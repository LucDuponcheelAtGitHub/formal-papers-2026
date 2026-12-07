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

public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Self-Contained Optimal Transport and Wasserstein-1 Metric Definitions

This module formalizes the foundational optimal transport definitions and elementary metric and
Lipschitz properties of the dual and primal Wasserstein-1 distances from Joseph K. Miller,
*"A Formalization of the Mean-Field Derivation of the Vlasov Equation"* (`arXiv:2607.08986v2`), in
Lean under standard Lean axioms.

In accordance with the dependency isolation of the optimal transport layer in the source paper,
this file imports only general optimal transport foundations, with zero dependencies on
kinetic-theory or particle-system modules. Couplings use the canonical `TauCeti.IsCoupling`
predicate (`IsCoupling` is an `abbrev` for `TauCeti.IsCoupling`), and both the dual
Kantorovich–Rubinstein face (`wassersteinCost`, `wasserstein1`, `wassersteinBar`) and the primal
coupling face (`wassersteinCost_coupling`, `wasserstein1_coupling`) are defined and identified with
`TauCeti.transportCost` and `TauCeti.wassersteinEDist 1`.

## Main declarations

* `Papers.arxiv_2607_08986.IsCoupling`: canonical coupling predicate (`TauCeti.IsCoupling`).
* `Papers.arxiv_2607_08986.wassersteinCost`: dual Kantorovich–Rubinstein transport cost for a
  general ground cost `c : α → α → ℝ`.
* `Papers.arxiv_2607_08986.wasserstein1`: dual Wasserstein-1 distance (`c = dist`).
* `Papers.arxiv_2607_08986.wassersteinBar`: truncated dual Wasserstein distance
  (`c x y = min 1 (dist x y)`).
* `Papers.arxiv_2607_08986.wassersteinCost_coupling`: primal coupling transport cost.
* `Papers.arxiv_2607_08986.wasserstein1_coupling`: primal coupling Wasserstein-1 distance, shown
  equal to `TauCeti.wassersteinEDist 1`.
* `Papers.arxiv_2607_08986.wassersteinCost_self`,
  `Papers.arxiv_2607_08986.wassersteinCost_comm`,
  `Papers.arxiv_2607_08986.wassersteinCost_triangle`,
  `Papers.arxiv_2607_08986.wassersteinCost_lipschitz`,
  `Papers.arxiv_2607_08986.wasserstein1_self`,
  `Papers.arxiv_2607_08986.wasserstein1_comm`,
  `Papers.arxiv_2607_08986.wasserstein1_triangle`,
  `Papers.arxiv_2607_08986.wasserstein1_lipschitz`: pseudometric and Lipschitz test-function
  properties of the dual transport cost and Wasserstein-1 distance.

## Source correspondence

* Section 1.3, Definition 1.4 (`\label{def:w1}`): `wasserstein1`, `wasserstein1_coupling`.
* Section 2.1, Table 1 (`\label{tab:lgen}`): `wassersteinCost`, `wasserstein1`,
  `wasserstein1_coupling`, `wassersteinBar`.
* Section 3.2 (`\label{ssec:wasserstein}`): `wassersteinCost`, `wasserstein1`,
  `wasserstein1_coupling`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_08986

/-! ### Couplings of measures -/

section Coupling

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}

/-- A measure `π` on `α × β` is a coupling of `μ` and `ν` when its first and second marginal
pushforwards are `μ` and `ν` respectively (`TauCeti.IsCoupling`). -/
abbrev IsCoupling (π : Measure (α × β)) (μ : Measure α) (ν : Measure β) : Prop :=
  TauCeti.IsCoupling π μ ν

/-- Unfolding lemma for `IsCoupling`. -/
theorem isCoupling_def (π : Measure (α × β)) (μ : Measure α) (ν : Measure β) :
    IsCoupling π μ ν ↔ π.fst = μ ∧ π.snd = ν :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Characterization of `IsCoupling` in terms of the two marginal pushforwards. -/
@[scoped grind =]
theorem isCoupling_iff :
    IsCoupling π μ ν ↔ Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν :=
  ⟨fun h ↦ ⟨h.fst_eq, h.snd_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Pushing a measure forward along the diagonal map `x ↦ (x, x)` couples it with itself. -/
theorem isCoupling_diagonal (μ : Measure α) :
    IsCoupling (Measure.map (fun x ↦ (x, x)) μ) μ μ :=
  ⟨(Measure.map_map measurable_fst (measurable_id.prodMk measurable_id)).trans Measure.map_id,
    (Measure.map_map measurable_snd (measurable_id.prodMk measurable_id)).trans Measure.map_id⟩

/-- The product of two probability measures is a coupling of them. -/
theorem isCoupling_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsCoupling (μ.prod ν) μ ν :=
  TauCeti.isCoupling_prod μ ν

/-- Two Dirac measures are coupled by the Dirac measure at the pair. -/
theorem isCoupling_dirac_dirac (x : α) (y : β) :
    IsCoupling (Measure.dirac (x, y)) (Measure.dirac x) (Measure.dirac y) :=
  TauCeti.isCoupling_dirac_dirac x y

end Coupling

/-! ### Dual and primal optimal transport costs and Wasserstein-1 distance -/

section Definitions

/-- Dual Kantorovich–Rubinstein transport cost for a ground cost function `c : α → α → ℝ`:
the supremum of `ENNReal.ofReal (∫ f ∂μ - ∫ f ∂ν)` over functions `f : α → ℝ` satisfying
`∀ x y, |f x - f y| ≤ c x y`. -/
def wassersteinCost {α : Type*} [MeasurableSpace α] (c : α → α → ℝ) (μ ν : Measure α) :
    ENNReal :=
  ⨆ (f : α → ℝ) (_ : ∀ x y, |f x - f y| ≤ c x y),
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)

/-- Defining formula for `wassersteinCost`. -/
theorem wassersteinCost_def {α : Type*} [MeasurableSpace α] (c : α → α → ℝ)
    (μ ν : Measure α) :
    wassersteinCost c μ ν =
      ⨆ (f : α → ℝ) (_ : ∀ x y, |f x - f y| ≤ c x y),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) :=
  (rfl)

/-- Dual Wasserstein-1 distance between measures `μ` and `ν`, defined as `wassersteinCost`
with ground cost `dist`. -/
def wasserstein1 {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) : ENNReal :=
  wassersteinCost (fun x y => dist x y) μ ν

/-- Defining formula for `wasserstein1`. -/
theorem wasserstein1_def {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) :
    wasserstein1 μ ν = wassersteinCost (fun x y => dist x y) μ ν :=
  (rfl)

/-- Truncated dual Wasserstein-1 distance with ground cost `min 1 (dist x y)`. -/
def wassersteinBar {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) : ENNReal :=
  wassersteinCost (fun x y => min 1 (dist x y)) μ ν

/-- Defining formula for `wassersteinBar`. -/
theorem wassersteinBar_def {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) :
    wassersteinBar μ ν = wassersteinCost (fun x y => min 1 (dist x y)) μ ν :=
  (rfl)

/-- Primal Kantorovich coupling cost for a ground cost function `c : α → α → ℝ`:
the infimum of `∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π` over all couplings `π` of `μ` and `ν`. -/
def wassersteinCost_coupling {α : Type*} [MeasurableSpace α] (c : α → α → ℝ)
    (μ ν : Measure α) : ENNReal :=
  ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν),
    ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π

/-- Defining formula for `wassersteinCost_coupling`. -/
theorem wassersteinCost_coupling_def {α : Type*} [MeasurableSpace α] (c : α → α → ℝ)
    (μ ν : Measure α) :
    wassersteinCost_coupling c μ ν =
      ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν),
        ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π :=
  (rfl)

/-- Primal Wasserstein-1 distance defined as the infimum of `∫⁻ z, edist z.1 z.2 ∂π` over all
couplings `π` of `μ` and `ν`. -/
def wasserstein1_coupling {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) : ENNReal :=
  ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν), ∫⁻ z, edist z.1 z.2 ∂π

/-- Defining formula for `wasserstein1_coupling`. -/
theorem wasserstein1_coupling_def {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) :
    wasserstein1_coupling μ ν =
      ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν), ∫⁻ z, edist z.1 z.2 ∂π :=
  (rfl)

/-- The primal Wasserstein-1 coupling distance coincides with `wassersteinCost_coupling` for the
metric distance `dist`. -/
theorem wasserstein1_coupling_eq_wassersteinCost_coupling {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] (μ ν : Measure α) :
    wasserstein1_coupling μ ν = wassersteinCost_coupling dist μ ν := by
  simp only [wasserstein1_coupling, wassersteinCost_coupling, edist_dist]

/-- Pointwise `dist`-oscillation bound is equivalent to `LipschitzWith 1`. -/
private theorem forall_abs_sub_le_dist_iff_lipschitzWith_one {α : Type*} [PseudoMetricSpace α]
    {f : α → ℝ} :
    (∀ x y, |f x - f y| ≤ dist x y) ↔ LipschitzWith 1 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]

/-- The dual `wasserstein1` distance expressed as a supremum over `1`-Lipschitz functions. -/
theorem wasserstein1_eq_iSup_lipschitzWith {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) :
    wasserstein1 μ ν =
      ⨆ (f : α → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  simp only [wasserstein1, wassersteinCost, forall_abs_sub_le_dist_iff_lipschitzWith_one]

/-- Identification of `wassersteinCost_coupling` with `TauCeti.transportCost`. -/
theorem wassersteinCost_coupling_eq_transportCost {α : Type*} [MeasurableSpace α]
    (c : α → α → ℝ) (μ ν : Measure α) :
    wassersteinCost_coupling c μ ν =
      TauCeti.transportCost (fun z : α × α ↦ ENNReal.ofReal (c z.1 z.2)) μ ν := by
  simp only [wassersteinCost_coupling, TauCeti.transportCost_def]

/-- Identification of `wasserstein1_coupling` with `TauCeti.transportCost` for `edist`. -/
theorem wasserstein1_coupling_eq_transportCost {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] (μ ν : Measure α) :
    wasserstein1_coupling μ ν =
      TauCeti.transportCost (fun z : α × α ↦ edist z.1 z.2) μ ν := by
  simp only [wasserstein1_coupling, TauCeti.transportCost_def]

/-- On a second-countable pseudometric space with measurable open sets, `wasserstein1_coupling`
coincides with `TauCeti.wassersteinEDist 1`. -/
theorem wasserstein1_coupling_eq_wassersteinEDist_one {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    (μ ν : Measure α) :
    wasserstein1_coupling μ ν = TauCeti.wassersteinEDist 1 μ ν := by
  rw [wasserstein1_coupling_eq_transportCost,
    ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]

end Definitions

/-! ### Metric and Lipschitz properties of dual transport cost and Wasserstein-1 -/

section MetricAndLipschitz

variable {α : Type*} [MeasurableSpace α]

/-- Any test function `f` satisfying `∀ x y, |f x - f y| ≤ c x y` bounds `wassersteinCost c μ ν`
from below. -/
theorem wassersteinCost_lipschitz {c : α → α → ℝ} {μ ν : Measure α} {f : α → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c x y) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ wassersteinCost c μ ν :=
  le_iSup₂ (f := fun (f : α → ℝ) (_ : ∀ x y, |f x - f y| ≤ c x y) ↦
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)) f hf

/-- Any test function `f` satisfying `∀ x y, |f x - f y| ≤ c x y` has the absolute difference of
its integrals bounded by `wassersteinCost c μ ν`. -/
theorem wassersteinCost_lipschitz_abs {c : α → α → ℝ} {μ ν : Measure α} {f : α → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c x y) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ wassersteinCost c μ ν := by
  rcases le_total 0 (∫ x, f x ∂μ - ∫ x, f x ∂ν) with h | h
  · rw [abs_of_nonneg h]
    exact wassersteinCost_lipschitz hf
  · rw [abs_of_nonpos h]
    have hneg : ∀ x y, |(-f x) - (-f y)| ≤ c x y := fun x y ↦ by
      have hsub : -f x - -f y = -(f x - f y) := by ring
      rw [hsub, abs_neg]
      exact hf x y
    have hbound := wassersteinCost_lipschitz (μ := μ) (ν := ν) hneg
    simp only [integral_neg] at hbound
    convert hbound using 2
    ring

/-- The dual transport cost from a measure to itself is zero. -/
@[simp]
theorem wassersteinCost_self (c : α → α → ℝ) (μ : Measure α) :
    wassersteinCost c μ μ = 0 := by
  simp [wassersteinCost]

/-- Symmetry of the dual transport cost `wassersteinCost`: negating test functions exchanges the
roles of `μ` and `ν`. -/
theorem wassersteinCost_comm (c : α → α → ℝ) (μ ν : Measure α) :
    wassersteinCost c μ ν = wassersteinCost c ν μ := by
  have hle : ∀ μ₁ μ₂ : Measure α, wassersteinCost c μ₁ μ₂ ≤ wassersteinCost c μ₂ μ₁ := by
    intro μ₁ μ₂
    refine iSup₂_le fun f hf ↦ ?_
    have hneg : ∀ x y, |(-f x) - (-f y)| ≤ c x y := fun x y ↦ by
      have hsub : -f x - -f y = -(f x - f y) := by ring
      rw [hsub, abs_neg]
      exact hf x y
    have hbound := wassersteinCost_lipschitz (μ := μ₂) (ν := μ₁) hneg
    simp only [integral_neg] at hbound
    exact ( by congr 1; ring :
      ENNReal.ofReal (∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂) =
        ENNReal.ofReal (-∫ x, f x ∂μ₂ - -∫ x, f x ∂μ₁) ).trans_le hbound
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Triangle inequality for the dual transport cost `wassersteinCost`. -/
theorem wassersteinCost_triangle (c : α → α → ℝ) (μ ν κ : Measure α) :
    wassersteinCost c μ κ ≤ wassersteinCost c μ ν + wassersteinCost c ν κ := by
  refine iSup₂_le fun f hf ↦ ?_
  have hsplit : ∫ x, f x ∂μ - ∫ x, f x ∂κ =
      (∫ x, f x ∂μ - ∫ x, f x ∂ν) + (∫ x, f x ∂ν - ∫ x, f x ∂κ) := by ring
  rw [hsplit]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (wassersteinCost_lipschitz hf) (wassersteinCost_lipschitz hf))

/-- Monotonicity of `wassersteinCost` in the ground cost function. -/
theorem wassersteinCost_mono {c₁ c₂ : α → α → ℝ} (h : ∀ x y, c₁ x y ≤ c₂ x y)
    (μ ν : Measure α) :
    wassersteinCost c₁ μ ν ≤ wassersteinCost c₂ μ ν :=
  iSup₂_le fun _ hf ↦
    wassersteinCost_lipschitz fun x y ↦ (hf x y).trans (h x y)

variable [PseudoMetricSpace α]

/-- The dual Wasserstein-1 distance from a measure to itself is zero. -/
@[simp]
theorem wasserstein1_self (μ : Measure α) : wasserstein1 μ μ = 0 :=
  wassersteinCost_self _ μ

/-- Symmetry of the dual Wasserstein-1 distance. -/
theorem wasserstein1_comm (μ ν : Measure α) : wasserstein1 μ ν = wasserstein1 ν μ :=
  wassersteinCost_comm _ μ ν

/-- Triangle inequality for the dual Wasserstein-1 distance. -/
theorem wasserstein1_triangle (μ ν κ : Measure α) :
    wasserstein1 μ κ ≤ wasserstein1 μ ν + wasserstein1 ν κ :=
  wassersteinCost_triangle _ μ ν κ

/-- A `1`-Lipschitz function has its integral difference bounded by `wasserstein1`. -/
theorem ofReal_integral_sub_integral_le_wasserstein1 {μ ν : Measure α} {f : α → ℝ}
    (hf : LipschitzWith 1 f) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ wasserstein1 μ ν :=
  wassersteinCost_lipschitz (forall_abs_sub_le_dist_iff_lipschitzWith_one.mpr hf)

/-- A `1`-Lipschitz function has the absolute value of its integral difference bounded by
`wasserstein1`. -/
theorem ofReal_abs_integral_sub_integral_le_wasserstein1 {μ ν : Measure α} {f : α → ℝ}
    (hf : LipschitzWith 1 f) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ wasserstein1 μ ν :=
  wassersteinCost_lipschitz_abs (forall_abs_sub_le_dist_iff_lipschitzWith_one.mpr hf)

/-- An `L`-Lipschitz function has the absolute difference of its expectations under two
probability measures bounded by `L * wasserstein1 μ ν`. -/
theorem wasserstein1_lipschitz {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {L : ℝ≥0} {f : α → ℝ} (hf : LipschitzWith L f) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (L : ℝ≥0∞) * wasserstein1 μ ν := by
  by_cases hL : L = 0
  · subst hL
    have hne : Nonempty α := μ.nonempty_of_neZero
    obtain ⟨x₀⟩ := hne
    have hconst (x : α) : f x = f x₀ := by
      have hx := hf.dist_le_mul x x₀
      simpa [Real.dist_eq, sub_eq_zero] using hx
    have hμ : ∫ x, f x ∂μ = ∫ _, f x₀ ∂μ := integral_congr_ae (.of_forall hconst)
    have hν : ∫ x, f x ∂ν = ∫ _, f x₀ ∂ν := integral_congr_ae (.of_forall hconst)
    rw [hμ, hν, integral_const, integral_const, probReal_univ, probReal_univ,
      sub_self, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hLpos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)
    set g : α → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := by
      rw [← forall_abs_sub_le_dist_iff_lipschitzWith_one]
      intro x y
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hLpos, inv_mul_le_iff₀ hLpos]
      simpa [Real.dist_eq] using hf.dist_le_mul x y
    have hfg (x : α) : f x = (L : ℝ) * g x := by
      dsimp only [g]
      rw [mul_inv_cancel_left₀ hLpos.ne']
    have hμ : ∫ x, f x ∂μ = (L : ℝ) * ∫ x, g x ∂μ := by
      rw [integral_congr_ae (.of_forall hfg), integral_const_mul]
    have hν : ∫ x, f x ∂ν = (L : ℝ) * ∫ x, g x ∂ν := by
      rw [integral_congr_ae (.of_forall hfg), integral_const_mul]
    have hint : |∫ x, f x ∂μ - ∫ x, f x ∂ν| = (L : ℝ) * |∫ x, g x ∂μ - ∫ x, g x ∂ν| := by
      rw [hμ, hν, ← mul_sub, abs_mul, abs_of_pos hLpos]
    rw [hint, ENNReal.ofReal_mul hLpos.le, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_of_nonneg_left
      (ofReal_abs_integral_sub_integral_le_wasserstein1 hg) zero_le

/-- The truncated Wasserstein distance `wassersteinBar` is bounded above by `wasserstein1`. -/
theorem wassersteinBar_le_wasserstein1 (μ ν : Measure α) :
    wassersteinBar μ ν ≤ wasserstein1 μ ν :=
  wassersteinCost_mono (fun x y ↦ min_le_right 1 (dist x y)) μ ν

/-- For probability measures on a pseudometric space with measurable open sets, the truncated
Wasserstein distance `wassersteinBar` is at most `1`. -/
theorem wassersteinBar_le_one [OpensMeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinBar μ ν ≤ 1 := by
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have : Nonempty α := ⟨x₀⟩
  have hlip : LipschitzWith 1 f :=
    forall_abs_sub_le_dist_iff_lipschitzWith_one.mp fun x y ↦
      (hf x y).trans (min_le_right 1 (dist x y))
  have hosc : ∀ x y, |f x - f y| ≤ 1 := fun x y ↦
    (hf x y).trans (min_le_left 1 (dist x y))
  have hbdd : BddBelow (Set.range f) :=
    ⟨f x₀ - 1, Set.forall_mem_range.2 fun y ↦ by linarith [(abs_le.1 (hosc x₀ y)).2]⟩
  set a : ℝ := ⨅ y, f y
  have ha_le : ∀ y, a ≤ f y := fun y ↦ ciInf_le hbdd y
  have hle_a : ∀ x, f x ≤ a + 1 := fun x ↦ by
    rw [← sub_le_iff_le_add]
    exact le_ciInf fun y ↦ by linarith [(abs_le.1 (hosc x y)).2]
  have hf_int (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable f ρ := by
    refine Integrable.of_bound hlip.continuous.aestronglyMeasurable (|f x₀| + 1)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f x) (f x₀), hosc x x₀]
  have hμ_le : ∫ x, f x ∂μ ≤ a + 1 := by
    calc ∫ x, f x ∂μ ≤ ∫ _, (a + 1) ∂μ :=
          integral_mono (hf_int μ) (integrable_const _) hle_a
      _ = a + 1 := by simp [probReal_univ]
  have hν_ge : a ≤ ∫ y, f y ∂ν := by
    calc a = ∫ _, a ∂ν := by simp [probReal_univ]
      _ ≤ ∫ y, f y ∂ν := integral_mono (integrable_const _) (hf_int ν) ha_le
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end MetricAndLipschitz

end Papers.arxiv_2607_08986

end
