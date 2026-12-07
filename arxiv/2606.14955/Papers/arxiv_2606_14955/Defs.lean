module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coral--Macroalgae Reef Model with Crowding: Core Definitions

This module formalizes the benthic coral--macroalgae--turf model with density-dependent coral
crowding from Blackwood, Nik, and Nik (`arXiv:2606.14955`, Sections 2--4):

- The 3-species cover ODE system (Eq. (2.1), Eq. (2.2)) and crowding mortality
  `m(C) = m₀ + d C^δ` (Eq. (2.3)).
- Standing parameter assumptions `(GA)` (Section 2, (GA)), with a concrete witness verifying joint
  satisfiability.
- The reduced planar system `(dx/dt, dy/dt) = (x F(x, y), y G(x, y))` (Eq. (2.5)) on the
  open biologically relevant simplex `Ω` (Eq. (2.6)).
- Nullcline graphs `y = M(x)` (Eq. (3.1)) and `x = K(y)` (Eq. (3.5)), boundary intercepts
  `y_A, x_B, y_C, x_D` (Eqs. (3.2)--(3.7)), and boundary equilibria `O, B, C`.
- Grazing thresholds `g₁` (Eq. (3.11)), `g₀` (Eq. (3.12)), the reduced scalar function
  `L(y)` (Eq. (4.1)) and its derivatives (Eq. (4.3)), the grazing profile `g̃(y)`
  (Eq. (4.9)), and `g⋆` (Eq. (4.10)).
- Linearization Jacobian `J(x, y)` (Eq. (3.10)) and local equilibrium classification
  predicates.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Model Parameters and Standing Assumptions `(GA)` -/

/-- Parameter tuple `(a, b, γ, g, n, m₀, d, δ)` of the coral--macroalgae crowding model. -/
@[ext]
structure ModelParams where
  /-- Rate at which macroalgae overgrow coral (`a`). -/
  a : ℝ
  /-- Rate at which coral overgrows algal turf (`b`). -/
  b : ℝ
  /-- Rate at which macroalgae spread vegetatively over turf (`γ`). -/
  γ : ℝ
  /-- Maximum grazing rate on algae (`g`). -/
  g : ℝ
  /-- Natural mortality rate of macroalgae (`n`). -/
  n : ℝ
  /-- Density-independent baseline coral mortality rate (`m₀`). -/
  m₀ : ℝ
  /-- Crowding (density-dependent) coral mortality coefficient (`d`). -/
  d : ℝ
  /-- Crowding exponent (`δ`). -/
  δ : ℝ

/-- Standing parameter assumptions `(GA)` (Section 2, (GA)). -/
structure GeneralAssumptions (p : ModelParams) : Prop where
  /-- Positivity of `a`. -/
  a_pos : 0 < p.a
  /-- Positivity of `b`. -/
  b_pos : 0 < p.b
  /-- Positivity of `γ`. -/
  γ_pos : 0 < p.γ
  /-- Positivity of `g`. -/
  g_pos : 0 < p.g
  /-- Positivity of `n`. -/
  n_pos : 0 < p.n
  /-- Positivity of `m₀`. -/
  m₀_pos : 0 < p.m₀
  /-- Positivity of `d`. -/
  d_pos : 0 < p.d
  /-- Positivity of `δ`. -/
  δ_pos : 0 < p.δ
  /-- Baseline coral mortality is strictly smaller than coral overgrowth rate (`b > m₀`). -/
  m₀_lt_b : p.m₀ < p.b
  /-- Macroalgal overgrowth of coral is slower than vegetative spread (`a < γ`). -/
  a_lt_γ : p.a < p.γ
  /-- Upper bound `n < min {a, γ - g, γ(a + m₀)/(a + b)}`. -/
  n_lt_min : p.n < min p.a (min (p.γ - p.g) (p.γ * (p.a + p.m₀) / (p.a + p.b)))
  /-- Upper bound on `m₀ + d` ensuring `g₀ < g₁`. -/
  m₀_add_d_lt_min :
    p.m₀ + p.d < min
      (p.b / (2 * (p.a - p.n)) * (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n))
      (p.b / Real.sqrt (2 * (p.γ - p.a)) *
        Real.sqrt (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n))

namespace GeneralAssumptions

theorem n_lt_a {p : ModelParams} (h : GeneralAssumptions p) : p.n < p.a :=
  lt_of_lt_of_le h.n_lt_min (min_le_left _ _)

theorem n_lt_γ_sub_g {p : ModelParams} (h : GeneralAssumptions p) : p.n < p.γ - p.g :=
  lt_of_lt_of_le h.n_lt_min ((min_le_right _ _).trans (min_le_left _ _))

theorem g_add_n_lt_γ {p : ModelParams} (h : GeneralAssumptions p) : p.g + p.n < p.γ := by
  linarith [h.n_lt_γ_sub_g]

theorem n_lt_threshold {p : ModelParams} (h : GeneralAssumptions p) :
    p.n < p.γ * (p.a + p.m₀) / (p.a + p.b) :=
  lt_of_lt_of_le h.n_lt_min ((min_le_right _ _).trans (min_le_right _ _))

theorem m₀_add_d_lt_lin {p : ModelParams} (h : GeneralAssumptions p) :
    p.m₀ + p.d < p.b / (2 * (p.a - p.n)) * (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n) :=
  lt_of_lt_of_le h.m₀_add_d_lt_min (min_le_left _ _)

theorem m₀_add_d_lt_sqrt {p : ModelParams} (h : GeneralAssumptions p) :
    p.m₀ + p.d <
      p.b / Real.sqrt (2 * (p.γ - p.a)) *
        Real.sqrt (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n) :=
  lt_of_lt_of_le h.m₀_add_d_lt_min (min_le_right _ _)

theorem a_add_b_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < p.a + p.b :=
  add_pos h.a_pos h.b_pos

theorem γ_sub_a_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < p.γ - p.a :=
  sub_pos.mpr h.a_lt_γ

theorem a_sub_n_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < p.a - p.n :=
  sub_pos.mpr h.n_lt_a

theorem b_sub_m₀_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < p.b - p.m₀ :=
  sub_pos.mpr h.m₀_lt_b

theorem m₀_add_d_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < p.m₀ + p.d :=
  add_pos h.m₀_pos h.d_pos

end GeneralAssumptions

/-- Replace the grazing rate `g` in a parameter tuple while keeping all other parameters fixed. -/
@[expose]
def ModelParams.withGrazing (p : ModelParams) (g' : ℝ) : ModelParams :=
  { p with g := g' }

@[simp] theorem ModelParams.withGrazing_a (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').a = p.a := rfl
@[simp] theorem ModelParams.withGrazing_b (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').b = p.b := rfl
@[simp] theorem ModelParams.withGrazing_γ (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').γ = p.γ := rfl
@[simp] theorem ModelParams.withGrazing_g (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').g = g' := rfl
@[simp] theorem ModelParams.withGrazing_n (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').n = p.n := rfl
@[simp] theorem ModelParams.withGrazing_m₀ (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').m₀ = p.m₀ := rfl
@[simp] theorem ModelParams.withGrazing_d (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').d = p.d := rfl
@[simp] theorem ModelParams.withGrazing_δ (p : ModelParams) (g' : ℝ) :
    (p.withGrazing g').δ = p.δ := rfl

theorem GeneralAssumptions.withGrazing {p : ModelParams} (h : GeneralAssumptions p)
    {g' : ℝ} (hg'₀ : 0 < g') (hg'₁ : p.n < p.γ - g') :
    GeneralAssumptions (p.withGrazing g') where
  a_pos := h.a_pos
  b_pos := h.b_pos
  γ_pos := h.γ_pos
  g_pos := hg'₀
  n_pos := h.n_pos
  m₀_pos := h.m₀_pos
  d_pos := h.d_pos
  δ_pos := h.δ_pos
  m₀_lt_b := h.m₀_lt_b
  a_lt_γ := h.a_lt_γ
  n_lt_min := lt_min h.n_lt_a (lt_min hg'₁ h.n_lt_threshold)
  m₀_add_d_lt_min := h.m₀_add_d_lt_min

/-! ### 2. Coral Crowding Mortality, 3-Species System, and Planar Reduction -/

/-- Density-dependent coral mortality `m(C) = m₀ + d C^δ` (Eq. (2.3)). -/
@[expose] def coralMortality (p : ModelParams) (C : ℝ) : ℝ :=
  p.m₀ + p.d * C ^ p.δ

theorem coralMortality_apply (p : ModelParams) (C : ℝ) :
    coralMortality p C = p.m₀ + p.d * C ^ p.δ :=
  rfl

/-- Calibration range equivalence (Eq. (2.3), lines 187--194): for `d > 0` and `δ > 0`,
`m(C) ∈ [0.02, 0.30]` for all `C ∈ [0, 1]` iff `0.02 ≤ m₀` and `m₀ + d ≤ 0.30`. -/
theorem coralMortality_mem_Icc_iff {p : ModelParams} (hd : 0 < p.d) (hδ : 0 < p.δ) :
    (∀ C ∈ Icc (0 : ℝ) 1, coralMortality p C ∈ Icc (0.02 : ℝ) 0.30) ↔
      0.02 ≤ p.m₀ ∧ p.m₀ + p.d ≤ 0.30 := by
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    simp only [coralMortality_apply, Real.zero_rpow hδ.ne', mul_zero, add_zero,
      Real.one_rpow, mul_one, mem_Icc] at h0 h1
    exact ⟨h0.1, h1.2⟩
  · rintro ⟨hm₀, hmd⟩ C ⟨hC0, hC1⟩
    have hpow_nonneg : 0 ≤ C ^ p.δ := Real.rpow_nonneg hC0 _
    have hpow_le_one : C ^ p.δ ≤ 1 := Real.rpow_le_one hC0 hC1 hδ.le
    simp only [coralMortality_apply, mem_Icc]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Full 3-species benthic ODE vector field `(dM/dt, dC/dt, dT/dt)` (Eq. (2.2)). -/
@[expose] def cmtField (p : ModelParams) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let M := q.1
  let C := q.2.1
  let T := q.2.2
  (p.a * M * C + p.γ * M * T - p.g * M / (M + T) - p.n * M,
   p.b * C * T - p.a * M * C - coralMortality p C * C,
   p.g * M / (M + T) + p.n * M + coralMortality p C * C - p.b * C * T - p.γ * M * T)

theorem cmtField_def (p : ModelParams) (q : ℝ × ℝ × ℝ) :
    cmtField p q =
      (p.a * q.1 * q.2.1 + p.γ * q.1 * q.2.2 - p.g * q.1 / (q.1 + q.2.2) - p.n * q.1,
       p.b * q.2.1 * q.2.2 - p.a * q.1 * q.2.1 - coralMortality p q.2.1 * q.2.1,
       p.g * q.1 / (q.1 + q.2.2) + p.n * q.1 + coralMortality p q.2.1 * q.2.1 -
         p.b * q.2.1 * q.2.2 - p.γ * q.1 * q.2.2) :=
  rfl

/-- Total seabed cover is conserved by the 3-species vector field (Eq. (2.1),
Eq. (2.2)). -/
theorem cmtField_sum_zero (p : ModelParams) (q : ℝ × ℝ × ℝ) :
    (cmtField p q).1 + (cmtField p q).2.1 + (cmtField p q).2.2 = 0 := by
  simp only [cmtField_def]
  ring

/-- Macroalgal per-capita growth factor `F(x, y)` (Eq. (2.5a)). -/
@[expose] def macroFactor (p : ModelParams) (x y : ℝ) : ℝ :=
  p.γ * (1 - x) - p.n + (p.a - p.γ) * y - p.g / (1 - y)

theorem macroFactor_apply (p : ModelParams) (x y : ℝ) :
    macroFactor p x y = p.γ * (1 - x) - p.n + (p.a - p.γ) * y - p.g / (1 - y) :=
  rfl

/-- Coral per-capita growth factor `G(x, y)` (Eq. (2.5b)). -/
@[expose] def coralFactor (p : ModelParams) (x y : ℝ) : ℝ :=
  p.b - p.m₀ - (p.a + p.b) * x - p.b * y - p.d * y ^ p.δ

theorem coralFactor_apply (p : ModelParams) (x y : ℝ) :
    coralFactor p x y = p.b - p.m₀ - (p.a + p.b) * x - p.b * y - p.d * y ^ p.δ :=
  rfl

/-- Reduced planar ODE vector field `V(x, y) = (x F(x, y), y G(x, y))` (Eq. (2.5)). -/
@[expose] def planarField (p : ModelParams) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * macroFactor p q.1 q.2, q.2 * coralFactor p q.1 q.2)

theorem planarField_def (p : ModelParams) (q : ℝ × ℝ) :
    planarField p q = (q.1 * macroFactor p q.1 q.2, q.2 * coralFactor p q.1 q.2) :=
  rfl

theorem planarField_apply (p : ModelParams) (x y : ℝ) :
    planarField p (x, y) = (x * macroFactor p x y, y * coralFactor p x y) :=
  rfl

/-- Exact algebraic equivalence between the 3-species system on `C + M + T = 1` and the planar
system `(x, y) = (M, C)` (Eqs. (2.4)--(2.5)). -/
theorem cmtField_eq_planarField_of_cover (p : ModelParams) {M C T : ℝ} (hcover : C + M + T = 1) :
    (cmtField p (M, C, T)).1 = (planarField p (M, C)).1 ∧
    (cmtField p (M, C, T)).2.1 = (planarField p (M, C)).2 := by
  have hT : T = 1 - C - M := by linarith
  simp only [cmtField_def, planarField_apply, macroFactor_apply, coralFactor_apply,
    coralMortality_apply, hT]
  constructor <;> ring

/-- Biologically relevant open domain `Ω = {(x, y) ∈ ℝ² : x > 0, y > 0, x + y < 1}`
(Eq. (2.6)). -/
@[expose] def bioRegion : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}

theorem mem_bioRegion_iff {q : ℝ × ℝ} :
    q ∈ bioRegion ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 :=
  Iff.rfl

theorem isOpen_bioRegion : IsOpen bioRegion :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem convex_bioRegion : Convex ℝ bioRegion := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  simp only [mem_bioRegion_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; exact mul_pos (by linarith) h₂.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h₁.1) (mul_nonneg hb h₂.1.le)
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; exact mul_pos (by linarith) h₂.2.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h₁.2.1) (mul_nonneg hb h₂.2.1.le)
  · calc a * x₁ + b * x₂ + (a * y₁ + b * y₂)
        = a * (x₁ + y₁) + b * (x₂ + y₂) := by ring
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_mul, zero_add] at hab ⊢
            exact mul_lt_mul_of_pos_left h₂.2.2 (by linarith)
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁.2.2 ha')
              (mul_le_mul_of_nonneg_left h₂.2.2.le hb)
      _ = 1 := by linarith

theorem bioRegion_subset_Ioo : bioRegion ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

/-- Closure of `Ω`: `{(x, y) ∈ ℝ² : 0 ≤ x, 0 ≤ y, x + y ≤ 1}`. -/
@[expose] def closedBioRegion : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

theorem mem_closedBioRegion_iff {q : ℝ × ℝ} :
    q ∈ closedBioRegion ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 :=
  Iff.rfl

theorem closure_bioRegion_eq : closure bioRegion = closedBioRegion := by
  apply Subset.antisymm
  · exact (IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (IsClosed.inter (isClosed_le continuous_const continuous_snd)
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).closure_subset_iff.mpr
      fun q hq ↦ ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨((1 - t) * x + t / 4, (1 - t) * y + t / 4), ?_, ?_⟩
    · simp only [mem_bioRegion_iff]
      have h1t : 0 < 1 - t := sub_pos.mpr ht_lt_one
      refine ⟨by positivity, by positivity, ?_⟩
      have hsum : (1 - t) * x + t / 4 + ((1 - t) * y + t / 4) = (1 - t) * (x + y) + t / 2 := by
        ring
      rw [hsum]
      nlinarith
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hx_diff : |x - ((1 - t) * x + t / 4)| = t * |x - 1 / 4| := by
        rw [show x - ((1 - t) * x + t / 4) = t * (x - 1 / 4) by ring, abs_mul,
          abs_of_pos ht_pos]
      have hy_diff : |y - ((1 - t) * y + t / 4)| = t * |y - 1 / 4| := by
        rw [show y - ((1 - t) * y + t / 4) = t * (y - 1 / 4) by ring, abs_mul,
          abs_of_pos ht_pos]
      rw [hx_diff, hy_diff]
      have hx1 : x ≤ 1 := by linarith
      have hy1 : y ≤ 1 := by linarith
      have hbx : |x - 1 / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hby : |y - 1 / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ht_le : t ≤ ε / 4 := min_le_right _ _
      exact max_lt (by nlinarith) (by nlinarith)

/-- The topological frontier `∂Ω` of `bioRegion` equals `closedBioRegion \ bioRegion`. -/
theorem frontier_bioRegion_eq : frontier bioRegion = closedBioRegion \ bioRegion := by
  rw [frontier, closure_bioRegion_eq, isOpen_bioRegion.interior_eq]

/-! ### 3. Nullclines, Intercepts, Boundary Equilibria, and Thresholds -/

/-- Macroalgal nullcline branch `y = M(x)` (Eq. (3.1)). -/
@[expose] def macroNullcline (p : ModelParams) (x : ℝ) : ℝ :=
  (2 * p.γ - p.a - p.n - p.γ * x -
    Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a))) /
    (2 * (p.γ - p.a))

theorem macroNullcline_apply (p : ModelParams) (x : ℝ) :
    macroNullcline p x =
      (2 * p.γ - p.a - p.n - p.γ * x -
        Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a))) /
        (2 * (p.γ - p.a)) :=
  rfl

/-- `y`-intercept `y_A = M(0)` of the macroalgal nullcline (Eq. (3.2)). -/
@[expose] def yA (p : ModelParams) : ℝ :=
  macroNullcline p 0

theorem yA_def (p : ModelParams) : yA p = macroNullcline p 0 := rfl

/-- `x`-intercept `x_B = 1 - (g + n)/γ` of the macroalgal nullcline (Eq. (3.3)). -/
@[expose] def xB (p : ModelParams) : ℝ :=
  1 - (p.g + p.n) / p.γ

theorem xB_def (p : ModelParams) : xB p = 1 - (p.g + p.n) / p.γ := rfl

/-- Auxiliary monotone function `H(y) = b y + d y^δ` defining `y_C` (Eq. (3.6)). -/
@[expose] def coralSlopeAux (p : ModelParams) (y : ℝ) : ℝ :=
  p.b * y + p.d * y ^ p.δ

theorem coralSlopeAux_apply (p : ModelParams) (y : ℝ) :
    coralSlopeAux p y = p.b * y + p.d * y ^ p.δ :=
  rfl

theorem strictMonoOn_coralSlopeAux {p : ModelParams} (hb : 0 < p.b) (hd : 0 < p.d)
    (hδ : 0 < p.δ) : StrictMonoOn (coralSlopeAux p) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [coralSlopeAux_apply]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy hb)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₁ hy.le hδ.le) hd.le)

theorem existsUnique_yC {p : ModelParams} (h : GeneralAssumptions p) :
    ∃! y : ℝ, y ∈ Ioo (0 : ℝ) 1 ∧ coralSlopeAux p y = p.b - p.m₀ := by
  have hcont : ContinuousOn (coralSlopeAux p) (Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h.δ_pos.le).continuousOn)
  have h0 : coralSlopeAux p 0 = 0 := by
    simp [coralSlopeAux_apply, Real.zero_rpow h.δ_pos.ne']
  have h1 : coralSlopeAux p 1 = p.b + p.d := by
    simp [coralSlopeAux_apply]
  have hmem : p.b - p.m₀ ∈ Ioo (coralSlopeAux p 0) (coralSlopeAux p 1) := by
    rw [h0, h1]
    exact ⟨h.b_sub_m₀_pos, by linarith [h.m₀_pos, h.d_pos]⟩
  obtain ⟨y, hy_icc, hy_eq⟩ := intermediate_value_Icc zero_le_one hcont
    ⟨hmem.1.le, hmem.2.le⟩
  have hy_ne0 : y ≠ 0 := by rintro rfl; linarith [h0, hmem.1]
  have hy_ne1 : y ≠ 1 := by rintro rfl; linarith [h1, hmem.2]
  have hy_ioo : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hy_icc.1 hy_ne0.symm, lt_of_le_of_ne hy_icc.2 hy_ne1⟩
  refine ⟨y, ⟨hy_ioo, hy_eq⟩, fun y' ⟨hy'_ioo, hy'_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_coralSlopeAux h.b_pos h.d_pos h.δ_pos
  rcases lt_trichotomy y' y with hlt | rfl | hgt
  · linarith [hmono hy'_ioo.1.le hy_ioo.1.le hlt]
  · rfl
  · linarith [hmono hy_ioo.1.le hy'_ioo.1.le hgt]

/-- Unique root `y_C ∈ (0, 1)` of `b y_C + d y_C^δ = b - m₀` (Eq. (3.6)). -/
def yC (p : ModelParams) : ℝ := by
  classical
  exact if h : GeneralAssumptions p then Classical.choose (existsUnique_yC h) else 0

theorem yC_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) : yC p ∈ Ioo (0 : ℝ) 1 := by
  classical
  simp only [yC]
  split_ifs
  exact (Classical.choose_spec (existsUnique_yC h)).1.1

theorem yC_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < yC p :=
  (yC_mem_Ioo h).1

theorem yC_lt_one {p : ModelParams} (h : GeneralAssumptions p) : yC p < 1 :=
  (yC_mem_Ioo h).2

theorem yC_spec {p : ModelParams} (h : GeneralAssumptions p) :
    coralSlopeAux p (yC p) = p.b - p.m₀ := by
  classical
  simp only [yC]
  split_ifs
  exact (Classical.choose_spec (existsUnique_yC h)).1.2

theorem yC_eq_of_spec {p : ModelParams} (h : GeneralAssumptions p) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (heq : coralSlopeAux p y = p.b - p.m₀) :
    y = yC p := by
  classical
  simp only [yC]
  split_ifs
  exact (Classical.choose_spec (existsUnique_yC h)).2 y ⟨⟨hy0, hy1⟩, heq⟩

@[simp]
theorem yC_withGrazing {p : ModelParams} (h : GeneralAssumptions p) {g' : ℝ}
    (hg'₀ : 0 < g') (hg'₁ : p.n < p.γ - g') :
    yC (p.withGrazing g') = yC p := by
  have hy0 : 0 < yC p := yC_pos h
  have hy1 : yC p < 1 := yC_lt_one h
  have hspec : coralSlopeAux p (yC p) = p.b - p.m₀ := yC_spec h
  exact (yC_eq_of_spec (h.withGrazing hg'₀ hg'₁) hy0 hy1 hspec).symm

/-- Coral nullcline graph `x = K(y) = (b - m₀ - b y - d y^δ) / (a + b)` (Eq. (3.5)). -/
@[expose] def coralNullcline (p : ModelParams) (y : ℝ) : ℝ :=
  (p.b - p.m₀ - p.b * y - p.d * y ^ p.δ) / (p.a + p.b)

theorem coralNullcline_apply (p : ModelParams) (y : ℝ) :
    coralNullcline p y = (p.b - p.m₀ - p.b * y - p.d * y ^ p.δ) / (p.a + p.b) :=
  rfl

/-- `x`-intercept `x_D = K(0) = (b - m₀)/(a + b)` of the coral nullcline (Eq. (3.7)). -/
@[expose] def xD (p : ModelParams) : ℝ :=
  coralNullcline p 0

theorem xD_def (p : ModelParams) : xD p = coralNullcline p 0 := rfl

/-- Trivial boundary equilibrium `O = (0, 0)`. -/
@[expose] def eqO : ℝ × ℝ := (0, 0)

theorem eqO_def : eqO = ((0 : ℝ), (0 : ℝ)) := rfl

/-- Macroalgae-only boundary equilibrium `B = (x_B, 0)`. -/
@[expose] def eqB (p : ModelParams) : ℝ × ℝ := (xB p, 0)

theorem eqB_def (p : ModelParams) : eqB p = (xB p, 0) := rfl

/-- Coral-only boundary equilibrium `C = (0, y_C)`. -/
@[expose] def eqC (p : ModelParams) : ℝ × ℝ := (0, yC p)

theorem eqC_def (p : ModelParams) : eqC p = (0, yC p) := rfl

/-- Upper grazing threshold `g₁ = γ(a + m₀)/(a + b) - n` (Eq. (3.11)). -/
@[expose] def g1 (p : ModelParams) : ℝ :=
  p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n

theorem g1_apply (p : ModelParams) :
    g1 p = p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n :=
  rfl

@[simp]
theorem g1_withGrazing (p : ModelParams) (g' : ℝ) :
    g1 (p.withGrazing g') = g1 p :=
  rfl

/-- Lower grazing threshold `g₀ = (1 - y_C)(γ - n + (a - γ)y_C)` (Eq. (3.12)). -/
@[expose] def g0 (p : ModelParams) : ℝ :=
  (1 - yC p) * (p.γ - p.n + (p.a - p.γ) * yC p)

theorem g0_apply (p : ModelParams) :
    g0 p = (1 - yC p) * (p.γ - p.n + (p.a - p.γ) * yC p) :=
  rfl

theorem g0_withGrazing {p : ModelParams} (h : GeneralAssumptions p) {g' : ℝ}
    (hg'₀ : 0 < g') (hg'₁ : p.n < p.γ - g') :
    g0 (p.withGrazing g') = g0 p := by
  simp [g0_apply, yC_withGrazing h hg'₀ hg'₁]

/-- Reduced scalar function `L(y) = F(K(y), y)` (Eq. (4.1)). -/
@[expose] def reducedL (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ * (p.a + p.m₀ + p.b * y + p.d * y ^ p.δ) / (p.a + p.b) -
    p.n + (p.a - p.γ) * y - p.g / (1 - y)

theorem reducedL_apply (p : ModelParams) (y : ℝ) :
    reducedL p y =
      p.γ * (p.a + p.m₀ + p.b * y + p.d * y ^ p.δ) / (p.a + p.b) -
        p.n + (p.a - p.γ) * y - p.g / (1 - y) :=
  rfl

/-- First derivative `L'(y)` of the reduced scalar function (Eq. (4.3)). -/
@[expose] def reducedLDeriv (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ * (p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b) + (p.a - p.γ) - p.g / (1 - y) ^ 2

theorem reducedLDeriv_def (p : ModelParams) (y : ℝ) :
    reducedLDeriv p y =
      p.γ * (p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b) + (p.a - p.γ) -
        p.g / (1 - y) ^ 2 :=
  rfl

theorem reducedLDeriv_apply (p : ModelParams) (y : ℝ) :
    reducedLDeriv p y =
      p.γ * (p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b) + (p.a - p.γ) -
        p.g / (1 - y) ^ 2 :=
  rfl

/-- Second derivative `L''(y)` of the reduced scalar function (Eq. (4.3)). -/
@[expose] def reducedLSecondDeriv (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b) - 2 * p.g / (1 - y) ^ 3

theorem reducedLSecondDeriv_def (p : ModelParams) (y : ℝ) :
    reducedLSecondDeriv p y =
      p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b) - 2 * p.g / (1 - y) ^ 3 :=
  rfl

theorem reducedLSecondDeriv_apply (p : ModelParams) (y : ℝ) :
    reducedLSecondDeriv p y =
      p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b) - 2 * p.g / (1 - y) ^ 3 :=
  rfl

/-- Third derivative `L'''(y)` of the reduced scalar function. -/
@[expose] def reducedLThirdDeriv (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * y ^ (p.δ - 3) / (p.a + p.b) -
    6 * p.g / (1 - y) ^ 4

theorem reducedLThirdDeriv_def (p : ModelParams) (y : ℝ) :
    reducedLThirdDeriv p y =
      p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * y ^ (p.δ - 3) / (p.a + p.b) -
        6 * p.g / (1 - y) ^ 4 :=
  rfl

theorem reducedLThirdDeriv_apply (p : ModelParams) (y : ℝ) :
    reducedLThirdDeriv p y =
      p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * y ^ (p.δ - 3) / (p.a + p.b) -
        6 * p.g / (1 - y) ^ 4 :=
  rfl

/-- Grazing-independent profile `g̃(y)` (Eq. (4.9)), satisfying
`L(y) = (g̃(y) - g)/(1 - y)`. -/
@[expose] def tildeG (p : ModelParams) (y : ℝ) : ℝ :=
  (1 - y) * (p.γ / (p.a + p.b) * (p.a + p.m₀ + p.b * y + p.d * y ^ p.δ) -
    p.n + (p.a - p.γ) * y)

theorem tildeG_apply (p : ModelParams) (y : ℝ) :
    tildeG p y =
      (1 - y) * (p.γ / (p.a + p.b) * (p.a + p.m₀ + p.b * y + p.d * y ^ p.δ) -
        p.n + (p.a - p.γ) * y) :=
  rfl

@[simp]
theorem tildeG_withGrazing (p : ModelParams) (g' y : ℝ) :
    tildeG (p.withGrazing g') y = tildeG p y :=
  rfl

/-- Critical saddle-node grazing threshold `g⋆ = max_{y ∈ [0, y_C]} g̃(y)` (Eq. (4.10)). -/
@[expose] def gStar (p : ModelParams) : ℝ :=
  sSup (tildeG p '' Icc 0 (yC p))

theorem gStar_def (p : ModelParams) :
    gStar p = sSup (tildeG p '' Icc 0 (yC p)) :=
  rfl

@[simp]
theorem gStar_withGrazing {p : ModelParams} (h : GeneralAssumptions p) {g' : ℝ}
    (hg'₀ : 0 < g') (hg'₁ : p.n < p.γ - g') :
    gStar (p.withGrazing g') = gStar p := by
  have hfun : tildeG (p.withGrazing g') = tildeG p := funext (tildeG_withGrazing p g')
  simp only [gStar_def, hfun, yC_withGrazing h hg'₀ hg'₁]

/-! ### 4. Linearization Jacobian and Local Equilibrium Stability -/

/-- Jacobian matrix `J(x, y)` of the planar vector field (Eq. (3.10)). -/
@[expose] def planarJacobian (p : ModelParams) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![macroFactor p x y - p.γ * x, x * (p.a - p.γ - p.g / (1 - y) ^ 2);
     -(p.a + p.b) * y, coralFactor p x y - y * (p.b + p.δ * p.d * y ^ (p.δ - 1))]

theorem planarJacobian_def (p : ModelParams) (x y : ℝ) :
    planarJacobian p x y =
      !![macroFactor p x y - p.γ * x, x * (p.a - p.γ - p.g / (1 - y) ^ 2);
         -(p.a + p.b) * y, coralFactor p x y - y * (p.b + p.δ * p.d * y ^ (p.δ - 1))] :=
  rfl

/-- Equilibrium of the planar system Eq. (2.5). -/
@[expose] def IsEquilibrium (p : ModelParams) (q : ℝ × ℝ) : Prop :=
  planarField p q = 0

theorem isEquilibrium_def (p : ModelParams) (q : ℝ × ℝ) :
    IsEquilibrium p q = (planarField p q = 0) :=
  rfl

@[simp]
theorem isEquilibrium_iff {p : ModelParams} {q : ℝ × ℝ} :
    IsEquilibrium p q ↔ planarField p q = 0 :=
  Iff.rfl

/-- Interior equilibrium of Eq. (2.5) lying in `Ω`. -/
@[expose] def IsInteriorEquilibrium (p : ModelParams) (q : ℝ × ℝ) : Prop :=
  q ∈ bioRegion ∧ IsEquilibrium p q

theorem isInteriorEquilibrium_def (p : ModelParams) (q : ℝ × ℝ) :
    IsInteriorEquilibrium p q = (q ∈ bioRegion ∧ IsEquilibrium p q) :=
  rfl

theorem isInteriorEquilibrium_iff {p : ModelParams} {q : ℝ × ℝ} :
    IsInteriorEquilibrium p q ↔ q ∈ bioRegion ∧ IsEquilibrium p q :=
  Iff.rfl

/-- Hyperbolic stable node equilibrium (`planarField p q = 0`, `tr J < 0`, `det J > 0`, and
nonnegative real-eigenvalue discriminant `(tr J)^2 - 4 det J ≥ 0`). -/
@[expose] def IsStableNode (p : ModelParams) (q : ℝ × ℝ) : Prop :=
  let J := planarJacobian p q.1 q.2
  IsEquilibrium p q ∧ J.trace < 0 ∧ 0 < J.det ∧ 0 ≤ J.trace ^ 2 - 4 * J.det

theorem isStableNode_def (p : ModelParams) (q : ℝ × ℝ) :
    IsStableNode p q =
      (IsEquilibrium p q ∧
        (planarJacobian p q.1 q.2).trace < 0 ∧ 0 < (planarJacobian p q.1 q.2).det ∧
        0 ≤ (planarJacobian p q.1 q.2).trace ^ 2 - 4 * (planarJacobian p q.1 q.2).det) :=
  rfl

theorem isStableNode_iff {p : ModelParams} {q : ℝ × ℝ} :
    IsStableNode p q ↔
      IsEquilibrium p q ∧
        (planarJacobian p q.1 q.2).trace < 0 ∧ 0 < (planarJacobian p q.1 q.2).det ∧
        0 ≤ (planarJacobian p q.1 q.2).trace ^ 2 - 4 * (planarJacobian p q.1 q.2).det :=
  Iff.rfl

/-- Hyperbolic saddle equilibrium (`planarField p q = 0` and `det J < 0`, i.e. one positive and
one negative real eigenvalue). -/
@[expose] def IsSaddle (p : ModelParams) (q : ℝ × ℝ) : Prop :=
  IsEquilibrium p q ∧ (planarJacobian p q.1 q.2).det < 0

theorem isSaddle_def (p : ModelParams) (q : ℝ × ℝ) :
    IsSaddle p q = (IsEquilibrium p q ∧ (planarJacobian p q.1 q.2).det < 0) :=
  rfl

theorem isSaddle_iff {p : ModelParams} {q : ℝ × ℝ} :
    IsSaddle p q ↔ IsEquilibrium p q ∧ (planarJacobian p q.1 q.2).det < 0 :=
  Iff.rfl

/-- Hyperbolic unstable node equilibrium (`planarField p q = 0`, `tr J > 0`, `det J > 0`, and
nonnegative real-eigenvalue discriminant `(tr J)^2 - 4 det J ≥ 0`). -/
@[expose] def IsUnstableNode (p : ModelParams) (q : ℝ × ℝ) : Prop :=
  let J := planarJacobian p q.1 q.2
  IsEquilibrium p q ∧ 0 < J.trace ∧ 0 < J.det ∧ 0 ≤ J.trace ^ 2 - 4 * J.det

theorem isUnstableNode_def (p : ModelParams) (q : ℝ × ℝ) :
    IsUnstableNode p q =
      (IsEquilibrium p q ∧
        0 < (planarJacobian p q.1 q.2).trace ∧ 0 < (planarJacobian p q.1 q.2).det ∧
        0 ≤ (planarJacobian p q.1 q.2).trace ^ 2 - 4 * (planarJacobian p q.1 q.2).det) :=
  rfl

theorem isUnstableNode_iff {p : ModelParams} {q : ℝ × ℝ} :
    IsUnstableNode p q ↔
      IsEquilibrium p q ∧
        0 < (planarJacobian p q.1 q.2).trace ∧ 0 < (planarJacobian p q.1 q.2).det ∧
        0 ≤ (planarJacobian p q.1 q.2).trace ^ 2 - 4 * (planarJacobian p q.1 q.2).det :=
  Iff.rfl

/-- Nonhyperbolic equilibrium with zero eigenvalue (`planarField p q = 0` and `det J(q) = 0`; see
`Boundary.not_isHyperbolicSingularity_of_isNonhyperbolic` for the spectral bridge to
`Dynamics.IsHyperbolicSingularity`). -/
@[expose] def IsNonhyperbolic (p : ModelParams) (q : ℝ × ℝ) : Prop :=
  IsEquilibrium p q ∧ (planarJacobian p q.1 q.2).det = 0

theorem isNonhyperbolic_def (p : ModelParams) (q : ℝ × ℝ) :
    IsNonhyperbolic p q = (IsEquilibrium p q ∧ (planarJacobian p q.1 q.2).det = 0) :=
  rfl

theorem isNonhyperbolic_iff {p : ModelParams} {q : ℝ × ℝ} :
    IsNonhyperbolic p q ↔ IsEquilibrium p q ∧ (planarJacobian p q.1 q.2).det = 0 :=
  Iff.rfl

/-! ### 5. Concrete Parameter Witness for Joint Non-Vacuity -/

/-- Concrete parameter set from Section 6.1 / Figure 5 (`a = 0.035`, `b = 1`, `γ = 0.82`,
`g = 0.0212`, `n = 0.03`, `m₀ = 0.03`, `d = 0.075`, `δ = 1.8`). -/
@[expose]
def exampleParamsThreeInterior : ModelParams where
  a := 7 / 200
  b := 1
  γ := 41 / 50
  g := 53 / 2500
  n := 3 / 100
  m₀ := 3 / 100
  d := 3 / 40
  δ := 9 / 5

/-- Proof that `exampleParamsThreeInterior` satisfies all standing assumptions `(GA)`. -/
theorem generalAssumptions_exampleParamsThreeInterior :
    GeneralAssumptions exampleParamsThreeInterior where
  a_pos := by simp [exampleParamsThreeInterior]
  b_pos := by simp [exampleParamsThreeInterior]
  γ_pos := by simp [exampleParamsThreeInterior]
  g_pos := by simp [exampleParamsThreeInterior]
  n_pos := by simp [exampleParamsThreeInterior]
  m₀_pos := by simp [exampleParamsThreeInterior]
  d_pos := by simp [exampleParamsThreeInterior]
  δ_pos := by simp [exampleParamsThreeInterior]
  m₀_lt_b := by simp [exampleParamsThreeInterior]; norm_num
  a_lt_γ := by simp [exampleParamsThreeInterior]; norm_num
  n_lt_min := by
    simp only [exampleParamsThreeInterior]
    refine lt_min (by norm_num) (lt_min (by norm_num) (by norm_num))
  m₀_add_d_lt_min := by
    simp only [exampleParamsThreeInterior]
    have hval :
        (41 / 50 : ℝ) * (7 / 200 + 3 / 100) / (7 / 200 + 1) - 3 / 100 = 89 / 4140 := by
      norm_num
    rw [hval]
    refine lt_min (by norm_num) ?_
    have hsqrt_gt : (146 / 1000 : ℝ) < Real.sqrt (89 / 4140) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 146 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt (2 * (41 / 50 - 7 / 200)) < (126 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 126 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hquot : (146 / 1000 : ℝ) / (126 / 100) <
        Real.sqrt (89 / 4140) / Real.sqrt (2 * (41 / 50 - 7 / 200)) :=
      div_lt_div₀ hsqrt_gt hsqrt_lt.le (by positivity) (by positivity)
    have hrewrite :
        (1 : ℝ) / Real.sqrt (2 * (41 / 50 - 7 / 200)) * Real.sqrt (89 / 4140) =
          Real.sqrt (89 / 4140) / Real.sqrt (2 * (41 / 50 - 7 / 200)) := by
      ring
    linarith

end

end Papers.arxiv_2606_14955
