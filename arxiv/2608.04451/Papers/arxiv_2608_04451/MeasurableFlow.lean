module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.ClarkeCalculus
public import PaperLib.Analysis.ODE.CaratheodoryMarchaud
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.Polish

/-!
# Measurable Assignment of Global Clarke Trajectories (`arXiv:2608.04451`)

Existence of global Clarke trajectories for every initial parameter vector, uniform exponential
Grönwall growth bounds, closed graph and Arzelà–Ascoli compactness of bounded-initial solution
bundles in `TrajSpace p`, Effros measurability of the solution correspondence, a global
Borel-measurable selection via Kuratowski–Ryll-Nardzewski, and measurable patching on measurable
subdomains.

## Main declarations

* `clarkeGrowthConst`, `norm_le_of_isDiffInclusionSolOn`, `norm_le_of_isClarkeTrajectory`:
  linear-growth constant and exponential Grönwall growth bounds along Clarke differential
  inclusion solutions.
* `exists_isNonautDiffInclusionSolOn_clarke`, `exists_isDiffInclusionSolOn_clarke`,
  `exists_isClarkeTrajectory`: finite-horizon and global existence of Clarke trajectories.
* `clarkeSolSet`, `clarkeSolSet_nonempty`, `isClosed_graph_clarkeSolSet`, `isClosed_clarkeSolSet`,
  `isCompact_clarkeSolSet_closedBall`: closed-graph and compact-bundle properties.
* `isEffrosMeasurable_clarkeSolSet`, `exists_measurableTrajAssignment`,
  `patch_measurableTrajAssignment`: Effros measurability, Kuratowski–Ryll-Nardzewski global
  selection, and measurable patching on measurable sets.

## Source correspondence

* `intro.tex` (line 130: "A measurable assignment of complete Clarke trajectories means a
  Borel-measurable choice of one complete Clarke trajectory for each initial condition")
* `proof.tex` (line 123: "patched with any measurable assignment outside U, producing a global
  measurable assignment")
-/

namespace Papers.arxiv_2608_04451

open Filter Function intervalIntegral MeasureTheory Metric ODE Set TopologicalSpace Topology
open VariationalAnalysis
open scoped BoundedContinuousFunction NNReal Pointwise Uniformity

public section

section FlowDefs

/-- Set of global forward Clarke trajectories in `TrajSpace p` starting from `θ₀`. -/
def clarkeSolSet (p : ℕ) [NeZero p] (θ₀ : ParamSpace p) : Set (TrajSpace p) :=
  {γ : TrajSpace p |
    γ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧ IsClarkeTrajectory p (trajExtend γ)}

/-- Global linear-growth constant for `clarkeGradSubdiff (lossFun p)`. -/
noncomputable def clarkeGrowthConst (p : ℕ) [NeZero p] : ℝ :=
  (norm_mem_clarkeGradSubdiff_lossFun_le (p := p)).choose

end FlowDefs

section FlowExistence

variable {p : ℕ} [NeZero p]

/-- Definitional unfolding of `clarkeSolSet`. -/
theorem clarkeSolSet_def (θ₀ : ParamSpace p) :
    clarkeSolSet p θ₀ =
      {γ : TrajSpace p |
        γ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧ IsClarkeTrajectory p (trajExtend γ)} := by rfl

/-- Membership characterization for `clarkeSolSet`. -/
@[simp, grind =]
theorem mem_clarkeSolSet_iff {θ₀ : ParamSpace p} {γ : TrajSpace p} :
    γ ∈ clarkeSolSet p θ₀ ↔
      γ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧ IsClarkeTrajectory p (trajExtend γ) := by rfl

/-- Nonnegativity of `clarkeGrowthConst p`. -/
theorem clarkeGrowthConst_nonneg : 0 ≤ clarkeGrowthConst p :=
  (norm_mem_clarkeGradSubdiff_lossFun_le (p := p)).choose_spec.1

/-- Linear growth bound `‖ξ‖ ≤ clarkeGrowthConst p * ‖θ‖` for `ξ ∈ clarkeGradSubdiff (lossFun p) θ`.
-/
theorem norm_mem_clarkeGradSubdiff_le (θ ξ : ParamSpace p)
    (hξ : ξ ∈ clarkeGradSubdiff (lossFun p) θ) :
    ‖ξ‖ ≤ clarkeGrowthConst p * ‖θ‖ :=
  (norm_mem_clarkeGradSubdiff_lossFun_le (p := p)).choose_spec.2 θ ξ hξ

/-- Exponential Grönwall growth bound along any finite-horizon Clarke differential inclusion
solution on `[0, T]`. -/
theorem norm_le_of_isDiffInclusionSolOn {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → ParamSpace p}
    (hγ : IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T γ) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ ‖γ 0‖ * Real.exp (clarkeGrowthConst p * t) := by
  obtain ⟨v, hv_int, hrep, hae⟩ := hγ
  let C : ℝ := clarkeGrowthConst p
  have hC0 : 0 ≤ C := clarkeGrowthConst_nonneg
  intro t ht
  have hcont : ContinuousOn (fun s ↦ ‖γ s‖) (Icc 0 T) :=
    (IsAbsolutelyContinuousOn.continuousOn hT ⟨v, hv_int, hrep⟩).norm
  have hk_int : IntegrableOn (fun _ : ℝ ↦ C) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hle : ∀ s ∈ Icc 0 T, ‖γ s‖ ≤ ‖γ 0‖ + ∫ r in (0 : ℝ)..s, C * ‖γ r‖ := fun s hs ↦ by
    have hsub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2
    have hvn : IntervalIntegrable (fun r ↦ ‖v r‖) volume 0 s :=
      (hv_int.mono_set hsub).norm
    have hCn : IntervalIntegrable (fun r ↦ C * ‖γ r‖) volume 0 s :=
      (continuousOn_const.mul (hcont.mono (uIcc_of_le hs.1 ▸
        Icc_subset_Icc_right hs.2))).intervalIntegrable
    have hnorm_le : ‖γ s‖ ≤ ‖γ 0‖ + ‖∫ r in (0 : ℝ)..s, v r‖ := by
      rw [hrep s hs]; exact norm_add_le (γ 0) (∫ r in (0 : ℝ)..s, v r)
    have hint_norm : ‖∫ r in (0 : ℝ)..s, v r‖ ≤ ∫ r in (0 : ℝ)..s, ‖v r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs.1
    have hae_sub : ∀ᵐ r ∂(volume.restrict (Ioc 0 s)), ‖v r‖ ≤ C * ‖γ r‖ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with r hr hrm
      have hrI : r ∈ Icc 0 T := ⟨hrm.1.le, hrm.2.trans hs.2⟩
      simpa only [norm_neg] using norm_mem_clarkeGradSubdiff_le (γ r) (-v r) (hr hrI)
    have hint_mono : ∫ r in (0 : ℝ)..s, ‖v r‖ ≤ ∫ r in (0 : ℝ)..s, C * ‖γ r‖ := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp hvn)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp hCn) hae_sub
    linarith
  have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 hcont hk_int
    (Eventually.of_forall fun _ ↦ hC0) hle t ht
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t C] using hgr

/-- Global exponential Grönwall growth bound along any `IsClarkeTrajectory p γ`. -/
theorem norm_le_of_isClarkeTrajectory {γ : ℝ → ParamSpace p} (hγ : IsClarkeTrajectory p γ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t‖ ≤ ‖γ 0‖ * Real.exp (clarkeGrowthConst p * t) :=
  norm_le_of_isDiffInclusionSolOn (by positivity : 0 ≤ max t 1)
    ((isClarkeTrajectory_iff.mp hγ).2 (max t 1) (by positivity)) t ⟨ht, le_max_left t 1⟩

private lemma norm_radialRetract_le_norm (R : ℝ) (hR : 0 ≤ R) (x : ParamSpace p) :
    ‖radialRetract R x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [radialRetract_eq_self_of_le hx]
  · exact (norm_radialRetract_le hR x).trans (le_of_not_ge hx)

private lemma isMarchaudMap_neg_clarke_radialRetract {R : ℝ} (hR : 0 ≤ R) :
    IsMarchaudMap (fun θ : ParamSpace p ↦ -clarkeGradSubdiff (lossFun p) (radialRetract R θ)) := by
  have hM := isMarchaudMap_clarkeGradSubdiff_lossFun (p := p)
  have hret := continuous_radialRetract (H := ParamSpace p) hR
  refine ⟨fun θ ↦ (hM.nonempty (radialRetract R θ)).neg, fun θ ↦ (hM.convex _).neg, ?_, ?_⟩
  · have hpre : {q : ParamSpace p × ParamSpace p |
        q.2 ∈ -clarkeGradSubdiff (lossFun p) (radialRetract R q.1)} =
        (fun q : ParamSpace p × ParamSpace p ↦ (radialRetract R q.1, -q.2)) ⁻¹'
          {q : ParamSpace p × ParamSpace p | q.2 ∈ clarkeGradSubdiff (lossFun p) q.1} := by
      ext ⟨θ, ξ⟩; simp [Set.mem_neg]
    rw [hasClosedGraphSetValued_iff, hpre]
    exact hM.hasClosedGraph.preimage ((hret.comp continuous_fst).prodMk continuous_snd.neg)
  · intro θ
    obtain ⟨U, hU, M, hMbd⟩ := hM.isLocallyBounded (radialRetract R θ)
    refine ⟨radialRetract R ⁻¹' U, hret.continuousAt.preimage_mem_nhds hU, M,
      fun θ' hθ' v hv ↦ ?_⟩
    rw [Set.mem_neg] at hv
    simpa only [norm_neg] using hMbd (radialRetract R θ') hθ' (-v) hv

/-- Finite-horizon Filippov existence on `[a, b]` (`a < b`) starting from `y` at time `a`. -/
theorem exists_isNonautDiffInclusionSolOn_clarke {a b : ℝ} (hab : a < b) (y : ParamSpace p) :
    ∃ γ : ℝ → ParamSpace p, γ a = y ∧
      IsNonautDiffInclusionSolOn (fun _ θ ↦ -clarkeGradSubdiff (lossFun p) θ) a b γ := by
  let C : ℝ := clarkeGrowthConst p
  have hC0 : 0 ≤ C := clarkeGrowthConst_nonneg
  let R : ℝ := (‖y‖ + 1) * Real.exp (C * (b - a))
  have hR0 : 0 ≤ R := by positivity
  let K : ParamSpace p → Set (ParamSpace p) :=
    fun θ ↦ -clarkeGradSubdiff (lossFun p) (radialRetract R θ)
  have hK := isMarchaudMap_neg_clarke_radialRetract (p := p) hR0
  have hK_bdd : ∀ θ : ParamSpace p, ∀ w ∈ K θ, ‖w‖ ≤ C * R := fun θ w hw ↦ by
    rw [Set.mem_neg] at hw
    have hmem : ‖-w‖ ≤ C * ‖radialRetract R θ‖ := norm_mem_clarkeGradSubdiff_le _ (-w) hw
    rw [norm_neg] at hmem
    exact hmem.trans (mul_le_mul_of_nonneg_left (norm_radialRetract_le hR0 θ) hC0)
  obtain ⟨γ, hγa, hsol⟩ := exists_isNonautDiffInclusionSolOn_caratheodory_marchaud
    (f := fun _ _ ↦ (0 : ParamSpace p)) hK (mul_nonneg hC0 hR0) hK_bdd hab
    (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ continuous_const) (Mf := 0) le_rfl
    (Eventually.of_forall fun _ _ ↦ by simp) y
  obtain ⟨v, hv_int, hrep, hae⟩ := hsol
  have hnorm_R : ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := by
    have hcont : ContinuousOn (fun s ↦ ‖γ s‖) (Icc a b) :=
      (IsAbsolutelyContinuousOn.continuousOn hab.le ⟨v, hv_int, hrep⟩).norm
    have hk_int : IntegrableOn (fun _ : ℝ ↦ C) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hle : ∀ t ∈ Icc a b, ‖γ t‖ ≤ (‖y‖ + 1) + ∫ s in a..t, C * ‖γ s‖ := fun t ht ↦ by
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2
      have hvn : IntervalIntegrable (fun s ↦ ‖v s‖) volume a t := (hv_int.mono_set hsub).norm
      have hCn : IntervalIntegrable (fun s ↦ C * ‖γ s‖) volume a t :=
        (continuousOn_const.mul (hcont.mono (uIcc_of_le ht.1 ▸
          Icc_subset_Icc_right ht.2))).intervalIntegrable
      have hnorm_le : ‖γ t‖ ≤ ‖y‖ + ‖∫ s in a..t, v s‖ := by
        rw [hrep t ht, hγa]; exact norm_add_le y (∫ s in a..t, v s)
      have hint_norm : ‖∫ s in a..t, v s‖ ≤ ∫ s in a..t, ‖v s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Ioc a t)), ‖v s‖ ≤ C * ‖γ s‖ := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsm
        obtain ⟨w, hw, hvw⟩ := hs ⟨hsm.1.le, hsm.2.trans ht.2⟩
        rw [zero_add] at hvw
        rw [hvw]
        rw [Set.mem_neg] at hw
        have h1 : ‖w‖ ≤ C * ‖radialRetract R (γ s)‖ := by
          simpa only [norm_neg] using norm_mem_clarkeGradSubdiff_le _ (-w) hw
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_radialRetract_le_norm R hR0 (γ s)) hC0)
      have hint_mono : ∫ s in a..t, ‖v s‖ ≤ ∫ s in a..t, C * ‖γ s‖ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hvn)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hCn) hae_sub
      linarith
    intro t ht
    have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 hcont hk_int
      (Eventually.of_forall fun _ ↦ hC0) hle t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) C] at hgr
    have hexp_le : Real.exp (C * (t - a)) ≤ Real.exp (C * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC0)
    exact hgr.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  refine ⟨γ, hγa, v, hv_int, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
  obtain ⟨w, hw, hvw⟩ := hs
  rw [zero_add] at hvw
  have hret : radialRetract R (γ s) = γ s := radialRetract_eq_self_of_le (hnorm_R s hs_mem)
  rw [hvw]
  change w ∈ -clarkeGradSubdiff (lossFun p) (γ s)
  rwa [← hret]

/-- Finite-horizon Clarke differential inclusion existence on `[0, T]` (`0 < T`). -/
theorem exists_isDiffInclusionSolOn_clarke {T : ℝ} (hT : 0 < T) (θ₀ : ParamSpace p) :
    ∃ γ : ℝ → ParamSpace p, γ 0 = θ₀ ∧
      IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T γ := by
  obtain ⟨γ, hγ0, v, hv, hrep, hae⟩ := exists_isNonautDiffInclusionSolOn_clarke hT θ₀
  refine ⟨γ, hγ0, v, hv, hrep, ?_⟩
  filter_upwards [hae] with t ht
  change v t ∈ -clarkeGradSubdiff (lossFun p) (γ t) at ht
  rwa [Set.mem_neg] at ht

private lemma stitch_unit_steps (F : ℝ → ParamSpace p → Set (ParamSpace p)) (x₀ : ParamSpace p)
    (hex_unit : ∀ (k : ℕ) (y : ParamSpace p), ∃ σ : ℝ → ParamSpace p,
      σ (k : ℝ) = y ∧ IsNonautDiffInclusionSolOn F (k : ℝ) ((k + 1 : ℕ) : ℝ) σ) :
    ∃ γ : ℝ → ParamSpace p, γ 0 = x₀ ∧ IsNonautDiffInclusionSolFrom F 0 γ := by
  classical
  let step : ℕ → (ParamSpace p × (ℝ → ParamSpace p)) :=
    Nat.rec (x₀, (hex_unit 0 x₀).choose) fun k q ↦
      let yNext := q.2 ((k + 1 : ℕ) : ℝ)
      (yNext, (hex_unit (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → ParamSpace p := (step k).2
  have hσ_sol (k : ℕ) : IsNonautDiffInclusionSolOn F (k : ℝ) ((k + 1 : ℕ) : ℝ) (σ k) := by
    cases k with
    | zero => exact (hex_unit 0 x₀).choose_spec.2
    | succ k => exact (hex_unit (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 0 = x₀ := by
    change (hex_unit 0 x₀).choose 0 = x₀
    simpa only [Nat.cast_zero] using (hex_unit 0 x₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) ((k + 1 : ℕ) : ℝ) = σ k ((k + 1 : ℕ) : ℝ) :=
    (hex_unit (k + 1) ((step k).2 ((k + 1 : ℕ) : ℝ))).choose_spec.1
  let γ : ℝ → ParamSpace p := fun t ↦ if t ≤ 0 then x₀ else σ ⌊t⌋₊ t
  have hγ_0 : γ 0 = x₀ := ite_eq_left le_rfl
  have hγ_nat (k : ℕ) : γ ((k + 1 : ℕ) : ℝ) = σ (k + 1) ((k + 1 : ℕ) : ℝ) := by
    have hgt : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), Nat.floor_natCast]
  have hγ_on_cell : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) → γ t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [γ, hσ_init_zero]
      | succ k => exact hγ_nat k
    · have hgt : (0 : ℝ) < t := lt_of_le_of_lt (Nat.cast_nonneg k) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff hgt.le).mpr ⟨hlt1.le, by exact_mod_cast hlt2⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_N : ∀ N : ℕ, 0 < N → IsNonautDiffInclusionSolOn F 0 (N : ℝ) γ := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hγ_on_cell 0 (by simpa using ht), hγ_0, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hγ_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext : IsNonautDiffInclusionSolOn F ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) γ := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hγ_on_cell (N + 1) ht,
              hγ_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hγ_on_cell (N + 1) htmem]
        have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 1 + 1 := by push_cast; ring
        simpa only [hcast, ite_self] using
          hprev.concat (Nat.cast_nonneg _) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > 0, IsNonautDiffInclusionSolOn F 0 T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt T
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hγ_N N hNpos).mono le_rfl hT.le hN.le
  have hcont : ContinuousOn γ (Ici 0) := fun t ht ↦
    ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
      (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  exact ⟨γ, hγ_0, hcont, hsol_all⟩

/-- Existence of a global Clarke trajectory in `TrajSpace p` starting from any `θ₀`. -/
theorem exists_isClarkeTrajectory (θ₀ : ParamSpace p) :
    ∃ γ : TrajSpace p, γ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧
      IsClarkeTrajectory p (trajExtend γ) := by
  let F : ℝ → ParamSpace p → Set (ParamSpace p) := fun _ θ ↦ -clarkeGradSubdiff (lossFun p) θ
  obtain ⟨γ_fun, hγ₀, hsol_from⟩ := stitch_unit_steps F θ₀ fun k y ↦ by
    have hk : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact exists_isNonautDiffInclusionSolOn_clarke hk y
  let γ : TrajSpace p := ⟨fun t : Ici (0 : ℝ) ↦ γ_fun t.1, hsol_from.1.comp_continuous
    continuous_subtype_val fun t ↦ t.2⟩
  refine ⟨γ, by simpa [γ] using hγ₀, ?_⟩
  rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff_isNonautDiffInclusionSolFrom]
  refine ⟨(continuous_trajExtend γ).continuousOn, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hsol_from.2 T hT
  refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
  · rw [trajExtend_of_nonneg γ ht.1, trajExtend_of_nonneg γ le_rfl]
    exact hrep t ht
  · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    have hγt : γ ⟨t, htmem.1⟩ = γ_fun t := rfl
    change v t ∈ F t (trajExtend γ t)
    rw [trajExtend_of_nonneg γ htmem.1, hγt]
    exact ht

/-- Every initial parameter vector admits at least one global Clarke trajectory. -/
theorem clarkeSolSet_nonempty (θ₀ : ParamSpace p) : (clarkeSolSet p θ₀).Nonempty := by
  obtain ⟨γ, hγ₀, hγ_sol⟩ := exists_isClarkeTrajectory θ₀
  exact ⟨γ, hγ₀, hγ_sol⟩

end FlowExistence

section FlowClosedGraph

variable {p : ℕ} [NeZero p]

private lemma locallyCompactSpace_Ici : LocallyCompactSpace (Ici (0 : ℝ)) :=
  isClosed_Ici.locallyCompactSpace

private lemma sigmaCompactSpace_Ici : SigmaCompactSpace (Ici (0 : ℝ)) :=
  isClosed_Ici.sigmaCompactSpace

private lemma polishSpace_trajSpace : PolishSpace (TrajSpace p) := by
  have : LocallyCompactSpace (Ici (0 : ℝ)) := locallyCompactSpace_Ici
  have : SigmaCompactSpace (Ici (0 : ℝ)) := sigmaCompactSpace_Ici
  have : SecondCountableTopology (TrajSpace p) := inferInstance
  have : CompleteSpace (TrajSpace p) := inferInstance
  have : T0Space (TrajSpace p) := inferInstance
  have : IsCountablyGenerated (𝓤 (TrajSpace p)) := inferInstance
  let : MetricSpace (TrajSpace p) := UniformSpace.metricSpace (TrajSpace p)
  have : IsCompletelyMetrizableSpace (TrajSpace p) := inferInstance
  infer_instance

private lemma secondCountable_trajSpace : SecondCountableTopology (TrajSpace p) :=
  @PolishSpace.toSecondCountableTopology _ _ polishSpace_trajSpace

private lemma lipschitzOnWith_of_clarkeSolSet {R : ℝ} (hR : 0 ≤ R) {θ₀ : ParamSpace p}
    (hθ₀ : ‖θ₀‖ ≤ R) {γ : TrajSpace p} (hγ : γ ∈ clarkeSolSet p θ₀) {T : ℝ} (hT : 0 < T) :
    let R_T : ℝ := R * Real.exp (clarkeGrowthConst p * T)
    let M_T : ℝ≥0 := ⟨clarkeGrowthConst p * R_T,
      mul_nonneg clarkeGrowthConst_nonneg (mul_nonneg hR (Real.exp_nonneg _))⟩
    LipschitzOnWith M_T (trajExtend γ) (Icc 0 T) := by
  intro R_T M_T
  obtain ⟨h0, hsol⟩ := mem_clarkeSolSet_iff.mp hγ
  obtain ⟨v, hv, hrep, hae⟩ := (isClarkeTrajectory_iff.mp hsol).2 T hT
  refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
  have hgr := norm_le_of_isClarkeTrajectory hsol hs_mem.1
  rw [trajExtend_of_nonneg γ le_rfl, h0] at hgr
  have hexp : Real.exp (clarkeGrowthConst p * s) ≤ Real.exp (clarkeGrowthConst p * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_mem.2 clarkeGrowthConst_nonneg)
  have hs_le : ‖trajExtend γ s‖ ≤ R_T :=
    hgr.trans (mul_le_mul hθ₀ hexp (Real.exp_nonneg _) hR)
  have hvs : ‖-v s‖ ≤ clarkeGrowthConst p * ‖trajExtend γ s‖ :=
    norm_mem_clarkeGradSubdiff_le _ (-v s) hs
  rw [norm_neg] at hvs
  exact hvs.trans (mul_le_mul_of_nonneg_left hs_le clarkeGrowthConst_nonneg)

private lemma isMarchaudMap_neg_clarke :
    IsMarchaudMap (fun θ : ParamSpace p ↦ -clarkeGradSubdiff (lossFun p) θ) := by
  have hM := isMarchaudMap_clarkeGradSubdiff_lossFun (p := p)
  refine ⟨fun θ ↦ (hM.nonempty θ).neg, fun θ ↦ (hM.convex θ).neg, ?_, ?_⟩
  · have hpre : {q : ParamSpace p × ParamSpace p |
        q.2 ∈ -clarkeGradSubdiff (lossFun p) q.1} =
        (fun q : ParamSpace p × ParamSpace p ↦ (q.1, -q.2)) ⁻¹'
          {q : ParamSpace p × ParamSpace p | q.2 ∈ clarkeGradSubdiff (lossFun p) q.1} := by
      ext ⟨θ, ξ⟩; simp [Set.mem_neg]
    rw [hasClosedGraphSetValued_iff, hpre]
    exact hM.hasClosedGraph.preimage (continuous_fst.prodMk continuous_snd.neg)
  · intro θ
    obtain ⟨U, hU, C, hC⟩ := hM.isLocallyBounded θ
    exact ⟨U, hU, C, fun y hy v hv ↦ by
      rw [Set.mem_neg] at hv
      simpa only [norm_neg] using hC y hy (-v) hv⟩

private lemma lim_neg_hasDerivAt_mem_clarke {T M : ℝ} (hT : 0 < T) (hM0 : 0 ≤ M)
    {Mnn : ℝ≥0} (hMnn : (Mnn : ℝ) = M)
    {γn : ℕ → ℝ → ParamSpace p} {γ : ℝ → ParamSpace p}
    (hγn_sol : ∀ n, IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T (γn n))
    (hunif : TendstoUniformlyOn γn γ atTop (Icc 0 T))
    (hγ_lip : LipschitzOnWith Mnn γ (Icc 0 T))
    {t : ℝ} {vt : ParamSpace p} (htmem : t ∈ Icc 0 T) (htT : t ≠ T)
    (hdt : HasDerivAt γ vt t) :
    -vt ∈ clarkeGradSubdiff (lossFun p) (γ t) := by
  have hK : IsMarchaudMap (fun θ : ParamSpace p ↦ -clarkeGradSubdiff (lossFun p) θ) :=
    isMarchaudMap_neg_clarke
  suffices hmem : vt ∈ -clarkeGradSubdiff (lossFun p) (γ t) by simpa [Set.mem_neg] using hmem
  rw [(hK.isClosed_apply (γ t)).mem_iff_infDist_zero (hK.nonempty (γ t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hK_uhc⟩ := hK.exists_delta_subset_thickening (γ t) (half_pos hε)
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (T - t) :=
    Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htT))
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 ((δ / 2) / (M + 1)) :=
    Ioo_mem_nhdsGT (by positivity)
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ (t + h) - γ t)) vt < ε / 2 :=
    (HasDerivAt.tendsto_slope_zero_right hdt).eventually (Metric.ball_mem_nhds vt (half_pos hε))
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh_slope⟩ := (h1.and (h2.and h3)).exists
  have hh_pos : 0 < h := hh1.1
  have hth_mem : t + h ∈ Icc 0 T := ⟨by linarith [htmem.1], by linarith [hh1.2]⟩
  have hsub_Ioc : Ioc t (t + h) ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc htmem.1 hth_mem.2)
  have hsub_uIcc : uIcc t (t + h) ⊆ uIcc 0 T := by
    rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hT.le]
    exact Icc_subset_Icc htmem.1 hth_mem.2
  have havg_lim : Tendsto (fun n ↦ h⁻¹ • (γn n (t + h) - γn n t)) atTop
      (𝓝 (h⁻¹ • (γ (t + h) - γ t))) :=
    (((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹)
  have hmem_clos : h⁻¹ • (γ (t + h) - γ t) ∈
      closure (Metric.thickening (ε / 2) (-clarkeGradSubdiff (lossFun p) (γ t))) := by
    refine isClosed_closure.mem_of_tendsto havg_lim ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (half_pos hδ)] with n hn_u
    obtain ⟨vn, hvn_int, hrepn, haen⟩ := hγn_sol n
    have hvol_ne0 : volume (Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have hvol_top : volume (Ioc t (t + h)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hvn_thick : ∀ᵐ s ∂(volume.restrict (Ioc t (t + h))),
        vn s ∈ Metric.thickening (ε / 2) (-clarkeGradSubdiff (lossFun p) (γ t)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp haen] with s hsn hsm
      have hsI : s ∈ Icc 0 T := hsub_Ioc hsm
      have hst : dist s t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsm.1.le)]; linarith [hsm.2]
      have hdist_γ : dist (γ s) (γ t) < δ / 2 := by
        have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) s hsI t htmem
        rw [hMnn] at hlip
        have hpos : 0 < M + 1 := by positivity
        have h2' : M * h < δ / 2 :=
          (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt <|
            (mul_lt_mul_of_pos_left hh2.2 hpos).trans_eq (by field_simp [hpos.ne'])
        exact hlip.trans_lt ((mul_le_mul_of_nonneg_left hst hM0).trans_lt h2')
      have hdist_u : dist (γn n s) (γ s) < δ / 2 := by rw [dist_comm]; exact hn_u s hsI
      have hdist_tot : dist (γn n s) (γ t) < δ :=
        (dist_triangle (γn n s) (γ s) (γ t)).trans_lt
          ((add_lt_add hdist_u hdist_γ).trans_eq (add_halves δ))
      have hvn_mem : vn s ∈ -clarkeGradSubdiff (lossFun p) (γn n s) := by
        simpa [Set.mem_neg] using hsn hsI
      exact hK_uhc (γn n s) hdist_tot hvn_mem
    have havg := ((hK.convex (γ t)).thickening (ε / 2)).set_average_mem_closure
      hvol_ne0 hvol_top hvn_thick
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : t ≤ t + h)).mp
        (hvn_int.mono_set hsub_uIcc))
    have hdiff_eq : γn n (t + h) - γn n t = ∫ s in t..(t + h), vn s := by
      have hsub_at : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le htmem.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right htmem.2
      rw [hrepn (t + h) hth_mem, hrepn t htmem, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hvn_int.mono_set hsub_at) (hvn_int.mono_set hsub_uIcc), add_sub_cancel_left]
    have havg_eq : ⨍ s in Ioc t (t + h), vn s ∂volume = h⁻¹ • (γn n (t + h) - γn n t) := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, ← intervalIntegral.integral_of_le (by linarith : t ≤ t + h),
        hdiff_eq]
    rwa [← havg_eq]
  have hinf1 : Metric.infDist (h⁻¹ • (γ (t + h) - γ t)) (-clarkeGradSubdiff (lossFun p) (γ t)) ≤
      ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
        hmem_clos
  have hinf2 : Metric.infDist vt (-clarkeGradSubdiff (lossFun p) (γ t)) ≤
      Metric.infDist (h⁻¹ • (γ (t + h) - γ t)) (-clarkeGradSubdiff (lossFun p) (γ t)) +
        dist vt (h⁻¹ • (γ (t + h) - γ t)) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hinf2
  linarith

/-- The graph `{(θ₀, γ) | γ ∈ clarkeSolSet p θ₀}` is closed in `ParamSpace p × TrajSpace p`. -/
theorem isClosed_graph_clarkeSolSet :
    IsClosed {q : ParamSpace p × TrajSpace p | q.2 ∈ clarkeSolSet p q.1} := by
  have : SecondCountableTopology (TrajSpace p) := secondCountable_trajSpace
  have : FirstCountableTopology (ParamSpace p × TrajSpace p) := inferInstance
  refine IsSeqClosed.isClosed fun seq q hseq hlim ↦ ?_
  have hlim₁ : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim₂ : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hev0 : Continuous (fun γ : TrajSpace p ↦ γ ⟨0, Set.mem_Ici.mpr le_rfl⟩) :=
    continuous_eval_const _
  have h0_eval : Tendsto (fun n ↦ (seq n).2 ⟨0, Set.mem_Ici.mpr le_rfl⟩) atTop
      (𝓝 (q.2 ⟨0, Set.mem_Ici.mpr le_rfl⟩)) :=
    hev0.continuousAt.tendsto.comp hlim₂
  have h0_eq : ∀ n, (seq n).2 ⟨0, Set.mem_Ici.mpr le_rfl⟩ = (seq n).1 := fun n ↦
    (mem_clarkeSolSet_iff.mp (hseq n)).1
  have hq0 : q.2 ⟨0, Set.mem_Ici.mpr le_rfl⟩ = q.1 := by
    refine tendsto_nhds_unique h0_eval ?_
    simpa only [h0_eq] using hlim₁
  refine mem_clarkeSolSet_iff.mpr ⟨hq0, ?_⟩
  rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff]
  refine ⟨(continuous_trajExtend q.2).continuousOn, fun T hT ↦ ?_⟩
  have hunif_Ici : TendstoUniformlyOn (fun n (t : Ici (0 : ℝ)) ↦ (seq n).2 t)
      (fun (t : Ici (0 : ℝ)) ↦ q.2 t) atTop (Subtype.val ⁻¹' Icc 0 T) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim₂) _
      (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc)
  have hunif : TendstoUniformlyOn (fun n ↦ trajExtend ((seq n).2)) (trajExtend q.2)
      atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_Ici ⊢
    intro ε hε
    filter_upwards [hunif_Ici ε hε] with n hn t ht
    simpa only [trajExtend_of_nonneg _ ht.1] using hn ⟨t, ht.1⟩ ht
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ ≥ (0 : ℝ), ∀ n, ‖(seq n).1‖ ≤ R₀ := by
    obtain ⟨B, hB⟩ := (hlim₁.cauchySeq.isBounded_range).subset_closedBall (0 : ParamSpace p)
    refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
    have hmem := hB (mem_range_self n)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left _ _)
  let C : ℝ := clarkeGrowthConst p
  let R_T : ℝ := R₀ * Real.exp (C * T)
  let M_T : ℝ := C * R_T
  have hM0 : 0 ≤ M_T := mul_nonneg clarkeGrowthConst_nonneg (mul_nonneg hR₀.1 (Real.exp_nonneg _))
  let Mnn : ℝ≥0 := ⟨M_T, hM0⟩
  have hlip_n : ∀ n, LipschitzOnWith Mnn (trajExtend ((seq n).2)) (Icc 0 T) := fun n ↦
    lipschitzOnWith_of_clarkeSolSet hR₀.1 (hR₀.2 n) (hseq n) hT
  have hq_lip : LipschitzOnWith Mnn (trajExtend q.2) (Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun n ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip_n n)) s hs t ht)
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hT.le hq_lip
  refine ⟨v, hv_int, hrep, ?_⟩
  have hae_neT : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ≠ T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, hae_neT] with t ⟨hdt, _⟩ htmem htT
  exact lim_neg_hasDerivAt_mem_clarke hT hM0 rfl
    (fun n ↦ (isClarkeTrajectory_iff.mp (mem_clarkeSolSet_iff.mp (hseq n)).2).2 T hT)
    hunif hq_lip htmem htT hdt

/-- For every `θ₀ : ParamSpace p`, `clarkeSolSet p θ₀` is closed in `TrajSpace p`. -/
theorem isClosed_clarkeSolSet (θ₀ : ParamSpace p) : IsClosed (clarkeSolSet p θ₀) :=
  isClosed_graph_clarkeSolSet.preimage (continuous_const.prodMk continuous_id)

end FlowClosedGraph

section FlowCompactAndMeasurable

variable {p : ℕ} [NeZero p]

private lemma isCompact_Icc_lipschitz (n : ℕ) (R : ℝ) :
    let R_n : ℝ := max R 0 * Real.exp (clarkeGrowthConst p * ((n : ℝ) + 1))
    let M_n : ℝ≥0 := ⟨clarkeGrowthConst p * R_n,
      mul_nonneg clarkeGrowthConst_nonneg (by positivity)⟩
    IsCompact {f : C(Icc (0 : ℝ) ((n : ℝ) + 1), ParamSpace p) |
      (∀ t, ‖f t‖ ≤ R_n) ∧ LipschitzWith M_n f} := by
  intro R_n M_n
  let α := Icc (0 : ℝ) ((n : ℝ) + 1)
  have hcomp : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : C(α, ParamSpace p) ≃ᵢ (α →ᵇ ParamSpace p) :=
    ContinuousMap.isometryEquivBoundedOfCompact α (ParamSpace p)
  let B : Set (α →ᵇ ParamSpace p) :=
    {g | (∀ t, ‖g t‖ ≤ R_n) ∧ LipschitzWith M_n g}
  have hB_eq : {f : C(α, ParamSpace p) | (∀ t, ‖f t‖ ≤ R_n) ∧ LipschitzWith M_n f} = e ⁻¹' B := by
    ext f; rfl
  have hB_closed : IsClosed B := by
    have h1 : IsClosed {g : α →ᵇ ParamSpace p | ∀ t, ‖g t‖ ≤ R_n} := by
      have : {g : α →ᵇ ParamSpace p | ∀ t, ‖g t‖ ≤ R_n} =
          ⋂ t : α, (fun g : α →ᵇ ParamSpace p ↦ g t) ⁻¹' closedBall 0 R_n := by
        ext g; simp
      rw [this]
      refine isClosed_iInter fun t ↦ isClosed_closedBall.preimage ?_
      exact (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
    have h2 : IsClosed {g : α →ᵇ ParamSpace p | LipschitzWith M_n g} := by
      have : {g : α →ᵇ ParamSpace p | LipschitzWith M_n g} =
          ⋂ s : α, ⋂ t : α, {g : α →ᵇ ParamSpace p | dist (g s) (g t) ≤ (M_n : ℝ) * dist s t} := by
        ext g; simp [lipschitzWith_iff_dist_le_mul]
      rw [this]
      refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
      exact ((continuous_apply s).comp BoundedContinuousFunction.continuous_coe).dist
        ((continuous_apply t).comp BoundedContinuousFunction.continuous_coe)
    exact h1.inter h2
  have heq : Equicontinuous ((↑) : B → α → ParamSpace p) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((M_n : ℝ) + 1), by positivity, fun s hst ⟨g, hg⟩ ↦ ?_⟩
    have hlip := (lipschitzWith_iff_dist_le_mul.mp hg.2) t s
    have hpos : 0 < (M_n : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact hlip.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hB_comp : IsCompact B :=
    BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0 : ParamSpace p) R_n)
      (isCompact_closedBall _ _) B hB_closed
      (fun g t hg ↦ by simpa only [mem_closedBall_zero_iff] using hg.1 t) heq
  rw [hB_eq]
  exact e.toHomeomorph.isCompact_preimage.mpr hB_comp

/-- Compactness of the bundle of all global Clarke trajectories starting inside `closedBall 0 R`.
-/
theorem isCompact_clarkeSolSet_closedBall (R : ℝ) :
    IsCompact
      {γ : TrajSpace p | ∃ θ₀ ∈ closedBall (0 : ParamSpace p) R, γ ∈ clarkeSolSet p θ₀} := by
  let S : Set (TrajSpace p) :=
    {γ : TrajSpace p | ∃ θ₀ ∈ closedBall (0 : ParamSpace p) R, γ ∈ clarkeSolSet p θ₀}
  have hS_eq : S = (fun γ : TrajSpace p ↦ (γ ⟨0, mem_Ici.mpr le_rfl⟩, γ)) ⁻¹'
      {q : ParamSpace p × TrajSpace p | q.2 ∈ clarkeSolSet p q.1} ∩
      (fun γ : TrajSpace p ↦ γ ⟨0, mem_Ici.mpr le_rfl⟩) ⁻¹' closedBall 0 R := by
    ext γ; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_clarkeSolSet_iff]
    constructor
    · rintro ⟨θ₀, hθ₀, h0, hsol⟩; exact ⟨⟨trivial, hsol⟩, h0.symm ▸ hθ₀⟩
    · rintro ⟨⟨_, hsol⟩, h0⟩; exact ⟨γ ⟨0, mem_Ici.mpr le_rfl⟩, h0, ⟨rfl, hsol⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    have hev : Continuous (fun γ : TrajSpace p ↦ γ ⟨0, mem_Ici.mpr le_rfl⟩) :=
      continuous_eval_const _
    exact (isClosed_graph_clarkeSolSet.preimage (hev.prodMk continuous_id)).inter
      (isClosed_closedBall.preimage hev)
  let B (n : ℕ) := C(Icc (0 : ℝ) ((n : ℝ) + 1), ParamSpace p)
  let R_n (n : ℕ) : ℝ := max R 0 * Real.exp (clarkeGrowthConst p * ((n : ℝ) + 1))
  let M_n (n : ℕ) : ℝ≥0 := ⟨clarkeGrowthConst p * R_n n,
    mul_nonneg clarkeGrowthConst_nonneg (by positivity)⟩
  let A (n : ℕ) : Set (B n) := {f | (∀ t, ‖f t‖ ≤ R_n n) ∧ LipschitzWith (M_n n) f}
  let P : Set (∀ n, B n) := Set.univ.pi A
  have hP_comp : IsCompact P := isCompact_univ_pi fun n ↦ isCompact_Icc_lipschitz n R
  let Compat : Set (∀ n, B n) :=
    ⋂ (n : ℕ) (t : Icc (0 : ℝ) ((n : ℝ) + 1)),
      {f : ∀ k, B k | f (n + 1) ⟨t.1, t.2.1, t.2.2.trans (by push_cast; linarith)⟩ = f n t}
  have hCompat_closed : IsClosed Compat := by
    refine isClosed_iInter fun n ↦ isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
    · exact (continuous_eval_const _).comp (continuous_apply (n + 1))
    · exact (continuous_eval_const t).comp (continuous_apply n)
  let C_compat : Set (∀ n, B n) := P ∩ Compat
  have hC_comp : IsCompact C_compat := hP_comp.inter_right hCompat_closed
  have hcompat_step : ∀ f ∈ C_compat, ∀ (n : ℕ) (t : Icc (0 : ℝ) ((n : ℝ) + 1)),
      f (n + 1) ⟨t.1, t.2.1, t.2.2.trans (by push_cast; linarith)⟩ = f n t := by
    intro f hf n t
    have hs := mem_iInter.mp ((mem_iInter.mp hf.2) n) t
    exact hs
  have hcompat_le : ∀ f ∈ C_compat, ∀ {n m : ℕ} (hnm : n ≤ m), ∀ t : Icc (0 : ℝ) ((n : ℝ) + 1),
      f m ⟨t.1, t.2.1, t.2.2.trans (by exact_mod_cast Nat.add_le_add_right hnm 1)⟩ = f n t := by
    intro f hf n m hnm t
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk1 := hcompat_step f hf k
        ⟨t.1, t.2.1, t.2.2.trans (by exact_mod_cast Nat.add_le_add_right hk 1)⟩
      exact hk1.trans ih
  let glueFun (f : ∀ n, B n) (t : Ici (0 : ℝ)) : ParamSpace p :=
    f ⌊t.1⌋₊ ⟨t.1, t.2, (Nat.lt_floor_add_one t.1).le⟩
  have hglue_eq : ∀ f ∈ C_compat, ∀ (N : ℕ) (t : Ici (0 : ℝ)) (htN : t.1 ≤ (N : ℝ) + 1),
      glueFun f t = f N ⟨t.1, t.2, htN⟩ := by
    intro f hf N t htN
    rcases lt_or_eq_of_le htN with hlt | heq
    · have hkN : ⌊t.1⌋₊ ≤ N := by
        have hfl : ⌊t.1⌋₊ < N + 1 := Nat.floor_lt t.2 |>.mpr (by push_cast; linarith)
        exact Nat.lt_succ_iff.mp hfl
      exact (hcompat_le f hf hkN ⟨t.1, t.2, (Nat.lt_floor_add_one t.1).le⟩).symm
    · have hfl : ⌊t.1⌋₊ = N + 1 := by
        rw [heq]; exact_mod_cast Nat.floor_natCast (N + 1)
      have ht_mem : t.1 ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨t.2, htN⟩
      have hstep := hcompat_step f hf N ⟨t.1, ht_mem⟩
      have hcongr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (h₁ : t.1 ≤ (k₁ : ℝ) + 1) (h₂ : t.1 ≤ (k₂ : ℝ) + 1),
          f k₁ ⟨t.1, t.2, h₁⟩ = f k₂ ⟨t.1, t.2, h₂⟩ := by
        rintro k₁ _ rfl _ _; rfl
      exact (hcongr hfl (Nat.lt_floor_add_one t.1).le
        (htN.trans (by push_cast; linarith))).trans hstep
  have hglue_cont : ∀ f : C_compat, Continuous (glueFun f.1) := by
    intro ⟨f, hf⟩
    rw [continuous_iff_continuousAt]
    intro t
    let N : ℕ := ⌊t.1⌋₊ + 1
    let gN : Ici (0 : ℝ) → ParamSpace p := fun s ↦
      f N ⟨min s.1 ((N : ℝ) + 1), le_min s.2 (by positivity), min_le_right _ _⟩
    have hgN_cont : Continuous gN :=
      (f N).continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.min continuous_const) _)
    refine hgN_cont.continuousAt.congr_of_eventuallyEq ?_
    have hnhd : {s : Ici (0 : ℝ) | s.1 < (N : ℝ) + 1} ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds
        ((Nat.lt_floor_add_one t.1).trans (by dsimp only [N]; push_cast; linarith))
    filter_upwards [hnhd] with s hs
    have hs_le : s.1 ≤ (N : ℝ) + 1 := le_of_lt hs
    rw [hglue_eq f hf N s hs_le]
    dsimp only [gN]
    congr 1; ext1; exact (min_eq_left hs_le).symm
  let glue : C_compat → TrajSpace p := fun f ↦ ⟨glueFun f.1, hglue_cont f⟩
  have hglue_continuous : Continuous glue := by
    have : ∀ n : ℕ, CompactSpace (Icc (0 : ℝ) ((n : ℝ) + 1)) :=
      fun n ↦ isCompact_iff_compactSpace.mp isCompact_Icc
    have : ∀ n : ℕ, SecondCountableTopology (B n) := fun n ↦
      ContinuousMap.instSecondCountableTopology
    have : SecondCountableTopology (∀ n : ℕ, B n) := inferInstance
    have : FirstCountableTopology C_compat := inferInstance
    rw [continuous_iff_seqContinuous]
    intro seq f hseq
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    have hK_img : IsCompact ((Subtype.val : Ici (0 : ℝ) → ℝ) '' K) :=
      hK.image continuous_subtype_val
    rcases K.eq_empty_or_nonempty with hKe | _
    · subst hKe; simp [TendstoUniformlyOn]
    · obtain ⟨M, hM⟩ := hK_img.bddAbove
      obtain ⟨N, hN⟩ := exists_nat_gt M
      have hK_le : ∀ t ∈ K, t.1 ≤ (N : ℝ) + 1 := fun t ht ↦
        (hM (mem_image_of_mem _ ht)).trans (hN.le.trans (by linarith))
      have hN_lim : Tendsto (fun i ↦ (seq i).1 N) atTop (𝓝 (f.1 N)) :=
        (continuous_apply N).continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hseq)
      rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hN_lim
      rw [Metric.tendstoUniformlyOn_iff]
      rw [Metric.tendstoUniformly_iff] at hN_lim
      intro ε hε
      filter_upwards [hN_lim ε hε] with i hi t ht
      have htN : t.1 ≤ (N : ℝ) + 1 := hK_le t ht
      have h1 : glue f t = f.1 N ⟨t.1, t.2, htN⟩ := hglue_eq f.1 f.2 N t htN
      have h2 : glue (seq i) t = (seq i).1 N ⟨t.1, t.2, htN⟩ :=
        hglue_eq (seq i).1 (seq i).2 N t htN
      dsimp only [Function.comp_apply]
      rw [h1, h2]
      exact hi ⟨t.1, t.2, htN⟩
  have hS_sub : S ⊆ glue '' univ := by
    intro γ hγS
    rcases hγS with ⟨θ₀, hθ₀, hγ_sol⟩
    have h0 := hγ_sol.1
    have hsol := hγ_sol.2
    have hθ₀_norm : ‖θ₀‖ ≤ max R 0 := by
      rw [mem_closedBall_zero_iff] at hθ₀
      exact hθ₀.trans (le_max_left _ _)
    let f : ∀ n : ℕ, B n := fun n ↦
      γ.comp ⟨fun t ↦ ⟨t.1, t.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    have hf_P : f ∈ P := by
      intro n _
      refine ⟨fun t ↦ ?_, ?_⟩
      · have hgr := norm_le_of_isClarkeTrajectory hsol t.2.1
        rw [trajExtend_of_nonneg γ le_rfl, trajExtend_of_nonneg γ t.2.1, h0] at hgr
        have hexp : Real.exp (clarkeGrowthConst p * t.1) ≤
            Real.exp (clarkeGrowthConst p * ((n : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 clarkeGrowthConst_nonneg)
        exact hgr.trans (mul_le_mul hθ₀_norm hexp (Real.exp_nonneg _) (by positivity))
      · have hTpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlip_ext := lipschitzOnWith_of_clarkeSolSet (le_max_right R 0) hθ₀_norm hγ_sol hTpos
        rw [lipschitzWith_iff_dist_le_mul]
        intro s t
        have hsub := (lipschitzOnWith_iff_dist_le_mul.mp hlip_ext) s.1 s.2 t.1 t.2
        change dist (γ ⟨s.1, s.2.1⟩) (γ ⟨t.1, t.2.1⟩) ≤ (M_n n : ℝ) * dist s t
        rw [Subtype.dist_eq]
        simpa only [trajExtend_of_nonneg γ s.2.1, trajExtend_of_nonneg γ t.2.1] using hsub
    have hf_compat : f ∈ Compat := by
      rw [mem_iInter]; intro n; rw [mem_iInter]; intro t; rfl
    have hf_C : f ∈ C_compat := ⟨hf_P, hf_compat⟩
    refine ⟨⟨f, hf_C⟩, mem_univ _, ContinuousMap.ext fun t ↦ ?_⟩
    have hfl : t.1 ≤ (⌊t.1⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t.1).le
    change glueFun f t = γ t
    rw [hglue_eq f hf_C ⌊t.1⌋₊ t hfl]
    rfl
  exact (isCompact_iff_isCompact_univ.mp hC_comp).image hglue_continuous
    |>.of_isClosed_subset hS_closed hS_sub

/-- The solution correspondence `clarkeSolSet p` is Effros measurable on `ParamSpace p`. -/
theorem isEffrosMeasurable_clarkeSolSet :
    MeasureTheory.IsEffrosMeasurable (clarkeSolSet p) := by
  have : SecondCountableTopology (TrajSpace p) := secondCountable_trajSpace
  have : RegularSpace (TrajSpace p) := inferInstance
  intro U hU
  rw [SetValuedMap.preimage_eq_fst_image_graph_inter]
  let S_U : Set (Set (TrajSpace p)) :=
    {v ∈ countableBasis (TrajSpace p) | closure v ⊆ U}
  have hS_U_count : S_U.Countable := (countable_countableBasis _).mono fun _ h ↦ h.1
  have hU_eq : U = ⋃ v ∈ S_U, closure v := by
    have h1 := (isBasis_countableBasis (TrajSpace p)).open_eq_sUnion_of_closure_subset hU
    apply Subset.antisymm
    · intro γ hγ
      rw [h1] at hγ
      obtain ⟨v, ⟨hv1, hv2⟩, hγv⟩ := mem_sUnion.mp hγ
      exact mem_biUnion ⟨hv1, hv2⟩ (subset_closure hγv)
    · exact iUnion₂_subset fun v hv ↦ hv.2
  have heq : Prod.fst '' (SetValuedMap.graph (clarkeSolSet p) ∩ (Set.univ ×ˢ U)) =
      ⋃ m : ℕ, ⋃ v ∈ S_U, Prod.fst ''
        (SetValuedMap.graph (clarkeSolSet p) ∩ (closedBall (0 : ParamSpace p) m ×ˢ closure v)) := by
    ext θ₀
    simp only [mem_image, mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_univ,
      true_and, mem_iUnion, exists_prop, Prod.exists]
    constructor
    · rintro ⟨θ₁, γ, ⟨hsol, hγU⟩, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖θ₁‖
      rw [hU_eq] at hγU
      obtain ⟨v, hv, hγv⟩ := mem_iUnion₂.mp hγU
      exact ⟨m, v, hv, θ₁, γ, ⟨hsol, mem_closedBall_zero_iff.mpr hm, hγv⟩, rfl⟩
    · rintro ⟨m, v, hv, θ₁, γ, ⟨hsol, _, hγv⟩, rfl⟩
      exact ⟨θ₁, γ, ⟨hsol, hU_eq ▸ mem_biUnion hv hγv⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.biUnion hS_U_count fun v hv ↦ ?_
  let G := SetValuedMap.graph (clarkeSolSet p) ∩
    (closedBall (0 : ParamSpace p) m ×ˢ closure v)
  have hG_closed : IsClosed G :=
    isClosed_graph_clarkeSolSet.inter (isClosed_closedBall.prod isClosed_closure)
  let K_m := {γ : TrajSpace p | ∃ θ₀ ∈ closedBall (0 : ParamSpace p) m, γ ∈ clarkeSolSet p θ₀}
  have hG_sub : G ⊆ closedBall (0 : ParamSpace p) m ×ˢ K_m := by
    rintro ⟨θ₀, γ⟩ ⟨hsol, hθ₀, _⟩
    exact ⟨hθ₀, θ₀, hθ₀, hsol⟩
  have hG_comp : IsCompact G :=
    ((isCompact_closedBall (0 : ParamSpace p) (m : ℝ)).prod
      (isCompact_clarkeSolSet_closedBall (m : ℝ))).of_isClosed_subset hG_closed hG_sub
  exact (hG_comp.image continuous_fst).isClosed.measurableSet

/-- Existence of a global Borel-measurable assignment of complete Clarke trajectories. -/
theorem exists_measurableTrajAssignment :
    ∃ Φ : ParamSpace p → TrajSpace p, IsMeasurableTrajAssignment p Φ := by
  have : PolishSpace (TrajSpace p) := polishSpace_trajSpace
  obtain ⟨Φ, hΦ_meas, hΦ_mem⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      (clarkeSolSet_nonempty (p := p)) (isClosed_clarkeSolSet (p := p))
      (isEffrosMeasurable_clarkeSolSet (p := p))
  refine ⟨Φ, isMeasurableTrajAssignment_iff.mpr ⟨hΦ_meas, fun θ₀ ↦ ?_⟩⟩
  exact mem_clarkeSolSet_iff.mp (hΦ_mem θ₀)

/-- Measurable patching: combining a continuous valid trajectory assignment `Φ₀` on a measurable
set `U` with any background global assignment `Φ₁` produces a global `IsMeasurableTrajAssignment`.
-/
theorem patch_measurableTrajAssignment {U : Set (ParamSpace p)} [DecidablePred (· ∈ U)]
    (hU : MeasurableSet U) {Φ₀ Φ₁ : ParamSpace p → TrajSpace p} (hΦ₀_cont : ContinuousOn Φ₀ U)
    (hΦ₀_sol : ∀ θ₀ ∈ U, Φ₀ θ₀ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧
      IsClarkeTrajectory p (trajExtend (Φ₀ θ₀)))
    (hΦ₁ : IsMeasurableTrajAssignment p Φ₁) :
    IsMeasurableTrajAssignment p (fun θ₀ ↦ if θ₀ ∈ U then Φ₀ θ₀ else Φ₁ θ₀) := by
  let Φ : ParamSpace p → TrajSpace p := fun θ₀ ↦ if θ₀ ∈ U then Φ₀ θ₀ else Φ₁ θ₀
  refine isMeasurableTrajAssignment_iff.mpr ⟨?_, fun θ₀ ↦ ?_⟩
  · have : LocallyCompactSpace (Ici (0 : ℝ)) := locallyCompactSpace_Ici
    have : SecondCountableTopology (TrajSpace p) := secondCountable_trajSpace
    intro s hs
    have hs_borel :
        MeasurableSet[MeasurableSpace.generateFrom {V : Set (TrajSpace p) | IsOpen V}] s := by
      simpa only [BorelSpace.measurable_eq (α := TrajSpace p)] using hs
    refine MeasurableSpace.generateFrom_induction {V : Set (TrajSpace p) | IsOpen V}
      (fun A _ ↦ MeasurableSet (Φ ⁻¹' A)) ?_ ?_ ?_ ?_ s hs_borel
    · intro V hV _
      have hV_open : IsOpen V := hV
      have hsub_open : IsOpen ((U.domRestrict Φ₀) ⁻¹' V) :=
        hV_open.preimage (continuousOn_iff_continuous_domRestrict.mp hΦ₀_cont)
      rw [isOpen_induced_iff] at hsub_open
      obtain ⟨W, hW_open, hW_eq⟩ := hsub_open
      have hU_inter : U ∩ Φ₀ ⁻¹' V = U ∩ W := by
        ext θ₀
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          have hmem : (⟨θ₀, h1⟩ : U) ∈ (Subtype.val ⁻¹' W : Set U) := by
            rw [hW_eq]; exact h2
          exact ⟨h1, hmem⟩
        · rintro ⟨h1, h2⟩
          have hmem : (⟨θ₀, h1⟩ : U) ∈ (U.domRestrict Φ₀) ⁻¹' V := by
            rw [← hW_eq]; exact h2
          exact ⟨h1, hmem⟩
      have hpre : Φ ⁻¹' V = (U ∩ Φ₀ ⁻¹' V) ∪ (Uᶜ ∩ Φ₁ ⁻¹' V) := by
        ext θ₀
        simp only [Φ, mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
        by_cases hθ₀ : θ₀ ∈ U <;> simp [hθ₀]
      rw [hpre, hU_inter]
      exact (hU.inter hW_open.measurableSet).union
        (hU.compl.inter ((isMeasurableTrajAssignment_iff.mp hΦ₁).1 hV_open.measurableSet))
    · simp
    · intro t _ ih
      simpa only [preimage_compl] using ih.compl
    · intro f _ ih
      simpa only [preimage_iUnion] using MeasurableSet.iUnion ih
  · by_cases hθ₀ : θ₀ ∈ U
    · simp only [ite_eq_left hθ₀]; exact hΦ₀_sol θ₀ hθ₀
    · simp only [ite_eq_right hθ₀]; exact (isMeasurableTrajAssignment_iff.mp hΦ₁).2 θ₀

end FlowCompactAndMeasurable

end

end Papers.arxiv_2608_04451
