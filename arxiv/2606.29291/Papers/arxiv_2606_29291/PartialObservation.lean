module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2606_29291.Defs
public import Papers.arxiv_2606_29291.NudgedSmoothness
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2606_29291.LorenzIOIndependence
import Papers.arxiv_2606_29291.WellPosedness

/-!
# Partial-State Parameter Well-Posedness for the Lorenz-63 System

Quantitative inverse Lipschitz stability of the parameter vector `θ = (σ, ρ, β)` with respect to
uniform `x`-component observations `‖x₁ - x₂‖_{L^∞(I)}` away from the degeneracy locus
`lorenzDegeneracySet` for the Lorenz-63 system in Ahmad, Biswas, and Hoffman
(`arXiv:2606.29291v1`, Section 4.2) under standard Lean axioms.

## Main declarations

- `exists_pos_norm_sub_le_of_compact_injOn_injective_fderiv`: quantitative inverse Lipschitz
  stability for a `C¹` injective immersion from a finite-dimensional normed space into a Banach
  or normed space over a compact subset.
- `obsXTrajMap`, `obsXTrajMap_def`, `obsXTrajMap_apply`, `contDiffOn_obsXTrajMap`: compact-interval
  first-coordinate observation map `(θ, x_a) ↦ (t ↦ X(t)_0)` into `C(Set.Icc a b, ℝ)` and its `C¹`
  smoothness on `{p | 0 < p.1 0 ∧ 0 < p.1 2}`.
- `eq_of_obsXTrajMap_eq`, `injective_fderiv_obsXTrajMap`: global injectivity and infinitesimal
  immersion of `obsXTrajMap a b` along trajectories avoiding `lorenzDegeneracySet` (`a < b`).
- `exists_pos_norm_param_sub_le_sup_obsX_Icc`, `exists_pos_norm_param_sub_le_sup_obsX`,
  `exists_pos_norm_param_sub_le_sup_obsX_attractor`,
  `exists_chaotic_partialObs_wellPosed_witness`: partial-observation parameter well-posedness on
  compact intervals, general intervals/rays, the global attractor, and the chaotic `(10, 30, 8/3)`
  benchmark witness.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.2.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Function Metric Set Topology
open scoped ContDiff
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Quantitative Inverse Lipschitz Stability for Compact `C¹` Immersions -/

/-- Quantitative inverse Lipschitz stability for a `C¹` injective immersion on a compact set: if
`Ψ : E → F` from a finite-dimensional real normed space `E` into a real normed space `F` is `C¹` on
an open neighborhood `U` of a compact set `K ⊆ U`, injective on `K`, and has injective Fréchet
derivative `fderiv ℝ Ψ p` at every `p ∈ K`, then there exists `C > 0` such that
`‖p₁ - p₂‖ ≤ C * ‖Ψ p₁ - Ψ p₂‖` for all `p₁, p₂ ∈ K`. -/
theorem exists_pos_norm_sub_le_of_compact_injOn_injective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U K : Set E} {Ψ : E → F}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hinj : Set.InjOn Ψ K) (hfderiv : ∀ p ∈ K, Function.Injective (fderiv ℝ Ψ p)) :
    ∃ C > 0, ∀ p₁ ∈ K, ∀ p₂ ∈ K, ‖p₁ - p₂‖ ≤ C * ‖Ψ p₁ - Ψ p₂‖ := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ p : E × E, p.1 ∈ K ∧ p.2 ∈ K ∧
      ((n : ℝ) + 1) * ‖Ψ p.1 - Ψ p.2‖ < ‖p.1 - p.2‖ := fun n ↦ by
    obtain ⟨p₁, hp₁, p₂, hp₂, hlt⟩ := hnot ((n : ℝ) + 1) (by positivity)
    exact ⟨(p₁, p₂), hp₁, hp₂, hlt⟩
  choose p hp₁ hp₂ hgt using hex
  have hd_pos : ∀ n, 0 < ‖(p n).1 - (p n).2‖ := fun n ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hgt n)
  obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hK.prod hK).isSeqCompact (fun n ↦ ⟨hp₁ n, hp₂ n⟩)
  have hp₁_lim : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 q₁) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hp₂_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 q₂) :=
    (continuous_snd.tendsto _).comp hφ_lim
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hΨ_at {q : E} (hq : q ∈ K) : ContinuousAt Ψ q :=
    (hΨ.contDiffAt (hU.mem_nhds (hKU hq))).continuousAt
  have hΨ₁_lim : Tendsto (fun k ↦ Ψ (p (φ k)).1) atTop (𝓝 (Ψ q₁)) :=
    (hΨ_at hq₁).tendsto.comp hp₁_lim
  have hΨ₂_lim : Tendsto (fun k ↦ Ψ (p (φ k)).2) atTop (𝓝 (Ψ q₂)) :=
    (hΨ_at hq₂).tendsto.comp hp₂_lim
  have hΨ_diff_zero : Tendsto (fun k ↦ ‖Ψ (p (φ k)).1 - Ψ (p (φ k)).2‖) atTop (𝓝 0) := by
    let M : ℝ := 2 * max R 0
    refine squeeze_zero (g := fun k : ℕ ↦ M / ((k : ℝ) + 1)) (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ?_
    · have hle : ‖(p (φ k)).1 - (p (φ k)).2‖ ≤ M := by
        have h1 : ‖(p (φ k)).1‖ ≤ max R 0 := (hR _ (hp₁ (φ k))).trans (le_max_left R 0)
        have h2 : ‖(p (φ k)).2‖ ≤ max R 0 := (hR _ (hp₂ (φ k))).trans (le_max_left R 0)
        dsimp only [M]
        linarith [norm_sub_le (p (φ k)).1 (p (φ k)).2]
      have hk_le : ((k : ℝ) + 1) ≤ ((φ k : ℝ) + 1) := by
        exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
      rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1), mul_comm]
      exact (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)).trans ((hgt (φ k)).le.trans hle)
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hq_eq : q₁ = q₂ := hinj hq₁ hq₂ <| sub_eq_zero.mp <| norm_eq_zero.mp <|
    tendsto_nhds_unique ((hΨ₁_lim.sub hΨ₂_lim).norm) hΨ_diff_zero
  subst hq_eq
  let a : ℕ → E := fun k ↦ (p (φ k)).1
  let b : ℕ → E := fun k ↦ (p (φ k)).2
  let d : ℕ → ℝ := fun k ↦ ‖a k - b k‖
  let u : ℕ → E := fun k ↦ (d k)⁻¹ • (a k - b k)
  have hu_mem : ∀ k, u k ∈ sphere (0 : E) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos (φ k)).le)]
    exact inv_mul_cancel₀ (hd_pos (φ k)).ne'
  obtain ⟨v, hv_mem, ψ, hψ_mono, hu_lim⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact hu_mem
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_mem
  let L : E →L[ℝ] F := fderiv ℝ Ψ q₁
  have hstrict : HasStrictFDerivAt Ψ L q₁ := by
    have hc1 : ContDiffAt ℝ 1 Ψ q₁ := hΨ.contDiffAt (hU.mem_nhds (hKU hq₁))
    exact hc1.hasStrictFDerivAt (hc1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hab_lim : Tendsto (fun m ↦ (a (ψ m), b (ψ m))) atTop (𝓝 (q₁, q₁)) :=
    (hp₁_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds (hp₂_lim.comp hψ_mono.tendsto_atTop)
  have ho := hstrict.isLittleO.comp_tendsto hab_lim
  have hLu_zero : Tendsto (fun m ↦ ‖L (u (ψ m))‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev1 := ho.bound hε2
    have hev2 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / ((m : ℝ) + 1) < ε / 2 := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_order.mp h0).2 (ε / 2) hε2
    filter_upwards [hev1, hev2] with m hm1 hm2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hdm_pos : 0 < d (ψ m) := hd_pos (φ (ψ m))
    have hLu_eq : L (u (ψ m)) = (d (ψ m))⁻¹ • L (a (ψ m) - b (ψ m)) := by simp [u]
    rw [hLu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdm_pos.le)]
    have htri : ‖L (a (ψ m) - b (ψ m))‖ ≤
        ‖Ψ (a (ψ m)) - Ψ (b (ψ m)) - L (a (ψ m) - b (ψ m))‖ + ‖Ψ (a (ψ m)) - Ψ (b (ψ m))‖ :=
      calc ‖L (a (ψ m) - b (ψ m))‖
          = ‖(Ψ (a (ψ m)) - Ψ (b (ψ m))) -
              (Ψ (a (ψ m)) - Ψ (b (ψ m)) - L (a (ψ m) - b (ψ m)))‖ := congrArg norm (by abel)
        _ ≤ ‖Ψ (a (ψ m)) - Ψ (b (ψ m))‖ +
              ‖Ψ (a (ψ m)) - Ψ (b (ψ m)) - L (a (ψ m) - b (ψ m))‖ := norm_sub_le _ _
        _ = ‖Ψ (a (ψ m)) - Ψ (b (ψ m)) - L (a (ψ m) - b (ψ m))‖ +
              ‖Ψ (a (ψ m)) - Ψ (b (ψ m))‖ := add_comm _ _
    have h1 : (d (ψ m))⁻¹ * ‖Ψ (a (ψ m)) - Ψ (b (ψ m)) - L (a (ψ m) - b (ψ m))‖ ≤ ε / 2 := by
      rw [inv_mul_le_iff₀ hdm_pos, mul_comm]; exact hm1
    have h2 : (d (ψ m))⁻¹ * ‖Ψ (a (ψ m)) - Ψ (b (ψ m))‖ < ε / 2 := by
      rw [inv_mul_lt_iff₀ hdm_pos]
      have hm_le : ((m : ℝ) + 1) ≤ ((φ (ψ m) : ℝ) + 1) := by
        exact_mod_cast Nat.add_le_add_right ((hψ_mono.id_le m).trans (hφ_mono.id_le (ψ m))) 1
      have hdiv : ‖Ψ (a (ψ m)) - Ψ (b (ψ m))‖ < d (ψ m) / ((m : ℝ) + 1) := by
        rw [lt_div_iff₀ (by positivity : 0 < (m : ℝ) + 1), mul_comm]
        exact (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)).trans_lt (hgt (φ (ψ m)))
      refine hdiv.trans ?_
      rw [div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
      have hm2' := (div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mp hm2
      nlinarith
    linarith [mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hdm_pos.le)]
  have hLv_zero : L v = 0 := norm_eq_zero.mp <|
    tendsto_nhds_unique (((L.continuous.tendsto v).comp hu_lim).norm) hLu_zero
  have hv_zero : v = 0 := hfderiv q₁ hq₁ (hLv_zero.trans L.map_zero.symm)
  rw [hv_zero, norm_zero] at hv_norm
  norm_num at hv_norm

/-! ### 2. First-Coordinate Observation Map, Global Injectivity & Infinitesimal Immersion -/

private lemma hasDerivAt_zero_of_eq_const_Ioo' {a b c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo a b, g s = c) {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt g 0 t :=
  (hasDerivAt_const t c).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hg s hs)

/-- Compact-interval first-coordinate observation map `(θ, x_a) ↦ (t ↦ (lorenzTrajMap a b p t)_0)`
valued in `C(Set.Icc a b, ℝ)`. -/
noncomputable def obsXTrajMap (a b : ℝ) (p : ℝ³ × ℝ³) : C(Icc a b, ℝ) :=
  ContinuousMap.applyContinuousLinearMap (ContinuousMap.const (Icc a b) lorenzObsX)
    (lorenzTrajMap a b p)

theorem obsXTrajMap_def (a b : ℝ) (p : ℝ³ × ℝ³) :
    obsXTrajMap a b p =
      ContinuousMap.applyContinuousLinearMap (ContinuousMap.const (Icc a b) lorenzObsX)
        (lorenzTrajMap a b p) := by unfold obsXTrajMap; rfl

@[simp, grind =] theorem obsXTrajMap_apply (a b : ℝ) (p : ℝ³ × ℝ³) (t : Icc a b) :
    obsXTrajMap a b p t = lorenzTrajMap a b p t 0 := by
  rw [obsXTrajMap_def, ContinuousMap.applyContinuousLinearMap_apply]; rfl

/-- Joint `C¹` smoothness of `(θ, x_a) ↦ obsXTrajMap a b (θ, x_a)` on
`{p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2}`. -/
theorem contDiffOn_obsXTrajMap {a b : ℝ} (hab : a ≤ b) :
    ContDiffOn ℝ 1 (obsXTrajMap a b) {p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2} :=
  (ContinuousMap.applyContinuousLinearMap
    (ContinuousMap.const (Icc a b) lorenzObsX)).contDiff.comp_contDiffOn
    (contDiffOn_lorenzTrajMap hab)

private lemma eqOn_deriv_of_eqOn_Ioo {a b : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Ioo a b)) :
    EqOn (deriv f) (deriv g) (Ioo a b) := fun _ ht ↦
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ h hs)

/-- Global injectivity of `obsXTrajMap a b` (`a < b`): if two parameter-state pairs `p₁, p₂` in
`{p | 0 < p.1 0 ∧ 0 < p.1 2}` produce the same `x`-observation on `[a, b]` and the trajectory of
`p₁` avoids `lorenzDegeneracySet` on `(a, b)`, then `p₁ = p₂`. -/
theorem eq_of_obsXTrajMap_eq {a b : ℝ} (hab : a < b) {p₁ p₂ : ℝ³ × ℝ³}
    (hp₁ : 0 < p₁.1 0 ∧ 0 < p₁.1 2) (hp₂ : 0 < p₂.1 0 ∧ 0 < p₂.1 2)
    (hnd : ∀ t : Icc a b, t.1 ∈ Ioo a b → lorenzTrajMap a b p₁ t ∉ lorenzDegeneracySet)
    (hobs : obsXTrajMap a b p₁ = obsXTrajMap a b p₂) : p₁ = p₂ := by
  let θ₁ := p₁.1; let x₁ := p₁.2; let θ₂ := p₂.1; let x₂ := p₂.2
  let X₁ : ℝ → ℝ³ := fun s ↦ lorenzSemigroup θ₁ (s - a) x₁
  let X₂ : ℝ → ℝ³ := fun s ↦ lorenzSemigroup θ₂ (s - a) x₂
  have hX₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt X₁ (lorenzField θ₁ (X₁ t)) t := fun t ht ↦ by
    simpa [X₁, Function.comp_def] using
      (hasDerivAt_lorenzSemigroup hp₁.1 hp₁.2 x₁ (sub_pos.mpr ht.1)).scomp t
        ((hasDerivAt_id t).sub_const a)
  have hX₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt X₂ (lorenzField θ₂ (X₂ t)) t := fun t ht ↦ by
    simpa [X₂, Function.comp_def] using
      (hasDerivAt_lorenzSemigroup hp₂.1 hp₂.2 x₂ (sub_pos.mpr ht.1)).scomp t
        ((hasDerivAt_id t).sub_const a)
  have hX₁_nd : ∀ t ∈ Ioo a b, X₁ t ∉ lorenzDegeneracySet := fun t ht ↦ by
    have htr : lorenzTrajMap a b p₁ ⟨t, Ioo_subset_Icc_self ht⟩ = X₁ t :=
      lorenzTrajMap_apply_eq_lorenzSemigroup hp₁.1 hp₁.2 p₁.2 ⟨t, Ioo_subset_Icc_self ht⟩
    rw [← htr]; exact hnd ⟨t, Ioo_subset_Icc_self ht⟩ ht
  have hx_eq_Icc : ∀ t ∈ Icc a b, X₁ t 0 = X₂ t 0 := fun t ht ↦ by
    have hpt := congrArg (fun f : C(Icc a b, ℝ) ↦ f ⟨t, ht⟩) hobs
    have h1 := lorenzTrajMap_apply_eq_lorenzSemigroup hp₁.1 hp₁.2 p₁.2 ⟨t, ht⟩
    have h2 := lorenzTrajMap_apply_eq_lorenzSemigroup hp₂.1 hp₂.2 p₂.2 ⟨t, ht⟩
    rwa [obsXTrajMap_apply, obsXTrajMap_apply, h1, h2] at hpt
  have hx_eq : EqOn (fun s ↦ X₁ s 0) (fun s ↦ X₂ s 0) (Ioo a b) :=
    fun t ht ↦ hx_eq_Icc t (Ioo_subset_Icc_self ht)
  have hx1_eq : EqOn (deriv (fun s ↦ X₁ s 0)) (deriv (fun s ↦ X₂ s 0)) (Ioo a b) :=
    eqOn_deriv_of_eqOn_Ioo hx_eq
  have hx2_eq : EqOn (deriv^[2] (fun s ↦ X₁ s 0)) (deriv^[2] (fun s ↦ X₂ s 0)) (Ioo a b) := by
    simpa [Function.iterate_succ_apply'] using eqOn_deriv_of_eqOn_Ioo hx1_eq
  have hx3_eq : EqOn (deriv^[3] (fun s ↦ X₁ s 0)) (deriv^[3] (fun s ↦ X₂ s 0)) (Ioo a b) := by
    simpa [Function.iterate_succ_apply'] using eqOn_deriv_of_eqOn_Ioo hx2_eq
  let kB : ℝ := θ₁ 0 - θ₂ 0
  let kA : ℝ := (θ₁ 0 - θ₂ 0) + (θ₁ 2 - θ₂ 2)
  let kC : ℝ := θ₁ 2 * (θ₁ 0 + 1) - θ₂ 2 * (θ₂ 0 + 1)
  let kD : ℝ := θ₁ 0 * θ₁ 2 * (1 - θ₁ 1) - θ₂ 0 * θ₂ 2 * (1 - θ₂ 1)
  have hkC : kC = (kA - kB) * (θ₁ 0 + 1) + θ₁ 2 * kB - 1 * kB * (kA - kB) := by
    dsimp only [kA, kB, kC]; ring
  have heq_comb : ∀ t ∈ Ioo a b, kA * X₁ t 0 * deriv^[2] (fun s ↦ X₁ s 0) t -
      kB * (deriv (fun s ↦ X₁ s 0) t) ^ 2 + kB * (X₁ t 0) ^ 4 +
      kC * X₁ t 0 * deriv (fun s ↦ X₁ s 0) t + kD * (X₁ t 0) ^ 2 = 0 := fun t ht ↦ by
    have hres₁ := lorenzInputOutputResidual_eq_zero_of_hasDerivAt isOpen_Ioo hX₁_deriv ht
    have hres₂ := lorenzInputOutputResidual_eq_zero_of_hasDerivAt isOpen_Ioo hX₂_deriv ht
    have hx0 : X₁ t 0 = X₂ t 0 := hx_eq ht; dsimp only at hres₁ hres₂
    rw [← hx0, ← hx1_eq ht, ← hx2_eq ht, ← hx3_eq ht] at hres₂
    rw [lorenzInputOutputResidual_def] at hres₁ hres₂
    dsimp only [kA, kB, kC, kD]; linear_combination hres₁ - hres₂
  obtain ⟨hkA0, hkB0, -, hkD0⟩ :=
    eq_zero_of_lorenz_inputOutput_comb hp₁.1 hp₁.2 hab hX₁_deriv hX₁_nd hkC heq_comb
  have hθ0 : θ₁ 0 = θ₂ 0 := by dsimp [kB] at hkB0; linarith
  have hθ2 : θ₁ 2 = θ₂ 2 := by dsimp [kA] at hkA0; linarith
  have hθ1 : θ₁ 1 = θ₂ 1 := by
    dsimp [kD] at hkD0; rw [← hθ0, ← hθ2] at hkD0
    have hfac : (θ₁ 0 * θ₁ 2) * (θ₂ 1 - θ₁ 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp₁.1.ne' hp₁.2.ne')]
  have hθ_eq : θ₁ = θ₂ := ext_coords hθ0 hθ1 hθ2
  have hX_eq_Ioo : EqOn X₁ X₂ (Ioo a b) := fun t ht ↦ by
    have h0 : X₁ t 0 = X₂ t 0 := hx_eq ht
    have h1 : X₁ t 1 = X₂ t 1 := by
      have hd1 := deriv_lorenzCoordZero_eq hX₁_deriv ht
      have hd2 := deriv_lorenzCoordZero_eq hX₂_deriv ht
      rw [← hx1_eq ht, hd1, ← hθ0, h0] at hd2
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        θ₁ 0 * (X₁ t 1 - X₂ t 1) = 0)).resolve_left hp₁.1.ne')
    have h2 : X₁ t 2 = X₂ t 2 := by
      have hx_ne : X₁ t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hX₁_nd t ht)).2.1
      have hd1 := deriv_iterate_two_lorenzCoordZero_eq isOpen_Ioo hX₁_deriv ht
      have hd2 := deriv_iterate_two_lorenzCoordZero_eq isOpen_Ioo hX₂_deriv ht
      rw [← hx2_eq ht, hd1, ← hθ_eq, ← h0, ← h1] at hd2
      exact (sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : (θ₁ 0 * X₁ t 0) * (X₂ t 2 - X₁ t 2) = 0)).resolve_left
        (mul_ne_zero hp₁.1.ne' hx_ne))).symm
    exact ext_coords h0 h1 h2
  have hx_init : x₁ = x₂ := by
    have hc₁ : ContinuousOn X₁ (Icc a b) :=
      ((lorenzTrajMap a b p₁).continuous.comp (continuous_projIcc (h := hab.le))).continuousOn.congr
        fun s hs ↦ by
          simp only [Function.comp_apply, projIcc_of_mem hab.le hs]
          exact (lorenzTrajMap_apply_eq_lorenzSemigroup hp₁.1 hp₁.2 p₁.2 ⟨s, hs⟩).symm
    have hc₂ : ContinuousOn X₂ (Icc a b) :=
      ((lorenzTrajMap a b p₂).continuous.comp (continuous_projIcc (h := hab.le))).continuousOn.congr
        fun s hs ↦ by
          simp only [Function.comp_apply, projIcc_of_mem hab.le hs]
          exact (lorenzTrajMap_apply_eq_lorenzSemigroup hp₂.1 hp₂.2 p₂.2 ⟨s, hs⟩).symm
    have hnb : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hab]; infer_instance
    have ht₁ := (hc₁ a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self
    have ht₂ := (hc₂ a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self
    simpa [X₁, X₂] using
      tendsto_nhds_unique ht₁ (ht₂.congr' (eventually_nhdsWithin_of_forall hX_eq_Ioo.symm))
  exact Prod.ext hθ_eq hx_init

private def lorenzAutVarRHS (θ u δθ P : ℝ³) : ℝ³ :=
  vec3 (θ 0 * (P 1 - P 0) + δθ 0 * (u 1 - u 0))
    (P 0 * (θ 1 - u 2) + u 0 * (δθ 1 - P 2) - P 1)
    (P 0 * u 1 + u 0 * P 1 - θ 2 * P 2 - δθ 2 * u 2)

private lemma fderiv_lorenzTrajMap_variational {a b : ℝ} (hab : a ≤ b) {p₀ : ℝ³ × ℝ³}
    (hp₀ : 0 < p₀.1 0 ∧ 0 < p₀.1 2) (δp : ℝ³ × ℝ³) :
    let D : ℝ → ℝ³ := fun s ↦
      (fderiv ℝ (lorenzTrajMap a b) p₀ δp) (projIcc a b hab s)
    let X : ℝ → ℝ³ := fun s ↦ lorenzSemigroup p₀.1 (s - a) p₀.2
    D a = δp.2 ∧ Continuous D ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt D
        (lorenzAutVarRHS p₀.1 (X t) δp.1 (D t)) (Icc a b) t := by
  intro D X
  let I := Icc a b
  let Φ : ℝ³ × ℝ³ → C(I, ℝ³) := lorenzTrajMap a b
  have hΦ_c1 := contDiffOn_lorenzTrajMap hab
  have hΦ_diff : HasFDerivAt Φ (fderiv ℝ Φ p₀) p₀ :=
    ((hΦ_c1.contDiffAt (isOpen_lorenzPosParamProd.mem_nhds hp₀)).differentiableAt
      one_ne_zero).hasFDerivAt
  let projCLM (i : Fin 3) : C(I, ℝ³) →L[ℝ] C(I, ℝ) := ContinuousMap.applyContinuousLinearMap
    (ContinuousMap.const I (EuclideanSpace.proj (𝕜 := ℝ) i))
  let embCLM (i : Fin 3) : C(I, ℝ) →L[ℝ] C(I, ℝ³) := ContinuousMap.applyContinuousLinearMap
    (ContinuousMap.const I ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)))
  let constCLM : ℝ →L[ℝ] C(I, ℝ) := ContinuousLinearMap.const ℝ I
  let constVecCLM : ℝ³ →L[ℝ] C(I, ℝ³) := ContinuousLinearMap.const ℝ I
  let fstProj (i : Fin 3) : ℝ³ × ℝ³ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ ℝ³ ℝ³)
  let Φc (i : Fin 3) : ℝ³ × ℝ³ → C(I, ℝ) := fun q ↦ projCLM i (Φ q)
  have hΦc (i : Fin 3) : HasFDerivAt (Φc i) ((projCLM i).comp (fderiv ℝ Φ p₀)) p₀ :=
    (projCLM i).hasFDerivAt.comp p₀ hΦ_diff
  have hp (i : Fin 3) : HasFDerivAt (fun q : ℝ³ × ℝ³ ↦ q.1 i) (fstProj i) p₀ :=
    (fstProj i).hasFDerivAt
  let N0 : ℝ³ × ℝ³ → C(I, ℝ) := fun q ↦ q.1 0 • (Φc 1 q - Φc 0 q)
  let N1 : ℝ³ × ℝ³ → C(I, ℝ) := fun q ↦ Φc 0 q * (constCLM (q.1 1) - Φc 2 q) - Φc 1 q
  let N2 : ℝ³ × ℝ³ → C(I, ℝ) := fun q ↦ Φc 0 q * Φc 1 q - q.1 2 • Φc 2 q
  let L0 : ℝ³ × ℝ³ →L[ℝ] C(I, ℝ) :=
    p₀.1 0 • (projCLM 1 ∘SL fderiv ℝ Φ p₀ - projCLM 0 ∘SL fderiv ℝ Φ p₀) +
      ContinuousLinearMap.smulRight (fstProj 0) ((Φc 1 - Φc 0) p₀)
  let L1 : ℝ³ × ℝ³ →L[ℝ] C(I, ℝ) :=
    Φc 0 p₀ • (constCLM ∘SL fstProj 1 - projCLM 2 ∘SL fderiv ℝ Φ p₀) +
      ((constCLM (p₀.1 1) - Φc 2 p₀) • (projCLM 0 ∘SL fderiv ℝ Φ p₀)) -
      (projCLM 1 ∘SL fderiv ℝ Φ p₀)
  let L2 : ℝ³ × ℝ³ →L[ℝ] C(I, ℝ) :=
    Φc 0 p₀ • (projCLM 1 ∘SL fderiv ℝ Φ p₀) + Φc 1 p₀ • (projCLM 0 ∘SL fderiv ℝ Φ p₀) -
      (p₀.1 2 • (projCLM 2 ∘SL fderiv ℝ Φ p₀) +
        ContinuousLinearMap.smulRight (fstProj 2) (Φc 2 p₀))
  let N : ℝ³ × ℝ³ → C(I, ℝ³) := fun q ↦ embCLM 0 (N0 q) + embCLM 1 (N1 q) + embCLM 2 (N2 q)
  let L_N : ℝ³ × ℝ³ →L[ℝ] C(I, ℝ³) :=
    (embCLM 0).comp L0 + (embCLM 1).comp L1 + (embCLM 2).comp L2
  have hN : HasFDerivAt N L_N p₀ :=
    (((embCLM 0).hasFDerivAt.comp p₀ ((hp 0).smul ((hΦc 1).sub (hΦc 0)))).add
      ((embCLM 1).hasFDerivAt.comp p₀
        (((hΦc 0).mul ((constCLM.hasFDerivAt.comp p₀ (hp 1)).sub (hΦc 2))).sub (hΦc 1)))).add
      ((embCLM 2).hasFDerivAt.comp p₀ (((hΦc 0).mul (hΦc 1)).sub ((hp 2).smul (hΦc 2))))
  let IntOp : C(I, ℝ³) →L[ℝ] C(I, ℝ³) := ContinuousMap.intervalIntegralOperator a b hab
  let initMap : ℝ³ × ℝ³ →L[ℝ] C(I, ℝ³) :=
    constVecCLM.comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ³)
  have hΦ_eq_int : Φ =ᶠ[𝓝 p₀] fun q ↦ initMap q + IntOp (N q) := by
    filter_upwards [isOpen_lorenzPosParamProd.mem_nhds hp₀] with q hq
    let Xq : ℝ → ℝ³ := fun s ↦ lorenzSemigroup q.1 (s - a) q.2
    have hXq_eq : ∀ r : I, Φ q r = Xq r.1 := fun r ↦
      lorenzTrajMap_apply_eq_lorenzSemigroup hq.1 hq.2 q.2 r
    have hN_apply : ∀ r : I, N q r = lorenzField q.1 (Xq r.1) := fun r ↦ by
      refine ext_coords ?_ ?_ ?_ <;>
        simp [N, N0, N1, N2, embCLM, projCLM, constCLM, Φc, hXq_eq]
    ext1 t
    have hinit_pt : (initMap q) t = q.2 := rfl
    rw [ContinuousMap.add_apply, hinit_pt]
    dsimp only [IntOp]; rw [ContinuousMap.intervalIntegralOperator_apply]
    rw [intervalIntegral.integral_congr fun s hs ↦ by
      have hm : s ∈ I := subset_of_eq_of_subset (uIcc_of_le t.2.1) (Icc_subset_Icc_right t.2.2) hs
      simpa [projIcc_of_mem hab hm] using hN_apply ⟨s, hm⟩]
    have hXq_cont : ContinuousOn Xq (Icc a t.1) :=
      (((lorenzTrajMap a b q).continuous.comp
        (continuous_projIcc (h := hab))).continuousOn.mono
        (Icc_subset_Icc_right t.2.2)).congr fun s hs ↦ by
          have hm : s ∈ I := Icc_subset_Icc_right t.2.2 hs
          simp only [Function.comp_apply, projIcc_of_mem hab hm]
          exact (lorenzTrajMap_apply_eq_lorenzSemigroup hq.1 hq.2 q.2 ⟨s, hm⟩).symm
    have hcont_rhs : ContinuousOn (fun s ↦ lorenzField q.1 (Xq s)) (Icc a t.1) :=
      (contDiff_lorenzField_right q.1).continuous.comp_continuousOn hXq_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 hXq_cont
      (fun s hs ↦ by
        simpa [Xq, Function.comp_def] using
          (hasDerivAt_lorenzSemigroup hq.1 hq.2 q.2 (sub_pos.mpr hs.1)).scomp s
            ((hasDerivAt_id s).sub_const a))
      (hcont_rhs.intervalIntegrable_of_Icc t.2.1)
    have hXa : Xq a = q.2 := by simp [Xq]
    rw [hftc, hXa, hXq_eq t, add_sub_cancel]
  have hderiv_eq := hΦ_diff.unique
    ((initMap.hasFDerivAt.add (IntOp.hasFDerivAt.comp p₀ hN)).congr_of_eventuallyEq hΦ_eq_int)
  have hrhs_eq : fderiv ℝ Φ p₀ δp = ContinuousMap.const I δp.2 + IntOp (L_N δp) := by
    rw [hderiv_eq]; rfl
  have hrhs_apply : ∀ r : I, (L_N δp) r =
      lorenzAutVarRHS p₀.1 (X r.1) δp.1 (D r.1) := fun r ↦ by
    have hc_eval (i : Fin 3) : (projCLM i (fderiv ℝ Φ p₀ δp)) r = D r.1 i := by
      simp [projCLM, D, Φ, projIcc_of_mem hab r.2]
    have hx_eval (i : Fin 3) : (Φc i p₀) r = X r.1 i := by
      have htr : Φ p₀ r = X r.1 :=
        lorenzTrajMap_apply_eq_lorenzSemigroup hp₀.1 hp₀.2 p₀.2 r
      simp [Φc, projCLM, htr]
    have hconst_eval (c : ℝ) : (constCLM c) r = c := rfl
    have hproj (i : Fin 3) : (fstProj i) δp = δp.1 i := rfl
    have h0_eval : (L0 δp) r =
        p₀.1 0 * (D r.1 1 - D r.1 0) + δp.1 0 * (X r.1 1 - X r.1 0) := by
      simp only [L0, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, Pi.sub_apply, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hproj, hc_eval, hx_eval]
    have h1_eval : (L1 δp) r =
        D r.1 0 * (p₀.1 1 - X r.1 2) + X r.1 0 * (δp.1 1 - D r.1 2) - D r.1 1 := by
      simp only [L1, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply, smul_eq_mul,
        hproj, hconst_eval, hc_eval, hx_eval]
      ring
    have h2_eval : (L2 δp) r =
        D r.1 0 * X r.1 1 + X r.1 0 * D r.1 1 - p₀.1 2 * D r.1 2 - δp.1 2 * X r.1 2 := by
      simp only [L2, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hproj, hc_eval, hx_eval]
      ring
    refine ext_coords ?_ ?_ ?_ <;> simp [L_N, embCLM, lorenzAutVarRHS, h0_eval, h1_eval, h2_eval]
  have hDa : D a = δp.2 := by
    have ha_mem : a ∈ I := left_mem_Icc.mpr hab
    have hpt := congrArg (fun w : C(I, ℝ³) ↦ w ⟨a, ha_mem⟩) hrhs_eq
    dsimp only [IntOp] at hpt
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.intervalIntegralOperator_apply, intervalIntegral.integral_same, add_zero]
      at hpt
    simpa [D, Φ, projIcc_of_mem hab ha_mem] using hpt
  have hD_cont : Continuous D :=
    (fderiv ℝ Φ p₀ δp).continuous.comp (continuous_projIcc (h := hab))
  refine ⟨hDa, hD_cont, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ³ := fun s ↦ (L_N δp) (projIcc a b hab s)
  have hprim := (((((L_N δp).continuous.comp
    (continuous_projIcc (h := hab))).integral_hasStrictDerivAt a t).hasDerivAt).const_add
    δp.2).hasDerivWithinAt (s := I)
  have hEq : EqOn D (fun r ↦ δp.2 + ∫ s in a..r, g s) I := fun r hr ↦ by
    have hrhs_pt := congrArg (fun w : C(I, ℝ³) ↦ w ⟨r, hr⟩) hrhs_eq
    dsimp only [IntOp] at hrhs_pt
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.intervalIntegralOperator_apply] at hrhs_pt
    simpa [D, Φ, projIcc_of_mem hab hr, g] using hrhs_pt
  exact (hprim.congr hEq (hEq ht)).congr_deriv
    (by simpa [g, projIcc_of_mem hab ht] using hrhs_apply ⟨t, ht⟩)

/-- Infinitesimal immersion of `obsXTrajMap a b` (`a < b`): if `p₀ = (θ, x_a)` satisfies
`0 < θ 0`, `0 < θ 2` and its trajectory avoids `lorenzDegeneracySet` on `(a, b)`, then the Fréchet
derivative `fderiv ℝ (obsXTrajMap a b) p₀` is injective. -/
theorem injective_fderiv_obsXTrajMap {a b : ℝ} (hab : a < b) {p₀ : ℝ³ × ℝ³}
    (hp₀ : 0 < p₀.1 0 ∧ 0 < p₀.1 2)
    (hnd : ∀ t : Icc a b, t.1 ∈ Ioo a b → lorenzTrajMap a b p₀ t ∉ lorenzDegeneracySet) :
    Function.Injective (fderiv ℝ (obsXTrajMap a b) p₀) := by
  refine (injective_iff_map_eq_zero (fderiv ℝ (obsXTrajMap a b) p₀)).mpr fun δp hker ↦ ?_
  let θ := p₀.1; let x_a := p₀.2; let δθ := δp.1; let δx_a := δp.2
  let Φ := lorenzTrajMap a b
  let rCLM := ContinuousMap.applyContinuousLinearMap (ContinuousMap.const (Icc a b) lorenzObsX)
  have hΦ_diff : DifferentiableAt ℝ Φ p₀ :=
    ((contDiffOn_lorenzTrajMap hab.le).contDiffAt
      (isOpen_lorenzPosParamProd.mem_nhds hp₀)).differentiableAt one_ne_zero
  have hfderiv_comp : fderiv ℝ (obsXTrajMap a b) p₀ = rCLM.comp (fderiv ℝ Φ p₀) :=
    (rCLM.hasFDerivAt.comp p₀ hΦ_diff.hasFDerivAt).fderiv
  rw [hfderiv_comp, ContinuousLinearMap.comp_apply] at hker
  let D : ℝ → ℝ³ := fun s ↦ (fderiv ℝ Φ p₀ δp) (projIcc a b hab.le s)
  let X : ℝ → ℝ³ := fun s ↦ lorenzSemigroup θ (s - a) x_a
  obtain ⟨hDa, hD_cont, hD_var⟩ := fderiv_lorenzTrajMap_variational hab.le hp₀ δp
  have hD0_zero : ∀ s : ℝ, D s 0 = 0 := fun s ↦ by
    have hpt := congrArg (fun w : C(Icc a b, ℝ) ↦ w (projIcc a b hab.le s)) hker
    simpa [rCLM, D] using hpt
  have hX_deriv : ∀ t ∈ Ioo a b, HasDerivAt X (lorenzField θ (X t)) t := fun t ht ↦ by
    simpa [X, Function.comp_def] using
      (hasDerivAt_lorenzSemigroup hp₀.1 hp₀.2 x_a (sub_pos.mpr ht.1)).scomp t
        ((hasDerivAt_id t).sub_const a)
  have hX_nd : ∀ t ∈ Ioo a b, X t ∉ lorenzDegeneracySet := fun t ht ↦ by
    have hmem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have htr : lorenzTrajMap a b p₀ ⟨t, hmem⟩ = X t :=
      lorenzTrajMap_apply_eq_lorenzSemigroup hp₀.1 hp₀.2 p₀.2 ⟨t, hmem⟩
    rw [← htr]; exact hnd ⟨t, hmem⟩ ht
  have hD_deriv : ∀ t ∈ Ioo a b, HasDerivAt D (lorenzAutVarRHS θ (X t) δθ (D t)) t :=
    fun t ht ↦ (hD_var t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let x : ℝ → ℝ := fun s ↦ X s 0
  have hc_inf : ContDiffOn ℝ (⊤ : ℕ∞) x (Ioo a b) :=
    contDiffOn_lorenzCoordZero isOpen_Ioo hX_deriv
  have hx_d0 : ∀ t ∈ Ioo a b, HasDerivAt x (deriv x t) t := fun t ht ↦
    ((hc_inf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hx_d1 : ∀ t ∈ Ioo a b, HasDerivAt (deriv x) (deriv^[2] x t) t := fun t ht ↦ by
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv x) (Ioo a b) :=
      hc_inf.deriv_of_isOpen isOpen_Ioo (by simp)
    simpa [Function.iterate_succ_apply'] using
      ((hc1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hx_d2 : ∀ t ∈ Ioo a b, HasDerivAt (deriv^[2] x) (deriv^[3] x t) t := fun t ht ↦ by
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv x) (Ioo a b) :=
      hc_inf.deriv_of_isOpen isOpen_Ioo (by simp)
    have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv x)) (Ioo a b) :=
      hc1.deriv_of_isOpen isOpen_Ioo (by simp)
    simpa [Function.iterate_succ_apply'] using
      ((hc2.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hs2_D1 : ∀ t ∈ Ioo a b, (θ 0) ^ 2 * D t 1 = -δθ 0 * deriv x t := fun t ht ↦ by
    have hd0 := ((hasDerivAt_iff_coords.mp (hD_deriv t ht)).1).unique
      (hasDerivAt_zero_of_eq_const_Ioo' (fun s _ ↦ hD0_zero s) ht)
    have hx1 := deriv_lorenzCoordZero_eq hX_deriv ht
    dsimp only [lorenzAutVarRHS] at hd0
    simp only [vec3_zero_idx, hD0_zero t, sub_zero] at hd0
    dsimp only [x]
    rw [hx1]; linear_combination θ 0 * hd0
  have hs2_xD2 : ∀ t ∈ Ioo a b,
      (θ 0) ^ 2 * x t * D t 2 =
        (θ 0) ^ 2 * δθ 1 * x t + δθ 0 * (deriv x t + deriv^[2] x t) := fun t ht ↦ by
    have hd1_var := (hasDerivAt_iff_coords.mp (hD_deriv t ht)).2.1
    have hd_s2D1 : HasDerivAt (fun s ↦ (θ 0) ^ 2 * D s 1) (-δθ 0 * deriv^[2] x t) t :=
      ((hx_d1 t ht).const_mul (-δθ 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hs2_D1 s hs)
    have heq := (hd1_var.const_mul ((θ 0) ^ 2)).unique hd_s2D1
    have hD1_t := hs2_D1 t ht
    dsimp only [lorenzAutVarRHS] at heq
    simp only [vec3_one_idx, hD0_zero t, zero_mul, zero_add] at heq
    dsimp only [x] at hD1_t ⊢
    linear_combination -heq - hD1_t
  let kB : ℝ := δθ 0
  let kA : ℝ := δθ 0 + δθ 2
  let kC : ℝ := δθ 2 * (θ 0 + 1) + θ 2 * δθ 0
  let kD : ℝ := (δθ 0 * θ 2 + θ 0 * δθ 2) * (1 - θ 1) - θ 0 * θ 2 * δθ 1
  have hkC : kC = (kA - kB) * (θ 0 + 1) + θ 2 * kB - 0 * kB * (kA - kB) := by
    dsimp only [kA, kB, kC]; ring
  have heq_comb : ∀ t ∈ Ioo a b, kA * x t * deriv^[2] x t -
      kB * (deriv x t) ^ 2 + kB * (x t) ^ 4 +
      kC * x t * deriv x t + kD * (x t) ^ 2 = 0 := fun t ht ↦ by
    obtain ⟨_, hd1_var, hd2_var⟩ := hasDerivAt_iff_coords.mp (hD_deriv t ht)
    have hd_lhs : HasDerivAt (fun s ↦ (θ 0) ^ 2 * x s * D s 2)
        ((θ 0) ^ 2 * (deriv x t * D t 2 + x t * lorenzAutVarRHS θ (X t) δθ (D t) 2)) t := by
      have hmul := (hx_d0 t ht).mul hd2_var
      exact ((hmul.const_mul ((θ 0) ^ 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s _ ↦ by
          dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
    have hd_rhs : HasDerivAt
        (fun s ↦ (θ 0) ^ 2 * δθ 1 * x s + δθ 0 * (deriv x s + deriv^[2] x s))
        ((θ 0) ^ 2 * δθ 1 * deriv x t + δθ 0 * (deriv^[2] x t + deriv^[3] x t)) t :=
      (((hx_d0 t ht).const_mul ((θ 0) ^ 2 * δθ 1)).add
        (((hx_d1 t ht).add (hx_d2 t ht)).const_mul (δθ 0))).congr_deriv (by ring)
    have heq_d := (hd_lhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hs2_xD2 s hs).symm)).unique
      hd_rhs
    dsimp only [lorenzAutVarRHS] at heq_d
    simp only [vec3_two_idx, hD0_zero t, zero_mul, zero_add] at heq_d
    have hres := lorenzInputOutputResidual_eq_zero_of_hasDerivAt isOpen_Ioo hX_deriv ht
    dsimp only at hres
    rw [lorenzInputOutputResidual_def] at hres
    have hx1_eq := deriv_lorenzCoordZero_eq hX_deriv ht
    have hx2_eq := deriv_iterate_two_lorenzCoordZero_eq isOpen_Ioo hX_deriv ht
    have hD1_t := hs2_D1 t ht
    have hxD2_t := hs2_xD2 t ht
    have hz_id : θ 0 * X t 0 * X t 2 =
        θ 0 * (θ 1 - 1) * X t 0 - deriv^[2] x t - (θ 0 + 1) * deriv x t := by
      dsimp only [x]; linear_combination hx2_eq + (θ 0 + 1) * hx1_eq
    have hmul_s : θ 0 * (kA * x t * deriv^[2] x t - kB * (deriv x t) ^ 2 + kB * (x t) ^ 4 +
        kC * x t * deriv x t + kD * (x t) ^ 2) = 0 := by
      dsimp only [kA, kB, kC, kD, x] at heq_d hD1_t hxD2_t hz_id ⊢
      linear_combination (X t 0) * heq_d + δθ 0 * hres - (X t 0) ^ 3 * hD1_t +
        (θ 2 * X t 0 - deriv (fun s ↦ X s 0) t) * hxD2_t + δθ 2 * θ 0 * X t 0 * hz_id
    exact (mul_eq_zero.mp hmul_s).resolve_left hp₀.1.ne'
  obtain ⟨hkA0, hkB0, -, hkD0⟩ :=
    eq_zero_of_lorenz_inputOutput_comb hp₀.1 hp₀.2 hab hX_deriv hX_nd hkC heq_comb
  have hδθ0 : δθ 0 = 0 := hkB0
  have hδθ2 : δθ 2 = 0 := by dsimp [kA] at hkA0; linarith
  have hδθ1 : δθ 1 = 0 := by
    dsimp [kD] at hkD0
    rw [hδθ0, hδθ2] at hkD0
    have hfac : (θ 0 * θ 2) * δθ 1 = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp₀.1.ne' hp₀.2.ne')
  have hδθ_zero : δθ = 0 := ext_coords hδθ0 hδθ1 hδθ2
  have hD_zero_Ioo : ∀ t ∈ Ioo a b, D t = 0 := fun t ht ↦ by
    have hx_ne : x t ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hX_nd t ht)).2.1
    have h1 : D t 1 = 0 := by
      have h := hs2_D1 t ht; rw [hδθ0, neg_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hp₀.1.ne')
    have h2 : D t 2 = 0 := by
      have h := hs2_xD2 t ht; rw [hδθ0, hδθ1, mul_zero, zero_mul, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero 2 hp₀.1.ne') hx_ne)
    exact ext_coords (hD0_zero t) h1 h2
  have hδxa_zero : δx_a = 0 := by
    have hnb : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hab]; infer_instance
    have htend : Tendsto D (𝓝[Ioo a b] a) (𝓝 (D a)) := hD_cont.continuousAt.continuousWithinAt
    have h0 : D a = 0 := tendsto_nhds_unique htend (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hD_zero_Ioo t ht).symm))
    exact hDa.symm.trans h0
  exact Prod.ext hδθ_zero hδxa_zero

/-! ### 3. Partial-Observation Parameter Well-Posedness -/

private lemma isClosed_lorenzNonDegeneracySet (δ : ℝ) : IsClosed (lorenzNonDegeneracySet δ) := by
  rw [lorenzNonDegeneracySet_def]
  exact isClosed_le continuous_const (Metric.continuous_infDist_pt _)

private lemma notMem_degeneracy_of_mem_nonDegeneracy {δ : ℝ} (hδ : 0 < δ) {u : ℝ³}
    (hu : u ∈ lorenzNonDegeneracySet δ) : u ∉ lorenzDegeneracySet := by
  obtain ⟨h10, h0, h2⟩ := abs_coords_ge_of_mem_lorenzNonDegeneracySet hu
  exact notMem_lorenzDegeneracySet_iff.mpr
    ⟨sub_ne_zero.mp (abs_pos.mp (hδ.trans_le h10)),
      abs_pos.mp (hδ.trans_le h0), abs_pos.mp (hδ.trans_le h2)⟩

/-- Compact-interval partial-observation parameter well-posedness: for `a < b`, `0 < δ`, any
state bound `K`, and any compact parameter set `Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}`, there exists
`C > 0` such that any two Lorenz trajectories `X₁, X₂` on `[a, b]` for `θ₁, θ₂ ∈ Θ_ad` bounded by
`K` and staying in `lorenzNonDegeneracySet δ` satisfy
`‖θ₁ - θ₂‖ ≤ C * sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' Icc a b)`. -/
theorem exists_pos_norm_param_sub_le_sup_obsX_Icc {a b δ K : ℝ} (hab : a < b) (hδ : 0 < δ)
    {Θ_ad : Set ℝ³} (hΘ_comp : IsCompact Θ_ad)
    (hΘ_pos : Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}) :
    ∃ C > 0, ∀ θ₁ ∈ Θ_ad, ∀ θ₂ ∈ Θ_ad, ∀ X₁ X₂ : ℝ → ℝ³,
      IsLorenzTrajectory θ₁ (Icc a b) X₁ → IsLorenzTrajectory θ₂ (Icc a b) X₂ →
      (∀ t ∈ Icc a b, ‖X₁ t‖ ≤ K ∧ ‖X₂ t‖ ≤ K) →
      (∀ t ∈ Icc a b, X₁ t ∈ lorenzNonDegeneracySet δ ∧ X₂ t ∈ lorenzNonDegeneracySet δ) →
      ‖θ₁ - θ₂‖ ≤ C * sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' Icc a b) := by
  let U : Set (ℝ³ × ℝ³) := {p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2}
  let K₀ : Set (ℝ³ × ℝ³) := Θ_ad ×ˢ closedBall (0 : ℝ³) K
  have hK₀_comp : IsCompact K₀ := hΘ_comp.prod (isCompact_closedBall 0 K)
  have hK₀_sub : K₀ ⊆ U := fun p hp ↦ hΘ_pos hp.1
  let K_ad : Set (ℝ³ × ℝ³) :=
    K₀ ∩ ⋂ t : Icc a b, {p : ℝ³ × ℝ³ | lorenzTrajMap a b p t ∈ lorenzNonDegeneracySet δ}
  have hKad_sub_K₀ : K_ad ⊆ K₀ := inter_subset_left
  have hKad_comp : IsCompact K_ad := by
    have hΦ_cont : ContinuousOn (lorenzTrajMap a b) K₀ :=
      (contDiffOn_lorenzTrajMap hab.le).continuousOn.mono hK₀_sub
    have hKad_eq : K_ad = K₀ ∩ ⋂ t : Icc a b,
        {p ∈ K₀ | lorenzTrajMap a b p t ∈ lorenzNonDegeneracySet δ} := by
      ext p
      exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, mem_iInter.mpr fun t ↦ ⟨h0, mem_iInter.mp h t⟩⟩,
        fun ⟨h0, h⟩ ↦ ⟨h0, mem_iInter.mpr fun t ↦ (mem_iInter.mp h t).2⟩⟩
    rw [hKad_eq]
    refine hK₀_comp.inter_right (isClosed_iInter fun t ↦ ?_)
    have hev_cont : ContinuousOn (fun p ↦ lorenzTrajMap a b p t) K₀ :=
      (ContinuousMap.evalCLM ℝ t).continuous.comp_continuousOn hΦ_cont
    exact hev_cont.preimage_isClosed_of_isClosed hK₀_comp.isClosed
      (isClosed_lorenzNonDegeneracySet δ)
  have hinj : Set.InjOn (obsXTrajMap a b) K_ad := fun p₁ hp₁ p₂ hp₂ hobs ↦
    eq_of_obsXTrajMap_eq hab (hK₀_sub hp₁.1) (hK₀_sub hp₂.1)
      (fun t _ ↦ notMem_degeneracy_of_mem_nonDegeneracy hδ (mem_iInter.mp hp₁.2 t)) hobs
  have hfderiv : ∀ p ∈ K_ad, Function.Injective (fderiv ℝ (obsXTrajMap a b) p) := fun p hp ↦
    injective_fderiv_obsXTrajMap hab (hK₀_sub hp.1)
      (fun t _ ↦ notMem_degeneracy_of_mem_nonDegeneracy hδ (mem_iInter.mp hp.2 t))
  obtain ⟨C, hC_pos, hC_est⟩ := exists_pos_norm_sub_le_of_compact_injOn_injective_fderiv
    isOpen_lorenzPosParamProd hKad_comp (hKad_sub_K₀.trans hK₀_sub)
    (contDiffOn_obsXTrajMap hab.le) hinj hfderiv
  refine ⟨C, hC_pos, fun θ₁ hθ₁ θ₂ hθ₂ X₁ X₂ hX₁ hX₂ hbd hnd ↦ ?_⟩
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hp₁_mem : (θ₁, X₁ a) ∈ K_ad := ⟨⟨hθ₁, mem_closedBall_zero_iff.mpr (hbd a ha_mem).1⟩,
    mem_iInter.mpr fun t ↦ by
      simp only [mem_ofPred_eq, lorenzTrajMap_apply_of_isLorenzTrajectory rfl hX₁ t]
      exact (hnd t.1 t.2).1⟩
  have hp₂_mem : (θ₂, X₂ a) ∈ K_ad := ⟨⟨hθ₂, mem_closedBall_zero_iff.mpr (hbd a ha_mem).2⟩,
    mem_iInter.mpr fun t ↦ by
      simp only [mem_ofPred_eq, lorenzTrajMap_apply_of_isLorenzTrajectory rfl hX₂ t]
      exact (hnd t.1 t.2).2⟩
  have hparam_le : ‖θ₁ - θ₂‖ ≤ ‖(θ₁, X₁ a) - (θ₂, X₂ a)‖ := le_max_left _ _
  have hbdd_sup : BddAbove ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' Icc a b) := by
    refine ⟨2 * K, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : |X₁ t 0| ≤ ‖X₁ t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₁ t) 0
    have h2 : |X₂ t 0| ≤ ‖X₂ t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₂ t) 0
    linarith [abs_sub (X₁ t 0) (X₂ t 0), (hbd t ht).1, (hbd t ht).2]
  have hsup_nn : 0 ≤ sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' Icc a b) :=
    (abs_nonneg _).trans (le_csSup hbdd_sup ⟨a, ha_mem, rfl⟩)
  have hnorm_obs : ‖obsXTrajMap a b (θ₁, X₁ a) - obsXTrajMap a b (θ₂, X₂ a)‖ ≤
      sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' Icc a b) := by
    refine ContinuousMap.norm_le _ hsup_nn |>.mpr fun t ↦ ?_
    simp only [ContinuousMap.sub_apply, obsXTrajMap_apply,
      lorenzTrajMap_apply_of_isLorenzTrajectory rfl hX₁ t,
      lorenzTrajMap_apply_of_isLorenzTrajectory rfl hX₂ t, Real.norm_eq_abs]
    exact le_csSup hbdd_sup ⟨t.1, t.2, rfl⟩
  exact (hparam_le.trans (hC_est _ hp₁_mem _ hp₂_mem)).trans
    (mul_le_mul_of_nonneg_left hnorm_obs hC_pos.le)

/-- Partial-observation parameter well-posedness: for `δ > 0`, any compact admissible parameter set
`Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}`, any uniform state bound `K`, and any observation set
`I ⊆ ℝ` that is either a nontrivial interval (`I.OrdConnected ∧ I.Nontrivial`) or contains
`[t₀, ∞)` for some `t₀ > 0`, there exists `C > 0` such that any two Lorenz trajectories `X₁, X₂` on
`I` for `θ₁, θ₂ ∈ Θ_ad` bounded by `K` and staying in `lorenzNonDegeneracySet δ` satisfy
`‖θ₁ - θ₂‖ ≤ C * sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' I)`. -/
theorem exists_pos_norm_param_sub_le_sup_obsX {δ K : ℝ} (hδ : 0 < δ) {Θ_ad : Set ℝ³}
    (hΘ_comp : IsCompact Θ_ad) (hΘ_pos : Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}) {I : Set ℝ}
    (hI : (I.OrdConnected ∧ I.Nontrivial) ∨ (∃ t₀ > 0, Ici t₀ ⊆ I)) :
    ∃ C > 0, ∀ θ₁ ∈ Θ_ad, ∀ θ₂ ∈ Θ_ad, ∀ X₁ X₂ : ℝ → ℝ³,
      IsLorenzTrajectory θ₁ I X₁ → IsLorenzTrajectory θ₂ I X₂ →
      (∀ t ∈ I, ‖X₁ t‖ ≤ K ∧ ‖X₂ t‖ ≤ K) →
      (∀ t ∈ I, X₁ t ∈ lorenzNonDegeneracySet δ ∧ X₂ t ∈ lorenzNonDegeneracySet δ) →
      ‖θ₁ - θ₂‖ ≤ C * sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' I) := by
  have hex_Icc : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I := by
    rcases hI with ⟨hord, x, hx, y, hy, hne⟩ | ⟨t₀, _, hray⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, y, hlt, hord.out hx hy⟩
      · exact ⟨y, x, hgt, hord.out hy hx⟩
    · exact ⟨t₀, t₀ + 1, lt_add_one t₀, fun s hs ↦ hray hs.1⟩
  obtain ⟨a, b, hab, hsub⟩ := hex_Icc
  obtain ⟨C, hC_pos, hC_Icc⟩ :=
    exists_pos_norm_param_sub_le_sup_obsX_Icc (K := K) hab hδ hΘ_comp hΘ_pos
  refine ⟨C, hC_pos, fun θ₁ hθ₁ θ₂ hθ₂ X₁ X₂ hX₁ hX₂ hbd hnd ↦ ?_⟩
  have hX₁_ab : IsLorenzTrajectory θ₁ (Icc a b) X₁ := fun t ht ↦ (hX₁ t (hsub ht)).mono hsub
  have hX₂_ab : IsLorenzTrajectory θ₂ (Icc a b) X₂ := fun t ht ↦ (hX₂ t (hsub ht)).mono hsub
  have hbdd_I : BddAbove ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' I) := by
    refine ⟨2 * K, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : |X₁ t 0| ≤ ‖X₁ t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₁ t) 0
    have h2 : |X₂ t 0| ≤ ‖X₂ t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₂ t) 0
    linarith [abs_sub (X₁ t 0) (X₂ t 0), (hbd t ht).1, (hbd t ht).2]
  have hsup_mono : sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' Icc a b) ≤
      sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' I) :=
    csSup_le_csSup hbdd_I ((nonempty_Icc.mpr hab.le).image _) (image_mono hsub)
  exact (hC_Icc θ₁ hθ₁ θ₂ hθ₂ X₁ X₂ hX₁_ab hX₂_ab (fun t ht ↦ hbd t (hsub ht))
    (fun t ht ↦ hnd t (hsub ht))).trans (mul_le_mul_of_nonneg_left hsup_mono hC_pos.le)

private lemma continuousOn_lorenzAbsorbingRadius :
    ContinuousOn lorenzAbsorbingRadius {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2} := by
  have hc (i : Fin 3) : ContinuousOn (fun θ : ℝ³ ↦ θ i) {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2} :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hrate : ContinuousOn (fun θ : ℝ³ ↦ 2 * min (θ 0) (min 1 (θ 2 / 2)))
      {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2} :=
    continuousOn_const.mul
      ((hc 0).inf (continuousOn_const.inf ((hc 2).div_const 2)))
  have hrate_ne : ∀ θ ∈ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2},
      2 * min (θ 0) (min 1 (θ 2 / 2)) ≠ 0 := fun θ hθ ↦
    (mul_pos two_pos (lt_min hθ.1 (lt_min zero_lt_one (half_pos hθ.2)))).ne'
  have hrad : ContinuousOn
      (fun θ : ℝ³ ↦ |θ 0 + θ 1| +
        Real.sqrt (θ 2 * (θ 0 + θ 1) ^ 2 / (2 * min (θ 0) (min 1 (θ 2 / 2))) + 1))
      {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2} :=
    ((hc 0).add (hc 1)).abs.add <| Real.continuous_sqrt.comp_continuousOn <|
      (((hc 2).mul (((hc 0).add (hc 1)).pow 2)).div hrate hrate_ne).add continuousOn_const
  exact hrad.congr fun θ _ ↦ lorenzAbsorbingRadius_def θ

/-- Global-attractor partial-observation parameter well-posedness: over any nontrivial interval
`I` (`I.OrdConnected ∧ I.Nontrivial`) and compact parameter set
`Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}`, there exists `C > 0` depending only on `δ, Θ_ad, I` such
that any two Lorenz trajectories `X₁, X₂` on `I` staying in `lorenzGlobalAttractor θᵢ` and in
`lorenzNonDegeneracySet δ` (`0 < δ`) satisfy
`‖θ₁ - θ₂‖ ≤ C * sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' I)`. -/
theorem exists_pos_norm_param_sub_le_sup_obsX_attractor {δ : ℝ} (hδ : 0 < δ) {Θ_ad : Set ℝ³}
    (hΘ_comp : IsCompact Θ_ad) (hΘ_pos : Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}) {I : Set ℝ}
    (hI_ord : I.OrdConnected) (hI_nt : I.Nontrivial) :
    ∃ C > 0, ∀ θ₁ ∈ Θ_ad, ∀ θ₂ ∈ Θ_ad, ∀ X₁ X₂ : ℝ → ℝ³,
      IsLorenzTrajectory θ₁ I X₁ → IsLorenzTrajectory θ₂ I X₂ →
      (∀ t ∈ I, X₁ t ∈ lorenzGlobalAttractor θ₁ ∧ X₂ t ∈ lorenzGlobalAttractor θ₂) →
      (∀ t ∈ I, X₁ t ∈ lorenzNonDegeneracySet δ ∧ X₂ t ∈ lorenzNonDegeneracySet δ) →
      ‖θ₁ - θ₂‖ ≤ C * sSup ((fun t ↦ |X₁ t 0 - X₂ t 0|) '' I) := by
  obtain ⟨K, hK⟩ := hΘ_comp.exists_bound_of_continuousOn
    (continuousOn_lorenzAbsorbingRadius.mono hΘ_pos)
  obtain ⟨C, hC_pos, hC_est⟩ := exists_pos_norm_param_sub_le_sup_obsX (K := K) hδ hΘ_comp hΘ_pos
    (Or.inl ⟨hI_ord, hI_nt⟩)
  refine ⟨C, hC_pos, fun θ₁ hθ₁ θ₂ hθ₂ X₁ X₂ hX₁ hX₂ hattr hnd ↦
    hC_est θ₁ hθ₁ θ₂ hθ₂ X₁ X₂ hX₁ hX₂ (fun t ht ↦ ⟨?_, ?_⟩) hnd⟩
  · exact (norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor
      (hΘ_pos hθ₁).1 (hΘ_pos hθ₁).2 (hattr t ht).1).trans
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK θ₁ hθ₁))
  · exact (norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor
      (hΘ_pos hθ₂).1 (hΘ_pos hθ₂).2 (hattr t ht).2).trans
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK θ₂ hθ₂))

/-- Concrete intended-domain witness for partial-observation parameter well-posedness on the
chaotic benchmark neighborhood `closedBall lorenzChaoticParam 1` along the forward trajectory from
`(1, 1, 1)`. -/
theorem exists_chaotic_partialObs_wellPosed_witness :
    let Θ_ad := closedBall lorenzChaoticParam 1
    let X := fun t ↦ lorenzSemigroup lorenzChaoticParam t (vec3 1 1 1)
    IsCompact Θ_ad ∧ Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2} ∧ lorenzChaoticParam ∈ Θ_ad ∧
      ∃ a b δ K C : ℝ, a < b ∧ 0 < δ ∧ 0 < K ∧ 0 < C ∧ Icc a b ⊆ Ioo 0 1 ∧
        IsLorenzTrajectory lorenzChaoticParam (Icc a b) X ∧
        (∀ t ∈ Icc a b, ‖X t‖ ≤ K ∧ X t ∈ lorenzNonDegeneracySet δ) ∧
        ∀ θ₂ ∈ Θ_ad, ∀ X₂ : ℝ → ℝ³, IsLorenzTrajectory θ₂ (Icc a b) X₂ →
          (∀ t ∈ Icc a b, ‖X₂ t‖ ≤ K ∧ X₂ t ∈ lorenzNonDegeneracySet δ) →
          ‖lorenzChaoticParam - θ₂‖ ≤ C * sSup ((fun t ↦ |X t 0 - X₂ t 0|) '' Icc a b) := by
  intro Θ_ad X
  have hΘ_comp : IsCompact Θ_ad := isCompact_closedBall _ _
  have hΘ_pos : Θ_ad ⊆ {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2} := fun θ hθ ↦ by
    have hdist : ‖θ - lorenzChaoticParam‖ ≤ 1 := by simpa [Θ_ad, dist_eq_norm] using hθ
    have h0 : |θ 0 - lorenzChaoticParam 0| ≤ 1 :=
      (show |θ 0 - lorenzChaoticParam 0| ≤ ‖θ - lorenzChaoticParam‖ from by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (θ - lorenzChaoticParam) 0).trans hdist
    have h2 : |θ 2 - lorenzChaoticParam 2| ≤ 1 :=
      (show |θ 2 - lorenzChaoticParam 2| ≤ ‖θ - lorenzChaoticParam‖ from by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (θ - lorenzChaoticParam) 2).trans hdist
    have hc0 : lorenzChaoticParam 0 = 10 := by simp [lorenzChaoticParam_def]
    have hc2 : lorenzChaoticParam 2 = 8 / 3 := by simp [lorenzChaoticParam_def]
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h2).1]⟩
  have hmem_center : lorenzChaoticParam ∈ Θ_ad := mem_closedBall_self zero_le_one
  obtain ⟨a, b, δ, hab, hδ, hsub, hnd, hC1⟩ := exists_Icc_lorenzNonDegeneracySet_chaotic_vec3_one
  have hX_traj : IsLorenzTrajectory lorenzChaoticParam (Icc a b) X := fun t ht ↦
    (hasDerivAt_lorenzSemigroup (by norm_num [lorenzChaoticParam_def])
      (by norm_num [lorenzChaoticParam_def]) (vec3 1 1 1) (hsub ht).1).hasDerivWithinAt
  let K : ℝ := max (c1BdNorm (Icc a b) X) 1
  have hK_pos : 0 < K := lt_max_of_lt_right zero_lt_one
  have hX_bd : ∀ t ∈ Icc a b, ‖X t‖ ≤ K := fun t ht ↦
    (norm_le_c1BdNorm hC1 ht).trans (le_max_left _ _)
  obtain ⟨C, hC_pos, hC_est⟩ :=
    exists_pos_norm_param_sub_le_sup_obsX_Icc (K := K) hab hδ hΘ_comp hΘ_pos
  refine ⟨hΘ_comp, hΘ_pos, hmem_center, a, b, δ, K, C, hab, hδ, hK_pos, hC_pos, hsub, hX_traj,
    fun t ht ↦ ⟨hX_bd t ht, hnd t ht⟩, fun θ₂ hθ₂ X₂ hX₂ h₂ ↦ ?_⟩
  exact hC_est lorenzChaoticParam hmem_center θ₂ hθ₂ X X₂ hX_traj hX₂
    (fun t ht ↦ ⟨hX_bd t ht, (h₂ t ht).1⟩) (fun t ht ↦ ⟨hnd t ht, (h₂ t ht).2⟩)

end Papers.arxiv_2606_29291
