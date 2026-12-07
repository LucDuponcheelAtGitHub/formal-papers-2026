/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C2DistanceFunction
public import PaperLib.Analysis.Viscosity.EllipticComparison
public import Papers.arxiv_2608_02198.BlowUpRate
public import Papers.arxiv_2608_02198.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Exact Boundary Blow-Up Asymptotics for Top-Eigenvalue Equations (`arXiv:2608.02198`)

This module proves Proposition 5.8, its generalization to arbitrary
nonnegative damping $\alpha \ge 0$ (used in Proposition 5.15), and the
exact boundary-rate and ratio-limit corollaries for explosive viscosity solutions of
$-\lambda_N(D^2 u) + |Du|^p + \alpha u = g(x)$ on bounded $C^2$ domains for $p \in (1, 2]$.

## Main declarations

* `eigVal_top_hessianOperator_comp_infDist`, `norm_gradient_comp_infDist`: exact top Hessian
  eigenvalue $\lambda_N(D^2(\psi \circ d)(x)) = \psi''(d(x))$ and gradient norm
  $\|\nabla(\psi \circ d)(x)\| = |\psi'(d(x))|$ on a $C^2$ collar when
  $|\psi'(d(x))| \cdot K \le \psi''(d(x))$.
* `blowUp_subsolution_upper_bound_damped`, `blowUp_subsolution_upper_bound_damped_lt_two`,
  `blowUp_subsolution_upper_bound_damped_eq_two`, `blowUp_subsolution_limsup_ereal_damped`,
  `blowUp_subsolution_limsup_damped`, `blowUp_subsolution_upper_bound`:
  sharp upper asymptotic blow-up bounds for USC viscosity subsolutions with $\alpha \ge 0$
  and $\alpha = 0$.
* `blowUp_supersolution_lower_bound_damped`, `blowUp_supersolution_lower_bound_damped_lt_two`,
  `blowUp_supersolution_lower_bound_damped_eq_two`, `blowUp_supersolution_liminf_ereal_damped`,
  `blowUp_supersolution_lower_bound`:
  sharp lower asymptotic blow-up bounds for explosive LSC viscosity supersolutions with
  $\alpha \ge 0$ and $\alpha = 0$.
* `blowUp_solution_tendsto_rateConst_damped`, `blowUp_solution_tendsto_rateConst`:
  exact asymptotic limit $u(x) \, w_p(d(x)) \to C_L$ for continuous blow-up solutions.
* `blowUp_solutions_tendsto_ratio_one`, `blowUp_solutions_tendsto_ratio_one_of_bounded`:
  $\lim_{d(x) \to 0} u_1(x) / u_2(x) = 1$ for explosive solutions sharing the same boundary
  forcing limit $L \ge 0$ (and in particular for bounded forcing terms with $L = 0$).

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 5, lines 2788–2885 (Proposition 5.8, Eqs. (5.17)–(5.23)):
  Proposition 5.8 and its upper and lower asymptotic bounds for $p \in (1, 2)$ and $p = 2$.
* Section 5, lines 3344–3347: extension of Proposition 5.8 to damped
  equations ($\alpha \ge 0$) and the ratio limit $u_1 / u_2 \to 1$ as $d(x) \to 0^+$.

## Axioms

Standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open EllipticPDE Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Section 1: Exact Top Hessian Eigenvalue of Distance Compositions -/

section DistanceTopEigenvalue

/-- On a $C^2$ collar point where $\|\nabla d(x)\| = 1$, $D^2 d(x)(\nabla d(x)) = 0$, and
$\|D^2 d(x)\| \le K$, if $\psi$ is $C^2$ at $d(x)$ and $|\psi'(d(x))| \cdot K \le \psi''(d(x))$,
then the largest Hessian eigenvalue of $\psi \circ d$ at $x$ equals $\psi''(d(x))$. -/
theorem eigVal_top_hessianOperator_comp_infDist {N : ℕ} (hN : 0 < N)
    {d : EuclideanSpace ℝ (Fin N) → ℝ} {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {K : ℝ}
    (hd : ContDiffAt ℝ 2 d x) (hψ : ContDiffAt ℝ 2 ψ (d x))
    (hgrad : ‖∇ d x‖ = 1) (hnull : TauCeti.hessianOperator d x (∇ d x) = 0)
    (hK : ‖TauCeti.hessianOperator d x‖ ≤ K)
    (hdom : |deriv ψ (d x)| * K ≤ deriv (deriv ψ) (d x)) :
    eigVal ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (TauCeti.hessianOperator (ψ ∘ d) x) =
      deriv (deriv ψ) (d x) := by
  rw [eigVal_def]
  refine le_antisymm ?_ ?_
  · refine Viscosity.orderedEig_last_le_of_rayleigh
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) hN _ fun v hv ↦ ?_
    have hle := inner_hessianOperator_comp_infDist_le hd hψ hgrad hnull hK hv
    rwa [max_eq_left hdom] at hle
  · have hray := Viscosity.orderedEig_last_ge_rayleigh
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) hN
      (TauCeti.hessianOperator (ψ ∘ d) x) hgrad
    rwa [inner_hessianOperator_comp_infDist_grad hd hψ hgrad hnull] at hray

/-- Gradient norm of a radial-in-distance composition $\psi \circ d$ at a point where
$\|\nabla d(x)\| = 1$. -/
theorem norm_gradient_comp_infDist {N : ℕ}
    {d : EuclideanSpace ℝ (Fin N) → ℝ} {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hd : DifferentiableAt ℝ d x) (hψ : DifferentiableAt ℝ ψ (d x)) (hgrad : ‖∇ d x‖ = 1) :
    ‖∇ (ψ ∘ d) x‖ = |deriv ψ (d x)| := by
  rw [gradient_comp_infDist hd hψ, norm_smul, Real.norm_eq_abs, hgrad, mul_one]

end DistanceTopEigenvalue

/-! ### Section 2: Collar Annuli and Unified Barrier Profiles -/

section BarrierHelpers

private lemma mem_domain_of_mem_closure_of_infDist_pos {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx_cl : x ∈ closure Ω)
    (hd_pos : 0 < Metric.infDist x (frontier Ω)) : x ∈ Ω := by
  by_contra hxΩ
  have hx_fr : x ∈ frontier Ω := ⟨hx_cl, by rwa [hopen.interior_eq]⟩
  linarith [infDist_frontier_eq_zero_of_mem_frontier hx_fr]

private lemma isCompact_closure_inter_infDist_ge {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) {a : ℝ} (ha : 0 < a) :
    IsCompact {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω)} ∧
      {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω)} ⊆ Ω := by
  have hclosed : IsClosed {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω)} :=
    isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_frontier Ω))
  refine ⟨hΩ.isCompact_closure.of_isClosed_subset hclosed fun _ hx ↦ hx.1, fun x hx ↦ ?_⟩
  exact mem_domain_of_mem_closure_of_infDist_pos hΩ.isOpen hx.1 (lt_of_lt_of_le ha hx.2)

private lemma exists_upper_bound_on_annulus {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : UpperSemicontinuousOn u Ω)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Ω, a ≤ Metric.infDist x (frontier Ω) → Metric.infDist x (frontier Ω) ≤ b →
        u x ≤ M := by
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω) ∧ Metric.infDist x (frontier Ω) ≤ b}
  have hclosed : IsClosed K :=
    isClosed_closure.inter
      ((isClosed_le continuous_const (continuous_infDist_frontier Ω)).inter
        (isClosed_le (continuous_infDist_frontier Ω) continuous_const))
  have hK_comp : IsCompact K := hΩ.isCompact_closure.of_isClosed_subset hclosed fun _ hx ↦ hx.1
  have hK_sub : K ⊆ Ω := fun x hx ↦
    mem_domain_of_mem_closure_of_infDist_pos hΩ.isOpen hx.1 (lt_of_lt_of_le ha hx.2.1)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, le_rfl, fun x hx hxa hxb ↦ ?_⟩
    have hxK : x ∈ K := ⟨subset_closure hx, hxa, hxb⟩
    rw [hK_empty] at hxK
    exact hxK.elim
  · obtain ⟨x₀, hx₀K, hx₀_max⟩ := (hu.mono hK_sub).exists_isMaxOn hK_ne hK_comp
    refine ⟨max (u x₀) 0, le_max_right _ _, fun x hx hxa hxb ↦ ?_⟩
    exact (hx₀_max ⟨subset_closure hx, hxa, hxb⟩).trans (le_max_left _ _)

private lemma exists_lower_bound_of_lsc_blowUp {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : LowerSemicontinuousOn v Ω)
    (hv_blow : TendsToInfinityOnBoundary Ω v) :
    ∃ m : ℝ, ∀ x ∈ Ω, m ≤ v x := by
  obtain ⟨r, hr, hnear⟩ := (tendsToInfinityOnBoundary_iff.mp hv_blow) 0
  obtain ⟨hK_comp, hK_sub⟩ := isCompact_closure_inter_infDist_ge hΩ hr
  let K : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ closure Ω | r ≤ Metric.infDist x (frontier Ω)}
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, fun x hx ↦ ?_⟩
    by_cases hxr : Metric.infDist x (frontier Ω) < r
    · exact hnear x hx hxr
    · have hxK : x ∈ K := ⟨subset_closure hx, not_lt.mp hxr⟩
      rw [hK_empty] at hxK
      exact hxK.elim
  · obtain ⟨x₀, _, hx₀_min⟩ := (hv.mono hK_sub).exists_isMinOn hK_ne hK_comp
    refine ⟨min 0 (v x₀), fun x hx ↦ ?_⟩
    by_cases hxr : Metric.infDist x (frontier Ω) < r
    · exact (min_le_left _ _).trans (hnear x hx hxr)
    · exact (min_le_right _ _).trans (hx₀_min ⟨subset_closure hx, not_lt.mp hxr⟩)

private lemma open_annulus_props {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) {a b : ℝ} (ha : 0 < a) :
    let U : Set (EuclideanSpace ℝ (Fin N)) :=
      {x ∈ Ω | a < Metric.infDist x (frontier Ω) ∧ Metric.infDist x (frontier Ω) < b}
    IsOpen U ∧ IsCompact (closure U) ∧
      (∀ x ∈ closure U, x ∈ Ω ∧ a ≤ Metric.infDist x (frontier Ω) ∧
        Metric.infDist x (frontier Ω) ≤ b) ∧
      (∀ x ∈ frontier U, x ∈ Ω ∧
        (Metric.infDist x (frontier Ω) = a ∨ Metric.infDist x (frontier Ω) = b)) := by
  intro U
  have hU_open : IsOpen U :=
    hΩ.isOpen.inter ((isOpen_lt continuous_const (continuous_infDist_frontier Ω)).inter
      (isOpen_lt (continuous_infDist_frontier Ω) continuous_const))
  have hK_closed : IsClosed
      {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω) ∧ Metric.infDist x (frontier Ω) ≤ b} :=
    isClosed_closure.inter
      ((isClosed_le continuous_const (continuous_infDist_frontier Ω)).inter
        (isClosed_le (continuous_infDist_frontier Ω) continuous_const))
  have hcl_sub : closure U ⊆
      {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω) ∧ Metric.infDist x (frontier Ω) ≤ b} :=
    closure_minimal (fun x hx ↦ ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩) hK_closed
  have hcl_comp : IsCompact (closure U) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono fun _ hx ↦ hx.1)
  have hcl_mem : ∀ x ∈ closure U, x ∈ Ω ∧ a ≤ Metric.infDist x (frontier Ω) ∧
      Metric.infDist x (frontier Ω) ≤ b := fun x hx ↦ by
    have hxK := hcl_sub hx
    exact ⟨mem_domain_of_mem_closure_of_infDist_pos hΩ.isOpen hxK.1
      (lt_of_lt_of_le ha hxK.2.1), hxK.2.1, hxK.2.2⟩
  refine ⟨hU_open, hcl_comp, hcl_mem, fun x hx ↦ ?_⟩
  have hxm := hcl_mem x hx.1
  refine ⟨hxm.1, ?_⟩
  by_contra hne
  push Not at hne
  have hxU : x ∈ U :=
    ⟨hxm.1, lt_of_le_of_ne hxm.2.1 (Ne.symm hne.1), lt_of_le_of_ne hxm.2.2 hne.2⟩
  exact hx.2 (by rwa [hU_open.interior_eq])

/-- Unified radial blow-up base profile $r^{-\gamma(p)}$ for $p < 2$ and $-\log r$ for $p = 2$. -/
private def baseProfile (p r : ℝ) : ℝ :=
  if p < 2 then r ^ (-blowUpExp p) else -Real.log r

private lemma baseProfile_of_lt_two {p : ℝ} (hp2 : p < 2) (r : ℝ) :
    baseProfile p r = r ^ (-blowUpExp p) := by
  simp [baseProfile, hp2]

private lemma baseProfile_two (r : ℝ) : baseProfile 2 r = -Real.log r := by
  simp [baseProfile]

private lemma baseProfile_pos {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < baseProfile p r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two]
    linarith [Real.log_neg hr0 hr1]
  · rw [baseProfile_of_lt_two hp2']
    exact Real.rpow_pos_of_pos hr0 _

private lemma baseProfile_anti {p r₁ r₂ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) : baseProfile p r₂ ≤ baseProfile p r₁ := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two, baseProfile_two]
    linarith [Real.log_le_log hr₁ hle]
  · rw [baseProfile_of_lt_two hp2', baseProfile_of_lt_two hp2']
    have hγ : 0 < blowUpExp p := (blowUpExp_pos_iff hp1).mpr hp2'
    exact Real.rpow_le_rpow_of_nonpos hr₁ hle (by linarith)

private lemma blowUpWeight_pos {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < blowUpWeight p r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [blowUpWeight_two]
    exact inv_pos.mpr (by linarith [Real.log_neg hr0 hr1])
  · rw [blowUpWeight_of_lt_two hp2']
    exact Real.rpow_pos_of_pos hr0 _

private lemma baseProfile_mul_weight {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hr0 : 0 < r) (hr1 : r < 1) :
    baseProfile p r * blowUpWeight p r = 1 := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two, blowUpWeight_two]
    have hpos : 0 < -Real.log r := by linarith [Real.log_neg hr0 hr1]
    exact mul_inv_cancel₀ hpos.ne'
  · rw [baseProfile_of_lt_two hp2', blowUpWeight_of_lt_two hp2', ← Real.rpow_add hr0]
    simp

private lemma baseProfile_mul_rpow_le {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    baseProfile p r * r ^ (p / (p - 1)) ≤ r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    have hlog : -Real.log r ≤ r⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    have h1 : (-Real.log r) * r ^ 2 ≤ (r⁻¹ - 1) * r ^ 2 :=
      mul_le_mul_of_nonneg_right hlog (sq_nonneg r)
    have h2 : (r⁻¹ - 1) * r ^ 2 = r - r ^ 2 := by field_simp [hr0.ne']
    nlinarith [sq_nonneg r]
  · rw [baseProfile_of_lt_two hp2', ← blowUpExp_add_two hp1, ← Real.rpow_add hr0]
    have hexp : -blowUpExp p + (blowUpExp p + 2) = 2 := by ring
    rw [hexp, Real.rpow_two]
    nlinarith

private lemma baseProfile_continuousOn {p : ℝ} (hp2 : p ≤ 2) :
    ContinuousOn (baseProfile p) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · refine (Real.continuousOn_log.neg.mono fun r hr ↦ ne_of_gt hr).congr fun r _ ↦ ?_
    rw [baseProfile_two]; rfl
  · refine (continuousOn_id.rpow_const (p := -blowUpExp p) fun r hr ↦
      Or.inl (ne_of_gt hr)).congr fun r _ ↦ ?_
    rw [baseProfile_of_lt_two hp2']; rfl

private lemma blowUpWeight_tendsto_zero {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Tendsto (blowUpWeight p) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · have hlog : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hinv : Tendsto (fun t : ℝ ↦ (-Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog
    exact hinv.congr fun t ↦ (blowUpWeight_two t).symm
  · have hγ : 0 < blowUpExp p := (blowUpExp_pos_iff hp1).mpr hp2'
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ blowUpExp p) 0 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inr hγ.le)
    have hlim : Tendsto (fun t : ℝ ↦ t ^ blowUpExp p) (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ blowUpExp p = 0 := Real.zero_rpow hγ.ne'
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at ht
    exact hlim.congr fun t ↦ (blowUpWeight_of_lt_two hp2' t).symm

private lemma baseProfile_tendsto_atTop {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Tendsto (baseProfile p) (𝓝[>] 0) atTop := by
  have hw0 : Tendsto (blowUpWeight p) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨blowUpWeight_tendsto_zero hp1 hp2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact blowUpWeight_pos hp1 hp2 hr.1 hr.2
  have hinv : Tendsto (fun r : ℝ ↦ (blowUpWeight p r)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hw0
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hmul := baseProfile_mul_weight hp1 hp2 hr.1 hr.2
  exact eq_inv_of_mul_eq_one_left hmul |>.symm

private lemma baseProfile_contDiffAt {p r : ℝ} (hp2 : p ≤ 2) (hr : 0 < r) :
    ContDiffAt ℝ 2 (baseProfile p) r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · have heq : baseProfile 2 = fun t ↦ -Real.log t := funext baseProfile_two
    rw [heq]
    exact (Real.contDiffAt_log.mpr hr.ne').neg
  · have heq : baseProfile p = fun t ↦ t ^ (-blowUpExp p) := funext (baseProfile_of_lt_two hp2')
    rw [heq]
    exact contDiffAt_id.rpow_const_of_ne hr.ne'

private def barrierProfile (p a s c : ℝ) (t : ℝ) : ℝ :=
  a * baseProfile p (t + s) + c

private lemma barrierProfile_contDiffAt {p a s c t : ℝ} (hp2 : p ≤ 2) (ht : 0 < t + s) :
    ContDiffAt ℝ 2 (barrierProfile p a s c) t := by
  change ContDiffAt ℝ 2 (fun x ↦ a * baseProfile p (x + s) + c) t
  have hlin : ContDiffAt ℝ 2 (fun x : ℝ ↦ x + s) t := contDiffAt_id.add contDiffAt_const
  exact (contDiffAt_const.mul ((baseProfile_contDiffAt hp2 ht).comp t hlin)).add contDiffAt_const

private lemma barrierProfile_derivs_lt_two {p a s c t : ℝ} (_hp1 : 1 < p) (hp2 : p < 2)
    (ht : 0 < t + s) :
    deriv (barrierProfile p a s c) t = -a * blowUpExp p * (t + s) ^ (-(blowUpExp p + 1)) ∧
      deriv (deriv (barrierProfile p a s c)) t =
        a * blowUpExp p * (blowUpExp p + 1) * (t + s) ^ (-(blowUpExp p + 2)) := by
  set γ : ℝ := blowUpExp p
  have hfun : ∀ x, 0 < x + s →
      HasDerivAt (barrierProfile p a s c) (-a * γ * (x + s) ^ (-(γ + 1))) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y + s) 1 x := by
      simpa using (hasDerivAt_id x).add_const s
    have h2 := h1.rpow_const (p := -γ) (Or.inl hx.ne')
    have h3 := (h2.const_mul a).add_const c
    have heq : barrierProfile p a s c = fun y ↦ a * (y + s) ^ (-γ) + c := by
      funext y; simp [barrierProfile, baseProfile_of_lt_two hp2, γ]
    rw [heq]
    convert h3 using 1
    have hexp : -γ - 1 = -(γ + 1) := by ring
    rw [hexp]; ring
  have hd1 : deriv (barrierProfile p a s c) t = -a * γ * (t + s) ^ (-(γ + 1)) :=
    (hfun t ht).deriv
  have hev : deriv (barrierProfile p a s c) =ᶠ[𝓝 t]
      fun x ↦ -a * γ * (x + s) ^ (-(γ + 1)) := by
    have hopen : IsOpen {x : ℝ | 0 < x + s} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds ht] with x hx
    exact (hfun x hx).deriv
  have hd2_has : HasDerivAt (fun x : ℝ ↦ -a * γ * (x + s) ^ (-(γ + 1)))
      (a * γ * (γ + 1) * (t + s) ^ (-(γ + 2))) t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y + s) 1 t := by
      simpa using (hasDerivAt_id t).add_const s
    have h2 := h1.rpow_const (p := -(γ + 1)) (Or.inl ht.ne')
    have h3 := h2.const_mul (-a * γ)
    convert h3 using 1
    have hexp : -(γ + 1) - 1 = -(γ + 2) := by ring
    rw [hexp]; ring
  exact ⟨hd1, (hd2_has.congr_of_eventuallyEq hev).deriv⟩

private lemma barrierProfile_derivs_two {a s c t : ℝ} (ht : 0 < t + s) :
    deriv (barrierProfile 2 a s c) t = -a * (t + s)⁻¹ ∧
      deriv (deriv (barrierProfile 2 a s c)) t = a * ((t + s) ^ 2)⁻¹ := by
  have hfun : ∀ x, 0 < x + s → HasDerivAt (barrierProfile 2 a s c) (-a * (x + s)⁻¹) x :=
    fun x hx ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + s) 1 x := by
        simpa using (hasDerivAt_id x).add_const s
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y + s)) (1 / (x + s)) x := h1.log hx.ne'
      have h3 : HasDerivAt (fun y : ℝ ↦ a * (-Real.log (y + s)) + c)
          (a * (-(1 / (x + s)))) x :=
        (h2.neg.const_mul a).add_const c
      have heq : barrierProfile 2 a s c = fun y ↦ a * (-Real.log (y + s)) + c := by
        funext y; simp [barrierProfile, baseProfile_two]
      rw [heq]
      convert h3 using 1
      ring
  have hd1 : deriv (barrierProfile 2 a s c) t = -a * (t + s)⁻¹ := (hfun t ht).deriv
  have hev : deriv (barrierProfile 2 a s c) =ᶠ[𝓝 t] fun x ↦ -a * (x + s)⁻¹ := by
    have hopen : IsOpen {x : ℝ | 0 < x + s} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds ht] with x hx
    exact (hfun x hx).deriv
  have hd2_has : HasDerivAt (fun x : ℝ ↦ -a * (x + s)⁻¹) (a * ((t + s) ^ 2)⁻¹) t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y + s) 1 t := by
      simpa using (hasDerivAt_id t).add_const s
    have h2 := h1.inv ht.ne'
    have h3 := h2.const_mul (-a)
    convert h3 using 1
    ring
  exact ⟨hd1, (hd2_has.congr_of_eventuallyEq hev).deriv⟩

private lemma barrierProfile_principal_eq {N : ℕ} (hN : 0 < N)
    {d : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {K p a s c : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (ha : 0 < a) (_hK_pos : 0 < K)
    (hd : ContDiffAt ℝ 2 d x) (hgrad : ‖∇ d x‖ = 1)
    (hnull : TauCeti.hessianOperator d x (∇ d x) = 0)
    (hK : ‖TauCeti.hessianOperator d x‖ ≤ K)
    (hr_pos : 0 < d x + s) (hrK : (d x + s) * K ≤ 1) :
    -eigVal ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        (TauCeti.hessianOperator (barrierProfile p a s c ∘ d) x) +
      ‖∇ (barrierProfile p a s c ∘ d) x‖ ^ p =
        blowUpRateFn p a / (d x + s) ^ (p / (p - 1)) := by
  set ψ := barrierProfile p a s c
  set r := d x + s
  have hψ : ContDiffAt ℝ 2 ψ (d x) := barrierProfile_contDiffAt hp2 hr_pos
  have hgrad_norm : ‖∇ (ψ ∘ d) x‖ = |deriv ψ (d x)| :=
    norm_gradient_comp_infDist (hd.differentiableAt two_ne_zero)
      (hψ.differentiableAt two_ne_zero) hgrad
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · obtain ⟨hd1, hd2⟩ := barrierProfile_derivs_two (a := a) (s := s) (c := c) hr_pos
    have habs : |deriv ψ (d x)| = a * r⁻¹ := by
      rw [hd1, neg_mul, abs_neg, abs_of_pos (by positivity)]
    have hdom : |deriv ψ (d x)| * K ≤ deriv (deriv ψ) (d x) := by
      rw [habs, hd2]
      have hK_le : K ≤ r⁻¹ := by
        rw [← one_div]; exact (le_div_iff₀ hr_pos).mpr (by linarith)
      calc a * r⁻¹ * K ≤ a * r⁻¹ * r⁻¹ :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = a * (r ^ 2)⁻¹ := by dsimp only [r]; field_simp [hr_pos.ne']
    have heig := eigVal_top_hessianOperator_comp_infDist hN hd hψ hgrad hnull hK hdom
    rw [heig, hgrad_norm, hd2, habs, blowUpRateFn_two,
      show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
    dsimp only [r]
    field_simp [hr_pos.ne']
  · obtain ⟨hd1, hd2⟩ := barrierProfile_derivs_lt_two hp1 hp2' (a := a) (s := s) (c := c) hr_pos
    set γ := blowUpExp p
    have hγ : 0 < γ := (blowUpExp_pos_iff hp1).mpr hp2'
    have habs : |deriv ψ (d x)| = a * γ * r ^ (-(γ + 1)) := by
      rw [hd1, neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
    have hdom : |deriv ψ (d x)| * K ≤ deriv (deriv ψ) (d x) := by
      rw [habs, hd2]
      have hsplit : r ^ (-(γ + 2)) = r ^ (-(γ + 1)) * r⁻¹ := by
        rw [show -(γ + 2) = -(γ + 1) + (-1 : ℝ) by ring, Real.rpow_add hr_pos, Real.rpow_neg_one]
      rw [hsplit]
      have hK_le : K ≤ (γ + 1) * r⁻¹ := by
        have h1 : K ≤ r⁻¹ := by
          rw [← one_div]; exact (le_div_iff₀ hr_pos).mpr (by linarith)
        have h2 : r⁻¹ ≤ (γ + 1) * r⁻¹ :=
          le_mul_of_one_le_left (inv_nonneg.mpr hr_pos.le) (by linarith)
        exact h1.trans h2
      calc a * γ * r ^ (-(γ + 1)) * K
          ≤ a * γ * r ^ (-(γ + 1)) * ((γ + 1) * r⁻¹) :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = a * γ * (γ + 1) * (r ^ (-(γ + 1)) * r⁻¹) := by ring
    have heig := eigVal_top_hessianOperator_comp_infDist hN hd hψ hgrad hnull hK hdom
    rw [heig, hgrad_norm, hd2, habs, blowUpRateFn_of_lt_two hp1 hp2', abs_of_pos ha]
    have hpow_r : (r ^ (-(γ + 1))) ^ p = r ^ (-(γ + 2)) := by
      rw [← Real.rpow_mul hr_pos.le]
      congr 1
      have h1 : γ + 1 = 1 / (p - 1) := blowUpExp_add_one hp1
      have h2 : γ + 2 = p / (p - 1) := blowUpExp_add_two hp1
      rw [h1, h2]
      ring
    have hgrad_p : (a * γ * r ^ (-(γ + 1))) ^ p = (γ * a) ^ p * r ^ (-(γ + 2)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _), hpow_r, mul_comm a γ]
    rw [hgrad_p, ← blowUpExp_add_two hp1, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
    ring

private lemma tendsto_infDist_rpow_boundaryFilter {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (_hΩ : IsC2Domain hN Ω) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x ↦ (Metric.infDist x (frontier Ω)) ^ q) (boundaryFilter Ω) (𝓝 0) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ q) 0 :=
    ContinuousAt.rpow_const continuousAt_id (Or.inr hq.le)
  have h0 : (0 : ℝ) ^ q = 0 := Real.zero_rpow hq.ne'
  have hlim : Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[>] 0) (𝓝 0) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at ht
  rw [boundaryFilter_def]
  exact (hlim.comp tendsto_comap).mono_left inf_le_left

private lemma tendsto_blowUpWeight_boundaryFilter {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Tendsto (fun x ↦ blowUpWeight p (Metric.infDist x (frontier Ω))) (boundaryFilter Ω) (𝓝 0) := by
  rw [boundaryFilter_def]
  exact ((blowUpWeight_tendsto_zero hp1 hp2).comp tendsto_comap).mono_left inf_le_left

end BarrierHelpers

/-! ### Section 3: Proposition 5.8 — Upper Asymptotic Bound for USC Subsolutions -/

section UpperBound

/-- **Proposition 5.8 (upper bound, damped $\alpha \ge 0$)**: on a bounded $C^2$ domain $\Omega$,
any USC viscosity subsolution $u$ of $-\lambda_N(D^2 u) + |Du|^p + \alpha u \le g(x)$
($p \in (1, 2]$, $\alpha \ge 0$) satisfies
$u(x) \, w_p(d(x)) \le C_L + \varepsilon$ eventually as $d(x) \to 0^+$. -/
theorem blowUp_subsolution_upper_bound_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) u) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      u x * blowUpWeight p (Metric.infDist x (frontier Ω)) ≤ blowUpRateConst p L + ε := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set d : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  have hp_exp : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  intro ε hε
  set a : ℝ := blowUpRateConst p L + ε / 2
  have ha_gt : blowUpRateConst p L < a := by dsimp only [a]; linarith
  have hC_pos : 0 < blowUpRateConst p L := blowUpRateConst_pos hp1 hp2 hL
  have ha_pos : 0 < a := lt_trans hC_pos ha_gt
  have hrate_gt : L < blowUpRateFn p a := by
    rw [← blowUpRateFn_blowUpRateConst hp1 hp2 hL]
    exact blowUpRateFn_strictMonoOn hp1 hp2
      (le_of_lt (blowUpRateMinArg_lt_blowUpRateConst hp1 hp2 hL))
      (le_of_lt (lt_trans (blowUpRateMinArg_lt_blowUpRateConst hp1 hp2 hL) ha_gt)) ha_gt
  have hrate_pos : 0 < blowUpRateFn p a := lt_of_le_of_lt hL hrate_gt
  obtain ⟨δ_c, hδc_pos, K, hK_pos, hC2, hgrad, hnull, hhess⟩ :=
    exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain hΩ
  have hg_ev : ∀ᶠ x in boundaryFilter Ω, g x * d x ^ (p / (p - 1)) < blowUpRateFn p a :=
    hg_lim.eventually (Iio_mem_nhds hrate_gt)
  obtain ⟨δ_g, hδg_pos, hδg⟩ :=
    (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mp hg_ev
  set δ_ε : ℝ := min (min (δ_c / 2) (δ_g / 2)) (min (1 / (2 * K)) (1 / 2))
  have hδε_pos : 0 < δ_ε :=
    lt_min (lt_min (half_pos hδc_pos) (half_pos hδg_pos)) (lt_min (by positivity) (by norm_num))
  have hδε_lt_c : δ_ε < δ_c :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδc_pos)
  have hδε_lt_g : δ_ε < δ_g :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδg_pos)
  have hδε_K : δ_ε * K ≤ 1 := by
    have h1 : δ_ε ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ_ε * K ≤ 1 / (2 * K) * K := mul_le_mul_of_nonneg_right h1 hK_pos.le
    have h3 : 1 / (2 * K) * K = 1 / 2 := by field_simp [hK_pos.ne']
    linarith
  have hδε_lt_one : δ_ε < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_upper_bound_on_annulus hΩ hu_usc hδε_pos δ_ε
  -- Step 1: For every `x₀ ∈ Ω` with `d x₀ < δ_ε`, compare `u` with shifted barriers `φ_δ`
  -- on inner annuli `{δ + η < d < δ_ε}` and send `δ → 0⁺`.
  have hpt : ∀ x₀ ∈ Ω, d x₀ < δ_ε →
      u x₀ ≤ a * (baseProfile p (d x₀) - baseProfile p δ_ε) + M₀ := by
    intro x₀ hx₀ hx₀_lt
    have hdx₀_pos : 0 < d x₀ :=
      infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hx₀
    have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < d x₀ →
        u x₀ ≤ barrierProfile p a (-δ) (M₀ - a * baseProfile p (δ_ε - δ)) (d x₀) := by
      intro δ hδ_pos hδ_lt
      have hδε_sub_pos : 0 < δ_ε - δ := by linarith
      set c_δ : ℝ := M₀ - a * baseProfile p (δ_ε - δ)
      set ψ_δ : ℝ → ℝ := barrierProfile p a (-δ) c_δ
      set φ_δ : EuclideanSpace ℝ (Fin N) → ℝ := ψ_δ ∘ d
      obtain ⟨M_δ, _, hM_δ⟩ := exists_upper_bound_on_annulus hΩ hu_usc hδ_pos δ_ε
      have hψ_top : Tendsto (fun η : ℝ ↦ ψ_δ (δ + η)) (𝓝[>] 0) atTop := by
        have h1 : Tendsto (fun η : ℝ ↦ a * baseProfile p η + c_δ) (𝓝[>] 0) atTop :=
          (Tendsto.const_mul_atTop ha_pos (baseProfile_tendsto_atTop hp1 hp2)).atTop_add
            tendsto_const_nhds
        exact h1.congr fun η ↦ by
          simp only [ψ_δ, barrierProfile, add_neg_cancel_comm]
      have hη_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          η < d x₀ - δ ∧ M_δ ≤ ψ_δ (δ + η) := by
        have hlt : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < d x₀ - δ :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < d x₀ - δ))
        exact hlt.and (hψ_top.eventually_ge_atTop M_δ)
      obtain ⟨η, ⟨hη_lt, hη_ge⟩, hη_pos⟩ := (hη_ev.and self_mem_nhdsWithin).exists
      set U : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | δ + η < d x ∧ d x < δ_ε}
      obtain ⟨hU_open, hcl_comp, hcl_mem, hfr_mem⟩ :=
        open_annulus_props hΩ (a := δ + η) (b := δ_ε) (by linarith)
      have hcl_sub_Ω : closure U ⊆ Ω := fun x hx ↦ (hcl_mem x hx).1
      have hφ_cont : ContinuousOn φ_δ (closure U) := by
        have hbase : ContinuousOn (fun x ↦ baseProfile p (d x + -δ)) (closure U) :=
          (baseProfile_continuousOn hp2).comp
            ((continuous_infDist_frontier Ω).add continuous_const).continuousOn
            fun x hx ↦ by
              have := (hcl_mem x hx).2.1
              change 0 < d x + -δ
              linarith
        exact (continuousOn_const.mul hbase).add continuousOn_const
      have hφ_c2 : ContDiffOn ℝ 2 φ_δ U := by
        intro x hx
        have hx_col : x ∈ boundaryCollar Ω δ_c :=
          mem_boundaryCollar_iff.mpr ⟨hx.1, hx.2.2.trans hδε_lt_c⟩
        have hd_c2 : ContDiffAt ℝ 2 d x :=
          hC2.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen δ_c).mem_nhds hx_col)
        have hψ_c2 : ContDiffAt ℝ 2 ψ_δ (d x) :=
          barrierProfile_contDiffAt hp2 (by linarith [hx.2.1])
        exact (contDiffAt_comp_infDist hd_c2 hψ_c2).contDiffWithinAt
      have hφ_strict : ∀ x ∈ U,
          0 < eigOp iN p α g x (φ_δ x) (∇ φ_δ x) (TauCeti.hessianOperator φ_δ x) := by
        intro x hx
        have hx_col : x ∈ boundaryCollar Ω δ_c :=
          mem_boundaryCollar_iff.mpr ⟨hx.1, hx.2.2.trans hδε_lt_c⟩
        have hd_c2 : ContDiffAt ℝ 2 d x :=
          hC2.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen δ_c).mem_nhds hx_col)
        have hr_pos : 0 < d x + -δ := by linarith [hx.2.1]
        have hr_lt_dx : d x + -δ < d x := by linarith
        have hrK : (d x + -δ) * K ≤ 1 := by
          have h1 : d x + -δ ≤ δ_ε := by linarith [hx.2.2]
          exact (mul_le_mul_of_nonneg_right h1 hK_pos.le).trans hδε_K
        have hprin := barrierProfile_principal_eq hN (c := c_δ) hp1 hp2 ha_pos hK_pos hd_c2
          (hgrad x hx_col) (hnull x hx_col) (hhess x hx_col) hr_pos hrK
        have hφ_nn : 0 ≤ φ_δ x := by
          have hanti : baseProfile p (δ_ε - δ) ≤ baseProfile p (d x + -δ) :=
            baseProfile_anti hp1 hp2 hr_pos (by linarith [hx.2.2])
          have hsub_nn : 0 ≤ a * (baseProfile p (d x + -δ) - baseProfile p (δ_ε - δ)) :=
            mul_nonneg ha_pos.le (sub_nonneg.mpr hanti)
          change 0 ≤ a * baseProfile p (d x + -δ) + (M₀ - a * baseProfile p (δ_ε - δ))
          linarith
        have hαφ : 0 ≤ α * φ_δ x := mul_nonneg hα hφ_nn
        have hg_lt : max (g x) 0 * d x ^ (p / (p - 1)) < blowUpRateFn p a := by
          by_cases hgx : 0 ≤ g x
          · rw [max_eq_left hgx]
            exact hδg x hx.1 (hx.2.2.trans hδε_lt_g)
          · rw [max_eq_right (le_of_not_ge hgx), zero_mul]
            exact hrate_pos
        have hr_pow_pos : 0 < (d x + -δ) ^ (p / (p - 1)) := Real.rpow_pos_of_pos hr_pos _
        have hdx_ge : (d x + -δ) ^ (p / (p - 1)) ≤ d x ^ (p / (p - 1)) :=
          Real.rpow_le_rpow hr_pos.le hr_lt_dx.le hp_exp.le
        have hgx_lt : g x < blowUpRateFn p a / (d x + -δ) ^ (p / (p - 1)) := by
          rw [lt_div_iff₀ hr_pow_pos]
          calc g x * (d x + -δ) ^ (p / (p - 1))
              ≤ max (g x) 0 * (d x + -δ) ^ (p / (p - 1)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pow_pos.le
            _ ≤ max (g x) 0 * d x ^ (p / (p - 1)) :=
                mul_le_mul_of_nonneg_left hdx_ge (le_max_right _ _)
            _ < blowUpRateFn p a := hg_lt
        rw [eigOp_apply]
        change 0 < -eigVal iN (TauCeti.hessianOperator (ψ_δ ∘ d) x) +
          ‖∇ (ψ_δ ∘ d) x‖ ^ p + α * φ_δ x - g x
        rw [hprin]
        linarith
      have hbdry : ∀ y ∈ frontier U, u y ≤ φ_δ y := by
        intro y hy
        obtain ⟨hyΩ, hyd | hyd⟩ := hfr_mem y hy
        · have hy_le : u y ≤ M_δ := hM_δ y hyΩ (by linarith) (by linarith)
          have hφ_eq : φ_δ y = ψ_δ (δ + η) := by
            dsimp only [φ_δ, Function.comp_apply, d]; rw [hyd]
          linarith
        · have hy_le : u y ≤ M₀ := hM₀ y hyΩ (by linarith) (by linarith)
          have hφ_eq : φ_δ y = M₀ := by
            dsimp only [φ_δ, Function.comp_apply, ψ_δ, barrierProfile, c_δ, d]
            rw [hyd, show δ_ε + -δ = δ_ε - δ by ring]
            ring
          linarith
      have hcomp := Viscosity.le_of_strict_classical_supersolution hU_open hcl_comp
        (F := eigOp iN p α g)
        (fun _ _ r₁ r₂ _ _ hle ↦ by simp only [eigOp_apply]; nlinarith)
        (hu_usc.mono hcl_sub_Ω) hφ_cont hφ_c2
        (hu_sub.mono hU_open fun _ hx ↦ hx.1) hφ_strict hbdry
      exact hcomp x₀ (subset_closure ⟨hx₀, by linarith, hx₀_lt⟩)
    -- Send `δ → 0⁺` by continuity of the barrier in `δ` at `0`.
    have hlim : Tendsto
        (fun δ : ℝ ↦ barrierProfile p a (-δ) (M₀ - a * baseProfile p (δ_ε - δ)) (d x₀))
        (𝓝[>] 0) (𝓝 (a * (baseProfile p (d x₀) - baseProfile p δ_ε) + M₀)) := by
      have h1 : ContinuousAt (fun δ : ℝ ↦ baseProfile p (d x₀ + -δ)) 0 := by
        have hbp : ContinuousAt (baseProfile p) (d x₀ + -(0 : ℝ)) :=
          (baseProfile_continuousOn hp2).continuousAt (Ioi_mem_nhds (by simpa using hdx₀_pos))
        exact ContinuousAt.comp (g := baseProfile p) (f := fun δ : ℝ ↦ d x₀ + -δ) hbp
          (continuousAt_const.add continuousAt_id.neg)
      have h2 : ContinuousAt (fun δ : ℝ ↦ baseProfile p (δ_ε - δ)) 0 := by
        have hbp : ContinuousAt (baseProfile p) (δ_ε - (0 : ℝ)) :=
          (baseProfile_continuousOn hp2).continuousAt (Ioi_mem_nhds (by simpa using hδε_pos))
        exact ContinuousAt.comp (g := baseProfile p) (f := fun δ : ℝ ↦ δ_ε - δ) hbp
          (continuousAt_const.sub continuousAt_id)
      have h3 : ContinuousAt
          (fun δ : ℝ ↦ a * baseProfile p (d x₀ + -δ) + (M₀ - a * baseProfile p (δ_ε - δ))) 0 :=
        (continuousAt_const.mul h1).add (continuousAt_const.sub (continuousAt_const.mul h2))
      have hval : a * baseProfile p (d x₀ + -0) + (M₀ - a * baseProfile p (δ_ε - 0)) =
          a * (baseProfile p (d x₀) - baseProfile p δ_ε) + M₀ := by
        simp; ring
      have ht := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at ht
    have hev_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        u x₀ ≤ barrierProfile p a (-δ) (M₀ - a * baseProfile p (δ_ε - δ)) (d x₀) := by
      filter_upwards [Ioo_mem_nhdsGT hdx₀_pos] with δ hδ
      exact hδ_bound δ hδ.1 hδ.2
    exact ge_of_tendsto hlim hev_le
  -- Step 2: Multiply by `blowUpWeight p (d x)` and absorb the lower-order term `M₀ * weight → 0`.
  have hM₀_ev : ∀ᶠ x in boundaryFilter Ω, M₀ * blowUpWeight p (d x) ≤ ε / 2 := by
    have hlim : Tendsto (fun x ↦ M₀ * blowUpWeight p (d x)) (boundaryFilter Ω) (𝓝 0) := by
      simpa using (tendsto_blowUpWeight_boundaryFilter (Ω := Ω) hp1 hp2).const_mul M₀
    exact hlim.eventually (Iic_mem_nhds (half_pos hε))
  have hcol_ev : ∀ᶠ x in boundaryFilter Ω, x ∈ Ω ∧ d x < δ_ε :=
    (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mpr
      ⟨δ_ε, hδε_pos, fun x hx hxd ↦ ⟨hx, hxd⟩⟩
  filter_upwards [hcol_ev, hM₀_ev] with x ⟨hxΩ, hxd⟩ hM₀x
  have hdx_pos : 0 < d x :=
    infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hxΩ
  have hdx_lt1 : d x < 1 := hxd.trans hδε_lt_one
  have hbp_pos : 0 < baseProfile p δ_ε := baseProfile_pos hp1 hp2 hδε_pos hδε_lt_one
  have hu_le : u x ≤ a * baseProfile p (d x) + M₀ := by
    have h1 := hpt x hxΩ hxd
    nlinarith
  have hw_pos : 0 < blowUpWeight p (d x) := blowUpWeight_pos hp1 hp2 hdx_pos hdx_lt1
  have hmul : u x * blowUpWeight p (d x) ≤ (a * baseProfile p (d x) + M₀) * blowUpWeight p (d x) :=
    mul_le_mul_of_nonneg_right hu_le hw_pos.le
  rw [add_mul, mul_assoc, baseProfile_mul_weight hp1 hp2 hdx_pos hdx_lt1, mul_one] at hmul
  dsimp only [a, d] at hmul hM₀x ⊢
  linarith

/-- Explicit $p \in (1, 2)$ specialization of `blowUp_subsolution_upper_bound_damped`. -/
theorem blowUp_subsolution_upper_bound_damped_lt_two {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) u) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      u x * (Metric.infDist x (frontier Ω)) ^ blowUpExp p ≤ blowUpRateConst p L + ε := by
  intro ε hε
  filter_upwards [blowUp_subsolution_upper_bound_damped hN hΩ hp1 hp2.le hα hL hg_lim hu_usc
    hu_sub ε hε] with x hx
  simpa [blowUpWeight_of_lt_two hp2] using hx

/-- Explicit $p = 2$ specialization of `blowUp_subsolution_upper_bound_damped`. -/
theorem blowUp_subsolution_upper_bound_damped_eq_two {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (2 : ℝ))
      (boundaryFilter Ω) (𝓝 L))
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ 2 α g) u) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      u x / (-Real.log (Metric.infDist x (frontier Ω))) ≤ blowUpRateConst 2 L + ε := by
  intro ε hε
  have hg_lim' : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ ((2 : ℝ) / (2 - 1)))
      (boundaryFilter Ω) (𝓝 L) := by
    simpa [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using hg_lim
  filter_upwards [blowUp_subsolution_upper_bound_damped hN hΩ (by norm_num) le_rfl hα hL hg_lim'
    hu_usc hu_sub ε hε] with x hx
  simpa [blowUpWeight_two, div_eq_mul_inv] using hx

/-- `EReal` `limsup` form of Proposition 5.8 (upper bound, damped $\alpha \ge 0$). -/
theorem blowUp_subsolution_limsup_ereal_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) u) :
    Filter.limsup
        (fun x ↦ ((u x * blowUpWeight p (Metric.infDist x (frontier Ω)) : ℝ) : EReal))
        (boundaryFilter Ω) ≤
      (blowUpRateConst p L : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
  have hε : 0 < r - blowUpRateConst p L := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr1)
  have hev := blowUp_subsolution_upper_bound_damped hN hΩ hp1 hp2 hα hL hg_lim hu_usc hu_sub
    (r - blowUpRateConst p L) hε
  have hle : Filter.limsup
      (fun x ↦ ((u x * blowUpWeight p (Metric.infDist x (frontier Ω)) : ℝ) : EReal))
      (boundaryFilter Ω) ≤ (r : EReal) := by
    refine Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
    filter_upwards [hev] with x hx
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact not_le_of_gt hr2 hle

/-- Real-valued `limsup` form of Proposition 5.8 (upper bound, damped $\alpha \ge 0$) for
explosive USC subsolutions. -/
theorem blowUp_subsolution_limsup_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) u)
    (hu_blow : TendsToInfinityOnBoundary Ω u) :
    Filter.limsup (fun x ↦ u x * blowUpWeight p (Metric.infDist x (frontier Ω)))
        (boundaryFilter Ω) ≤
      blowUpRateConst p L := by
  have : (boundaryFilter Ω).NeBot := boundaryFilter_neBot (hN := hN) hΩ.isOpen hΩ.isBounded
    hΩ.nonempty
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (boundaryFilter Ω)
      (fun x ↦ u x * blowUpWeight p (Metric.infDist x (frontier Ω))) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le (boundaryFilter Ω) (x := 0) ?_
    have hu0 : ∀ᶠ x in boundaryFilter Ω, 0 ≤ u x :=
      ((tendsToInfinityOnBoundary_iff_tendsto_boundaryFilter (hN := hN) hΩ.isOpen
        hΩ.isBounded).mp hu_blow).eventually_ge_atTop 0
    have hd1 : ∀ᶠ x in boundaryFilter Ω,
        x ∈ Ω ∧ Metric.infDist x (frontier Ω) < 1 :=
      (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mpr
        ⟨1, zero_lt_one, fun x hx hxd ↦ ⟨hx, hxd⟩⟩
    filter_upwards [hu0, hd1] with x hux ⟨hxΩ, hxd⟩
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hdx_pos : 0 < Metric.infDist x (frontier Ω) :=
      infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hxΩ
    exact mul_nonneg hux (blowUpWeight_pos hp1 hp2 hdx_pos hxd).le
  refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcobdd ?_
  exact blowUp_subsolution_upper_bound_damped hN hΩ hp1 hp2 hα hL hg_lim hu_usc hu_sub ε hε

/-- **Proposition 5.8 (upper bound, undamped $\alpha = 0$)**: specialization of
`blowUp_subsolution_upper_bound_damped` to $\alpha = 0$. -/
theorem blowUp_subsolution_upper_bound {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 g) u) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      u x * blowUpWeight p (Metric.infDist x (frontier Ω)) ≤ blowUpRateConst p L + ε :=
  blowUp_subsolution_upper_bound_damped hN hΩ hp1 hp2 le_rfl hL hg_lim hu_usc hu_sub

end UpperBound

/-! ### Section 4: Proposition 5.8 — Lower Asymptotic Bound for Explosive LSC Supersolutions -/

section LowerBound

/-- **Proposition 5.8 (lower bound, damped $\alpha \ge 0$)**: on a bounded $C^2$ domain $\Omega$,
if $g$ is bounded below on $\Omega$ with $g(x) \, d(x)^{p/(p-1)} \to L \ge 0$ as $d(x) \to 0^+$,
then any explosive LSC viscosity supersolution $v$ of
$-\lambda_N(D^2 v) + |Dv|^p + \alpha v \ge g(x)$ ($p \in (1, 2]$, $\alpha \ge 0$) satisfies
$C_L - \varepsilon \le v(x) \, w_p(d(x))$ eventually as $d(x) \to 0^+$. -/
theorem blowUp_supersolution_lower_bound_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hv_lsc : LowerSemicontinuousOn v Ω)
    (hv_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) v)
    (hv_blow : TendsToInfinityOnBoundary Ω v) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      blowUpRateConst p L - ε ≤ v x * blowUpWeight p (Metric.infDist x (frontier Ω)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set d : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  have hp_exp : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  -- Step 1: Shift `v` and `g` to obtain a nonnegative forcing `g + Mneg ≥ 0` and damped
  -- supersolution `w = v + C ≥ Mneg ≥ 0` for `eigOp iN p (α + 1) (g + Mneg)`.
  obtain ⟨m_v, hm_v⟩ := exists_lower_bound_of_lsc_blowUp hΩ hv_lsc hv_blow
  obtain ⟨m_g, hm_g⟩ := hg_bdd
  set Mneg : ℝ := max (-m_g) 0
  have hMneg_nn : 0 ≤ Mneg := le_max_right _ _
  have hg_shift_nn : ∀ x ∈ Ω, 0 ≤ g x + Mneg := fun x hx ↦ by
    have h1 : m_g ≤ g x := hm_g (mem_image_of_mem g hx)
    linarith [le_max_left (-m_g) 0]
  set C : ℝ := max (-m_v) 0 + Mneg
  have hC_nn : 0 ≤ C := add_nonneg (le_max_right _ _) hMneg_nn
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ v x + C
  have hw_ge_Mneg : ∀ x ∈ Ω, Mneg ≤ w x := fun x hx ↦ by
    have h1 : m_v ≤ v x := hm_v x hx
    have h2 : -m_v ≤ max (-m_v) 0 := le_max_left _ _
    dsimp only [w, C]
    linarith
  have hw_lsc : LowerSemicontinuousOn w Ω := hv_lsc.add continuousOn_const.lowerSemicontinuousOn
  have hw_blow : TendsToInfinityOnBoundary Ω w := by
    rw [tendsToInfinityOnBoundary_iff]
    intro M
    obtain ⟨r, hr, hvr⟩ := (tendsToInfinityOnBoundary_iff.mp hv_blow) (M - C)
    exact ⟨r, hr, fun x hx hxd ↦ by dsimp only [w]; linarith [hvr x hx hxd]⟩
  have hw_sup : Viscosity.IsSupersolutionOn Ω (eigOp iN p (α + 1) (fun x ↦ g x + Mneg)) w := by
    rw [Viscosity.isSupersolutionOn_iff]
    intro x hx φ hφ ht
    have hψ_c2 : ContDiffAt ℝ 2 (fun y ↦ φ y - C) x := hφ.sub contDiffAt_const
    have hψ_touch : TauCeti.PDE.TouchesFromBelowOn Ω v (fun y ↦ φ y - C) x := by
      rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht ⊢
      refine ⟨ht.1, by dsimp only [w] at ht; linarith [ht.2.1], ?_⟩
      filter_upwards [ht.2.2] with y hy
      dsimp only [w] at hy
      linarith
    have hres := (Viscosity.isSupersolutionOn_iff.mp hv_sup) x hx (fun y ↦ φ y - C) hψ_c2 hψ_touch
    have hgrad_fun : ∇ (fun y ↦ φ y - C) = ∇ φ := by
      funext y; simp [gradient, fderiv_sub_const]
    have hgrad_eq : ∇ (fun y ↦ φ y - C) x = ∇ φ x := congrFun hgrad_fun x
    have hhess_eq : TauCeti.hessianOperator (fun y ↦ φ y - C) x = TauCeti.hessianOperator φ x := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_fun]
    rw [eigOp_apply, hgrad_eq, hhess_eq] at hres
    rw [eigOp_apply]
    have hwm : Mneg ≤ w x := hw_ge_Mneg x hx
    have hαC : 0 ≤ α * C := mul_nonneg hα hC_nn
    dsimp only [w] at hwm ⊢
    linarith
  have hg_shift_lim :
      Tendsto (fun x ↦ (g x + Mneg) * d x ^ (p / (p - 1))) (boundaryFilter Ω) (𝓝 L) := by
    have h0 : Tendsto (fun x ↦ Mneg * d x ^ (p / (p - 1))) (boundaryFilter Ω) (𝓝 0) := by
      simpa using (tendsto_infDist_rpow_boundaryFilter hΩ hp_exp).const_mul Mneg
    have hadd := hg_lim.add h0
    rw [add_zero] at hadd
    exact hadd.congr fun x ↦ by ring
  -- Step 2: Choose subcritical rate `a = C_L - ε₁ ∈ (t_min, C_L)` and small collar width `δ_ε`.
  intro ε hε
  have htmin_lt : blowUpRateMinArg p < blowUpRateConst p L :=
    blowUpRateMinArg_lt_blowUpRateConst hp1 hp2 hL
  set ε₁ : ℝ := min (ε / 2) ((blowUpRateConst p L - blowUpRateMinArg p) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (by linarith)
  have hε₁_le : ε₁ ≤ ε / 2 := min_le_left _ _
  set a : ℝ := blowUpRateConst p L - ε₁
  have ha_gt_min : blowUpRateMinArg p < a := by
    have : ε₁ ≤ (blowUpRateConst p L - blowUpRateMinArg p) / 2 := min_le_right _ _
    dsimp only [a]; linarith
  have ha_lt_C : a < blowUpRateConst p L := by dsimp only [a]; linarith
  have ha_pos : 0 < a := lt_trans (blowUpRateMinArg_pos hp1 hp2) ha_gt_min
  have hrate_lt : blowUpRateFn p a < L := by
    rw [← blowUpRateFn_blowUpRateConst hp1 hp2 hL]
    exact blowUpRateFn_strictMonoOn hp1 hp2 (le_of_lt ha_gt_min) (le_of_lt htmin_lt) ha_lt_C
  set η₀ : ℝ := L - blowUpRateFn p a
  have hη₀_pos : 0 < η₀ := sub_pos.mpr hrate_lt
  obtain ⟨δ_c, hδc_pos, K, hK_pos, hC2, hgrad, hnull, hhess⟩ :=
    exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain hΩ
  have hg_ev : ∀ᶠ x in boundaryFilter Ω,
      L - η₀ / 2 < (g x + Mneg) * d x ^ (p / (p - 1)) :=
    hg_shift_lim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ_g, hδg_pos, hδg⟩ :=
    (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mp hg_ev
  set δ_ε : ℝ :=
    min (min (δ_c / 2) (δ_g / 2))
      (min (min (1 / (4 * K)) (1 / 4)) (η₀ / (8 * (α + 1) * a)))
  have hα1_pos : 0 < α + 1 := by linarith
  have hδε_pos : 0 < δ_ε :=
    lt_min (lt_min (half_pos hδc_pos) (half_pos hδg_pos))
      (lt_min (lt_min (by positivity) (by norm_num)) (by positivity))
  have hδε_lt_c : δ_ε < δ_c :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδc_pos)
  have hδε_lt_g : δ_ε < δ_g :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδg_pos)
  have h2δε_K : (2 * δ_ε) * K ≤ 1 := by
    have h1 : δ_ε ≤ 1 / (4 * K) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : (2 * δ_ε) * K ≤ 2 * (1 / (4 * K)) * K := by nlinarith
    have h3 : 2 * (1 / (4 * K)) * K = 1 / 2 := by field_simp [hK_pos.ne']; norm_num
    linarith
  have h2δε_lt_one : 2 * δ_ε < 1 := by
    have h1 : δ_ε ≤ 1 / 4 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have h2δε_damp : (α + 1) * a * (2 * δ_ε) < η₀ / 2 := by
    have h1 : δ_ε ≤ η₀ / (8 * (α + 1) * a) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (α + 1) * a * (2 * δ_ε) ≤ (α + 1) * a * (2 * (η₀ / (8 * (α + 1) * a))) := by
      gcongr
    have h3 : (α + 1) * a * (2 * (η₀ / (8 * (α + 1) * a))) = η₀ / 4 := by
      field_simp [hα1_pos.ne', ha_pos.ne']
      ring
    linarith
  -- Step 3: For every `x₀ ∈ Ω` with `d x₀ < δ_ε`, compare `w` against strict classical
  -- subsolutions `φ_δ` on `{η < d < δ_ε}` and send `δ → 0⁺`.
  have hpt : ∀ x₀ ∈ Ω, d x₀ < δ_ε →
      a * (baseProfile p (d x₀) - baseProfile p δ_ε) ≤ w x₀ := by
    intro x₀ hx₀ hx₀_lt
    have hdx₀_pos : 0 < d x₀ :=
      infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hx₀
    have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < δ_ε →
        barrierProfile p a δ (-a * baseProfile p (δ_ε + δ)) (d x₀) ≤ w x₀ := by
      intro δ hδ_pos hδ_lt
      set c_δ : ℝ := -a * baseProfile p (δ_ε + δ)
      set ψ_δ : ℝ → ℝ := barrierProfile p a δ c_δ
      set φ_δ : EuclideanSpace ℝ (Fin N) → ℝ := ψ_δ ∘ d
      set B_δ : ℝ := a * baseProfile p δ
      obtain ⟨δ_w, hδw_pos, hδw⟩ := (tendsToInfinityOnBoundary_iff.mp hw_blow) B_δ
      set η : ℝ := min (δ_w / 2) (d x₀ / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδw_pos) (half_pos hdx₀_pos)
      have hη_lt_w : η < δ_w := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδw_pos)
      have hη_lt_x₀ : η < d x₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hdx₀_pos)
      set U : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | η < d x ∧ d x < δ_ε}
      obtain ⟨hU_open, hcl_comp, hcl_mem, hfr_mem⟩ := open_annulus_props hΩ (b := δ_ε) hη_pos
      have hcl_sub_Ω : closure U ⊆ Ω := fun x hx ↦ (hcl_mem x hx).1
      have hφ_cont : ContinuousOn φ_δ (closure U) := by
        have hbase : ContinuousOn (fun x ↦ baseProfile p (d x + δ)) (closure U) :=
          (baseProfile_continuousOn hp2).comp
            ((continuous_infDist_frontier Ω).add continuous_const).continuousOn
            fun x hx ↦ by
              have := (hcl_mem x hx).2.1
              change 0 < d x + δ
              linarith
        exact (continuousOn_const.mul hbase).add continuousOn_const
      have hφ_c2 : ContDiffOn ℝ 2 φ_δ U := by
        intro x hx
        have hx_col : x ∈ boundaryCollar Ω δ_c :=
          mem_boundaryCollar_iff.mpr ⟨hx.1, hx.2.2.trans hδε_lt_c⟩
        have hd_c2 : ContDiffAt ℝ 2 d x :=
          hC2.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen δ_c).mem_nhds hx_col)
        have hψ_c2 : ContDiffAt ℝ 2 ψ_δ (d x) :=
          barrierProfile_contDiffAt hp2 (by linarith [hx.2.1])
        exact (contDiffAt_comp_infDist hd_c2 hψ_c2).contDiffWithinAt
      have hφ_strict : ∀ x ∈ U,
          eigOp iN p (α + 1) (fun y ↦ g y + Mneg) x (φ_δ x) (∇ φ_δ x)
            (TauCeti.hessianOperator φ_δ x) < 0 := by
        intro x hx
        have hx_col : x ∈ boundaryCollar Ω δ_c :=
          mem_boundaryCollar_iff.mpr ⟨hx.1, hx.2.2.trans hδε_lt_c⟩
        have hd_c2 : ContDiffAt ℝ 2 d x :=
          hC2.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen δ_c).mem_nhds hx_col)
        have hdx_pos : 0 < d x :=
          infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hx.1
        set t : ℝ := d x + δ
        have ht_pos : 0 < t := by linarith
        have ht_lt_2δε : t < 2 * δ_ε := by linarith [hx.2.2]
        have ht_lt_1 : t < 1 := ht_lt_2δε.trans h2δε_lt_one
        have htK : t * K ≤ 1 :=
          (mul_le_mul_of_nonneg_right ht_lt_2δε.le hK_pos.le).trans h2δε_K
        have hprin := barrierProfile_principal_eq hN (c := c_δ) hp1 hp2 ha_pos hK_pos hd_c2
          (hgrad x hx_col) (hnull x hx_col) (hhess x hx_col) ht_pos htK
        have hδεδ_pos : 0 < δ_ε + δ := by linarith
        have hδεδ_lt1 : δ_ε + δ < 1 := by linarith
        have hbp_δεδ : 0 < baseProfile p (δ_ε + δ) :=
          baseProfile_pos hp1 hp2 hδεδ_pos hδεδ_lt1
        have hφ_le : φ_δ x ≤ a * baseProfile p t := by
          change a * baseProfile p t + (-a * baseProfile p (δ_ε + δ)) ≤ a * baseProfile p t
          nlinarith
        have ht_pow_pos : 0 < t ^ (p / (p - 1)) := Real.rpow_pos_of_pos ht_pos _
        have hdamp : (α + 1) * φ_δ x * t ^ (p / (p - 1)) < η₀ / 2 := by
          have h1 : (α + 1) * φ_δ x * t ^ (p / (p - 1)) ≤
              (α + 1) * (a * baseProfile p t) * t ^ (p / (p - 1)) := by
            gcongr
          have h2 : baseProfile p t * t ^ (p / (p - 1)) ≤ t :=
            baseProfile_mul_rpow_le hp1 hp2 ht_pos ht_lt_1.le
          have h3 : (α + 1) * (a * baseProfile p t) * t ^ (p / (p - 1)) ≤
              (α + 1) * a * t := by
            calc (α + 1) * (a * baseProfile p t) * t ^ (p / (p - 1))
                = (α + 1) * a * (baseProfile p t * t ^ (p / (p - 1))) := by ring
              _ ≤ (α + 1) * a * t := mul_le_mul_of_nonneg_left h2 (by positivity)
          have h4 : (α + 1) * a * t < (α + 1) * a * (2 * δ_ε) :=
            mul_lt_mul_of_pos_left ht_lt_2δε (by positivity)
          linarith
        have hnum_lt : blowUpRateFn p a + (α + 1) * φ_δ x * t ^ (p / (p - 1)) <
            (g x + Mneg) * d x ^ (p / (p - 1)) := by
          have hg_gt := hδg x hx.1 (hx.2.2.trans hδε_lt_g)
          dsimp only [η₀] at hdamp hg_gt
          linarith
        have hpow_le : d x ^ (p / (p - 1)) ≤ t ^ (p / (p - 1)) :=
          Real.rpow_le_rpow hdx_pos.le (by linarith) hp_exp.le
        have hmul_lt : blowUpRateFn p a + (α + 1) * φ_δ x * t ^ (p / (p - 1)) <
            (g x + Mneg) * t ^ (p / (p - 1)) :=
          hnum_lt.trans_le (mul_le_mul_of_nonneg_left hpow_le (hg_shift_nn x hx.1))
        have hdiv_lt :
            blowUpRateFn p a / t ^ (p / (p - 1)) + (α + 1) * φ_δ x < g x + Mneg := by
          have h1 := (div_lt_iff₀ ht_pow_pos).mpr hmul_lt
          rw [add_div, mul_div_cancel_right₀ _ ht_pow_pos.ne'] at h1
          exact h1
        rw [eigOp_apply]
        change -eigVal iN (TauCeti.hessianOperator (ψ_δ ∘ d) x) +
          ‖∇ (ψ_δ ∘ d) x‖ ^ p + (α + 1) * φ_δ x - (g x + Mneg) < 0
        rw [hprin]
        linarith
      have hbdry : ∀ y ∈ frontier U, φ_δ y ≤ w y := by
        intro y hy
        obtain ⟨hyΩ, hyd | hyd⟩ := hfr_mem y hy
        · have hy_ge : B_δ ≤ w y := hδw y hyΩ (by linarith)
          have hdy_pos : 0 < d y :=
            infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hyΩ
          have hanti : baseProfile p (d y + δ) ≤ baseProfile p δ :=
            baseProfile_anti hp1 hp2 hδ_pos (by linarith)
          have hbp_δεδ : 0 < baseProfile p (δ_ε + δ) :=
            baseProfile_pos hp1 hp2 (by linarith) (by linarith)
          have hφ_le_B : φ_δ y ≤ B_δ := by
            change a * baseProfile p (d y + δ) + (-a * baseProfile p (δ_ε + δ)) ≤
              a * baseProfile p δ
            nlinarith
          exact hφ_le_B.trans hy_ge
        · have hφ_zero : φ_δ y = 0 := by
            dsimp only [φ_δ, Function.comp_apply, ψ_δ, barrierProfile, c_δ, d]
            rw [hyd]
            ring
          rw [hφ_zero]
          exact hMneg_nn.trans (hw_ge_Mneg y hyΩ)
      have hcomp := Viscosity.ge_of_strict_classical_subsolution hU_open hcl_comp
        (F := eigOp iN p (α + 1) (fun y ↦ g y + Mneg))
        (fun _ _ r₁ r₂ _ _ hle ↦ by simp only [eigOp_apply]; nlinarith)
        (hw_lsc.mono hcl_sub_Ω) hφ_cont hφ_c2
        (hw_sup.mono hU_open fun _ hx ↦ hx.1) hφ_strict hbdry
      exact hcomp x₀ (subset_closure ⟨hx₀, hη_lt_x₀, hx₀_lt⟩)
    -- Send `δ → 0⁺` by continuity in `δ` at `0`.
    have hlim : Tendsto
        (fun δ : ℝ ↦ barrierProfile p a δ (-a * baseProfile p (δ_ε + δ)) (d x₀))
        (𝓝[>] 0) (𝓝 (a * (baseProfile p (d x₀) - baseProfile p δ_ε))) := by
      have h1 : ContinuousAt (fun δ : ℝ ↦ baseProfile p (d x₀ + δ)) 0 := by
        have hbp : ContinuousAt (baseProfile p) (d x₀ + (0 : ℝ)) :=
          (baseProfile_continuousOn hp2).continuousAt (Ioi_mem_nhds (by simpa using hdx₀_pos))
        exact ContinuousAt.comp (g := baseProfile p) (f := fun δ : ℝ ↦ d x₀ + δ) hbp
          (continuousAt_const.add continuousAt_id)
      have h2 : ContinuousAt (fun δ : ℝ ↦ baseProfile p (δ_ε + δ)) 0 := by
        have hbp : ContinuousAt (baseProfile p) (δ_ε + (0 : ℝ)) :=
          (baseProfile_continuousOn hp2).continuousAt (Ioi_mem_nhds (by simpa using hδε_pos))
        exact ContinuousAt.comp (g := baseProfile p) (f := fun δ : ℝ ↦ δ_ε + δ) hbp
          (continuousAt_const.add continuousAt_id)
      have h3 : ContinuousAt
          (fun δ : ℝ ↦ a * baseProfile p (d x₀ + δ) + (-a * baseProfile p (δ_ε + δ))) 0 :=
        (continuousAt_const.mul h1).add (continuousAt_const.mul h2)
      have hval : a * baseProfile p (d x₀ + 0) + (-a * baseProfile p (δ_ε + 0)) =
          a * (baseProfile p (d x₀) - baseProfile p δ_ε) := by
        simp; ring
      have ht := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at ht
    have hev_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        barrierProfile p a δ (-a * baseProfile p (δ_ε + δ)) (d x₀) ≤ w x₀ := by
      filter_upwards [Ioo_mem_nhdsGT hδε_pos] with δ hδ
      exact hδ_bound δ hδ.1 hδ.2
    exact le_of_tendsto hlim hev_le
  -- Step 4: Multiply by `blowUpWeight p (d x)` and absorb `(a * baseProfile p δ_ε + C) * weight`.
  set B : ℝ := a * baseProfile p δ_ε + C
  have hB_ev : ∀ᶠ x in boundaryFilter Ω, B * blowUpWeight p (d x) ≤ ε / 2 := by
    have hlim : Tendsto (fun x ↦ B * blowUpWeight p (d x)) (boundaryFilter Ω) (𝓝 0) := by
      simpa using (tendsto_blowUpWeight_boundaryFilter (Ω := Ω) hp1 hp2).const_mul B
    exact hlim.eventually (Iic_mem_nhds (half_pos hε))
  have hcol_ev : ∀ᶠ x in boundaryFilter Ω, x ∈ Ω ∧ d x < δ_ε :=
    (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mpr
      ⟨δ_ε, hδε_pos, fun x hx hxd ↦ ⟨hx, hxd⟩⟩
  filter_upwards [hcol_ev, hB_ev] with x ⟨hxΩ, hxd⟩ hBx
  have hdx_pos : 0 < d x :=
    infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hxΩ
  have hdx_lt1 : d x < 1 := by linarith
  have hw_pos : 0 < blowUpWeight p (d x) := blowUpWeight_pos hp1 hp2 hdx_pos hdx_lt1
  have hv_ge : a * baseProfile p (d x) - B ≤ v x := by
    have h1 := hpt x hxΩ hxd
    dsimp only [w, B] at h1 ⊢
    linarith
  have hmul : (a * baseProfile p (d x) - B) * blowUpWeight p (d x) ≤ v x * blowUpWeight p (d x) :=
    mul_le_mul_of_nonneg_right hv_ge hw_pos.le
  rw [sub_mul, mul_assoc, baseProfile_mul_weight hp1 hp2 hdx_pos hdx_lt1, mul_one] at hmul
  dsimp only [a, d] at hmul hBx ⊢
  linarith

/-- Explicit $p \in (1, 2)$ specialization of `blowUp_supersolution_lower_bound_damped`. -/
theorem blowUp_supersolution_lower_bound_damped_lt_two {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hv_lsc : LowerSemicontinuousOn v Ω)
    (hv_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) v)
    (hv_blow : TendsToInfinityOnBoundary Ω v) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      blowUpRateConst p L - ε ≤ v x * (Metric.infDist x (frontier Ω)) ^ blowUpExp p := by
  intro ε hε
  filter_upwards [blowUp_supersolution_lower_bound_damped hN hΩ hp1 hp2.le hα hL hg_bdd hg_lim
    hv_lsc hv_sup hv_blow ε hε] with x hx
  simpa [blowUpWeight_of_lt_two hp2] using hx

/-- Explicit $p = 2$ specialization of `blowUp_supersolution_lower_bound_damped`. -/
theorem blowUp_supersolution_lower_bound_damped_eq_two {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (2 : ℝ))
      (boundaryFilter Ω) (𝓝 L))
    (hv_lsc : LowerSemicontinuousOn v Ω)
    (hv_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ 2 α g) v)
    (hv_blow : TendsToInfinityOnBoundary Ω v) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      blowUpRateConst 2 L - ε ≤ v x / (-Real.log (Metric.infDist x (frontier Ω))) := by
  intro ε hε
  have hg_lim' : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ ((2 : ℝ) / (2 - 1)))
      (boundaryFilter Ω) (𝓝 L) := by
    simpa [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using hg_lim
  filter_upwards [blowUp_supersolution_lower_bound_damped hN hΩ (by norm_num) le_rfl hα hL hg_bdd
    hg_lim' hv_lsc hv_sup hv_blow ε hε] with x hx
  simpa [blowUpWeight_two, div_eq_mul_inv] using hx

/-- `EReal` `liminf` form of Proposition 5.8 (lower bound, damped $\alpha \ge 0$). -/
theorem blowUp_supersolution_liminf_ereal_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hv_lsc : LowerSemicontinuousOn v Ω)
    (hv_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g) v)
    (hv_blow : TendsToInfinityOnBoundary Ω v) :
    (blowUpRateConst p L : EReal) ≤
      Filter.liminf
        (fun x ↦ ((v x * blowUpWeight p (Metric.infDist x (frontier Ω)) : ℝ) : EReal))
        (boundaryFilter Ω) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
  have hε : 0 < blowUpRateConst p L - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr2)
  have hev := blowUp_supersolution_lower_bound_damped hN hΩ hp1 hp2 hα hL hg_bdd hg_lim hv_lsc
    hv_sup hv_blow (blowUpRateConst p L - r) hε
  have hge : (r : EReal) ≤ Filter.liminf
      (fun x ↦ ((v x * blowUpWeight p (Metric.infDist x (frontier Ω)) : ℝ) : EReal))
      (boundaryFilter Ω) := by
    refine Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ ?_
    filter_upwards [hev] with x hx
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact not_le_of_gt hr1 hge

/-- **Proposition 5.8 (lower bound, undamped $\alpha = 0$)**: specialization of
`blowUp_supersolution_lower_bound_damped` to $\alpha = 0$. -/
theorem blowUp_supersolution_lower_bound {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 ≤ L)
    {g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hv_lsc : LowerSemicontinuousOn v Ω)
    (hv_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 g) v)
    (hv_blow : TendsToInfinityOnBoundary Ω v) :
    ∀ ε > 0, ∀ᶠ x in boundaryFilter Ω,
      blowUpRateConst p L - ε ≤ v x * blowUpWeight p (Metric.infDist x (frontier Ω)) :=
  blowUp_supersolution_lower_bound_damped hN hΩ hp1 hp2 le_rfl hL hg_bdd hg_lim hv_lsc hv_sup
    hv_blow

end LowerBound

/-! ### Section 5: Exact Blow-Up Limit and Ratio Corollaries -/

section LimitAndRatio

/-- **Exact boundary blow-up limit (damped $\alpha \ge 0$)**: any continuous blow-up solution
$u$ of $-\lambda_N(D^2 u) + |Du|^p + \alpha u = g(x)$ ($p \in (1, 2]$, $\alpha \ge 0$) with
$g$ bounded below and $g(x) \, d(x)^{p/(p-1)} \to L \ge 0$ satisfies
$\lim_{d(x) \to 0^+} u(x) \, w_p(d(x)) = C_L$. -/
theorem blowUp_solution_tendsto_rateConst_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α g u) :
    Tendsto (fun x ↦ u x * blowUpWeight p (Metric.infDist x (frontier Ω)))
      (boundaryFilter Ω) (𝓝 (blowUpRateConst p L)) := by
  obtain ⟨hu_cont, hu_sol, hu_blow⟩ := isBlowUpSolution_iff.mp hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup := blowUp_subsolution_upper_bound_damped hN hΩ hp1 hp2 hα hL hg_lim
    hu_cont.upperSemicontinuousOn hu_sol.1 (ε / 2) (half_pos hε)
  have hlo := blowUp_supersolution_lower_bound_damped hN hΩ hp1 hp2 hα hL hg_bdd hg_lim
    hu_cont.lowerSemicontinuousOn hu_sol.2 hu_blow (ε / 2) (half_pos hε)
  filter_upwards [hup, hlo] with x hxu hxl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Exact boundary blow-up limit (undamped $\alpha = 0$)**: specialization of
`blowUp_solution_tendsto_rateConst_damped` to $\alpha = 0$. -/
theorem blowUp_solution_tendsto_rateConst {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 ≤ L)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_bdd : BddBelow (g '' Ω))
    (hg_lim : Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 g u) :
    Tendsto (fun x ↦ u x * blowUpWeight p (Metric.infDist x (frontier Ω)))
      (boundaryFilter Ω) (𝓝 (blowUpRateConst p L)) :=
  blowUp_solution_tendsto_rateConst_damped hN hΩ hp1 hp2 le_rfl hL hg_bdd hg_lim hu

/-- **Asymptotic ratio limit for two explosive solutions**: if $u_1, u_2$ are continuous blow-up
solutions for nonnegative dampings $\alpha_1, \alpha_2 \ge 0$ and forcing terms $g_1, g_2$
bounded below on $\Omega$ with the same boundary limit $L \ge 0$, then
$\lim_{d(x) \to 0^+} u_1(x) / u_2(x) = 1$. -/
theorem blowUp_solutions_tendsto_ratio_one {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α₁ α₂ L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hL : 0 ≤ L)
    {g₁ g₂ u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg₁_bdd : BddBelow (g₁ '' Ω)) (hg₂_bdd : BddBelow (g₂ '' Ω))
    (hg₁_lim : Tendsto (fun x ↦ g₁ x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hg₂_lim : Tendsto (fun x ↦ g₂ x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu₁ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α₁ g₁ u₁)
    (hu₂ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α₂ g₂ u₂) :
    Tendsto (fun x ↦ u₁ x / u₂ x) (boundaryFilter Ω) (𝓝 1) := by
  have h1 := blowUp_solution_tendsto_rateConst_damped hN hΩ hp1 hp2 hα₁ hL hg₁_bdd hg₁_lim hu₁
  have h2 := blowUp_solution_tendsto_rateConst_damped hN hΩ hp1 hp2 hα₂ hL hg₂_bdd hg₂_lim hu₂
  have hC_pos : 0 < blowUpRateConst p L := blowUpRateConst_pos hp1 hp2 hL
  have hdiv : Tendsto
      (fun x ↦ (u₁ x * blowUpWeight p (Metric.infDist x (frontier Ω))) /
        (u₂ x * blowUpWeight p (Metric.infDist x (frontier Ω))))
      (boundaryFilter Ω) (𝓝 1) := by
    have ht := h1.div h2 hC_pos.ne'
    rw [div_self hC_pos.ne'] at ht
    exact ht
  refine hdiv.congr' ?_
  have hd1 : ∀ᶠ x in boundaryFilter Ω, x ∈ Ω ∧ Metric.infDist x (frontier Ω) < 1 :=
    (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mpr
      ⟨1, zero_lt_one, fun x hx hxd ↦ ⟨hx, hxd⟩⟩
  filter_upwards [hd1] with x ⟨hxΩ, hxd⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdx_pos : 0 < Metric.infDist x (frontier Ω) :=
    infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hxΩ
  have hw_ne : blowUpWeight p (Metric.infDist x (frontier Ω)) ≠ 0 :=
    (blowUpWeight_pos hp1 hp2 hdx_pos hxd).ne'
  exact mul_div_mul_right (u₁ x) (u₂ x) hw_ne

/-- **Asymptotic ratio limit for bounded forcing terms**: specialization of
`blowUp_solutions_tendsto_ratio_one` to bounded $g_1, g_2$ on $\Omega$ (with automatic $L = 0$). -/
theorem blowUp_solutions_tendsto_ratio_one_of_bounded {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {p α₁ α₂ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {g₁ g₂ u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg₁_bdd : Bornology.IsBounded (g₁ '' Ω)) (hg₂_bdd : Bornology.IsBounded (g₂ '' Ω))
    (hu₁ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α₁ g₁ u₁)
    (hu₂ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p α₂ g₂ u₂) :
    Tendsto (fun x ↦ u₁ x / u₂ x) (boundaryFilter Ω) (𝓝 1) := by
  have hp_exp : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hlim_zero : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ}, Bornology.IsBounded (g '' Ω) →
      BddBelow (g '' Ω) ∧
        Tendsto (fun x ↦ g x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
          (boundaryFilter Ω) (𝓝 0) := by
    intro g hgb
    obtain ⟨C, hC⟩ := hgb.subset_closedBall 0
    have hC_nn : 0 ≤ max C 0 := le_max_right _ _
    have hbound : ∀ x ∈ Ω, |g x| ≤ max C 0 := fun x hx ↦ by
      have hmem := hC (mem_image_of_mem g hx)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left _ _)
    refine ⟨⟨-max C 0, ?_⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      linarith [(abs_le.mp (hbound x hx)).1]
    · have hzero : Tendsto (fun x ↦ max C 0 * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
          (boundaryFilter Ω) (𝓝 0) := by
        simpa using (tendsto_infDist_rpow_boundaryFilter hΩ hp_exp).const_mul (max C 0)
      refine squeeze_zero_norm' ?_ hzero
      have hΩ_ev : ∀ᶠ x in boundaryFilter Ω, x ∈ Ω :=
        (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mpr
          ⟨1, zero_lt_one, fun _ hx _ ↦ hx⟩
      filter_upwards [hΩ_ev] with x hx
      have hpow_nn : 0 ≤ (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)) :=
        Real.rpow_nonneg Metric.infDist_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
      exact mul_le_mul_of_nonneg_right (hbound x hx) hpow_nn
  obtain ⟨h1_bdd, h1_lim⟩ := hlim_zero hg₁_bdd
  obtain ⟨h2_bdd, h2_lim⟩ := hlim_zero hg₂_bdd
  exact blowUp_solutions_tendsto_ratio_one hN hΩ hp1 hp2 hα₁ hα₂ le_rfl h1_bdd h2_bdd h1_lim
    h2_lim hu₁ hu₂

end LimitAndRatio

end Papers.arxiv_2608_02198
