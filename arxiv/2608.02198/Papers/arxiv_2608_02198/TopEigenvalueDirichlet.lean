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

public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.RadialTopExistence
public import Papers.arxiv_2608_02198.Regularity
public import Papers.arxiv_2608_02198.TopEigenvalueRadial

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Top-Eigenvalue Dirichlet Problems and Uniform Equicontinuity (`arXiv:2608.02198`)

Formalization of the Dirichlet problem existence, uniqueness, equicontinuity, and uniform
convexity results in Section 5 of Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii,
*Balance between degenerate elliptic operators and coercive Hamiltonians* (`arXiv:2608.02198`),
under standard Lean axioms.

## Main declarations

* `existsUnique_dirichlet_lambdaN_damped`, `existsUnique_dirichlet_lambdaN_damped_const_bdry`:
  existence and uniqueness for the damped Dirichlet problem ($p \in (1, 2]$, $\gamma > 0$) with
  zero or constant boundary data.
* `exists_subseq_tendsto_dirichlet_of_barriers`: equicontinuity, Arzelà–Ascoli compactness, and
  viscosity stability for $\gamma_n \to 0^+$ under uniform continuous Dirichlet barriers (all
  $p > 1$).
* `topBallThreshold`, `subTopBallThreshold_lt_topBallThreshold`,
  `existsUnique_dirichlet_lambdaN_uniformConvex`, `exists_dirichlet_lambdaN_zero_uniformConvex`:
  uniformly convex Dirichlet existence and uniqueness for all $p > 1$ with $\gamma > 0$ and
  $\gamma = 0$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 5.2 (equicontinuity argument): `exists_subseq_tendsto_dirichlet_of_barriers`.
* Section 5.3:
  `existsUnique_dirichlet_lambdaN_damped`, `existsUnique_dirichlet_lambdaN_damped_const_bdry`,
  `topBallThreshold`, `subTopBallThreshold_lt_topBallThreshold`,
  `existsUnique_dirichlet_lambdaN_uniformConvex`, `exists_dirichlet_lambdaN_zero_uniformConvex`.

## Formalization Notes

In the sketch proof of Proposition 5.12, the displayed formula for the pasted
subsolution writes $\max\{-\underline u, -M\}$ instead of $\max\{\underline u, -M\}$; the
formalization uses the intended $\max\{\underline u, -M\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction Gradient InnerProductSpace NNReal

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 3: Proposition 5.12 — Damped Dirichlet Existence and Uniqueness -/

section DampedDirichlet

private lemma frontier_subset_closure_boundaryCollar {N : ℕ} {Ω : Set (Euc N)} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) : frontier Ω ⊆ closure (EllipticPDE.boundaryCollar Ω ε₀) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨y, hyΩ, hyr⟩ := Metric.mem_closure_iff.mp hx.1 (min r ε₀) (lt_min hr hε₀)
  refine ⟨y, EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hyΩ, ?_⟩, hyr.trans_le (min_le_left r ε₀)⟩
  calc Metric.infDist y (frontier Ω) ≤ dist y x := Metric.infDist_le_dist_of_mem hx
    _ = dist x y := dist_comm y x
    _ < ε₀ := hyr.trans_le (min_le_right r ε₀)

private lemma mem_closure_boundaryCollar_of_infDist_lt {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x : Euc N} (hx : x ∈ closure Ω)
    (hd : Metric.infDist x (frontier Ω) < ε₀) :
    x ∈ closure (EllipticPDE.boundaryCollar Ω ε₀) := by
  by_cases hxΩ : x ∈ Ω
  · exact subset_closure (EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hxΩ, hd⟩)
  · exact frontier_subset_closure_boundaryCollar hε₀ ⟨hx, by rwa [hΩ.interior_eq]⟩

private lemma continuousOn_paste_max {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) {ε₀ M : ℝ}
    (hε₀ : 0 < ε₀) {u_lo : Euc N → ℝ}
    (hu_cont : ContinuousOn u_lo (closure (EllipticPDE.boundaryCollar Ω ε₀)))
    (hu_inner : ∀ x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω, u_lo x ≤ -M) :
    ContinuousOn
      (fun x : Euc N ↦ if Metric.infDist x (frontier Ω) < ε₀ then max (u_lo x) (-M) else -M)
      (closure Ω) := by
  let d : Euc N → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  let U : Euc N → ℝ := fun x ↦ if d x < ε₀ then max (u_lo x) (-M) else -M
  intro x hx
  change ContinuousWithinAt U (closure Ω) x
  rcases lt_trichotomy (d x) ε₀ with hlt | heq | hgt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hdu⟩ := Metric.continuousWithinAt_iff.mp
      ((hu_cont x (mem_closure_boundaryCollar_of_infDist_lt hΩ hε₀ hx hlt)).max
        continuousWithinAt_const) ε hε
    obtain ⟨δ₂, hδ₂, hdd⟩ := Metric.continuousAt_iff.mp
      (EllipticPDE.continuous_infDist_frontier Ω).continuousAt (ε₀ - d x) (sub_pos.mpr hlt)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
    have hdy : d y < ε₀ := by
      have h1 := hdd (hdist.trans_le (min_le_right δ₁ δ₂))
      rw [Real.dist_eq, abs_lt] at h1; dsimp [d] at *; linarith
    have hycl := mem_closure_boundaryCollar_of_infDist_lt hΩ hε₀ hy hdy
    simp only [U, hlt, hdy, ↓reduceIte]
    exact hdu hycl (hdist.trans_le (min_le_left δ₁ δ₂))
  · by_cases hxcl : x ∈ closure (EllipticPDE.boundaryCollar Ω ε₀)
    · have hxΩ : x ∈ Ω := by
        by_contra hnot
        have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
        linarith [EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hfr]
      have hxfr : x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω :=
        ⟨⟨hxcl, by
          rw [(EllipticPDE.isOpen_boundaryCollar hΩ ε₀).interior_eq,
            EllipticPDE.mem_boundaryCollar_iff]
          intro h; linarith [h.2]⟩, hxΩ⟩
      have hux_le : u_lo x ≤ -M := hu_inner x hxfr
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ_u⟩ := Metric.continuousWithinAt_iff.mp (hu_cont x hxcl) ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      have hUx : U x = -M := by simp [U, heq]
      rw [hUx, Real.dist_eq]
      by_cases hdy : d y < ε₀
      · have hycl := mem_closure_boundaryCollar_of_infDist_lt hΩ hε₀ hy hdy
        have hdu := hδ_u hycl hdist
        rw [Real.dist_eq, abs_lt] at hdu
        simp only [U, hdy, ↓reduceIte]
        rw [abs_lt]
        have hmax_lt : max (u_lo y) (-M) < -M + ε := max_lt (by linarith) (by linarith)
        exact ⟨by linarith [le_max_right (u_lo y) (-M)], by linarith⟩
      · simp [U, hdy, hε]
    · have hopen : IsOpen (closure (EllipticPDE.boundaryCollar Ω ε₀))ᶜ :=
        isClosed_closure.isOpen_compl
      refine (continuousWithinAt_const (b := -M)).congr_of_eventuallyEq ?_ (by simp [U, heq])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hxcl), self_mem_nhdsWithin] with y hyc hy
      have hnot : ¬ d y < ε₀ := fun hlt ↦
        hyc (mem_closure_boundaryCollar_of_infDist_lt hΩ hε₀ hy hlt)
      simp [U, hnot]
  · have hopen : IsOpen {y : Euc N | ε₀ < d y} :=
      isOpen_lt continuous_const (EllipticPDE.continuous_infDist_frontier Ω)
    refine (continuousWithinAt_const (b := -M)).congr_of_eventuallyEq ?_
      (by simp [U, not_lt.mpr hgt.le])
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hgt)] with y hy
    simp [U, not_lt.mpr hy.le]

private lemma continuousOn_paste_min {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) {ε₀ M : ℝ}
    (hε₀ : 0 < ε₀) {u_hi : Euc N → ℝ}
    (hu_cont : ContinuousOn u_hi (closure (EllipticPDE.boundaryCollar Ω ε₀)))
    (hu_inner : ∀ x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω, M ≤ u_hi x) :
    ContinuousOn
      (fun x : Euc N ↦ if Metric.infDist x (frontier Ω) < ε₀ then min (u_hi x) M else M)
      (closure Ω) := by
  have h := (continuousOn_paste_max hΩ hε₀ hu_cont.neg
    (fun x hx ↦ neg_le_neg (hu_inner x hx))).neg
  refine h.congr fun x _ ↦ ?_
  simp only [Pi.neg_apply]
  split_ifs
  · simp only [max_neg_neg, neg_neg]
  · rw [neg_neg]

private lemma isSubsolutionOn_const_eigOp {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) (i : Fin N)
    {p γ c : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hfc : ∀ x ∈ Ω, γ * c ≤ f x) :
    Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) (fun _ ↦ c) := by
  rw [Viscosity.isSubsolutionOn_iff_classical hΩ contDiffOn_const
    (isDegenerateElliptic_eigOp i p γ f)]
  intro x hx
  have hg : ∇ (fun _ : Euc N ↦ c) x = 0 := by simp [gradient]
  have hh : TauCeti.hessianOperator (fun _ : Euc N ↦ c) x = 0 := by
    rw [← TauCeti.fderiv_gradient]
    have h0 : ∇ (fun _ : Euc N ↦ c) = fun _ ↦ (0 : Euc N) := funext fun _ ↦ by simp [gradient]
    rw [h0]; simp
  rw [eigOp_apply, hg, hh, eigVal_def, Viscosity.orderedEig_zero, norm_zero,
    Real.zero_rpow hp.ne']
  linarith [hfc x hx]

private lemma isSupersolutionOn_const_eigOp {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) (i : Fin N)
    {p γ c : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hfc : ∀ x ∈ Ω, f x ≤ γ * c) :
    Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) (fun _ ↦ c) := by
  rw [Viscosity.isSupersolutionOn_iff_classical hΩ contDiffOn_const
    (isDegenerateElliptic_eigOp i p γ f)]
  intro x hx
  have hg : ∇ (fun _ : Euc N ↦ c) x = 0 := by simp [gradient]
  have hh : TauCeti.hessianOperator (fun _ : Euc N ↦ c) x = 0 := by
    rw [← TauCeti.fderiv_gradient]
    have h0 : ∇ (fun _ : Euc N ↦ c) = fun _ ↦ (0 : Euc N) := funext fun _ ↦ by simp [gradient]
    rw [h0]; simp
  rw [eigOp_apply, hg, hh, eigVal_def, Viscosity.orderedEig_zero, norm_zero,
    Real.zero_rpow hp.ne']
  linarith [hfc x hx]

/-- **Proposition 5.12** (`DirN`): on a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($N \ge 1$), for $p \in (1, 2]$, $\gamma > 0$, and $f \in C(\Omega) \cap L^\infty(\Omega)$, the
homogeneous Dirichlet problem $-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in $\Omega$, $u = 0$ on
$\partial\Omega$ admits a unique viscosity solution $u \in C(\overline\Omega)$. -/
theorem existsUnique_dirichlet_lambdaN_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p γ : ℝ} (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f v →
        ∀ x ∈ closure Ω, v x = u x := by
  obtain ⟨Bf, hBf⟩ := hf_bdd
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  set M : ℝ := max (max Bf 1) (max Bf 1 / γ)
  have hM_pos : 0 < M := lt_of_lt_of_le (one_pos.trans_le (le_max_right Bf 1)) (le_max_left _ _)
  have hBf_le_M : Bf ≤ M := (le_max_left Bf 1).trans (le_max_left _ _)
  have hBf_le_γM : Bf ≤ γ * M := by
    have h1 : max Bf 1 / γ ≤ M := le_max_right _ _
    have h2 : max Bf 1 ≤ γ * M := by rw [div_le_iff₀ hγ] at h1; linarith
    exact (le_max_left Bf 1).trans h2
  obtain ⟨ε₀, hε₀, u_lo, u_hi, _, hlo_cont, _, hlo_sub, hlo_neg, hlo_in, hlo_fr,
    _, hhi_cont, _, hhi_sup, hhi_pos, hhi_in, hhi_fr⟩ :=
    exists_lambdaN_boundary_barriers hN hΩ hp hM_pos
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  let U_lo : Euc N → ℝ := fun x ↦
    if Metric.infDist x (frontier Ω) < ε₀ then max (u_lo x) (-M) else -M
  let U_hi : Euc N → ℝ := fun x ↦
    if Metric.infDist x (frontier Ω) < ε₀ then min (u_hi x) M else M
  have hUlo_cont : ContinuousOn U_lo (closure Ω) :=
    continuousOn_paste_max hΩ.isOpen hε₀ hlo_cont hlo_in
  have hUhi_cont : ContinuousOn U_hi (closure Ω) :=
    continuousOn_paste_min hΩ.isOpen hε₀ hhi_cont hhi_in
  have hUlo_fr : ∀ x ∈ frontier Ω, U_lo x = 0 := fun x hx ↦ by
    have hd0 : Metric.infDist x (frontier Ω) = 0 :=
      EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hx
    simp [U_lo, hd0, hε₀, hlo_fr x hx, hM_pos.le]
  have hUhi_fr : ∀ x ∈ frontier Ω, U_hi x = 0 := fun x hx ↦ by
    have hd0 : Metric.infDist x (frontier Ω) = 0 :=
      EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hx
    simp [U_hi, hd0, hε₀, hhi_fr x hx, hM_pos.le]
  have hUlo_le : ∀ x ∈ closure Ω, U_lo x ≤ 0 := fun x hx ↦ by
    dsimp [U_lo]; split_ifs with hlt
    · by_cases hxΩ : x ∈ Ω
      · exact max_le (hlo_neg x
          (EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hxΩ, hlt⟩)).le (by linarith)
      · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
        rw [hlo_fr x hfr]; exact max_le le_rfl (by linarith)
    · linarith
  have hUhi_ge : ∀ x ∈ closure Ω, 0 ≤ U_hi x := fun x hx ↦ by
    dsimp [U_hi]; split_ifs with hlt
    · by_cases hxΩ : x ∈ Ω
      · exact le_min (hhi_pos x (EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hxΩ, hlt⟩)).le hM_pos.le
      · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
        rw [hhi_fr x hfr]; exact le_min le_rfl hM_pos.le
    · exact hM_pos.le
  have hUlo_sub : Viscosity.IsSubsolutionOn Ω (eigOp iN p γ f) U_lo := by
    have hconst_sub : Viscosity.IsSubsolutionOn Ω (eigOp iN p γ f) (fun _ ↦ -M) :=
      isSubsolutionOn_const_eigOp hΩ.isOpen iN hp0 fun x hx ↦ by
        have := (abs_le.mp (hBf x hx)).1; linarith
    intro x hx φ hφ ht
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
    by_cases hEq : U_lo x = -M
    · have ht' : TauCeti.PDE.TouchesFromAboveOn Ω (fun _ ↦ -M) φ x :=
        TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, hEq.symm.trans ht.2.1,
          ht.2.2.mono fun y hy ↦ (by
            dsimp [U_lo]; split_ifs <;> [exact le_max_right _ _; exact le_rfl] : -M ≤ U_lo y).trans
            hy⟩
      have hres := hconst_sub x hx φ hφ ht'
      rwa [hEq]
    · have hlt : Metric.infDist x (frontier Ω) < ε₀ := by
        by_contra hnot; exact hEq (by simp [U_lo, hnot])
      have hxcol : x ∈ EllipticPDE.boundaryCollar Ω ε₀ :=
        EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hx, hlt⟩
      have hUeq : U_lo x = u_lo x := by
        have : U_lo x = max (u_lo x) (-M) := by simp [U_lo, hlt]
        rcases max_choice (u_lo x) (-M) with hm | hm
        · exact this.trans hm
        · exact (hEq (this.trans hm)).elim
      have ht' : TauCeti.PDE.TouchesFromAboveOn (EllipticPDE.boundaryCollar Ω ε₀) u_lo φ x := by
        refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hxcol, hUeq.symm.trans ht.2.1, ?_⟩
        filter_upwards [ht.2.2.filter_mono
            (nhdsWithin_mono x (EllipticPDE.boundaryCollar_subset Ω ε₀)),
          self_mem_nhdsWithin] with y hy hyc
        have : u_lo y ≤ U_lo y := by
          simp [U_lo, (EllipticPDE.mem_boundaryCollar_iff.mp hyc).2]
        exact this.trans hy
      have hres := hlo_sub x hxcol φ hφ ht'
      simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hres ⊢
      have hfx := (abs_le.mp (hBf x hx)).1
      have hγu : γ * U_lo x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hγ.le (hUlo_le x (subset_closure hx))
      linarith
  have hUhi_sup : Viscosity.IsSupersolutionOn Ω (eigOp iN p γ f) U_hi := by
    have hconst_sup : Viscosity.IsSupersolutionOn Ω (eigOp iN p γ f) (fun _ ↦ M) :=
      isSupersolutionOn_const_eigOp hΩ.isOpen iN hp0 fun x hx ↦ by
        have := (abs_le.mp (hBf x hx)).2; linarith
    intro x hx φ hφ ht
    rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht
    by_cases hEq : U_hi x = M
    · have ht' : TauCeti.PDE.TouchesFromBelowOn Ω (fun _ ↦ M) φ x :=
        TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hx, hEq.symm.trans ht.2.1,
          ht.2.2.mono fun y hy ↦ hy.trans (by
            dsimp [U_hi]; split_ifs <;> [exact min_le_right _ _; exact le_rfl])⟩
      have hres := hconst_sup x hx φ hφ ht'
      rwa [hEq]
    · have hlt : Metric.infDist x (frontier Ω) < ε₀ := by
        by_contra hnot; exact hEq (by simp [U_hi, hnot])
      have hxcol : x ∈ EllipticPDE.boundaryCollar Ω ε₀ :=
        EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hx, hlt⟩
      have hUeq : U_hi x = u_hi x := by
        have : U_hi x = min (u_hi x) M := by simp [U_hi, hlt]
        rcases min_choice (u_hi x) M with hm | hm
        · exact this.trans hm
        · exact (hEq (this.trans hm)).elim
      have ht' : TauCeti.PDE.TouchesFromBelowOn (EllipticPDE.boundaryCollar Ω ε₀) u_hi φ x := by
        refine TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hxcol, hUeq.symm.trans ht.2.1, ?_⟩
        filter_upwards [ht.2.2.filter_mono
            (nhdsWithin_mono x (EllipticPDE.boundaryCollar_subset Ω ε₀)),
          self_mem_nhdsWithin] with y hy hyc
        have : U_hi y ≤ u_hi y := by
          simp [U_hi, (EllipticPDE.mem_boundaryCollar_iff.mp hyc).2]
        exact hy.trans this
      have hres := hhi_sup x hxcol φ hφ ht'
      simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢
      have hfx := (abs_le.mp (hBf x hx)).2
      have hγu : 0 ≤ γ * U_hi x := mul_nonneg hγ.le (hUhi_ge x (subset_closure hx))
      linarith
  obtain ⟨u, hu_sol, _, hu_uniq⟩ := existsUnique_dirichlet_eigOp_of_barriers hΩ.isOpen hΩ.isBounded
    iN hp0 hγ hf_cont hUlo_cont hUhi_cont (fun x hx ↦ (hUlo_le x hx).trans (hUhi_ge x hx))
    hUlo_sub hUhi_sup hUlo_fr hUhi_fr
  exact ⟨u, hu_sol, hu_uniq⟩

private lemma isSolutionOn_eigOp_add_const {N : ℕ} {Ω : Set (Euc N)} (i : Fin N)
    {p γ : ℝ} {f u : Euc N → ℝ} (c : ℝ)
    (hsol : Viscosity.IsSolutionOn Ω (eigOp i p γ (fun x ↦ f x - γ * c)) u) :
    Viscosity.IsSolutionOn Ω (eigOp i p γ f) (fun x ↦ u x + c) := by
  have hgrad : ∀ (φ : Euc N → ℝ) (x : Euc N), ∇ (fun y ↦ φ y - c) x = ∇ φ x := fun φ x ↦ by
    change ∇ (fun y ↦ φ y + (-c)) x = ∇ φ x; simp [gradient, fderiv_add_const]
  have hhess : ∀ (φ : Euc N → ℝ) (x : Euc N),
      TauCeti.hessianOperator (fun y ↦ φ y - c) x = TauCeti.hessianOperator φ x := fun φ x ↦ by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (fun y ↦ φ y - c) = ∇ φ from funext (hgrad φ)]
  refine ⟨fun x hx φ hφ ht ↦ ?_, fun x hx φ hφ ht ↦ ?_⟩
  · rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
    have ht' : TauCeti.PDE.TouchesFromAboveOn Ω u (fun y ↦ φ y - c) x :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, by linarith [ht.2.1],
        ht.2.2.mono fun y hy ↦ by linarith⟩
    have h := hsol.1 x hx (fun y ↦ φ y - c) (hφ.sub contDiffAt_const) ht'
    rw [hgrad, hhess] at h; simp only [eigOp_apply] at h ⊢; linarith
  · rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht
    have ht' : TauCeti.PDE.TouchesFromBelowOn Ω u (fun y ↦ φ y - c) x :=
      TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hx, by linarith [ht.2.1],
        ht.2.2.mono fun y hy ↦ by linarith⟩
    have h := hsol.2 x hx (fun y ↦ φ y - c) (hφ.sub contDiffAt_const) ht'
    rw [hgrad, hhess] at h; simp only [eigOp_apply] at h ⊢; linarith

/-- Constant-boundary-value variant of Proposition 5.12: existence and uniqueness of a continuous
viscosity solution to $-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in $\Omega$, $u = c$ on
$\partial\Omega$. -/
theorem existsUnique_dirichlet_lambdaN_damped_const_bdry {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p γ : ℝ} (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn u (closure Ω) ∧
      Viscosity.IsSolutionOn Ω (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f) u ∧
      (∀ x ∈ frontier Ω, u x = c) ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        ContinuousOn v (closure Ω) →
        Viscosity.IsSolutionOn Ω (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f) v →
        (∀ x ∈ frontier Ω, v x = c) →
        ∀ x ∈ closure Ω, v x = u x := by
  obtain ⟨Bf, hBf⟩ := hf_bdd
  obtain ⟨v, hv_sol, hv_uniq⟩ := existsUnique_dirichlet_lambdaN_damped hN hΩ hp hγ
    (hf_cont.sub continuousOn_const)
    ⟨Bf + γ * |c|, fun x hx ↦ by
      calc |f x - γ * c| ≤ |f x| + |γ * c| := abs_sub _ _
        _ = |f x| + γ * |c| := by rw [abs_mul, abs_of_pos hγ]
        _ ≤ Bf + γ * |c| := by linarith [hBf x hx]⟩
  obtain ⟨hv_cont, hv_pde, hv_fr⟩ := isDirichletSolution_iff.mp hv_sol
  refine ⟨fun x ↦ v x + c, hv_cont.add continuousOn_const,
    isSolutionOn_eigOp_add_const _ c hv_pde, fun x hx ↦ by simp [hv_fr x hx],
    fun w hw_cont hw_sol hw_fr x hx ↦ ?_⟩
  have hshift : IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ
      (fun y ↦ f y - γ * c) (fun y ↦ w y + (-c)) :=
    isDirichletSolution_iff.mpr ⟨hw_cont.add continuousOn_const,
      isSolutionOn_eigOp_add_const (f := fun y ↦ f y - γ * c) _ (-c)
        (hw_sol.congr (fun y _ r q X ↦ by simp [eigOp_apply]) fun _ _ ↦ rfl),
      fun y hy ↦ by simp [hw_fr y hy]⟩
  have heq := hv_uniq (fun y ↦ w y + (-c)) hshift x hx
  linarith

end DampedDirichlet

/-! ### Section 4: Equicontinuity and Stability from Uniform Dirichlet Barriers -/

section EquicontinuityStability

private lemma closedBall_subset_of_infDist_ge {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {y : Euc N} {ε : ℝ} (hy : y ∈ Ω) (hε : 0 < ε) (hdist : ε ≤ Metric.infDist y (frontier Ω)) :
    closedBall y (ε / 2) ⊆ Ω := by
  intro z hz
  by_contra hzΩ
  let g : ℝ → Euc N := fun t ↦ (1 - t) • y + t • z
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | g t ∉ Ω}
  have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, by simpa [g] using hzΩ⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf ⟨1, h1S⟩ fun _ ht ↦ ht.1.1, csInf_le hS_bdd h1S⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hΩ.isClosed_compl.preimage hg_cont)
  have ht₀_S : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
    · exfalso; exact ht₀_S.2 (by simpa [g, ← h0] using hy)
    · exact hpos
  have hgt₀_cl : g t₀ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨δ, hδ, hδ_g⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt r hr
    set t₁ : ℝ := max 0 (t₀ - min (δ / 2) (t₀ / 2))
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith [lt_min (half_pos hδ) (half_pos ht₀_pos)])
    have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.2⟩
    have ht₁_Ω : g t₁ ∈ Ω := by
      by_contra hnot
      exact not_lt_of_ge (csInf_le hS_bdd ⟨ht₁_Icc, hnot⟩) ht₁_lt
    have hdt : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
      have hge : t₀ - min (δ / 2) (t₀ / 2) ≤ t₁ := le_max_right _ _
      linarith [min_le_left (δ / 2) (t₀ / 2)]
    exact ⟨g t₁, ht₁_Ω, by rw [dist_comm]; exact hδ_g hdt⟩
  have hgt₀_fr : g t₀ ∈ frontier Ω := ⟨hgt₀_cl, by rw [hΩ.interior_eq]; exact ht₀_S.2⟩
  have hdist_le : dist y (g t₀) ≤ ε / 2 := by
    rw [dist_eq_norm, show y - g t₀ = t₀ • (y - z) by dsimp [g]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    have hzy : ‖y - z‖ ≤ ε / 2 := by
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    nlinarith [ht₀_mem.2]
  have hle := Metric.infDist_le_dist_of_mem (x := y) hgt₀_fr
  linarith

private lemma exists_segment_point_infDist_eq {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {x y : Euc N} {ε : ℝ} (hε : 0 < ε) (hx : x ∈ Ω) (hdx : ε ≤ Metric.infDist x (frontier Ω))
    (hdy : Metric.infDist y (frontier Ω) < ε) :
    ∃ z ∈ Ω, Metric.infDist z (frontier Ω) = ε ∧ dist x z ≤ dist x y := by
  let d : Euc N → ℝ := fun w ↦ Metric.infDist w (frontier Ω)
  let g : ℝ → Euc N := fun t ↦ (1 - t) • x + t • y
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hdg_cont : Continuous (d ∘ g) := (EllipticPDE.continuous_infDist_frontier Ω).comp hg_cont
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | d (g t) ≤ ε}
  have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, by simpa [g] using hdy.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hdg_cont continuous_const)
  set t₀ : ℝ := sInf S
  have ht₀_S : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
  have hdt₀ : d (g t₀) = ε := by
    rcases eq_or_lt_of_le ht₀_S.1.1 with h0 | ht₀_pos
    · exact le_antisymm ht₀_S.2 (by simpa [g, ← h0] using hdx)
    · refine le_antisymm ht₀_S.2 (le_of_forall_pos_le_add fun η hη ↦ ?_)
      obtain ⟨δ, hδ, hδ_d⟩ := Metric.continuousAt_iff.mp hdg_cont.continuousAt η hη
      set t₁ : ℝ := max 0 (t₀ - min (δ / 2) (t₀ / 2))
      have ht₁_lt : t₁ < t₀ :=
        max_lt ht₀_pos (by linarith [lt_min (half_pos hδ) (half_pos ht₀_pos)])
      have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_S.1.2⟩
      have hgt : ε < d (g t₁) := by
        by_contra hle; exact not_lt_of_ge (csInf_le hS_bdd ⟨ht₁_Icc, not_lt.mp hle⟩) ht₁_lt
      have hclose := hδ_d (show dist t₁ t₀ < δ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
        linarith [le_max_right (0 : ℝ) (t₀ - min (δ / 2) (t₀ / 2)), min_le_left (δ / 2) (t₀ / 2)])
      rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, abs_lt] at hclose
      linarith
  have hgt₀_Ω : g t₀ ∈ Ω := by
    by_contra hnot
    let T : Set ℝ := {t ∈ Icc (0 : ℝ) t₀ | g t ∉ Ω}
    have ht₀T : t₀ ∈ T := ⟨right_mem_Icc.mpr ht₀_S.1.1, hnot⟩
    have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hT_closed : IsClosed T := isClosed_Icc.inter (hΩ.isClosed_compl.preimage hg_cont)
    set s₀ : ℝ := sInf T
    have hs₀_T : s₀ ∈ T := hT_closed.csInf_mem ⟨t₀, ht₀T⟩ hT_bdd
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_T.1.1 with h0 | hpos
      · exfalso; exact hs₀_T.2 (by simpa [g, ← h0] using hx)
      · exact hpos
    have hgs₀_cl : g s₀ ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro r hr
      obtain ⟨δ, hδ, hδ_g⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt r hr
      set s₁ : ℝ := max 0 (s₀ - min (δ / 2) (s₀ / 2))
      have hs₁_lt : s₁ < s₀ :=
        max_lt hs₀_pos (by linarith [lt_min (half_pos hδ) (half_pos hs₀_pos)])
      have hs₁_Ω : g s₁ ∈ Ω := by
        by_contra hn
        exact not_lt_of_ge (csInf_le hT_bdd ⟨⟨le_max_left _ _, hs₁_lt.le.trans hs₀_T.1.2⟩, hn⟩)
          hs₁_lt
      have hds : dist s₁ s₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
        linarith [le_max_right (0 : ℝ) (s₀ - min (δ / 2) (s₀ / 2)), min_le_left (δ / 2) (s₀ / 2)]
      exact ⟨g s₁, hs₁_Ω, by rw [dist_comm]; exact hδ_g hds⟩
    have hgs₀_fr : g s₀ ∈ frontier Ω := ⟨hgs₀_cl, by rw [hΩ.interior_eq]; exact hs₀_T.2⟩
    have hds₀_zero : d (g s₀) = 0 := EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hgs₀_fr
    rcases eq_or_lt_of_le hs₀_T.1.2 with hEq | hs₀_lt
    · rw [hEq, hdt₀] at hds₀_zero; linarith
    · have hs₀_S : s₀ ∈ S := ⟨⟨hs₀_T.1.1, hs₀_T.1.2.trans ht₀_S.1.2⟩, by linarith⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs₀_S) hs₀_lt
  refine ⟨g t₀, hgt₀_Ω, hdt₀, ?_⟩
  rw [dist_eq_norm, dist_eq_norm, show x - g t₀ = t₀ • (x - y) by dsimp [g]; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀_S.1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_S.1.2

/-- **Equicontinuity and Stability from Uniform Barriers** (used in Theorem 5.2 and Corollary 5.18):
for $N \ge 1$, all $p > 1$, a bounded open set $\Omega \subseteq \mathbb{R}^N$, $f \in C(\Omega)
\cap L^\infty(\Omega)$, and a sequence $u_n$ of Dirichlet solutions for $\gamma_n \ge 0$ with
$\gamma_n \to 0$ uniformly sandwiched between continuous barriers $v \le u_n \le w$ vanishing on
$\partial\Omega$, there exists a strictly increasing subsequence $u_{\varphi(k)}$ converging
uniformly on $\overline\Omega$ to a continuous viscosity solution $u \in C(\overline\Omega)$ of
$-\lambda_N(D^2 u) + |Du|^p = f$ in $\Omega$, $u = 0$ on $\partial\Omega$, satisfying
$v \le u \le w$ on $\overline\Omega$. -/
theorem exists_subseq_tendsto_dirichlet_of_barriers {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 < p) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    {γ : ℕ → ℝ} (hγ_nn : ∀ n, 0 ≤ γ n) (hγ_lim : Tendsto γ atTop (𝓝 0))
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sol : ∀ n, IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p (γ n) f (u n))
    {v w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (closure Ω)) (hw_cont : ContinuousOn w (closure Ω))
    (hv_bdry : ∀ x ∈ frontier Ω, v x = 0) (hw_bdry : ∀ x ∈ frontier Ω, w x = 0)
    (hsand : ∀ n, ∀ x ∈ closure Ω, v x ≤ u n x ∧ u n x ≤ w x) :
    ∃ (φ : ℕ → ℕ) (uLim : EuclideanSpace ℝ (Fin N) → ℝ),
      StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) uLim atTop (closure Ω) ∧
      IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 f uLim ∧
      (∀ x ∈ closure Ω, v x ≤ uLim x ∧ uLim x ≤ w x) := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hΩ_empty : Ω = ∅
  · subst hΩ_empty
    refine ⟨id, fun _ ↦ 0, strictMono_id, by simp [tendstoUniformlyOn_empty],
      isDirichletSolution_iff.mpr ⟨by simp, ⟨fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩, by simp⟩,
      by simp⟩
  have hΩ_ne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩ_empty
  have : Nontrivial (Euc N) :=
    ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, by
      intro h; have := congrArg (fun z : Euc N ↦ z ⟨0, hN⟩) h; simp at this⟩⟩
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hfr_comp : IsCompact (frontier Ω) :=
    hcl_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty :=
    EllipticPDE.frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_ne
  obtain ⟨Bf, hBf⟩ := hf_bdd
  -- Uniform sup bound on $u_n$ and $\gamma_n$.
  obtain ⟨Bv, hBv⟩ := hcl_comp.exists_bound_of_continuousOn hv_cont
  obtain ⟨Bw, hBw⟩ := hcl_comp.exists_bound_of_continuousOn hw_cont
  set B : ℝ := max (max Bv Bw) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hu_bdd : ∀ n, ∀ x ∈ closure Ω, |u n x| ≤ B := fun n x hx ↦ by
    have hvx : |v x| ≤ B :=
      (by simpa [Real.norm_eq_abs] using hBv x hx : |v x| ≤ Bv).trans
        ((le_max_left Bv Bw).trans (le_max_left _ _))
    have hwx : |w x| ≤ B :=
      (by simpa [Real.norm_eq_abs] using hBw x hx : |w x| ≤ Bw).trans
        ((le_max_right Bv Bw).trans (le_max_left _ _))
    have ⟨hl, hr⟩ := hsand n x hx
    rw [abs_le] at hvx hwx ⊢
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hγ_lim 1 one_pos
  set Γ₀ : ℝ := 1 + ∑ k ∈ Finset.range N₀, |γ k|
  have hΓ₀_nn : 0 ≤ Γ₀ := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range N₀, |γ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hγ_le : ∀ n, γ n ≤ Γ₀ := fun n ↦ by
    by_cases hn : n < N₀
    · have hle : |γ n| ≤ ∑ k ∈ Finset.range N₀, |γ k| :=
        Finset.single_le_sum (f := fun k ↦ |γ k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hn)
      linarith [le_abs_self (γ n)]
    · have h1 := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero] at h1
      have hsum : 0 ≤ ∑ k ∈ Finset.range N₀, |γ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [le_abs_self (γ n)]
  set C : ℝ := max Bf 0 + Γ₀ * B
  have hC_nn : 0 ≤ C := by positivity
  -- Interior uniform continuity modulus on $\Omega \setminus \Omega_\varepsilon$.
  have hint_mod : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ n,
      ∀ x ∈ Ω \ EllipticPDE.boundaryCollar Ω ε, ∀ y ∈ Ω \ EllipticPDE.boundaryCollar Ω ε,
        dist x y < δ → |u n x - u n y| < η := by
    intro ε hε η hη
    set ω : Set (Euc N) := Ω \ EllipticPDE.boundaryCollar Ω ε
    have hmargin : ∀ y ∈ ω, closedBall y (ε / 2) ⊆ Ω := fun y hy ↦
      closedBall_subset_of_infDist_ge hΩ_open hy.1 hε (by
        by_contra! hlt
        exact hy.2 (EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hy.1, hlt⟩))
    by_cases hp2 : p ≤ 2
    · set K : ℝ := supersolLipConst p C (ε / 2) B
      have hK_pos : 0 < K := supersolLipConst_pos p C (half_pos hε) B
      refine ⟨η / K, div_pos hη hK_pos, fun n x hx y hy hdist ↦ ?_⟩
      obtain ⟨hun_cont, hun_pde, _⟩ := isDirichletSolution_iff.mp (hu_sol n)
      have hsup : Viscosity.IsSupersolutionOn Ω (eigOp iN p 0 (fun _ ↦ -C)) (u n) := by
        intro z hz φ hφ ht
        have hres := hun_pde.2 z hz φ hφ ht
        simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hres ⊢
        have hfz := (abs_le.mp (hBf z hz)).1
        have huz := (abs_le.mp (hu_bdd n z (subset_closure hz))).2
        have hγu : γ n * u n z ≤ Γ₀ * B :=
          (mul_le_mul_of_nonneg_left huz (hγ_nn n)).trans
            (mul_le_mul_of_nonneg_right (hγ_le n) hB_nn)
        dsimp only [C]; linarith [le_max_left Bf 0]
      have hlip := supersolution_lambdaN_locallyLipschitz hN hp0 hp2 hC_nn
        (hun_cont.mono subset_closure).lowerSemicontinuousOn hsup
        Set.sdiff_subset subset_rfl (half_pos hε) hmargin
        (fun z hz ↦ hu_bdd n z (subset_closure hz)) x hx y hy
      calc |u n x - u n y| ≤ K * dist x y := by simpa [dist_eq_norm] using hlip
        _ < K * (η / K) := mul_lt_mul_of_pos_left hdist hK_pos
        _ = η := mul_div_cancel₀ η hK_pos.ne'
    · push Not at hp2
      set α : ℝ := (p - 2) / (p - 1)
      have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
      set K : ℝ := subsolHolderConst p C (ε / 2) B
      have hK_pos : 0 < K := subsolHolderConst_pos hp2 C (ε / 2) B
      refine ⟨(η / K) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hη hK_pos) _,
        fun n x hx y hy hdist ↦ ?_⟩
      obtain ⟨hun_cont, hun_pde, _⟩ := isDirichletSolution_iff.mp (hu_sol n)
      have hsub : Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 (fun _ ↦ C)) (u n) := by
        intro z hz φ hφ ht
        have hres := hun_pde.1 z hz φ hφ ht
        simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢
        have hfz := (abs_le.mp (hBf z hz)).2
        have huz := (abs_le.mp (hu_bdd n z (subset_closure hz))).1
        have hγu : -(Γ₀ * B) ≤ γ n * u n z := by
          have h1 : γ n * (-B) ≤ γ n * u n z := mul_le_mul_of_nonneg_left huz (hγ_nn n)
          have h2 : γ n * B ≤ Γ₀ * B := mul_le_mul_of_nonneg_right (hγ_le n) hB_nn
          linarith
        dsimp only [C]; linarith [le_max_left Bf 0]
      have hhol := subsolution_lambdaN_locallyHolder_of_two_lt hN hp2 hC_nn
        (hun_cont.mono subset_closure).upperSemicontinuousOn hsub
        Set.sdiff_subset subset_rfl (half_pos hε) hmargin
        (fun z hz ↦ hu_bdd n z (subset_closure hz)) x hx y hy
      have hrp : (dist x y) ^ α < η / K := by
        have h := Real.rpow_lt_rpow dist_nonneg hdist hα_pos
        rwa [← Real.rpow_mul (div_nonneg hη.le hK_pos.le), one_div_mul_cancel hα_pos.ne',
          Real.rpow_one] at h
      calc |u n x - u n y| ≤ K * (dist x y) ^ α := by simpa [dist_eq_norm] using hhol
        _ < K * (η / K) := mul_lt_mul_of_pos_left hrp hK_pos
        _ = η := mul_div_cancel₀ η hK_pos.ne'
  -- Uniform equicontinuity on $\overline\Omega$ via the 3-case boundary/interior splitting.
  have hequicont : ∀ η > 0, ∃ δ > 0, ∀ n, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      dist x y < δ → |u n x - u n y| < η := by
    intro η hη
    have hv_uc := hcl_comp.uniformContinuousOn_of_continuous hv_cont
    have hw_uc := hcl_comp.uniformContinuousOn_of_continuous hw_cont
    obtain ⟨δv, hδv, hdv⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (η / 4) (by positivity)
    obtain ⟨δw, hδw, hdw⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (η / 4) (by positivity)
    set ε : ℝ := min δv δw / 2
    have hε : 0 < ε := half_pos (lt_min hδv hδw)
    have hbdry_small : ∀ x ∈ closure Ω, Metric.infDist x (frontier Ω) ≤ ε →
        ∀ n, |u n x| < η / 4 := fun x hx hdx n ↦ by
      obtain ⟨z, hz_fr, hxz⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne x
      have hz_cl : z ∈ closure Ω := frontier_subset_closure hz_fr
      have hdist_v : dist x z < δv := by
        rw [← hxz]; exact hdx.trans_lt (by dsimp [ε]; linarith [min_le_left δv δw])
      have hdist_w : dist x z < δw := by
        rw [← hxz]; exact hdx.trans_lt (by dsimp [ε]; linarith [min_le_right δv δw])
      have hvx : |v x| < η / 4 := by
        simpa [Real.dist_eq, hv_bdry z hz_fr] using hdv x hx z hz_cl hdist_v
      have hwx : |w x| < η / 4 := by
        simpa [Real.dist_eq, hw_bdry z hz_fr] using hdw x hx z hz_cl hdist_w
      have ⟨hl, hr⟩ := hsand n x hx
      rw [abs_lt] at hvx hwx ⊢
      exact ⟨by linarith, by linarith⟩
    obtain ⟨δ, hδ, hd_int⟩ := hint_mod ε hε (η / 4) (by positivity)
    have hΩ_est : ∀ n, ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → |u n x - u n y| < 3 * η / 4 := by
      intro n x hx y hy hdist
      by_cases hdx : ε ≤ Metric.infDist x (frontier Ω)
      · by_cases hdy : ε ≤ Metric.infDist y (frontier Ω)
        · have hx' : x ∈ Ω \ EllipticPDE.boundaryCollar Ω ε :=
            ⟨hx, fun h ↦ not_lt_of_ge hdx (EllipticPDE.mem_boundaryCollar_iff.mp h).2⟩
          have hy' : y ∈ Ω \ EllipticPDE.boundaryCollar Ω ε :=
            ⟨hy, fun h ↦ not_lt_of_ge hdy (EllipticPDE.mem_boundaryCollar_iff.mp h).2⟩
          linarith [hd_int n x hx' y hy' hdist]
        · push Not at hdy
          obtain ⟨z, hzΩ, hdz, hxz⟩ :=
            exists_segment_point_infDist_eq hΩ_open hε hx hdx hdy
          have hx' : x ∈ Ω \ EllipticPDE.boundaryCollar Ω ε :=
            ⟨hx, fun h ↦ not_lt_of_ge hdx (EllipticPDE.mem_boundaryCollar_iff.mp h).2⟩
          have hz' : z ∈ Ω \ EllipticPDE.boundaryCollar Ω ε :=
            ⟨hzΩ, fun h ↦ by linarith [(EllipticPDE.mem_boundaryCollar_iff.mp h).2]⟩
          have h1 := hd_int n x hx' z hz' (hxz.trans_lt hdist)
          have h2 := hbdry_small z (subset_closure hzΩ) hdz.le n
          have h3 := hbdry_small y (subset_closure hy) hdy.le n
          have htri : |u n x - u n y| ≤ |u n x - u n z| + |u n z| + |u n y| := by
            calc |u n x - u n y| = |(u n x - u n z) + (u n z - u n y)| := by ring_nf
              _ ≤ |u n x - u n z| + |u n z - u n y| := abs_add_le _ _
              _ ≤ |u n x - u n z| + (|u n z| + |u n y|) := add_le_add_right (abs_sub _ _) _
              _ = |u n x - u n z| + |u n z| + |u n y| := by ring
          linarith
      · push Not at hdx
        by_cases hdy : ε ≤ Metric.infDist y (frontier Ω)
        · obtain ⟨z, hzΩ, hdz, hyz⟩ :=
            exists_segment_point_infDist_eq hΩ_open hε hy hdy hdx
          have hy' : y ∈ Ω \ EllipticPDE.boundaryCollar Ω ε :=
            ⟨hy, fun h ↦ not_lt_of_ge hdy (EllipticPDE.mem_boundaryCollar_iff.mp h).2⟩
          have hz' : z ∈ Ω \ EllipticPDE.boundaryCollar Ω ε :=
            ⟨hzΩ, fun h ↦ by linarith [(EllipticPDE.mem_boundaryCollar_iff.mp h).2]⟩
          have h1 := hd_int n y hy' z hz' (hyz.trans_lt (by rwa [dist_comm]))
          have h2 := hbdry_small z (subset_closure hzΩ) hdz.le n
          have h3 := hbdry_small x (subset_closure hx) hdx.le n
          have htri : |u n x - u n y| ≤ |u n y - u n z| + |u n z| + |u n x| := by
            calc |u n x - u n y| = |-(u n y - u n z) + (u n x - u n z)| := by ring_nf
              _ ≤ |-(u n y - u n z)| + |u n x - u n z| := abs_add_le _ _
              _ = |u n y - u n z| + |u n x - u n z| := by rw [abs_neg]
              _ ≤ |u n y - u n z| + (|u n x| + |u n z|) := add_le_add_right (abs_sub _ _) _
              _ = |u n y - u n z| + |u n z| + |u n x| := by ring
          linarith
        · push Not at hdy
          have h1 := hbdry_small x (subset_closure hx) hdx.le n
          have h2 := hbdry_small y (subset_closure hy) hdy.le n
          linarith [abs_sub (u n x) (u n y)]
    refine ⟨δ, hδ, fun n x hx y hy hdist ↦ ?_⟩
    set r : ℝ := (δ - dist x y) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hdist)
    obtain ⟨hun_cont, _, _⟩ := isDirichletSolution_iff.mp (hu_sol n)
    obtain ⟨δx, hδx, hcx⟩ := Metric.continuousWithinAt_iff.mp (hun_cont x hx) (η / 8)
      (by positivity)
    obtain ⟨δy, hδy, hcy⟩ := Metric.continuousWithinAt_iff.mp (hun_cont y hy) (η / 8)
      (by positivity)
    obtain ⟨x', hx'Ω, hx'd⟩ := Metric.mem_closure_iff.mp hx (min r δx) (lt_min hr hδx)
    obtain ⟨y', hy'Ω, hy'd⟩ := Metric.mem_closure_iff.mp hy (min r δy) (lt_min hr hδy)
    have hxy' : dist x' y' < δ := by
      have h1 : dist x' x < r := by rw [dist_comm]; exact hx'd.trans_le (min_le_left r δx)
      have h2 : dist y y' < r := hy'd.trans_le (min_le_left r δy)
      calc dist x' y' ≤ dist x' x + dist x y' := dist_triangle x' x y'
        _ ≤ dist x' x + (dist x y + dist y y') := add_le_add_right (dist_triangle x y y') _
        _ < r + (dist x y + r) := by linarith
        _ = δ := by dsimp [r]; ring
    have h1 := hΩ_est n x' hx'Ω y' hy'Ω hxy'
    have h2 : |u n x - u n x'| < η / 8 := by
      rw [← Real.dist_eq, dist_comm]
      exact hcx (subset_closure hx'Ω) (by rw [dist_comm]; exact hx'd.trans_le (min_le_right r δx))
    have h3 : |u n y - u n y'| < η / 8 := by
      rw [← Real.dist_eq, dist_comm]
      exact hcy (subset_closure hy'Ω) (by rw [dist_comm]; exact hy'd.trans_le (min_le_right r δy))
    have htri : |u n x - u n y| ≤ |u n x - u n x'| + |u n x' - u n y'| + |u n y - u n y'| := by
      calc |u n x - u n y| = |(u n x - u n x') + ((u n x' - u n y') - (u n y - u n y'))| := by
            ring_nf
        _ ≤ |u n x - u n x'| + |(u n x' - u n y') - (u n y - u n y')| := abs_add_le _ _
        _ ≤ |u n x - u n x'| + (|u n x' - u n y'| + |u n y - u n y'|) :=
            add_le_add_right (abs_sub _ _) _
        _ = |u n x - u n x'| + |u n x' - u n y'| + |u n y - u n y'| := by ring
    linarith
  -- Apply Arzelà–Ascoli on the compact metric space `↥(closure Ω)`.
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hcl_comp
  let F : ℕ → (closure Ω →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : closure Ω ↦ u n x.1,
        (isDirichletSolution_iff.mp (hu_sol n)).1.comp_continuous continuous_subtype_val
          fun x ↦ x.2⟩
  let A : Set (closure Ω →ᵇ ℝ) := Set.range F
  have hA_comp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A ?_ ?_
    · rintro _ ⟨x, hx⟩ ⟨n, rfl⟩
      exact abs_le.mp (hu_bdd n x hx)
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro η hη
      obtain ⟨δ, hδ, hδ_u⟩ := hequicont η hη
      refine ⟨δ, hδ, fun x hx ⟨_, ⟨n, rfl⟩⟩ ↦ ?_⟩
      change dist (u n x₀.1) (u n x.1) < η
      rw [Real.dist_eq]
      exact hδ_u n x₀.1 x₀.2 x.1 x.2 (by rwa [dist_comm])
  obtain ⟨g, _, φ, hφ, hF_lim⟩ := hA_comp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  classical
  let uLim : Euc N → ℝ := fun x ↦ if hx : x ∈ closure Ω then g ⟨x, hx⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ u (φ k)) uLim atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hF_lim ε hε
    refine eventually_atTop.mpr ⟨K, fun k hk x hx ↦ ?_⟩
    have h1 : dist (F (φ k)) g < ε := hK k hk
    have h2 : dist (F (φ k) ⟨x, hx⟩) (g ⟨x, hx⟩) ≤ dist (F (φ k)) g :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : closure Ω)
    have h3 : uLim x = g ⟨x, hx⟩ := by simp only [uLim, hx, ↓reduceDIte]
    rw [h3, dist_comm]; exact h2.trans_lt h1
  have huLim_cont : ContinuousOn uLim (closure Ω) :=
    hunif.continuousOn (.of_forall fun k ↦ (isDirichletSolution_iff.mp (hu_sol (φ k))).1)
  have huLim_fr : ∀ x ∈ frontier Ω, uLim x = 0 := fun x hx ↦ by
    have ht : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (uLim x)) :=
      hunif.tendsto_at (frontier_subset_closure hx)
    have h0 : (fun k ↦ u (φ k) x) = fun _ ↦ (0 : ℝ) :=
      funext fun k ↦ (isDirichletSolution_iff.mp (hu_sol (φ k))).2.2 x hx
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have huLim_sand : ∀ x ∈ closure Ω, v x ≤ uLim x ∧ uLim x ≤ w x := fun x hx ↦ by
    have ht : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (uLim x)) := hunif.tendsto_at hx
    exact ⟨ge_of_tendsto ht (.of_forall fun k ↦ (hsand (φ k) x hx).1),
      le_of_tendsto ht (.of_forall fun k ↦ (hsand (φ k) x hx).2)⟩
  have huLim_pde : Viscosity.IsSolutionOn Ω (eigOp iN p 0 f) uLim := by
    have hsol_k : ∀ k, Viscosity.IsSolutionOn Ω
        (fun x r q X ↦ (-eigVal iN X + ‖q‖ ^ p) + γ (φ k) * r - f x) (u (φ k)) := fun k ↦
      ((isDirichletSolution_iff.mp (hu_sol (φ k))).2.1).congr
        (fun _ _ _ _ _ ↦ by simp [eigOp_apply]) fun _ _ ↦ rfl
    have hf_lim : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ f) f atTop Ω :=
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε).tendstoLocallyUniformlyOn
    have hstab := Viscosity.isSolutionOn_of_tendstoLocallyUniformlyOn_proper hΩ_open
      (G := fun q X ↦ -eigVal iN X + ‖q‖ ^ p) (continuous_eigPrincipal iN hp0)
      (hγ_lim.comp hφ.tendsto_atTop) hf_cont hf_lim
      (fun k ↦ (isDirichletSolution_iff.mp (hu_sol (φ k))).1.mono subset_closure)
      (hunif.mono subset_closure).tendstoLocallyUniformlyOn hsol_k
    exact hstab.congr (fun _ _ _ _ _ ↦ by simp [eigOp_apply]) fun _ _ ↦ rfl
  exact ⟨φ, uLim, hφ, hunif, isDirichletSolution_iff.mpr ⟨huLim_cont, huLim_pde, huLim_fr⟩,
    huLim_sand⟩

end EquicontinuityStability

/-! ### Section 5: Proposition 5.16, Remark 5.17, and Corollary 5.18 -/

section UniformConvexDirichlet

/-- The uniform-convexity radius threshold $\bar R = I_p / M^{(p - 1)/p}$ for $-\lambda_N$. -/
def topBallThreshold (p M : ℝ) : ℝ :=
  integralConst p / M ^ ((p - 1) / p)

/-- Unfolding equality for `topBallThreshold`. -/
theorem topBallThreshold_def (p M : ℝ) :
    topBallThreshold p M = integralConst p / M ^ ((p - 1) / p) := by
  rw [topBallThreshold]

/-- Positivity of `topBallThreshold p M` for $p > 1$ and $M > 0$. -/
theorem topBallThreshold_pos {p M : ℝ} (hp : 1 < p) (hM : 0 < M) :
    0 < topBallThreshold p M := by
  rw [topBallThreshold_def]
  exact div_pos (integralConst_pos hp) (Real.rpow_pos_of_pos hM _)

/-- **Remark 5.17**: for all $p > 1$ and $M > 0$, the sub-top uniformly convex ball threshold
$(p - 1)^{(p-1)/p} / (p M^{(p-1)/p})$ is strictly smaller than `topBallThreshold p M`. -/
theorem subTopBallThreshold_lt_topBallThreshold {p M : ℝ}
    (hp : 1 < p) (hM : 0 < M) :
    (p - 1) ^ ((p - 1) / p) / (p * M ^ ((p - 1) / p)) < topBallThreshold p M := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hMp : 0 < M ^ ((p - 1) / p) := Real.rpow_pos_of_pos hM _
  rw [topBallThreshold_def, ← div_div]
  refine div_lt_div_of_pos_right ?_ hMp
  by_cases hp2 : p ≤ 2
  · have hlt := radialGammaMin_lt_integralConst_pow hp hp2
    have hpow := Real.rpow_lt_rpow (by positivity) hlt (div_pos hp1 hp0)
    have hlhs : ((p - 1) / p ^ (p / (p - 1))) ^ ((p - 1) / p) = (p - 1) ^ ((p - 1) / p) / p := by
      rw [Real.div_rpow hp1.le (Real.rpow_nonneg hp0.le _), ← Real.rpow_mul hp0.le,
        show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
    have hrhs : ((integralConst p) ^ (p / (p - 1))) ^ ((p - 1) / p) = integralConst p := by
      rw [← Real.rpow_mul (integralConst_pos hp).le,
        show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
    rwa [hlhs, hrhs] at hpow
  · push Not at hp2
    have h1 : (p - 1) ^ ((p - 1) / p) / p < (p - 1) / p := by
      refine div_lt_div_of_pos_right ?_ hp0
      have hexp : (p - 1) / p < 1 := (div_lt_one hp0).mpr (by linarith)
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < p - 1)
        hexp
    have h2 : (p - 1) / p < p / (p + 1) := by
      rw [div_lt_div_iff₀ hp0 (by linarith : 0 < p + 1)]
      nlinarith
    have h3 : p / (p + 1) = ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ p) := by
      have hi : ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ p) = ∫ t in (0 : ℝ)..1, (1 - t ^ p) :=
        (intervalIntegral.integral_of_le zero_le_one).symm
      rw [hi, intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
        integral_rpow (Or.inl (by linarith : -1 < p)),
        Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
      field_simp [show p + 1 ≠ 0 by linarith]
      ring
    have h4 : ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ p) ≤ ∫ t in Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ := by
      refine setIntegral_mono_on ?_
        ((integrableOn_inv_one_add_rpow hp).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun t ht ↦ ?_
      · exact (intervalIntegrable_const.sub
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p))).1
      · have hpos : 0 < 1 + t ^ p := by linarith [Real.rpow_nonneg ht.1.le p]
        rw [← one_div, le_div_iff₀ hpos]
        nlinarith [Real.rpow_nonneg ht.1.le p]
    have h5 : ∫ t in Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ ≤ integralConst p := by
      rw [integralConst_def]
      refine setIntegral_mono_set (integrableOn_inv_one_add_rpow hp) ?_
        Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact inv_nonneg.mpr (by linarith [Real.rpow_nonneg (le_of_lt ht) p])
    calc (p - 1) ^ ((p - 1) / p) / p < (p - 1) / p := h1
      _ < p / (p + 1) := h2
      _ = ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ p) := h3
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ := h4
      _ ≤ integralConst p := h5

private lemma lipschitzOnWith_sInf {N : ℕ} {S : Set (Euc N)} {ℱ : Set (Euc N → ℝ)} {L : ℝ≥0}
    (hℱ_ne : ℱ.Nonempty) (hlip : ∀ g ∈ ℱ, LipschitzOnWith L g S)
    (hbdd : ∀ x ∈ S, BddBelow ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) :
    LipschitzOnWith L (fun x ↦ sInf ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hstep : ∀ a ∈ S, ∀ b ∈ S,
      sInf ((fun g : Euc N → ℝ ↦ g b) '' ℱ) - sInf ((fun g : Euc N → ℝ ↦ g a) '' ℱ) ≤
        L * dist a b := fun a ha b hb ↦ by
    have hle : sInf ((fun g : Euc N → ℝ ↦ g b) '' ℱ) - L * dist a b ≤
        sInf ((fun g : Euc N → ℝ ↦ g a) '' ℱ) := by
      refine le_csInf (hℱ_ne.image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      have h1 : sInf ((fun f : Euc N → ℝ ↦ f b) '' ℱ) ≤ g b := csInf_le (hbdd b hb) ⟨g, hg, rfl⟩
      have h2 : |g a - g b| ≤ L * dist a b := by
        simpa [Real.dist_eq] using (hlip g hg).dist_le_mul a ha b hb
      linarith [(abs_le.mp h2).1]
    linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hstep x hx y hy], by rw [dist_comm]; exact hstep y hy x hx⟩

private lemma lipschitzOnWith_sSup {N : ℕ} {S : Set (Euc N)} {ℱ : Set (Euc N → ℝ)} {L : ℝ≥0}
    (hℱ_ne : ℱ.Nonempty) (hlip : ∀ g ∈ ℱ, LipschitzOnWith L g S)
    (hbdd : ∀ x ∈ S, BddAbove ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) :
    LipschitzOnWith L (fun x ↦ sSup ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hstep : ∀ a ∈ S, ∀ b ∈ S,
      sSup ((fun g : Euc N → ℝ ↦ g a) '' ℱ) - sSup ((fun g : Euc N → ℝ ↦ g b) '' ℱ) ≤
        L * dist a b := fun a ha b hb ↦ by
    have hle : sSup ((fun g : Euc N → ℝ ↦ g a) '' ℱ) ≤
        sSup ((fun g : Euc N → ℝ ↦ g b) '' ℱ) + L * dist a b := by
      refine csSup_le (hℱ_ne.image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      have h1 : g b ≤ sSup ((fun f : Euc N → ℝ ↦ f b) '' ℱ) := le_csSup (hbdd b hb) ⟨g, hg, rfl⟩
      have h2 : |g a - g b| ≤ L * dist a b := by
        simpa [Real.dist_eq] using (hlip g hg).dist_le_mul a ha b hb
      linarith [(abs_le.mp h2).2]
    linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by rw [dist_comm]; linarith [hstep y hy x hx], hstep x hx y hy⟩

private lemma exists_mem_sphere_of_mem_frontier_iInter_ball {N : ℕ}
    {Ω Y : Set (Euc N)} {R : ℝ} (hΩ_open : IsOpen Ω) (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    {x : Euc N} (hx : x ∈ frontier Ω) : ∃ y ∈ Y, x ∈ sphere y R := by
  have hx_not : x ∉ Ω := by rw [← hΩ_open.interior_eq]; exact hx.2
  rw [hΩ_eq] at hx_not
  simp only [mem_iInter, not_forall] at hx_not
  obtain ⟨y, hyY, hnot_ball⟩ := hx_not
  have hΩ_sub : Ω ⊆ closedBall y R := fun z hz ↦ by
    rw [hΩ_eq] at hz
    exact ball_subset_closedBall (mem_iInter₂.mp hz y hyY)
  have hx_cl : x ∈ closedBall y R := closure_minimal hΩ_sub isClosed_closedBall hx.1
  refine ⟨y, hyY, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx_cl) ?_)⟩
  simpa [mem_ball] using hnot_ball

/-- **Proposition 5.16** (`DPl`): for $N \ge 1$, **all** $p > 1$, a bounded open nonempty
uniformly convex domain $\Omega = \bigcap_{y \in Y} B_R(y)$ with $Y$ nonempty and $R > 0$, and
$f \in C(\Omega)$ with $-M_- \le f \le M_+$ on $\Omega$ satisfying $R < \mathrm{topBallThreshold}
\ p\ M_-$ whenever $M_- > 0$, there exist uniform barriers $v \le 0 \le w$ in $C(\overline\Omega)$
vanishing on $\partial\Omega$ such that for every $\gamma > 0$, the damped Dirichlet problem
$-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$ admits a
unique viscosity solution $u_\gamma \in C(\overline\Omega)$, and $v \le u_\gamma \le w$ on
$\overline\Omega$ (`eq16lug26`). -/
theorem existsUnique_dirichlet_lambdaN_uniformConvex {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (_hΩ_ne : Ω.Nonempty) {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    {Mpos Mneg : ℝ} (hMpos : 0 ≤ Mpos) (hMneg : 0 ≤ Mneg)
    (hf_le : ∀ x ∈ Ω, f x ≤ Mpos) (hf_ge : ∀ x ∈ Ω, -Mneg ≤ f x)
    {Y : Set (EuclideanSpace ℝ (Fin N))} (hY_ne : Y.Nonempty) {R : ℝ} (hR : 0 < R)
    (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    (hR_lt : 0 < Mneg → R < topBallThreshold p Mneg) :
    ∃ v w : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn v (closure Ω) ∧ ContinuousOn w (closure Ω) ∧
      (∀ x ∈ frontier Ω, v x = 0) ∧ (∀ x ∈ frontier Ω, w x = 0) ∧
      (∀ x ∈ closure Ω, v x ≤ 0 ∧ 0 ≤ w x) ∧
      ∀ γ : ℝ, 0 < γ →
        ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
          IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u ∧
          (∀ x ∈ closure Ω, v x ≤ u x ∧ u x ≤ w x) ∧
          ∀ u' : EuclideanSpace ℝ (Fin N) → ℝ,
            IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u' →
            ∀ x ∈ closure Ω, u' x = u x := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcl_sub : ∀ y ∈ Y, closure Ω ⊆ closedBall y R := fun y hy ↦
    closure_minimal (fun x hx ↦ ball_subset_closedBall
      (by rw [hΩ_eq] at hx; exact mem_iInter₂.mp hx y hy))
      isClosed_closedBall
  have hΩ_sub : ∀ y ∈ Y, Ω ⊆ ball y R := fun y hy x hx ↦ by
    rw [hΩ_eq] at hx; exact mem_iInter₂.mp hx y hy
  -- Step 1: Upper barrier $w(x) = \inf\{\eta_{y,z}(x) : y \in Y, z \in \partial B_R(y)\}$.
  set c_w : ℝ := Mpos ^ (1 / p)
  have hc_w_nn : 0 ≤ c_w := Real.rpow_nonneg hMpos _
  have hc_w_pow : c_w ^ p = Mpos := by
    rw [show c_w = Mpos ^ (1 / p) from rfl, ← Real.rpow_mul hMpos, one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  let η : Euc N → Euc N → Euc N → ℝ := fun y z x ↦ c_w * ⟪R⁻¹ • (y - z), x - z⟫_ℝ
  let ℱ_w : Set (Euc N → ℝ) := {g | ∃ y ∈ Y, ∃ z ∈ sphere y R, g = η y z}
  have hℱw_ne : ℱ_w.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    have : Nontrivial (Euc N) :=
      ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, by
        intro h; have := congrArg (fun v : Euc N ↦ v ⟨0, hN⟩) h; simp at this⟩⟩
    obtain ⟨z₀, hz₀⟩ := NormedSpace.sphere_nonempty (x := y₀) (r := R) |>.mpr hR.le
    exact ⟨η y₀ z₀, y₀, hy₀, z₀, hz₀, rfl⟩
  have hη_nn : ∀ y ∈ Y, ∀ z ∈ sphere y R, ∀ x ∈ closure Ω, 0 ≤ η y z x := by
    intro y hy z hz x hx
    have hzx : ‖y - z‖ = R := by
      have h := mem_sphere.mp hz; rw [dist_eq_norm, norm_sub_rev] at h; exact h
    have hxy : ‖x - y‖ ≤ R := by
      have h := mem_closedBall.mp (hcl_sub y hy hx); rwa [dist_eq_norm] at h
    have hinner : 0 ≤ ⟪y - z, x - z⟫_ℝ := by
      have hsplit : x - z = (y - z) + (x - y) := by abel
      rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq, hzx]
      have hcs : |⟪y - z, x - y⟫_ℝ| ≤ R * ‖x - y‖ := by
        simpa [hzx] using abs_real_inner_le_norm (y - z) (x - y)
      nlinarith [(abs_le.mp hcs).1]
    simp only [η, real_inner_smul_left]
    exact mul_nonneg hc_w_nn (mul_nonneg (inv_nonneg.mpr hR.le) hinner)
  have hη_lip : ∀ y ∈ Y, ∀ z ∈ sphere y R, LipschitzOnWith ⟨c_w, hc_w_nn⟩ (η y z) (closure Ω) := by
    intro y _ z hz
    have hξ : ‖R⁻¹ • (y - z)‖ = 1 := by
      have h := mem_sphere.mp hz; rw [dist_eq_norm, norm_sub_rev] at h
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, h, inv_mul_cancel₀ hR.ne']
    refine LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hsub : η y z x₁ - η y z x₂ = c_w * ⟪R⁻¹ • (y - z), x₁ - x₂⟫_ℝ := by
      simp only [η, ← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
    rw [hsub, abs_mul, abs_of_nonneg hc_w_nn]
    calc c_w * |⟪R⁻¹ • (y - z), x₁ - x₂⟫_ℝ|
        ≤ c_w * (‖R⁻¹ • (y - z)‖ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hc_w_nn
      _ = c_w * ‖x₁ - x₂‖ := by rw [hξ, one_mul]
  have hη_sup : ∀ y ∈ Y, ∀ z ∈ sphere y R,
      Viscosity.IsSupersolutionOn Ω (eigOp iN p 0 f) (η y z) := by
    intro y _ z hz
    set ξ : Euc N := R⁻¹ • (y - z)
    have hξ : ‖ξ‖ = 1 := by
      have h := mem_sphere.mp hz; rw [dist_eq_norm, norm_sub_rev] at h
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, h, inv_mul_cancel₀ hR.ne']
    set v₀ : Euc N := c_w • ξ
    have hη_eq : η y z = fun x ↦ ⟪v₀, x⟫_ℝ + (-⟪v₀, z⟫_ℝ) := funext fun x ↦ by
      simp only [η, v₀, ξ, real_inner_smul_left, inner_sub_right]; ring
    have hη_cd2 : ContDiffOn ℝ 2 (η y z) Ω := by
      rw [hη_eq]
      exact ((InnerProductSpace.toDual ℝ (Euc N) v₀).contDiff.add contDiff_const).contDiffOn
    have hgrad : ∀ x : Euc N, ∇ (η y z) x = v₀ := fun x ↦ by
      rw [hη_eq, gradient]
      have hfd : HasFDerivAt (fun w : Euc N ↦ ⟪v₀, w⟫_ℝ + (-⟪v₀, z⟫_ℝ))
          (InnerProductSpace.toDual ℝ (Euc N) v₀) x :=
        ((InnerProductSpace.toDual ℝ (Euc N) v₀).hasFDerivAt).add_const _
      rw [hfd.fderiv]; simp
    have hhess : ∀ x : Euc N, TauCeti.hessianOperator (η y z) x = 0 := fun x ↦ by
      rw [← TauCeti.fderiv_gradient, show ∇ (η y z) = fun _ ↦ v₀ from funext hgrad]; simp
    rw [Viscosity.isSupersolutionOn_iff_classical hΩ_open hη_cd2
      (isDegenerateElliptic_eigOp iN p 0 f)]
    intro x hx
    rw [eigOp_apply, hgrad x, hhess x, eigVal_def, Viscosity.orderedEig_zero, zero_mul, add_zero,
      neg_zero, zero_add]
    have hv₀_norm : ‖v₀‖ = c_w := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_w_nn, hξ, mul_one]
    rw [hv₀_norm, hc_w_pow]
    linarith [hf_le x hx]
  let w : Euc N → ℝ := fun x ↦ sInf ((fun g : Euc N → ℝ ↦ g x) '' ℱ_w)
  have hw_nn : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx ↦
    le_csInf (hℱw_ne.image _) (by
      rintro _ ⟨g, ⟨y, hy, z, hz, rfl⟩, rfl⟩; exact hη_nn y hy z hz x hx)
  have hw_lip : LipschitzOnWith ⟨c_w, hc_w_nn⟩ w (closure Ω) :=
    lipschitzOnWith_sInf hℱw_ne
      (by rintro _ ⟨y, hy, z, hz, rfl⟩; exact hη_lip y hy z hz)
      fun x hx ↦ ⟨0, by rintro _ ⟨g, ⟨y, hy, z, hz, rfl⟩, rfl⟩; exact hη_nn y hy z hz x hx⟩
  have hw_cont : ContinuousOn w (closure Ω) := hw_lip.continuousOn
  have hw_fr : ∀ x ∈ frontier Ω, w x = 0 := fun x hx ↦ by
    obtain ⟨y, hyY, hxs⟩ := exists_mem_sphere_of_mem_frontier_iInter_ball hΩ_open hΩ_eq hx
    have hle : w x ≤ η y x x :=
      csInf_le ⟨0, by rintro _ ⟨g, ⟨y', hy', z', hz', rfl⟩, rfl⟩
                      exact hη_nn y' hy' z' hz' x (frontier_subset_closure hx)⟩
        ⟨η y x, ⟨y, hyY, x, hxs, rfl⟩, rfl⟩
    have h0 : η y x x = 0 := by simp [η]
    exact le_antisymm (hle.trans_eq h0) (hw_nn x (frontier_subset_closure hx))
  have hw_sup0 : Viscosity.IsSupersolutionOn Ω (eigOp iN p 0 f) w :=
    Viscosity.isSupersolutionOn_sInf_of_lsc hΩ_open (continuousOn_eigOp iN hp0 0 hf_cont) hℱw_ne
      (by rintro _ ⟨y, hy, z, hz, rfl⟩
          exact ((hη_lip y hy z hz).continuousOn.mono subset_closure).lowerSemicontinuousOn)
      (by rintro _ ⟨y, hy, z, hz, rfl⟩; exact hη_sup y hy z hz)
      (fun x hx ↦ ⟨Ω, hΩ_open.mem_nhds hx, 0, by
        rintro _ ⟨y, hy, z, hz, rfl⟩ w' hw'
        exact hη_nn y hy z hz w' (subset_closure hw'.1)⟩)
      (hw_cont.mono subset_closure).lowerSemicontinuousOn
  -- Step 2: Lower barrier $v \le 0$ vanishing on $\partial\Omega$.
  have hv_ex : ∃ v : Euc N → ℝ,
      ContinuousOn v (closure Ω) ∧ (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ closure Ω, v x ≤ 0) ∧ Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 f) v := by
    rcases eq_or_lt_of_le hMneg with hMn0 | hMn_pos
    · refine ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl,
        isSubsolutionOn_const_eigOp hΩ_open iN hp0 fun x hx ↦ ?_⟩
      have h := hf_ge x hx; rw [← hMn0] at h; linarith
    · have hRM : R * Mneg ^ ((p - 1) / p) < integralConst p := by
        have hlt := hR_lt hMn_pos
        rw [topBallThreshold_def, lt_div_iff₀ (Real.rpow_pos_of_pos hMn_pos _)] at hlt
        exact hlt
      obtain ⟨u₀, _, _, ⟨L₀, hL₀⟩, hu₀_fr, hu₀_le, _, _, hu₀_dir⟩ :=
        exists_radial_dirichlet_ball_lambdaN_const_neg hN hp hMn_pos hR hRM
      have hu₀_sub := (isDirichletSolution_iff.mp hu₀_dir).2.1.1
      let ℱ_v : Set (Euc N → ℝ) := {g | ∃ y ∈ Y, g = fun x ↦ u₀ (x - y)}
      have hℱv_ne : ℱ_v.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hY_ne; exact ⟨fun x ↦ u₀ (x - y₀), y₀, hy₀, rfl⟩
      have hgv_le : ∀ y ∈ Y, ∀ x ∈ closure Ω, u₀ (x - y) ≤ 0 := fun y hy x hx ↦
        hu₀_le (x - y) (by simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx)
      have hgv_lip : ∀ y ∈ Y, LipschitzOnWith L₀ (fun x ↦ u₀ (x - y)) (closure Ω) := fun y hy ↦
        LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
          have h1 : x₁ - y ∈ closedBall (0 : Euc N) R := by
            simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx₁
          have h2 : x₂ - y ∈ closedBall (0 : Euc N) R := by
            simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx₂
          simpa [dist_eq_norm] using hL₀.dist_le_mul (x₁ - y) h1 (x₂ - y) h2
      have hgv_sub : ∀ y ∈ Y,
          Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 f) (fun x ↦ u₀ (x - y)) := by
        intro y hy
        have htr := isSubsolutionOn_eigOp_comp_add iN p 0 hu₀_sub (-y)
        have hpre : (· + (-y)) ⁻¹' ball (0 : Euc N) R = ball y R := by
          ext z; simp [mem_ball, dist_eq_norm, ← sub_eq_add_neg]
        rw [hpre] at htr
        have hsubΩ : Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 (fun _ ↦ -Mneg))
            (fun x ↦ u₀ (x - y)) :=
          (htr.mono hΩ_open (hΩ_sub y hy)).congr (fun _ _ _ _ _ ↦ rfl)
            fun z _ ↦ by simp [sub_eq_add_neg]
        intro x hx φ hφ ht
        have hres := hsubΩ x hx φ hφ ht
        simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hres ⊢
        linarith [hf_ge x hx]
      let v : Euc N → ℝ := fun x ↦ sSup ((fun g : Euc N → ℝ ↦ g x) '' ℱ_v)
      have hv_le : ∀ x ∈ closure Ω, v x ≤ 0 := fun x hx ↦
        csSup_le (hℱv_ne.image _) (by rintro _ ⟨g, ⟨y, hy, rfl⟩, rfl⟩; exact hgv_le y hy x hx)
      have hv_lip : LipschitzOnWith L₀ v (closure Ω) :=
        lipschitzOnWith_sSup hℱv_ne
          (by rintro _ ⟨y, hy, rfl⟩; exact hgv_lip y hy)
          fun x hx ↦ ⟨0, by rintro _ ⟨g, ⟨y, hy, rfl⟩, rfl⟩; exact hgv_le y hy x hx⟩
      have hv_cont : ContinuousOn v (closure Ω) := hv_lip.continuousOn
      have hv_fr : ∀ x ∈ frontier Ω, v x = 0 := fun x hx ↦ by
        obtain ⟨y, hyY, hxs⟩ := exists_mem_sphere_of_mem_frontier_iInter_ball hΩ_open hΩ_eq hx
        have hge : u₀ (x - y) ≤ v x :=
          le_csSup ⟨0, by rintro _ ⟨g, ⟨y', hy', rfl⟩, rfl⟩
                          exact hgv_le y' hy' x (frontier_subset_closure hx)⟩
            ⟨fun z ↦ u₀ (z - y), ⟨y, hyY, rfl⟩, rfl⟩
        have h0 : u₀ (x - y) = 0 := hu₀_fr (x - y) (by
          rw [frontier, closure_ball (0 : Euc N) hR.ne', isOpen_ball.interior_eq,
            closedBall_sdiff_ball]
          simpa [mem_sphere, dist_eq_norm] using hxs)
        exact le_antisymm (hv_le x (frontier_subset_closure hx)) (h0 ▸ hge)
      have hv_sub0 : Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 f) v :=
        Viscosity.isSubsolutionOn_sSup_of_usc hΩ_open (continuousOn_eigOp iN hp0 0 hf_cont) hℱv_ne
          (by rintro _ ⟨y, hy, rfl⟩
              exact ((hgv_lip y hy).continuousOn.mono subset_closure).upperSemicontinuousOn)
          (by rintro _ ⟨y, hy, rfl⟩; exact hgv_sub y hy)
          (fun x hx ↦ ⟨Ω, hΩ_open.mem_nhds hx, 0, by
            rintro _ ⟨y, hy, rfl⟩ z hz; exact hgv_le y hy z (subset_closure hz.1)⟩)
          (hv_cont.mono subset_closure).upperSemicontinuousOn
      exact ⟨v, hv_cont, hv_fr, hv_le, hv_sub0⟩
  obtain ⟨v, hv_cont, hv_fr, hv_le, hv_sub0⟩ := hv_ex
  refine ⟨v, w, hv_cont, hw_cont, hv_fr, hw_fr, fun x hx ↦ ⟨hv_le x hx, hw_nn x hx⟩,
    fun γ hγ ↦ ?_⟩
  have hv_subγ : Viscosity.IsSubsolutionOn Ω (eigOp iN p γ f) v := fun x hx φ hφ ht ↦ by
    have h := hv_sub0 x hx φ hφ ht
    simp only [eigOp_apply, zero_mul, add_zero] at h ⊢
    linarith [mul_nonpos_of_nonneg_of_nonpos hγ.le (hv_le x (subset_closure hx))]
  have hw_supγ : Viscosity.IsSupersolutionOn Ω (eigOp iN p γ f) w := fun x hx φ hφ ht ↦ by
    have h := hw_sup0 x hx φ hφ ht
    simp only [eigOp_apply, zero_mul, add_zero] at h ⊢
    linarith [mul_nonneg hγ.le (hw_nn x (subset_closure hx))]
  exact existsUnique_dirichlet_eigOp_of_barriers hΩ_open hΩ_bdd iN hp0 hγ hf_cont hv_cont hw_cont
    (fun x hx ↦ (hv_le x hx).trans (hw_nn x hx)) hv_subγ hw_supγ hv_fr hw_fr

/-- **Corollary 5.18** (`cor6lug26`): under the same hypotheses as Proposition 5.16 (all $p > 1$,
uniformly convex $\Omega = \bigcap_{y \in Y} B_R(y)$ with $R < \mathrm{topBallThreshold}\ p\ M_-$
when $M_- > 0$), the undamped ($\gamma = 0$) Dirichlet problem $-\lambda_N(D^2 u) + |Du|^p = f$
in $\Omega$, $u = 0$ on $\partial\Omega$ admits a viscosity solution $u \in C(\overline\Omega)$. -/
theorem exists_dirichlet_lambdaN_zero_uniformConvex {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    {Mpos Mneg : ℝ} (hMpos : 0 ≤ Mpos) (hMneg : 0 ≤ Mneg)
    (hf_le : ∀ x ∈ Ω, f x ≤ Mpos) (hf_ge : ∀ x ∈ Ω, -Mneg ≤ f x)
    {Y : Set (EuclideanSpace ℝ (Fin N))} (hY_ne : Y.Nonempty) {R : ℝ} (hR : 0 < R)
    (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    (hR_lt : 0 < Mneg → R < topBallThreshold p Mneg) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 f u := by
  obtain ⟨v, w, hv_cont, hw_cont, hv_fr, hw_fr, _, hsol⟩ :=
    existsUnique_dirichlet_lambdaN_uniformConvex hN hΩ_open hΩ_bdd hΩ_ne hp hf_cont hMpos hMneg
      hf_le hf_ge hY_ne hR hΩ_eq hR_lt
  let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ inv_pos.mpr (by positivity)
  have hγ_lim : Tendsto γ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let u : ℕ → Euc N → ℝ := fun n ↦ Classical.choose (hsol (γ n) (hγ_pos n))
  have hu_spec : ∀ n, IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p (γ n) f (u n) ∧
      ∀ x ∈ closure Ω, v x ≤ u n x ∧ u n x ≤ w x := fun n ↦
    ⟨(Classical.choose_spec (hsol (γ n) (hγ_pos n))).1,
      (Classical.choose_spec (hsol (γ n) (hγ_pos n))).2.1⟩
  have hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf :=
    ⟨max Mpos Mneg, fun x hx ↦ abs_le.mpr
      ⟨by linarith [hf_ge x hx, le_max_right Mpos Mneg],
       (hf_le x hx).trans (le_max_left Mpos Mneg)⟩⟩
  obtain ⟨_, uLim, _, _, huLim_sol, _⟩ := exists_subseq_tendsto_dirichlet_of_barriers hN hΩ_open
    hΩ_bdd hp hf_cont hf_bdd (fun n ↦ (hγ_pos n).le) hγ_lim (fun n ↦ (hu_spec n).1)
    hv_cont hw_cont hv_fr hw_fr (fun n ↦ (hu_spec n).2)
  exact ⟨uLim, huLim_sol⟩

end UniformConvexDirichlet

end Papers.arxiv_2608_02198
