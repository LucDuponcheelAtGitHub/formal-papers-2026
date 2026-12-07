module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.DirichletResolvent
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Papers.arxiv_2601_06681.FunctionSpaces
public import TauCeti.Analysis.PDE.DirichletProblem

import PaperLib.Analysis.EllipticPDE.DirichletExistence
import PaperLib.Analysis.EllipticPDE.DirichletLocal
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Elliptic Water Resolvent, Profile $W(v)$, and Lipschitz Continuity (`arXiv:2601.06681v2`)

This module formalizes the elliptic water resolvent, existence/uniqueness, maximum principle, and
local Lipschitz continuity from Section 3.1 of Tadej, Martinez-Garcia, and Hecht
(`arXiv:2601.06681v2`), proved under standard Lean axioms:

- **Elliptic water resolvent and profile $W(v)$**: for any bounded $C^{1,1}$ domain
  $\Omega \subset \mathbb{R}^n$ ($n \ge 1$), $d_w > 0$, $A \in \mathbb{R}$, and
  $v \in C_{0,\Omega}(\mathbb{R}^n)$, $-d_w \Delta u + (v^2 + 1) u = g$ in $\Omega$,
  $u|_{\partial\Omega} = 0$ admits a unique weak solution in $W^{1,2}_0(\Omega)$ and strong
  solution in $W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)$ ($1 < p < \infty$), represented by
  `waterResolvent : CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))` with
  $\|S_v\| \le 1$ via Stampacchia truncation. Setting $g = A \mathbf{1}_\Omega$ defines
  `waterProfile`, with $0 \le W(v) \le A$ when $A \ge 0$.
- **Lipschitz continuity on $B_R \subset C_{0,\Omega}(\mathbb{R}^n)$**:
  $\|W(v_1) - W(v_2)\|_\infty \le 2 |A| R \|v_1 - v_2\|_\infty$ for $\|v_1\|, \|v_2\| \le R$.
- **Topological boundary nonemptiness**: `frontier_nonempty_of_isC11Domain` for bounded nonempty
  open $C^{1,1}$ domains $\Omega \subset \mathbb{R}^n$ ($n \ge 1$).

See `WaterProfileRegularity` for higher Fr\'echet differentiability ($C^2$ and $C^\infty$) of $W$
and $f$, as well as the singular-limit $d_w \to 0^+$ analysis.

## Main declarations

- `frontier_nonempty_of_isC11Domain`
- `existsUnique_isWeakSolutionDirichlet_water`, `existsUnique_strongWater_w2p`
- `waterResolvent`, `norm_waterResolvent_apply_le`, `opNorm_waterResolvent_le`,
  `waterResolvent_ae_eq_weak`, `dirichletC0ToL2_waterResolvent_eq`,
  `eq_waterResolvent_of_isWeakSolution`, `exists_strongWkp2_waterResolvent`,
  `waterResolvent_le_of_le`, `waterResolvent_extendZero_le_of_le`, `waterResolvent_nonneg`,
  `waterResolvent_extendZero_nonneg`, `waterResolvent_second_resolvent_eq`
- `waterProfile`, `waterProfile_def`, `existsUnique_waterProfile_weak`,
  `existsUnique_waterProfile_strong`, `waterProfile_nonneg`, `waterProfile_extendZero_nonneg`,
  `waterProfile_le`, `waterProfile_extendZero_le`, `norm_waterProfile_le`,
  `norm_waterProfile_le_of_nonneg`
- `waterProfile_sub_eq`, `norm_waterProfile_sub_le`, `norm_waterProfile_sub_le_of_nonneg`,
  `lipschitzOnWith_waterProfile_closedBall`

## Source correspondence

- `main.tex` Section 3.1:
  - `\label{lem:existence_of_inhomogeneous_elliptic_v}` (resolvent, $W(v)$, and bounds).
  - `\label{lem:stationary_v_lipschitz_constant}` (local Lipschitz continuity of $W(v)$).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped Distributions ENNReal Gradient NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti TauCeti.PDE TauCeti.PDE.DirichletW2p

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private Sobolev, Morrey, and Stampacchia maximum-principle helpers -/

section PrivateHelpers

private lemma fact_one_le_nat_succ (n : ℕ) : Fact (1 ≤ ((n + 1 : ℕ) : ℝ≥0∞)) :=
  ⟨by exact_mod_cast Nat.succ_pos n⟩

attribute [local instance] fact_one_le_nat_succ

/-- Every nonempty bounded open $C^{1,1}$ domain in $\mathbb{R}^n$ ($n \ge 1$) has nonempty
topological boundary $\partial\Omega$. -/
theorem frontier_nonempty_of_isC11Domain {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω) : (frontier Ω).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty; by_contra hfr_e; rw [not_nonempty_iff_eq_empty] at hfr_e
  have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun x hx ↦ by
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
    rw [hfr_e] at hxfr; exact hxfr
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ.isOpen⟩ ⟨z₀, hz₀⟩
  have hbdd := hΩ.isBounded; rw [huniv] at hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hle := hR ((|R| + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one] at hle
  linarith [le_abs_self R]

private lemma waterMass_meas {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : CZeroOmega Ω) :
    AEStronglyMeasurable (fun x ↦ v x ^ 2 + 1)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((v.continuousOn.pow 2).add continuousOn_const).aestronglyMeasurable Ω.isOpen.measurableSet

private lemma waterMass_norm_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : CZeroOmega Ω)
    (x : EuclideanSpace ℝ (Fin n)) : ‖v x ^ 2 + 1‖ ≤ ‖v‖ ^ 2 + 1 := by
  have hvx : v x ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [v.norm_apply_le x, sq_abs (v x), abs_nonneg (v x), norm_nonneg v]
  rw [Real.norm_of_nonneg (by positivity)]; linarith

private lemma waterElliptic {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) {d_w : ℝ}
    (hd_w : 0 < d_w) : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) d_w d_w :=
  uniformlyEllipticOn_const_smul_one_self (Ω : Set (EuclideanSpace ℝ (Fin n))) hd_w

private lemma waterEnergy_memLp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {d_w : ℝ}
    (hd_w : 0 < d_w) (v : CZeroOmega Ω) :
    MemLp (fun x ↦ energyIntegrand (d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (v x ^ 2 + 1))
      ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  memLp_energyIntegrand_of_bounds (beta := (0 : ℝ)) (gamma := ‖v‖ ^ 2 + 1)
    (waterElliptic Ω hd_w).upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    (waterMass_meas v) (fun _ hx η ξ ↦ (waterElliptic Ω hd_w).upper_bound hx η ξ)
    (fun _ _ ↦ by simp) fun x _ ↦ waterMass_norm_le v x

private lemma continuous_le_of_ae_le_on_open {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), g x ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) : g x ≤ M := by
  by_contra hlt; push Not at hlt
  have hpos := (Ω.isOpen.inter (isOpen_lt continuous_const hg)).measure_pos volume ⟨x, hx, hlt⟩
  have hzero : volume ((Ω : Set _) ∩ {y | M < g y}) = 0 := by
    rw [Set.inter_comm, ← Measure.restrict_apply' Ω.isOpen.measurableSet,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hylt; exact absurd hylt (not_lt.2 hy)
  exact hpos.ne' hzero

private lemma exists_continuous_zero_compl_of_w1p0 {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} {q : ℝ≥0} [Fact (1 ≤ p)]
    (hpq : p = (q : ℝ≥0∞)) (hq : (Module.finrank ℝ E : ℝ≥0) < q) {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Omega : Opens E} (hΩb : Bornology.IsBounded (Omega : Set E))
    {u : W1p mu Omega p} (hu0 : u ∈ w1p0Submodule mu Omega p) :
    ∃ ū : E → ℝ, Continuous ū ∧
      (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] ū ∧ ∀ z, z ∉ (Omega : Set E) → ū z = 0 := by
  subst hpq
  let ext : W1p0 mu Omega (q : ℝ≥0∞) →L[ℝ] W1p mu ⊤ (q : ℝ≥0∞) :=
    (w1p0Submodule mu ⊤ (q : ℝ≥0∞)).toSubmodule.subtypeL.comp (W1p0.extendByZeroL le_top)
  let rep : W1p0 mu Omega (q : ℝ≥0∞) → E → ℝ := fun v ↦ W1p.morreyRepresentative (ext v) hq
  obtain ⟨R, hR⟩ := hΩb.isCompact_closure.isBounded.subset_closedBall (0 : E)
  let x₀ : E := ((max R 0 + 1) / ‖v₀‖) • v₀
  have hx₀_out : x₀ ∈ (closure (Omega : Set E))ᶜ := fun hmem ↦ by
    have hle : ‖x₀‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
    have hnorm : ‖x₀‖ = max R 0 + 1 := by
      dsimp only [x₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_pos_iff.2 hv₀).ne']
    linarith [le_max_left R 0]
  have hrep_x₀ : ∀ v : W1p0 mu Omega (q : ℝ≥0∞), rep v x₀ = 0 := fun v ↦ by
    by_contra hne
    have hopen : IsOpen ((closure (Omega : Set E))ᶜ ∩ {x | rep v x ≠ 0}) :=
      isClosed_closure.isOpen_compl.inter
        (isOpen_ne_fun (W1p.continuous_morreyRepresentative (ext v) hq) continuous_const)
    have hpos := hopen.measure_pos mu ⟨x₀, hx₀_out, hne⟩
    have hzero : mu ((closure (Omega : Set E))ᶜ ∩ {x | rep v x ≠ 0}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [W1p.value_ae_eq_morreyRepresentative (ext v) hq,
        W1p0.value_extendByZeroL_ae_eq_zero_compl v] with x h1 h2 ⟨hx, hxg⟩
      exact hxg (by dsimp only [rep]; rw [← h1]; exact h2 (fun hxΩ ↦ hx (subset_closure hxΩ)))
    exact hpos.ne' hzero
  have hrep_sub : ∀ v w : W1p0 mu Omega (q : ℝ≥0∞), ∀ z, rep (v - w) z = rep v z - rep w z :=
    fun v w z ↦ by
      dsimp only [rep]; rw [map_sub ext v w]
      have h1 : ext v - ext w = ext v + (-1 : ℝ) • ext w := by rw [neg_one_smul, sub_eq_add_neg]
      rw [h1, W1p.morreyRepresentative_add hq _ _, W1p.morreyRepresentative_smul hq (-1 : ℝ) _]
      simp [sub_eq_add_neg]
  have hrep_zero_compl : ∀ z, z ∉ (Omega : Set E) → rep ⟨u, hu0⟩ z = 0 := fun z hz ↦ by
    let S : Set (W1p mu Omega (q : ℝ≥0∞)) :=
      {w | ∃ hw : w ∈ w1p0Submodule mu Omega (q : ℝ≥0∞), rep ⟨w, hw⟩ z = 0}
    suffices huS : u ∈ S by obtain ⟨_, hval⟩ := huS; exact hval
    have htest : ∀ phi : 𝓓(Omega, ℝ), W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi ∈ S :=
      fun phi ↦ by
        refine ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule phi, ?_⟩
        let vφ : W1p0 mu Omega (q : ℝ≥0∞) :=
          ⟨W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
        have hae_phi : rep vφ =ᵐ[mu] (phi : E → ℝ) := by
          have hval_ext : (W1p.value (ext vφ) : E → ℝ) =ᵐ[mu] (Omega : Set E).indicator
              (W1p.value (W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi) : E → ℝ) := by
            change (W1p.value (W1p0.extendByZeroL le_top vφ : W1p mu ⊤ (q : ℝ≥0∞)) : E → ℝ)
              =ᵐ[mu] _
            rw [W1p0.value_extendByZeroL]; simpa only [Opens.coe_top, Measure.restrict_univ] using
              coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
                (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) _
          filter_upwards [(W1p.value_ae_eq_morreyRepresentative (ext vφ) hq).symm, hval_ext,
            (ae_restrict_iff' Omega.isOpen.measurableSet).1 (W1p.value_ofTestFunctionₗ_ae
              (mu := mu) (Omega := Omega) (p := (q : ℝ≥0∞)) phi)] with x h1 h2 h3
          dsimp only [rep]; rw [h1, h2]; by_cases hxΩ : x ∈ (Omega : Set E)
          · rw [indicator_of_mem hxΩ, h3 hxΩ]
          · rw [indicator_of_notMem hxΩ]
            exact (image_eq_zero_of_notMem_tsupport (fun hx ↦ hxΩ (phi.tsupport_subset hx))).symm
        have heq_phi := (Continuous.ae_eq_iff_eq mu
          (W1p.continuous_morreyRepresentative (ext vφ) hq) phi.contDiff.continuous).1 hae_phi
        change W1p.morreyRepresentative (ext vφ) hq z = 0; rw [heq_phi]
        exact image_eq_zero_of_notMem_tsupport (fun hx ↦ hz (phi.tsupport_subset hx))
    have hcl : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]; intro seq w hseq hlim
      have hw0 := (w1p0Submodule mu Omega (q : ℝ≥0∞)).isClosed.mem_of_tendsto hlim
        (Eventually.of_forall fun k ↦ (hseq k).1)
      refine ⟨hw0, ?_⟩
      let w0 : W1p0 mu Omega (q : ℝ≥0∞) := ⟨w, hw0⟩
      let seq0 : ℕ → W1p0 mu Omega (q : ℝ≥0∞) := fun k ↦ ⟨seq k, (hseq k).1⟩
      have h0 : Tendsto (fun k ↦ ‖W1p.gradient (ext (w0 - seq0 k))‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (W1p.norm_gradient_le _).trans
          (ext.le_opNorm (w0 - seq0 k))) (by
            simpa only [mul_zero, norm_zero, sub_self, show ∀ k, ‖w0 - seq0 k‖ = ‖w - seq k‖ from
              fun _ ↦ rfl] using (((tendsto_const_nhds (x := w)).sub hlim).norm).const_mul ‖ext‖)
      let α : ℝ≥0 := 1 - (Module.finrank ℝ E : ℝ≥0) / q
      let C_M : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ E + 1) /
          (Module.finrank ℝ E * mu.real (ball 0 1)) * (Module.finrank ℝ E * mu.real (ball 0 1) *
            (q - 1) / (q - Module.finrank ℝ E)) ^ (1 - 1 / (q : ℝ)) *
          2 ^ (1 - Module.finrank ℝ E / (q : ℝ)))
      have hholder_le : ∀ k, edist (rep w0 z) 0 ≤ ((C_M : ℝ≥0∞) *
          (‖W1p.gradient (ext (w0 - seq0 k))‖₊ : ℝ≥0∞)) * edist z x₀ ^ (α : ℝ) := fun k ↦ by
        have hh := W1p.holderWith_morreyRepresentative (ext (w0 - seq0 k)) hq z x₀
        have hk0 : W1p.morreyRepresentative (ext (seq0 k)) hq z = 0 := (hseq k).2
        have hz_eq : W1p.morreyRepresentative (ext (w0 - seq0 k)) hq z = rep w0 z := by
          have hs := hrep_sub w0 (seq0 k) z; dsimp only [rep] at hs ⊢; rw [hs, hk0, sub_zero]
        rw [hz_eq, show W1p.morreyRepresentative (ext (w0 - seq0 k)) hq x₀ = 0 from
          hrep_x₀ (w0 - seq0 k)] at hh
        simpa only [ENNReal.coe_mul] using hh
      have hrhs : Tendsto (fun k ↦ ((C_M : ℝ≥0∞) *
          (‖W1p.gradient (ext (w0 - seq0 k))‖₊ : ℝ≥0∞)) * edist z x₀ ^ (α : ℝ)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun k ↦ ‖W1p.gradient (ext (w0 - seq0 k))‖₊) atTop (𝓝 0) :=
          NNReal.tendsto_coe.1 (by simpa only [coe_nnNorm, NNReal.coe_zero] using h0)
        have h2 := ENNReal.Tendsto.const_mul (a := (C_M : ℝ≥0∞)) (ENNReal.tendsto_coe.2 hsub)
          (Or.inr ENNReal.coe_ne_top)
        simpa only [ENNReal.coe_zero, mul_zero, zero_mul] using ENNReal.Tendsto.mul_const h2
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (NNReal.coe_nonneg α) (edist_ne_top z x₀)))
      exact edist_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs
        hholder_le) zero_le)
    exact w1p0Submodule_subset_of_isClosed hcl htest hu0
  refine ⟨rep ⟨u, hu0⟩, W1p.continuous_morreyRepresentative _ hq, ?_, hrep_zero_compl⟩
  have hval_ext : (W1p.value (ext ⟨u, hu0⟩) : E → ℝ) =ᵐ[mu.restrict Omega]
      (W1p.value u : E → ℝ) := by
    change (W1p.value (W1p0.extendByZeroL le_top ⟨u, hu0⟩ : W1p mu ⊤ (q : ℝ≥0∞)) : E → ℝ)
      =ᵐ[mu.restrict Omega] _
    rw [W1p0.value_extendByZeroL]; simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) _
  exact hval_ext.symm.trans (ae_restrict_of_ae (μ := mu) (s := (Omega : Set E))
    (W1p.value_ae_eq_morreyRepresentative (ext ⟨u, hu0⟩) hq))

private lemma strongNonDivergenceOp_smul_one_eq_trace {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (d_w : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 c u x =
      d_w * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u x) +
        c x * Wkp.value 2 u x := by
  rw [strongNonDivergenceOp_apply]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u x) =
      ∑ i : Fin n, ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, real_inner_comm]; rfl
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      d_w * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u x) := by
    rw [htr, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.one_apply]
  rw [hsum, Pi.zero_apply, inner_zero_left, add_zero]

private lemma isWeakSolutionDirichlet_of_strongNonDivergenceOp {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω)
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)
    (hstrong : strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) u.1 =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -g x) :
    IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) g ⟨Wkp.firstOrder 1 u.1, mem_zeroTraceW2pSubmodule.1 u.2⟩ := by
  have hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (v x ^ 2 + 1)) ⊤
      (volume.restrict (Ω : Set _)) := waterEnergy_memLp hd_w v
  rw [isWeakSolutionDirichlet_iff_forall_testFunction hcoeff]; intro φ
  let u₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 := Wkp.firstOrder 1 u.1
  have hu₁_val : W1p.value u₁ = Wkp.value 2 u.1 := Wkp.value_firstOrder 1 u.1
  have hgreen := (W1p.hasWeakFDerivOn u₁).integral_laplacian_smul_eq_neg_integral_inner φ
  have htrace := Wkp.integral_laplacian_smul_value_eq u.1 φ; rw [← hu₁_val] at htrace
  have hinner_eq : ∫ x in (Ω : Set _), ⟪∇ (φ : _ → ℝ) x, W1p.gradient u₁ x⟫_ℝ =
      - ∫ x in (Ω : Set _), (φ : _ → ℝ) x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u.1 x) := by
    have hs1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (Ω : Set _))
      (f := fun x ↦ ⟪∇ (φ : _ → ℝ) x, W1p.gradient u₁ x⟫_ℝ) fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), inner_zero_left]
    have hs2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (Ω : Set _))
      (f := fun x ↦ (φ : _ → ℝ) x •
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u.1 x))
      fun x hx ↦ by simp [φ.zero_on_compl hx]
    simp only [smul_eq_mul] at hgreen htrace hs2; rw [hs1, hs2]; linarith [hgreen, htrace]
  have hφ2 := φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    (p := 2) (μ := volume.restrict (Ω : Set _))
  have hint1 : Integrable (fun x ↦ d_w * ⟪∇ (φ : _ → ℝ) x, W1p.gradient u₁ x⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    (((φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      φ.hasCompactSupport.gradient (p := 2) (μ := volume.restrict (Ω : Set _))).integrable_inner
        (Lp.memLp (W1p.gradient u₁))).const_mul d_w
  have hm_top : MemLp (fun x ↦ v x ^ 2 + 1) ⊤ (volume.restrict (Ω : Set _)) :=
    memLp_top_of_bound (waterMass_meas v) (‖v‖ ^ 2 + 1) (ae_of_all _ (waterMass_norm_le v))
  have hvu : MemLp (fun x ↦ (v x ^ 2 + 1) * Wkp.value 2 u.1 x) 2
      (volume.restrict (Ω : Set _)) := hm_top.fun_mul (Lp.memLp (Wkp.value 2 u.1))
  have hint2 : Integrable (fun x ↦ (v x ^ 2 + 1) * Wkp.value 2 u.1 x * (φ : _ → ℝ) x)
      (volume.restrict (Ω : Set _)) := hvu.integrable_mul hφ2
  have hint_tr : Integrable (fun x ↦ d_w * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (Wkp.iteratedGradient 1 u.1 x) * (φ : _ → ℝ) x) (volume.restrict (Ω : Set _)) := by
    have hcomp := (traceCLM ℝ (EuclideanSpace ℝ (Fin n))).comp_memLp (Wkp.iteratedGradient 1 u.1)
    exact (((by simpa only [Function.comp_def, traceCLM_apply] using hcomp :
      MemLp (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (Wkp.iteratedGradient 1 u.1 x)) 2 _).const_mul d_w).integrable_mul hφ2)
  have heq_lhs : energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ v x ^ 2 + 1) u₁ (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set _), (d_w * ⟪∇ (φ : _ → ℝ) x, W1p.gradient u₁ x⟫_ℝ +
        (v x ^ 2 + 1) * Wkp.value 2 u.1 x * (φ : _ → ℝ) x) := by
    rw [energyFormH1_def]; refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hxg hxv
    simp only [energyIntegrand_apply, jetField_apply, W1p.gradient_ofTestFunctionₗ, hxg, hxv,
      driftForm_apply, Pi.zero_apply, zero_mul, add_zero, massForm_apply, hu₁_val,
      matrixBilinearForm_apply, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_zero, dotProduct_zero]
    rw [dotProduct_comm]
  rw [heq_lhs, integral_add hint1 hint2, integral_const_mul, hinner_eq]
  have h1 : d_w * ∫ x in (Ω : Set _), (φ : _ → ℝ) x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u.1 x) =
      ∫ x in (Ω : Set _), d_w * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (Wkp.iteratedGradient 1 u.1 x) * (φ : _ → ℝ) x := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hint_tr_neg : Integrable (fun x ↦ -(d_w * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (Wkp.iteratedGradient 1 u.1 x) * (φ : _ → ℝ) x)) (volume.restrict (Ω : Set _)) :=
    hint_tr.neg
  rw [mul_neg, h1, ← integral_neg, ← integral_add hint_tr_neg hint2]
  refine integral_congr_ae ?_; filter_upwards [hstrong] with x hx
  have hst := strongNonDivergenceOp_smul_one_eq_trace d_w (fun y ↦ -(v y ^ 2 + 1)) u.1 x
  rw [hx] at hst; dsimp only at hst; linear_combination ((φ : _ → ℝ) x) * hst

private lemma stampacchia_garding_nonneg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω)
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    0 ≤ energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1 - 1) w w := by
  have hc0_meas : AEStronglyMeasurable (fun x ↦ v x ^ 2 + 1 - 1)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (waterMass_meas v).sub aestronglyMeasurable_const
  have hg := (waterElliptic Ω hd_w).garding_energyFormH1_self (b := 0) (beta := 0)
    (gamma := ‖v‖ ^ 2) aestronglyMeasurable_const aestronglyMeasurable_const hc0_meas
    (fun _ _ ↦ by simp) (fun x _ ↦ by
      rw [show v x ^ 2 + 1 - 1 = v x ^ 2 by ring, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [v.norm_apply_le x, sq_abs (v x), abs_nonneg (v x), norm_nonneg v])
    (fun x _ ↦ by linarith [sq_nonneg (v x)]) w
  have hpos_g : 0 ≤ d_w / 2 * ‖W1p.gradient w‖ ^ 2 - 0 ^ 2 / (2 * d_w) * ‖W1p.value w‖ ^ 2 := by
    simp only [zero_pow two_ne_zero, zero_div, zero_mul, sub_zero]; positivity
  exact hpos_g.trans hg

private lemma stampacchia_lp_le_of_inner_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : ℝ} {u_val w_val F : Lp ℝ 2 μ}
    (hF_le : ∀ᵐ x ∂μ, F x ≤ M)
    (hw_val : ∀ᵐ x ∂μ, w_val x = max (u_val x - M) 0)
    (hinner : ⟪u_val, w_val⟫_ℝ ≤ ⟪F, w_val⟫_ℝ) :
    ∀ᵐ x ∂μ, u_val x ≤ M := by
  have hint_uw : Integrable (fun x ↦ u_val x * w_val x) μ :=
    (Lp.memLp u_val).integrable_mul (Lp.memLp w_val)
  have hint_Fw : Integrable (fun x ↦ F x * w_val x) μ :=
    (Lp.memLp F).integrable_mul (Lp.memLp w_val)
  have hint_sq : Integrable (fun x ↦ (w_val x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp w_val).norm.integrable_sq
  have hsq_le : ∫ x, (w_val x) ^ 2 ∂μ ≤ ∫ x, (u_val x - F x) * w_val x ∂μ := by
    refine integral_mono_ae hint_sq (hint_uw.sub hint_Fw |>.congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply]; ring)) ?_
    filter_upwards [hw_val, hF_le] with x hvx hFx
    rw [hvx]; by_cases hxM : M < u_val x
    · rw [max_eq_left (sub_nonneg.2 hxM.le), sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hxM.le)
    · rw [max_eq_right (sub_nonpos.2 (not_lt.1 hxM))]; simp
  have hrhs_nonpos : ∫ x, (u_val x - F x) * w_val x ∂μ ≤ 0 := by
    rw [show (fun x ↦ (u_val x - F x) * w_val x) =
        fun x ↦ u_val x * w_val x - F x * w_val x from funext fun x ↦ sub_mul _ _ _,
      integral_sub hint_uw hint_Fw]
    have hi1 : ∫ x, u_val x * w_val x ∂μ = ⟪u_val, w_val⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hi2 : ∫ x, F x * w_val x ∂μ = ⟪F, w_val⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    linarith
  have hnorm0 : ‖w_val‖ ^ 2 ≤ 0 := by
    have hself : ∫ x, (w_val x) ^ 2 ∂μ = ‖w_val‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
    linarith [hsq_le.trans hrhs_nonpos]
  have hw0 : w_val = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm0 (sq_nonneg _)))
  filter_upwards [hw_val, (Lp.ext_iff.1 hw0).trans (Lp.coeFn_zero ℝ 2 μ)] with x hx hz
  rw [hz, Pi.zero_apply] at hx
  linarith [le_max_left (u_val x - M) 0]

private lemma stampacchia_le_of_isWeakSolution {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {d_w M : ℝ} (hd_w : 0 < d_w) (hM : 0 ≤ M)
    (v : CZeroOmega Ω) {F : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hF_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), F x ≤ M)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) F u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (u : W1p volume Ω 2) x ≤ M := by
  have hcoeff := waterEnergy_memLp hd_w v
  have hc_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ v x ^ 2 + 1 - 1 := ae_of_all _ fun x ↦ by linarith [sq_nonneg (v x)]
  have hsub_c := memLp_energyIntegrand_mass_sub_const hcoeff 1
  obtain ⟨w, hw_val, hle_split⟩ :
      ∃ w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (w : W1p volume Ω 2) x = max (W1p.value (u : W1p volume Ω 2) x - M) 0) ∧
        energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v x ^ 2 + 1 - 1) (w : W1p volume Ω 2) (w : W1p volume Ω 2) ≤
        energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v x ^ 2 + 1 - 1) (u : W1p volume Ω 2) (w : W1p volume Ω 2) :=
    ⟨⟨W1p.posPartAbove ENNReal.ofNat_ne_top hM (u : W1p volume Ω 2),
      W1p.posPartAbove_mem_w1p0Submodule ENNReal.ofNat_ne_top hM u.2⟩,
      W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hM (u : W1p volume Ω 2),
      energyFormH1_posPartAbove_self_le hsub_c hc_pos hM (u : W1p volume Ω 2)⟩
  refine stampacchia_lp_le_of_inner_nonpos hF_le hw_val ?_
  have h0 := (stampacchia_garding_nonneg hd_w v (w : W1p volume Ω 2)).trans hle_split
  have hms := energyFormH1_mass_sub_const (b := 0) hcoeff 1 (u : W1p volume Ω 2)
    (w : W1p volume Ω 2)
  have heq := hu.energyFormH1_eq_dirichletForcing w
  rw [dirichletForcing_apply] at heq
  rw [hms, one_mul, heq] at h0
  linarith

private lemma stampacchia_abs_le_of_isWeakSolution {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {d_w M : ℝ} (hd_w : 0 < d_w) (hM : 0 ≤ M)
    (v : CZeroOmega Ω) {F : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hF_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |F x| ≤ M)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) F u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u : W1p volume Ω 2) x| ≤ M := by
  have hpos := stampacchia_le_of_isWeakSolution hd_w hM v
    (hF_abs.mono fun _ hx ↦ (abs_le.1 hx).2) hu
  have hu_neg : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ))
      0 (fun x ↦ v x ^ 2 + 1) (-F) (-u) := by
    rw [isWeakSolutionDirichlet_iff]; intro φ
    have heq := (isWeakSolutionDirichlet_iff F u).1 hu φ
    rw [Submodule.coe_neg, energyFormH1_neg_left, heq, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg F] with x hx; rw [hx, Pi.neg_apply, neg_mul]
  have hneg := stampacchia_le_of_isWeakSolution hd_w hM v (by
    filter_upwards [hF_abs, Lp.coeFn_neg F] with x hx hnx
    rw [hnx, Pi.neg_apply]; linarith [(abs_le.1 hx).1]) hu_neg
  filter_upwards [hpos, hneg, W1p.value_neg_ae (u : W1p volume Ω 2)] with x h1 h2 h3
  rw [Submodule.coe_neg] at h2
  have hcoe : (W1p.value (-(u : W1p volume Ω 2)) : _ → ℝ) x =
      -W1p.value (u : W1p volume Ω 2) x := h3
  exact abs_le.2 ⟨by linarith, h1⟩

end PrivateHelpers

/-! ### Elliptic water resolvent and existence of $W(v)$ -/

section WaterResolvent

variable {n : ℕ} {hn : 0 < n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

attribute [local instance] fact_one_le_nat_succ

private lemma existsUnique_strongWater_raw (hn : 0 < n)
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p 2,
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p ∧
      strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) u =ᵐ[volume.restrict (Ω : Set _)] f := by
  have hc_meas : AEStronglyMeasurable (fun x ↦ -(v x ^ 2 + 1)) (volume.restrict (Ω : Set _)) :=
    (waterMass_meas v).neg
  have hc_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set _), |-(v x ^ 2 + 1)| ≤ ‖v‖ ^ 2 + 1 :=
    ae_of_all _ fun x ↦ by
      have h := waterMass_norm_le v x; rw [Real.norm_of_nonneg (by positivity)] at h
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact h
  exact (calderonZygmund_dirichlet_w2p_existsUnique_volume hn hp hp_top hΩ (β := (0 : ℝ))
    (γ := ‖v‖ ^ 2 + 1) continuousOn_const (waterElliptic Ω hd_w) aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ by simp) hc_meas hc_bdd
    (ae_of_all _ fun x ↦ by nlinarith [sq_nonneg (v x)])).choose_spec.2 f |>.1

/-- Existence and uniqueness of the weak solution in $W^{1,2}_0(\Omega)$ to
$-d_w \Delta u + (v^2 + 1) u = f$ in $\Omega$ for arbitrary $L^2(\Omega)$ forcing $f$. -/
theorem existsUnique_isWeakSolutionDirichlet_water
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃! u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ v x ^ 2 + 1) f u :=
  (waterElliptic Ω hd_w).existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
    aestronglyMeasurable_const aestronglyMeasurable_const (waterMass_meas v) (fun _ _ ↦ by simp)
    (fun x _ ↦ waterMass_norm_le v x) (fun x _ ↦ by nlinarith [sq_nonneg (v x)])
    (beta := 0) (delta := 1) (by simpa using hd_w) f

/-- Existence and uniqueness of the strong solution in $W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)$
($1 < p < \infty$) to $d_w \Delta u - (v^2 + 1) u = f$ in $\Omega$ for any $f \in L^p(\Omega)$. -/
theorem existsUnique_strongWater_w2p
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p 2,
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p ∧
      strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) u =ᵐ[volume.restrict (Ω : Set _)] f :=
  existsUnique_strongWater_raw hn hΩ hd_w v hp hp_top f

private def waterResolventWkpQ (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ((n + 1 : ℕ) : ℝ≥0∞) :=
  let huniq := existsUnique_strongWater_raw hn hΩ hd_w v (by exact_mod_cast Nat.succ_lt_succ hn)
    (ENNReal.natCast_ne_top (n + 1)) (CZeroOmega.toLp Ω ((n + 1 : ℕ) : ℝ≥0∞) hΩ.isBounded (-g))
  ⟨huniq.choose, mem_zeroTraceW2pSubmodule.2 huniq.choose_spec.1.1⟩

private lemma waterResolventWkpQ_spec (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) (waterResolventWkpQ hΩ hd_w v g).1
      =ᵐ[volume.restrict (Ω : Set _)]
        (CZeroOmega.toLp Ω ((n + 1 : ℕ) : ℝ≥0∞) hΩ.isBounded (-g) : _ → ℝ) :=
  (existsUnique_strongWater_raw hn hΩ hd_w v (by exact_mod_cast Nat.succ_lt_succ hn)
    (ENNReal.natCast_ne_top (n + 1)) _).choose_spec.1.2

private lemma waterResolventWkpQ_weak (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    ∃ u₂ : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (Wkp.value 2 u₂.1 : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        Wkp.value 2 (waterResolventWkpQ hΩ hd_w v g).1 ∧
      IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded g)
        ⟨Wkp.firstOrder 1 u₂.1, mem_zeroTraceW2pSubmodule.1 u₂.2⟩ := by
  have h2Q : (2 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_succ hn
  obtain ⟨u₂_raw, hu₂_val, hu₂_tr⟩ := exists_wkp2_of_le_of_isBounded (p := ((n + 1 : ℕ) : ℝ≥0∞))
    hΩ.isBounded h2Q (waterResolventWkpQ hΩ hd_w v g).1
  have hmem : Wkp.firstOrder 1 (waterResolventWkpQ hΩ hd_w v g).1 ∈
      w1p0Submodule volume Ω ((n + 1 : ℕ) : ℝ≥0∞) :=
    mem_zeroTraceW2pSubmodule.1 (waterResolventWkpQ hΩ hd_w v g).2
  let u₂ : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
    ⟨u₂_raw, mem_zeroTraceW2pSubmodule.2 (hu₂_tr hmem)⟩
  refine ⟨u₂, hu₂_val, isWeakSolutionDirichlet_of_strongNonDivergenceOp hd_w v u₂ ?_⟩
  obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hu₂_val
  filter_upwards [hu₂_val, hgr, hhe, waterResolventWkpQ_spec hΩ hd_w v g,
    CZeroOmega.coeFn_toLp Ω ((n + 1 : ℕ) : ℝ≥0∞) hΩ.isBounded (-g),
    CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded g] with x h1 h2 h3 h4 h5 h6
  have heq : strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ -(v x ^ 2 + 1)) u₂.1 x =
      strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) (waterResolventWkpQ hΩ hd_w v g).1 x := by
    rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, h1, h2, h3]
  rw [heq, h4, h5, h6, CZeroOmega.neg_apply]

private lemma exists_dirichletC0_waterResolvent
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    ∃ w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      w.extendZero =ᵐ[volume.restrict (Ω : Set _)]
        Wkp.value 2 (waterResolventWkpQ hΩ hd_w v g).1 := by
  have hq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self n
  have hmem : Wkp.firstOrder 1 (waterResolventWkpQ hΩ hd_w v g).1 ∈
      w1p0Submodule volume Ω ((n + 1 : ℕ) : ℝ≥0∞) :=
    mem_zeroTraceW2pSubmodule.1 (waterResolventWkpQ hΩ hd_w v g).2
  obtain ⟨ū, hū_cont, hū_val, hū_compl⟩ := exists_continuous_zero_compl_of_w1p0
    (ENNReal.coe_natCast (n + 1)).symm hq
    (by simp : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ≠ 0) hΩ.isBounded hmem
  let hbdy : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ū z = 0 :=
    fun z hz ↦ hū_compl z (by rw [← Ω.isOpen.interior_eq]; exact hz.2)
  refine ⟨DirichletC0Space.ofContinuousOn hΩ.isBounded.isCompact_closure
    hū_cont.continuousOn hbdy, ?_⟩
  have hae : (DirichletC0Space.ofContinuousOn hΩ.isBounded.isCompact_closure
        hū_cont.continuousOn hbdy).extendZero =ᵐ[volume.restrict (Ω : Set _)] ū := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    rw [DirichletC0Space.extendZero_of_mem_closure _ (subset_closure hxΩ),
      DirichletC0Space.ofContinuousOn_apply]
  exact hae.trans (hū_val.symm.trans (by rw [Wkp.value_firstOrder]))

private def waterResolventFun (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (exists_dirichletC0_waterResolvent hΩ hd_w v g).choose

private lemma waterResolventFun_ae_eq_wkpQ
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    (waterResolventFun hΩ hd_w v g).extendZero =ᵐ[volume.restrict (Ω : Set _)]
      Wkp.value 2 (waterResolventWkpQ hΩ hd_w v g).1 :=
  (exists_dirichletC0_waterResolvent hΩ hd_w v g).choose_spec

private lemma waterResolventFun_ae_eq_weak
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded g) u) :
    (waterResolventFun hΩ hd_w v g).extendZero =ᵐ[volume.restrict (Ω : Set _)]
      W1p.value (u : W1p volume Ω 2) := by
  obtain ⟨u₂, hu₂_val, hu₂_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v g
  rw [(existsUnique_isWeakSolutionDirichlet_water hd_w v
    (CZeroOmega.toLp Ω 2 hΩ.isBounded g)).unique hu hu₂_weak, Wkp.value_firstOrder]
  exact (waterResolventFun_ae_eq_wkpQ hΩ hd_w v g).trans hu₂_val.symm

private lemma waterResolventFun_eq_of_isWeakSolution
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded g) u)
    (hw : w.extendZero =ᵐ[volume.restrict (Ω : Set _)] W1p.value (u : W1p volume Ω 2)) :
    w = waterResolventFun hΩ hd_w v g := by
  ext x
  by_cases hxΩ : x.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [← w.extendZero_of_mem_closure x.2,
      ← (waterResolventFun hΩ hd_w v g).extendZero_of_mem_closure x.2]
    exact Measure.eqOn_open_of_ae_eq
      (hw.trans (waterResolventFun_ae_eq_weak hΩ hd_w v g hu).symm) Ω.isOpen
      w.continuous_extendZero.continuousOn
      (waterResolventFun hΩ hd_w v g).continuous_extendZero.continuousOn hxΩ
  · have hfr : x.1 ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨x.2, by rwa [Ω.isOpen.interior_eq]⟩
    rw [show x = ⟨x.1, frontier_subset_closure hfr⟩ from Subtype.ext rfl,
      w.eq_zero_of_mem_frontier hfr,
      (waterResolventFun hΩ hd_w v g).eq_zero_of_mem_frontier hfr]

private lemma norm_waterResolventFun_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) : ‖waterResolventFun hΩ hd_w v g‖ ≤ ‖g‖ := by
  obtain ⟨u₂, hu₂_val, hu₂_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v g
  have hst := stampacchia_abs_le_of_isWeakSolution hd_w (norm_nonneg g) v (by
    filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded g] with x hx
    rw [hx]; exact g.norm_apply_le x) hu₂_weak
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |(waterResolventFun hΩ hd_w v g).extendZero x| ≤ ‖g‖ := by
    filter_upwards [waterResolventFun_ae_eq_wkpQ hΩ hd_w v g, hu₂_val, hst] with x h1 h2 h3
    rw [h1, ← h2, ← Wkp.value_firstOrder 1 u₂.1]; exact h3
  exact (dirichletC0_norm_le_iff_mem Ω).2 ⟨norm_nonneg g, fun x hx ↦
    continuous_le_of_ae_le_on_open
      (waterResolventFun hΩ hd_w v g).continuous_extendZero.abs hae x hx⟩

private lemma waterResolventFun_add
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g₁ g₂ : CZeroOmega Ω) :
    waterResolventFun hΩ hd_w v (g₁ + g₂) =
      waterResolventFun hΩ hd_w v g₁ + waterResolventFun hΩ hd_w v g₂ := by
  symm; obtain ⟨u₁, hu₁_val, hu₁_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v g₁
  obtain ⟨u₂, hu₂_val, hu₂_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v g₂
  obtain ⟨u₁₂, hu₁₂⟩ : ∃ u₁₂ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (u₁₂ : W1p volume Ω 2) = Wkp.firstOrder 1 u₁.1 + Wkp.firstOrder 1 u₂.1 :=
    ⟨⟨Wkp.firstOrder 1 u₁.1 + Wkp.firstOrder 1 u₂.1,
      (w1p0Submodule volume Ω 2).toSubmodule.add_mem
        (mem_zeroTraceW2pSubmodule.1 u₁.2) (mem_zeroTraceW2pSubmodule.1 u₂.2)⟩, rfl⟩
  refine waterResolventFun_eq_of_isWeakSolution hΩ hd_w v (g₁ + g₂) _ (u := u₁₂)
    ((isWeakSolutionDirichlet_iff _ _).2 fun w ↦ ?_) ?_
  · have h1 := (isWeakSolutionDirichlet_iff _ _).1 hu₁_weak w
    have h2 := (isWeakSolutionDirichlet_iff _ _).1 hu₂_weak w
    have hadd : energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ v x ^ 2 + 1) (Wkp.firstOrder 1 u₁.1 + Wkp.firstOrder 1 u₂.1)
        (w : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v x ^ 2 + 1) (Wkp.firstOrder 1 u₁.1) (w : W1p volume Ω 2) +
        energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v x ^ 2 + 1) (Wkp.firstOrder 1 u₂.1) (w : W1p volume Ω 2) :=
      energyFormH1_add_left (waterEnergy_memLp hd_w v) _ _ _
    have hint_g1 : Integrable (fun x ↦ (CZeroOmega.toLp Ω 2 hΩ.isBounded g₁ : _ → ℝ) x *
        W1p.value (w : W1p volume Ω 2) x) (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (CZeroOmega.toLp Ω 2 hΩ.isBounded g₁)).integrable_mul
        (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
    have hint_g2 : Integrable (fun x ↦ (CZeroOmega.toLp Ω 2 hΩ.isBounded g₂ : _ → ℝ) x *
        W1p.value (w : W1p volume Ω 2) x) (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (CZeroOmega.toLp Ω 2 hΩ.isBounded g₂)).integrable_mul
        (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
    rw [hu₁₂, hadd, h1, h2, ← integral_add hint_g1 hint_g2]
    refine integral_congr_ae ?_
    filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded g₁,
      CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded g₂,
      CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (g₁ + g₂)] with x hx1 hx2 hx12
    rw [hx1, hx2, hx12, CZeroOmega.add_apply, add_mul]
  · rw [hu₁₂]
    filter_upwards [waterResolventFun_ae_eq_wkpQ hΩ hd_w v g₁,
      waterResolventFun_ae_eq_wkpQ hΩ hd_w v g₂, hu₁_val, hu₂_val,
      W1p.value_add_ae (Wkp.firstOrder 1 u₁.1) (Wkp.firstOrder 1 u₂.1)] with x h1 h2 h3 h4 h5
    rw [← dirichletC0ToCZeroOmega_apply, map_add, CZeroOmega.add_apply,
      dirichletC0ToCZeroOmega_apply, dirichletC0ToCZeroOmega_apply, h1, h2, ← h3, ← h4, h5,
      Pi.add_apply, Wkp.value_firstOrder, Wkp.value_firstOrder]

private lemma waterResolventFun_smul
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω) (c : ℝ) (g : CZeroOmega Ω) :
    waterResolventFun hΩ hd_w v (c • g) = c • waterResolventFun hΩ hd_w v g := by
  symm; obtain ⟨u, hu_val, hu_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v g
  obtain ⟨cu, hcu⟩ : ∃ cu : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (cu : W1p volume Ω 2) = c • Wkp.firstOrder 1 u.1 :=
    ⟨⟨c • Wkp.firstOrder 1 u.1,
      (w1p0Submodule volume Ω 2).toSubmodule.smul_mem c (mem_zeroTraceW2pSubmodule.1 u.2)⟩, rfl⟩
  refine waterResolventFun_eq_of_isWeakSolution hΩ hd_w v (c • g) _ (u := cu)
    ((isWeakSolutionDirichlet_iff _ _).2 fun w ↦ ?_) ?_
  · have h1 := (isWeakSolutionDirichlet_iff _ _).1 hu_weak w
    have hsmul : energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ v x ^ 2 + 1) (c • Wkp.firstOrder 1 u.1) (w : W1p volume Ω 2) =
        c * energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v x ^ 2 + 1) (Wkp.firstOrder 1 u.1) (w : W1p volume Ω 2) :=
      energyFormH1_smul_left _ _ _ c _ _
    rw [hcu, hsmul, h1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded g,
      CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (c • g)] with x hx1 hx2
    rw [hx1, hx2, CZeroOmega.smul_apply]; ring
  · rw [hcu]
    filter_upwards [waterResolventFun_ae_eq_wkpQ hΩ hd_w v g, hu_val,
      W1p.value_smul_ae c (Wkp.firstOrder 1 u.1)] with x h1 h2 h3
    rw [← dirichletC0ToCZeroOmega_apply, map_smul, CZeroOmega.smul_apply,
      dirichletC0ToCZeroOmega_apply, h1, ← h2, ← Wkp.value_firstOrder 1 u.1, h3, Pi.smul_apply,
      smul_eq_mul]

/-- The continuous linear elliptic resolvent
$S_v : C_{0,\Omega}(\mathbb{R}^n) \to C_0(\Omega)$ solving $-d_w \Delta u + (v^2 + 1) u = g$ in
$\Omega$, $u|_{\partial\Omega} = 0$. -/
def waterResolvent (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω) :
    CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := waterResolventFun hΩ hd_w v
      map_add' := waterResolventFun_add hΩ hd_w v
      map_smul' := fun c g ↦ by
        simpa only [RingHom.id_apply] using waterResolventFun_smul hΩ hd_w v c g }
    1 fun g ↦ (norm_waterResolventFun_le hΩ hd_w v g).trans_eq (one_mul _).symm

/-- Uniform $L^\infty$ contraction estimate: $\|S_v g\|_\infty \le \|g\|_\infty$. -/
theorem norm_waterResolvent_apply_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    ‖waterResolvent hΩ hd_w v g‖ ≤ ‖g‖ := norm_waterResolventFun_le hΩ hd_w v g

/-- Uniform operator-norm bound $\|S_v\| \le 1$ independent of $v$, $d_w > 0$, and $\Omega$. -/
theorem opNorm_waterResolvent_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω) :
    ‖waterResolvent hΩ hd_w v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_waterResolvent_apply_le hΩ hd_w v g

/-- The zero-extended resolvent image `(waterResolvent hΩ hd_w v g).extendZero` agrees a.e. on
$\Omega$ with the unique $W^{1,2}_0(\Omega)$ weak solution of $-d_w \Delta u + (v^2 + 1) u = g$. -/
theorem waterResolvent_ae_eq_weak (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded g) u) :
    (waterResolvent hΩ hd_w v g).extendZero =ᵐ[volume.restrict (Ω : Set _)]
      W1p.value (u : W1p volume Ω 2) := waterResolventFun_ae_eq_weak hΩ hd_w v g hu

/-- Identification of the $L^2(\Omega)$ image `dirichletC0ToL2 hΩ.isBounded (waterResolvent ...)`
with the unique $W^{1,2}_0(\Omega)$ weak solution. -/
theorem dirichletC0ToL2_waterResolvent_eq
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded g) u) :
    dirichletC0ToL2 hΩ.isBounded (waterResolvent hΩ hd_w v g) = W1p.value (u : W1p volume Ω 2) :=
  Lp.ext ((coeFn_dirichletC0ToL2 hΩ.isBounded _).trans
    (waterResolvent_ae_eq_weak hΩ hd_w v g hu))

/-- Uniqueness identification in $C_0(\Omega)$ against a $W^{1,2}_0(\Omega)$ weak solution. -/
theorem eq_waterResolvent_of_isWeakSolution
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded g) u)
    (hw : w.extendZero =ᵐ[volume.restrict (Ω : Set _)] W1p.value (u : W1p volume Ω 2)) :
    w = waterResolvent hΩ hd_w v g := waterResolventFun_eq_of_isWeakSolution hΩ hd_w v g w hu hw

/-- Realization of `waterResolvent hΩ hd_w v g` by a strong solution in
$W^{2,2}(\Omega) \cap W^{1,2}_0(\Omega)$. -/
theorem exists_strongWkp2_waterResolvent
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) :
    ∃ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (Wkp.value 2 u.1 : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (waterResolvent hΩ hd_w v g).extendZero ∧
      strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) u.1 =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -g x := by
  have h2Q : (2 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_succ hn
  let uQ := waterResolventWkpQ hΩ hd_w v g
  obtain ⟨u₂_raw, hu₂_val, hu₂_tr⟩ := exists_wkp2_of_le_of_isBounded (p := ((n + 1 : ℕ) : ℝ≥0∞))
    hΩ.isBounded h2Q uQ.1
  have hmem : Wkp.firstOrder 1 uQ.1 ∈ w1p0Submodule volume Ω ((n + 1 : ℕ) : ℝ≥0∞) :=
    mem_zeroTraceW2pSubmodule.1 uQ.2
  let u₂ : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
    ⟨u₂_raw, mem_zeroTraceW2pSubmodule.2 (hu₂_tr hmem)⟩
  obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hu₂_val
  refine ⟨u₂, hu₂_val.trans (waterResolventFun_ae_eq_wkpQ hΩ hd_w v g).symm, ?_⟩
  filter_upwards [hu₂_val, hgr, hhe, waterResolventWkpQ_spec hΩ hd_w v g,
    CZeroOmega.coeFn_toLp Ω ((n + 1 : ℕ) : ℝ≥0∞) hΩ.isBounded (-g)] with x h1 h2 h3 h4 h5
  have heq : strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ -(v x ^ 2 + 1)) u₂.1 x =
      strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) uQ.1 x := by
    rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, h1, h2, h3]
  rw [heq, h4, h5, CZeroOmega.neg_apply]

/-- Maximum principle: if $g \le M$ on $\Omega$ with $M \ge 0$, then $S_v g \le M$ on
$\overline{\Omega}$. -/
theorem waterResolvent_le_of_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), g x ≤ M) :
    ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), waterResolvent hΩ hd_w v g x ≤ M := by
  obtain ⟨u₂, -, hu₂_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v g
  have hst := stampacchia_le_of_isWeakSolution hd_w hM v (by
    filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded g,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ; rw [hx]; exact hg x hxΩ) hu₂_weak
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      (waterResolvent hΩ hd_w v g).extendZero x ≤ M := by
    filter_upwards [waterResolvent_ae_eq_weak hΩ hd_w v g hu₂_weak, hst] with x h1 h2
    rw [h1]; exact h2
  exact (dirichletC0_le_iff_mem Ω (waterResolvent hΩ hd_w v g) hM).2 fun x hx ↦
    continuous_le_of_ae_le_on_open
      (waterResolvent hΩ hd_w v g).continuous_extendZero hae x hx

/-- Maximum principle (zero-extended form): if $g \le M$ on $\Omega$ with $M \ge 0$, then
`(waterResolvent hΩ hd_w v g).extendZero x ≤ M` everywhere on $\mathbb{R}^n$. -/
theorem waterResolvent_extendZero_le_of_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), g x ≤ M) :
    ∀ x, (waterResolvent hΩ hd_w v g).extendZero x ≤ M :=
  (dirichletC0_le_iff_extendZero Ω _ hM).1 (waterResolvent_le_of_le hΩ hd_w v g hM hg)

/-- Positivity: if $g \ge 0$ on $\Omega$, then $S_v g \ge 0$ on $\overline{\Omega}$. -/
theorem waterResolvent_nonneg (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    (hg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g x) :
    ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ waterResolvent hΩ hd_w v g x :=
  fun x ↦ by
    have h1 := waterResolvent_le_of_le hΩ hd_w v (-g) (le_refl 0) (fun y hy ↦ by
      rw [CZeroOmega.neg_apply]; linarith [hg y hy]) x
    rw [map_neg, DirichletC0Space.neg_apply] at h1; linarith

/-- Positivity (zero-extended form): if $g \ge 0$ on $\Omega$, then
`0 ≤ (waterResolvent hΩ hd_w v g).extendZero x` everywhere on $\mathbb{R}^n$. -/
theorem waterResolvent_extendZero_nonneg
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v g : CZeroOmega Ω)
    (hg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g x) :
    ∀ x, 0 ≤ (waterResolvent hΩ hd_w v g).extendZero x :=
  (dirichletC0_nonneg_iff_extendZero Ω _).1 (waterResolvent_nonneg hΩ hd_w v g hg)

/-- Second resolvent identity: $S_{v_1} g - S_{v_2} g = -S_{v_1}((v_1^2 - v_2^2) S_{v_2} g)$. -/
theorem waterResolvent_second_resolvent_eq
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v₁ v₂ g : CZeroOmega Ω) :
    waterResolvent hΩ hd_w v₁ g - waterResolvent hΩ hd_w v₂ g =
      - waterResolvent hΩ hd_w v₁ ((v₁.mul v₁ - v₂.mul v₂).mul
        (dirichletC0ToCZeroOmega Ω (waterResolvent hΩ hd_w v₂ g))) := by
  obtain ⟨u₁, -, hu₁_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v₁ g
  obtain ⟨u₂, -, hu₂_weak⟩ := waterResolventWkpQ_weak hΩ hd_w v₂ g
  let h : CZeroOmega Ω := -((v₁.mul v₁ - v₂.mul v₂).mul
    (dirichletC0ToCZeroOmega Ω (waterResolvent hΩ hd_w v₂ g)))
  let w₁₂ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
    ⟨(Wkp.firstOrder 1 u₁.1) - (Wkp.firstOrder 1 u₂.1),
      (w1p0Submodule volume Ω 2).toSubmodule.sub_mem
        (mem_zeroTraceW2pSubmodule.1 u₁.2) (mem_zeroTraceW2pSubmodule.1 u₂.2)⟩
  have hweak_diff : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v₁ x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded h) w₁₂ :=
    (isWeakSolutionDirichlet_iff _ _).2 fun φ ↦ by
      have hsub : energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v₁ x ^ 2 + 1) ((Wkp.firstOrder 1 u₁.1) - (Wkp.firstOrder 1 u₂.1))
          (φ : W1p volume Ω 2) =
          energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
            (fun x ↦ v₁ x ^ 2 + 1) (Wkp.firstOrder 1 u₁.1) (φ : W1p volume Ω 2) -
          energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
            (fun x ↦ v₁ x ^ 2 + 1) (Wkp.firstOrder 1 u₂.1) (φ : W1p volume Ω 2) :=
        energyFormH1_sub_left (waterEnergy_memLp hd_w v₁) _ _ _
      have h1 := (isWeakSolutionDirichlet_iff _ _).1 hu₁_weak φ
      have h2 := (isWeakSolutionDirichlet_iff _ _).1 hu₂_weak φ
      have hi1 := integrable_energyIntegrand_jetField (waterEnergy_memLp hd_w v₁)
        (Wkp.firstOrder 1 u₂.1) (φ : W1p volume Ω 2)
      have hi2 := integrable_energyIntegrand_jetField (waterEnergy_memLp hd_w v₂)
        (Wkp.firstOrder 1 u₂.1) (φ : W1p volume Ω 2)
      have hdiff_form :
          energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun x ↦ v₁ x ^ 2 + 1)
              (Wkp.firstOrder 1 u₂.1) (φ : W1p volume Ω 2) -
            energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun x ↦ v₂ x ^ 2 + 1)
              (Wkp.firstOrder 1 u₂.1) (φ : W1p volume Ω 2) =
          ∫ x in (Ω : Set _), (v₁ x ^ 2 - v₂ x ^ 2) * W1p.value (Wkp.firstOrder 1 u₂.1) x *
            W1p.value (φ : W1p volume Ω 2) x := by
        simp only [energyFormH1_def, Pi.zero_apply]; rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [energyIntegrand_apply, jetField_apply, massForm_apply]; ring
      have hrhs1 : ∫ x in (Ω : Set _), (CZeroOmega.toLp Ω 2 hΩ.isBounded h : _ → ℝ) x *
            W1p.value (φ : W1p volume Ω 2) x =
          - ∫ x in (Ω : Set _), (v₁ x ^ 2 - v₂ x ^ 2) * W1p.value (Wkp.firstOrder 1 u₂.1) x *
            W1p.value (φ : W1p volume Ω 2) x := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded h,
          waterResolvent_ae_eq_weak hΩ hd_w v₂ g hu₂_weak] with x hx hux
        rw [hx]; simp only [h, CZeroOmega.neg_apply, CZeroOmega.mul_apply, CZeroOmega.sub_apply,
          dirichletC0ToCZeroOmega_apply]
        rw [hux]; ring
      change energyFormH1 _ _ _ ((Wkp.firstOrder 1 u₁.1) - (Wkp.firstOrder 1 u₂.1))
          (φ : W1p volume Ω 2) = _
      rw [hsub, hrhs1]; linarith [h1, h2, hdiff_form]
  have hae : (waterResolvent hΩ hd_w v₁ g - waterResolvent hΩ hd_w v₂ g).extendZero
      =ᵐ[volume.restrict (Ω : Set _)] W1p.value (w₁₂ : W1p volume Ω 2) := by
    filter_upwards [waterResolvent_ae_eq_weak hΩ hd_w v₁ g hu₁_weak,
      waterResolvent_ae_eq_weak hΩ hd_w v₂ g hu₂_weak,
      W1p.value_sub_ae (Wkp.firstOrder 1 u₁.1) (Wkp.firstOrder 1 u₂.1)] with x h1 h2 h3
    rw [← dirichletC0ToCZeroOmega_apply, map_sub, CZeroOmega.sub_apply,
      dirichletC0ToCZeroOmega_apply, dirichletC0ToCZeroOmega_apply, h1, h2, ← Pi.sub_apply, ← h3]
  rw [eq_waterResolvent_of_isWeakSolution hΩ hd_w v₁ h _ (u := w₁₂) hweak_diff hae, map_neg]

/-- The stationary water profile $W(v) \in C_0(\Omega)$ solving
$-d_w \Delta W + (v^2 + 1) W = A$ in $\Omega$, $W = 0$ on $\partial\Omega$. -/
@[expose] def waterProfile (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  waterResolvent hΩ hd_w v (CZeroOmega.constIndicator Ω A)

/-- Definitional unfolding of `waterProfile` in terms of `waterResolvent`. -/
theorem waterProfile_def (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    waterProfile hΩ hd_w A v = waterResolvent hΩ hd_w v (CZeroOmega.constIndicator Ω A) := rfl

/-- Existence and uniqueness of the weak solution in $W^{1,2}_0(\Omega)$ to
$-d_w \Delta W + (v^2 + 1) W = A$, and identification with `waterProfile`. -/
theorem existsUnique_waterProfile_weak
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    ∃! u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ v x ^ 2 + 1) (CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A)) u ∧
      (waterProfile hΩ hd_w A v).extendZero =ᵐ[volume.restrict (Ω : Set _)]
        W1p.value (u : W1p volume Ω 2) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isWeakSolutionDirichlet_water hd_w v
    (CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A))
  refine ⟨u, ⟨hu, waterResolvent_ae_eq_weak hΩ hd_w v _ hu⟩, fun w ⟨hw, _⟩ ↦ huniq w hw⟩

/-- Existence and uniqueness of the strong solution in $W^{2,2}(\Omega) \cap W^{1,2}_0(\Omega)$
to $d_w \Delta W - (v^2 + 1) W = -A$ in $\Omega$, and identification with `waterProfile`. -/
theorem existsUnique_waterProfile_strong
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 2,
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω 2 ∧
      strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ -(v x ^ 2 + 1)) u =ᵐ[volume.restrict (Ω : Set _)] (fun _ ↦ -A) ∧
      (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (waterProfile hΩ hd_w A v).extendZero := by
  obtain ⟨u₂, hu₂_val, hu₂_eq⟩ :=
    exists_strongWkp2_waterResolvent hΩ hd_w v (CZeroOmega.constIndicator Ω A)
  have hu₂_const : strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ -(v x ^ 2 + 1)) u₂.1 =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ -A := by
    filter_upwards [hu₂_eq, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, CZeroOmega.constIndicator_apply_mem Ω A hxΩ]
  refine ⟨u₂.1, ⟨mem_zeroTraceW2pSubmodule.1 u₂.2, hu₂_const, hu₂_val⟩, fun w ⟨hw0, hw_eq, _⟩ ↦ ?_⟩
  have hw_lp : strongNonDivergenceOp (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ -(v x ^ 2 + 1)) w =ᵐ[volume.restrict (Ω : Set _)]
      (CZeroOmega.toLp Ω 2 hΩ.isBounded (-CZeroOmega.constIndicator Ω A) : _ → ℝ) := by
    filter_upwards [hw_eq, CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (-CZeroOmega.constIndicator Ω A),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
    rw [h1, h2, CZeroOmega.neg_apply, CZeroOmega.constIndicator_apply_mem Ω A hxΩ]
  exact (existsUnique_strongWater_w2p hΩ hd_w v ENNReal.one_lt_two ENNReal.ofNat_ne_top _).unique
    ⟨hw0, hw_lp⟩ ⟨mem_zeroTraceW2pSubmodule.1 u₂.2, hu₂_eq.trans (by
      filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (-CZeroOmega.constIndicator Ω A)]
        with x hx; rw [hx, CZeroOmega.neg_apply])⟩

/-- Nonnegativity of $W(v)$ on $\overline{\Omega}$ when $A \ge 0$. -/
theorem waterProfile_nonneg (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (v : CZeroOmega Ω) :
    ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ waterProfile hΩ hd_w A v x :=
  waterResolvent_nonneg hΩ hd_w v _ fun x hx ↦ by
    rw [CZeroOmega.constIndicator_apply_mem Ω A hx]; exact hA

/-- Nonnegativity of `(waterProfile hΩ hd_w A v).extendZero` everywhere on $\mathbb{R}^n$ when
$A \ge 0$. -/
theorem waterProfile_extendZero_nonneg (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (v : CZeroOmega Ω) :
    ∀ x, 0 ≤ (waterProfile hΩ hd_w A v).extendZero x :=
  (dirichletC0_nonneg_iff_extendZero Ω _).1 (waterProfile_nonneg hΩ hd_w hA v)

/-- Upper bound $W(v)(x) \le A$ on $\overline{\Omega}$ when $A \ge 0$. -/
theorem waterProfile_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (v : CZeroOmega Ω) :
    ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), waterProfile hΩ hd_w A v x ≤ A :=
  waterResolvent_le_of_le hΩ hd_w v _ hA fun x hx ↦ by
    rw [CZeroOmega.constIndicator_apply_mem Ω A hx]

/-- Upper bound `(waterProfile hΩ hd_w A v).extendZero x ≤ A` everywhere on $\mathbb{R}^n$ when
$A \ge 0$. -/
theorem waterProfile_extendZero_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (v : CZeroOmega Ω) :
    ∀ x, (waterProfile hΩ hd_w A v).extendZero x ≤ A :=
  (dirichletC0_le_iff_extendZero Ω _ hA).1 (waterProfile_le hΩ hd_w hA v)

/-- Uniform supremum bound $\|W(v)\|_\infty \le |A|$. -/
theorem norm_waterProfile_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) : ‖waterProfile hΩ hd_w A v‖ ≤ |A| :=
  (norm_waterResolvent_apply_le hΩ hd_w v _).trans (CZeroOmega.norm_constIndicator_le Ω A)

/-- Uniform supremum bound $\|W(v)\|_\infty \le A$ for $A \ge 0$. -/
theorem norm_waterProfile_le_of_nonneg (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (v : CZeroOmega Ω) :
    ‖waterProfile hΩ hd_w A v‖ ≤ A :=
  (norm_waterProfile_le hΩ hd_w A v).trans_eq (abs_of_nonneg hA)

end WaterResolvent

/-! ### Lipschitz continuity on balls in `CZeroOmega Ω` -/

section LipschitzContinuity

variable {n : ℕ} {hn : 0 < n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Difference identity for $W(v_1) - W(v_2)$ via the second resolvent identity. -/
theorem waterProfile_sub_eq (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v₁ v₂ : CZeroOmega Ω) :
    waterProfile hΩ hd_w A v₁ - waterProfile hΩ hd_w A v₂ =
      - waterResolvent hΩ hd_w v₁ ((v₁.mul v₁ - v₂.mul v₂).mul
        (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v₂))) :=
  waterResolvent_second_resolvent_eq hΩ hd_w v₁ v₂ (CZeroOmega.constIndicator Ω A)

/-- Local Lipschitz estimate on closed balls of radius $R$:
$\|W(v_1) - W(v_2)\|_\infty \le 2 |A| R \|v_1 - v_2\|_\infty$. -/
theorem norm_waterProfile_sub_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) {R : ℝ} {v₁ v₂ : CZeroOmega Ω}
    (hv₁ : ‖v₁‖ ≤ R) (hv₂ : ‖v₂‖ ≤ R) :
    ‖waterProfile hΩ hd_w A v₁ - waterProfile hΩ hd_w A v₂‖ ≤ 2 * |A| * R * ‖v₁ - v₂‖ := by
  rw [waterProfile_sub_eq, norm_neg]
  have hmul : v₁.mul v₁ - v₂.mul v₂ = (v₁ + v₂).mul (v₁ - v₂) := by
    ext x; simp only [CZeroOmega.sub_apply, CZeroOmega.mul_apply, CZeroOmega.add_apply]; ring
  have hW : ‖dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v₂)‖ ≤ |A| := by
    rw [(dirichletC0ToCZeroOmega Ω).norm_map]; exact norm_waterProfile_le hΩ hd_w A v₂
  calc ‖waterResolvent hΩ hd_w v₁ ((v₁.mul v₁ - v₂.mul v₂).mul
          (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v₂)))‖
      ≤ ‖(v₁.mul v₁ - v₂.mul v₂).mul
          (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v₂))‖ :=
        norm_waterResolvent_apply_le hΩ hd_w v₁ _
    _ ≤ ‖v₁.mul v₁ - v₂.mul v₂‖ *
          ‖dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v₂)‖ :=
        CZeroOmega.norm_mul_le _ _
    _ ≤ (‖v₁ + v₂‖ * ‖v₁ - v₂‖) * |A| := by
        rw [hmul]; exact mul_le_mul (CZeroOmega.norm_mul_le _ _) hW (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ((R + R) * ‖v₁ - v₂‖) * |A| := by
        gcongr; exact (norm_add_le v₁ v₂).trans (add_le_add hv₁ hv₂)
    _ = 2 * |A| * R * ‖v₁ - v₂‖ := by ring

/-- Local Lipschitz estimate on closed balls of radius $R$ for $A \ge 0$. -/
theorem norm_waterProfile_sub_le_of_nonneg
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A R : ℝ} (hA : 0 ≤ A) {v₁ v₂ : CZeroOmega Ω}
    (hv₁ : ‖v₁‖ ≤ R) (hv₂ : ‖v₂‖ ≤ R) :
    ‖waterProfile hΩ hd_w A v₁ - waterProfile hΩ hd_w A v₂‖ ≤ 2 * A * R * ‖v₁ - v₂‖ := by
  simpa only [abs_of_nonneg hA] using norm_waterProfile_sub_le hΩ hd_w A hv₁ hv₂

/-- Bundled `LipschitzOnWith` bound for `waterProfile` on closed balls centered at `0`. -/
theorem lipschitzOnWith_waterProfile_closedBall
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) {A R : ℝ} (hA : 0 ≤ A) :
    LipschitzOnWith (2 * A * R).toNNReal (waterProfile hΩ hd_w A)
      (Metric.closedBall (0 : CZeroOmega Ω) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; rw [mem_closedBall, dist_zero_right] at hv₁ hv₂
  have hR : 0 ≤ R := (norm_nonneg v₁).trans hv₁
  rw [Real.coe_toNNReal _ (by positivity)]
  exact norm_waterProfile_sub_le_of_nonneg hΩ hd_w hA hv₁ hv₂

end LipschitzContinuity

end Papers.arxiv_2601_06681
