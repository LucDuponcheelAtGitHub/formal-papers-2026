module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkCoupledEstimates

import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.Analysis.Normed.Lp.SmoothApprox

/-!
# Kinetic Transport Networks: Coupled Operator, Resolvent Formula, and Domain Density

This module establishes the closed-loop operator $\mathcal{A} = \tilde{A}|_{\ker(G - P)}$,
its Dirichlet characterization, the explicit coupled resolvent formula
$R(\lambda, \mathcal{A}) = R(\lambda, A_0) + D_\lambda (I - P D_\lambda)^{-1} P R(\lambda, A_0)$,
positivity of $R(\lambda, \mathcal{A})$, and density of both $D(A_0)$ and $D(\mathcal{A})$ in
`NetworkStateSpace` under standard Lean axioms for `Papers/arxiv_2604_11031`.

## Main declarations

* `Papers.arxiv_2604_11031.kineticCoupledOp`,
  `Papers.arxiv_2604_11031.mem_kineticCoupledOp_domain_iff`,
  `Papers.arxiv_2604_11031.kineticCoupledOp_apply`
* `Papers.arxiv_2604_11031.dirichletNetworkCLM_mem_domain`,
  `Papers.arxiv_2604_11031.networkMaxOp_dirichletNetworkCLM`,
  `Papers.arxiv_2604_11031.networkTraceG_dirichletNetworkCLM`,
  `Papers.arxiv_2604_11031.networkCouplingP_dirichletNetworkCLM`,
  `Papers.arxiv_2604_11031.dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent`,
  `Papers.arxiv_2604_11031.dirichletNetworkCLM_antitone`,
  `Papers.arxiv_2604_11031.boundaryFeedbackCLM_antitone`
* `Papers.arxiv_2604_11031.prNetworkCLM`,
  `Papers.arxiv_2604_11031.coupledNetworkResolventCLM`,
  `Papers.arxiv_2604_11031.isResolventAt_kineticCoupledOp`,
  `Papers.arxiv_2604_11031.mem_resolventSet_kineticCoupledOp`,
  `Papers.arxiv_2604_11031.resolvent_kineticCoupledOp`,
  `Papers.arxiv_2604_11031.coupledNetworkResolventCLM_nonneg`
* `Papers.arxiv_2604_11031.dense_uncoupledNetworkOp_domain`,
  `Papers.arxiv_2604_11031.dense_kineticCoupledOp_domain`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 and Section 4 (eq. `(4.2)`).

## Formalization notes

None in this module (see `KineticNetworkAppendix.lean` for the Appendix A counterexamples).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2604_11031

/-! ### 1. Coupled Operator `kineticCoupledOp` and Dirichlet Operator Identification -/

/-- Closed-loop coupled kinetic transport operator $\mathcal{A} = \tilde{A}|_{\ker(G - P)}$
on `NetworkStateSpace`. -/
def kineticCoupledOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    NetworkStateSpace J l r vmin vmax →ₗ.[ℝ] NetworkStateSpace J l r vmin vmax :=
  coupledOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
    (networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)

/-- Definitional unfolding of `kineticCoupledOp`. -/
theorem kineticCoupledOp_def {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM =
      coupledOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
        (networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) := by rfl

/-- Domain membership characterization for `kineticCoupledOp`. -/
@[simp, grind =]
theorem mem_kineticCoupledOp_domain_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    {ζ : NetworkStateSpace J l r vmin vmax} :
    ζ ∈ (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).domain ↔
      ∃ hζ : ζ ∈ (networkMaxOp hl hr hcoeff).domain,
        networkTraceG hl hr hcoeff ⟨ζ, hζ⟩ =
          networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ⟨ζ, hζ⟩ := by
  rw [kineticCoupledOp_def (hcoeff := hcoeff), mem_coupledOp_domain_iff]

/-- Evaluation of `kineticCoupledOp`. -/
@[simp, grind =]
theorem kineticCoupledOp_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (ζ : (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).domain) :
    kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ζ =
      networkMaxOp hl hr hcoeff ⟨ζ.1,
        ((mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).mp
          ζ.2).1⟩ := by rfl

/-- `dirichletNetworkCLM ... lam y` belongs to `(networkMaxOp hl hr hcoeff).domain`. -/
theorem dirichletNetworkCLM_mem_domain {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (y : NetworkBoundarySpace J vmin vmax) :
    dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff lam y ∈ (networkMaxOp hl hr hcoeff).domain := by
  rw [dirichletNetworkCLM_apply, mem_networkMaxOp_domain_iff]
  exact ⟨(mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff lam y.fst).choose,
    expLiftCLM_mem_domain hr hr_bdd lam y.snd⟩

/-- Eigenvector identity $\tilde{A}(D_\lambda y) = \lambda D_\lambda y$. -/
theorem networkMaxOp_dirichletNetworkCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (y : NetworkBoundarySpace J vmin vmax) :
    networkMaxOp hl hr hcoeff
      ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y,
       dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y⟩ =
      lam • dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y := by
  have hXi := (mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff lam y.fst).choose_spec.2.1
  have hEl := historyShiftOp_expLiftCLM hr hr_bdd lam y.snd
  rw [networkMaxOp_apply]
  refine WithLp.ofLp_injective 1 <| Prod.ext ?_ ?_
  · change edgeTransportOp hl hcoeff
        ⟨(dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam y).fst, _⟩ =
      lam • (dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y).fst
    simp only [dirichletNetworkCLM_apply, WithLp.toLp_fst] at hXi ⊢
    convert hXi
  · change historyShiftOp hr
        ⟨(dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam y).snd, _⟩ =
      lam • (dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y).snd
    simp only [dirichletNetworkCLM_apply, WithLp.toLp_snd] at hEl ⊢
    convert hEl

/-- Boundary trace identity $G(D_\lambda y) = y$. -/
theorem networkTraceG_dirichletNetworkCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (y : NetworkBoundarySpace J vmin vmax) :
    networkTraceG hl hr hcoeff
      ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y,
       dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y⟩ = y := by
  have hXi := (mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff lam y.fst).choose_spec.1
  have hEl := historyTraceZero_expLiftCLM hr hr_bdd lam y.snd
  rw [networkTraceG_apply]
  refine WithLp.ofLp_injective 1 <| Prod.ext ?_ ?_
  · change edgeTraceZero hl
        ⟨(dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam y).fst, _⟩ = y.fst
    simp only [dirichletNetworkCLM_apply, WithLp.toLp_fst] at hXi ⊢
    convert hXi
  · change historyTraceZero hr
        ⟨(dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam y).snd, _⟩ = y.snd
    simp only [dirichletNetworkCLM_apply, WithLp.toLp_snd] at hEl ⊢
    convert hEl

/-- Feedback identity $P(D_\lambda y) = \mathrm{boundaryFeedbackCLM}\,\lambda\,y$. -/
theorem networkCouplingP_dirichletNetworkCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (lam : ℝ) (y : NetworkBoundarySpace J vmin vmax) :
    networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
      ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y,
       dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y⟩ =
      boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam y := by
  have hsnd : (dirichletNetworkCLM hvmin (fun k ↦ (hl k).le) hl_bdd (fun k ↦ (hr k).le) hr_bdd
      hcoeff lam y).snd = expLiftCLM (fun k ↦ (hr k).le) hr_bdd lam y.snd := by
    rw [dirichletNetworkCLM_apply, WithLp.toLp_snd]
  have hfst : (dirichletNetworkCLM hvmin (fun k ↦ (hl k).le) hl_bdd (fun k ↦ (hr k).le) hr_bdd
      hcoeff lam y).fst = XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam y.fst := by
    rw [dirichletNetworkCLM_apply, WithLp.toLp_fst]
  rw [networkCouplingP_apply, boundaryFeedbackCLM_apply, blockAntiDiag_apply]
  refine WithLp.ofLp_injective 1 <| Prod.ext ?_ ?_
  · dsimp only
    refine lp.ext <| funext fun j ↦ ?_
    have hdelay := delayOp_expLiftCLM_apply hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη
      hvar_bdd lam y.snd j
    have hclm := delayExpCLM_apply hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd
      lam y.snd j
    have hdom_eq :
        (⟨(dirichletNetworkCLM hvmin (fun k ↦ (hl k).le) hl_bdd (fun k ↦ (hr k).le) hr_bdd
            hcoeff lam y).snd,
          ((mem_networkMaxOp_domain_iff hl hr hcoeff _).mp
            (dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y)).2⟩ :
          HistoryACDomain J r vmin vmax) =
        ⟨expLiftCLM (fun k ↦ (hr k).le) hr_bdd lam y.snd,
          expLiftCLM_mem_domain hr hr_bdd lam y.snd⟩ :=
      Subtype.ext hsnd
    rw [hdom_eq, hdelay, hclm]
  · dsimp only
    have hrout := routingXiCLM_eq_routingTraceF hvmin hl hl_bdd hcoeff hM lam y.fst
    have hdom_eq :
        (⟨(dirichletNetworkCLM hvmin (fun k ↦ (hl k).le) hl_bdd (fun k ↦ (hr k).le) hr_bdd
            hcoeff lam y).fst,
          ((mem_networkMaxOp_domain_iff hl hr hcoeff _).mp
            (dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y)).1⟩ :
          EdgeACDomain J l vmin vmax) =
        ⟨XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam y.fst,
          (mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff lam y.fst).choose⟩ :=
      Subtype.ext hfst
    rw [hdom_eq, hrout]

/-- Exact agreement between `dirichletNetworkCLM` and Greiner's abstract
`dirichletLinearMapOfResolvent`. -/
theorem dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (y : NetworkBoundarySpace J vmin vmax) :
    (dirichletLinearMapOfResolvent (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
      (networkTraceG_surjective hvmin hl hl_bdd hr hr_bdd hcoeff) lam
      (mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam) y :
        NetworkStateSpace J l r vmin vmax) =
      dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y := by
  have heq := eq_dirichletLinearMapOfResolvent_of_tildeA_eq_of_gamma_eq
    (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
    (networkTraceG_surjective hvmin hl hl_bdd hr hr_bdd hcoeff)
    (mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam)
    (z := ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff lam y,
      dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y⟩)
    (networkMaxOp_dirichletNetworkCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam y)
    (networkTraceG_dirichletNetworkCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam y)
  exact (congrArg Subtype.val heq).symm

/-- Antitone monotonicity of `dirichletNetworkCLM` in $\lambda \in \mathbb{R}$ on $Y_+$. -/
theorem dirichletNetworkCLM_antitone {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {μ ν : ℝ} (hμν : μ ≤ ν) {y : NetworkBoundarySpace J vmin vmax} (hy : 0 ≤ y) :
    dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff ν y ≤
      dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff μ y := by
  have hsub := dirichletLinearMapOfResolvent_sub (networkMaxOp hl hr hcoeff)
    (networkTraceG hl hr hcoeff) (networkTraceG_surjective hvmin hl hl_bdd hr hr_bdd hcoeff)
    (mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff μ)
    (mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff ν) y
  rw [dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent hvmin hl hl_bdd hr hr_bdd hcoeff μ y,
    dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent hvmin hl hl_bdd hr hr_bdd hcoeff ν y,
    resolvent_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff μ] at hsub
  rw [← sub_nonneg, hsub]
  exact smul_nonneg (sub_nonneg.mpr hμν)
    (uncoupledNetworkResolventCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd
      (fun j ↦ (hr j).le) hr_bdd hcoeff μ
      (dirichletNetworkCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd
        (fun j ↦ (hr j).le) hr_bdd hcoeff ν hy))

/-- Antitone monotonicity of `boundaryFeedbackCLM` in $\lambda \in \mathbb{R}$ on $Y_+$. -/
theorem boundaryFeedbackCLM_antitone {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hη_pos : IsPositiveStieltjesFamily η r)
    {μ ν : ℝ} (hμν : μ ≤ ν) {y : NetworkBoundarySpace J vmin vmax} (hy : 0 ≤ y) :
    boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM ν y ≤
      boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ y := by
  let dμ : (networkMaxOp hl hr hcoeff).domain :=
    ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff μ y,
     dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff μ y⟩
  let dν : (networkMaxOp hl hr hcoeff).domain :=
    ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff ν y,
     dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff ν y⟩
  rw [← sub_nonneg,
    ← networkCouplingP_dirichletNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM μ y,
    ← networkCouplingP_dirichletNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM ν y,
    ← LinearMap.map_sub]
  refine networkCouplingP_nonneg hvmin hv hl hr hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos ?_
  change 0 ≤ (dμ.1 - dν.1)
  rw [sub_nonneg]
  exact dirichletNetworkCLM_antitone hvmin hl hl_bdd hr hr_bdd hcoeff hμν hy

private lemma norm_delayOp_le {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (φ : HistoryACDomain J r vmin vmax) :
    ‖delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ‖ ≤
      max 0 (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin) * varSup η r) *
        (‖historyTraceZero hr φ‖ + ‖historyDeriv hr φ‖) := by
  rcases isEmpty_or_nonempty J with _ | hJ
  · have h0 : delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact mul_nonneg (le_max_left _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  let V := VelocitySpace vmin vmax
  let B : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).flip
  have hB_norm : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ by
      simpa [B, mul_comm] using T.le_opNorm w
  let C_fs := betaSup vmin vmax β * vmax * (vmax - vmin)
  have hCfs_nn : 0 ≤ C_fs := mul_nonneg (mul_nonneg
    (le_trans ENNReal.toReal_nonneg (le_betaSup hβ_bdd hJ.some)) (hvmin.le.trans hv))
    (sub_nonneg.mpr hv)
  let C_sc := vmin⁻¹ * C_fs
  let C := max 0 (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin) * varSup η r)
  have hvar_nn : 0 ≤ varSup η r := le_trans ENNReal.toReal_nonneg (le_varSup hvar_bdd hJ.some)
  have hC_eq : C = C_sc * varSup η r := by
    dsimp [C]
    rw [max_eq_right (mul_nonneg (mul_nonneg (mul_nonneg
      (le_trans ENNReal.toReal_nonneg (le_betaSup hβ_bdd hJ.some)) (hvmin.le.trans hv))
      (div_nonneg (sub_nonneg.mpr hv) hvmin.le)) hvar_nn)]
    dsimp [C_sc, C_fs]; ring
  have hd_sum : HasSum (fun j : J ↦ ‖delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ j‖)
      ‖delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ)
  have htr_sum : HasSum (fun j : J ↦ ‖historyTraceZero hr φ j‖)
      ‖historyTraceZero hr φ‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (historyTraceZero hr φ)
  have hder_sum : HasSum (fun j : J ↦ ‖historyDeriv hr φ j‖) ‖historyDeriv hr φ‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (historyDeriv hr φ)
  refine hasSum_le_of_le hd_sum ((htr_sum.add hder_sum).mul_left C) fun j ↦ ?_
  rw [delayOp_apply, hC_eq]
  have h1 := VectorMeasure.norm_setIntegral_le_of_norm_le_const
    (μ := delayVectorMeasure η r j) (B := B) (s := Set.Icc (-(r j)) 0)
    (C := C_fs * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖))
    (fun θ _ ↦ ((fluxScatterCLM hvmin hv hβ j).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (norm_historyContinuousRep_le hr φ j θ) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (norm_fluxScatterCLM_le hvmin hv hβ hβ_bdd j)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))))
  have hvar_j : (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0) ≤ varSup η r :=
    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
      (ENNReal.toReal_mono (hη.bv j)
        (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))).trans
      (le_varSup hvar_bdd j)
  refine ((invVelCLM hvmin hv).le_opNorm _).trans ?_
  calc ‖invVelCLM hvmin hv‖ *
          ‖∫ᵛ θ in Set.Icc (-(r j)) 0,
            fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
            ∂[B; delayVectorMeasure η r j]‖
      ≤ vmin⁻¹ * ((C_fs * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖)) * ‖B‖ *
          (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0)) :=
        mul_le_mul (norm_invVelCLM_le hvmin hv) h1 (norm_nonneg _) (inv_nonneg.mpr hvmin.le)
    _ ≤ vmin⁻¹ * ((C_fs * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖)) * 1 *
          varSup η r) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvmin.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hB_norm
          (mul_nonneg hCfs_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))) hvar_j
          ENNReal.toReal_nonneg
          (mul_nonneg (mul_nonneg hCfs_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            zero_le_one)
    _ = C_sc * varSup η r * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖) := by
        dsimp [C_sc]; ring

private lemma norm_edgeTraceEnd_le {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (u : EdgeACDomain J l vmin vmax) :
    ‖edgeTraceEnd hl u‖ ≤ ‖edgeTraceZero hl u‖ + ‖edgeDeriv hl u‖ := by
  have he_sum : HasSum (fun j : J ↦ ‖edgeTraceEnd hl u j‖) ‖edgeTraceEnd hl u‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (edgeTraceEnd hl u)
  have hz_sum : HasSum (fun j : J ↦ ‖edgeTraceZero hl u j‖) ‖edgeTraceZero hl u‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (edgeTraceZero hl u)
  have hd_sum : HasSum (fun j : J ↦ ‖edgeDeriv hl u j‖) ‖edgeDeriv hl u‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (edgeDeriv hl u)
  refine hasSum_le_of_le he_sum (hz_sum.add hd_sum) fun j ↦ ?_
  have hnorm_e : ‖edgeTraceEnd hl u j‖ =
      ∫ v, ‖edgeTraceZero hl u j v + ∫ y in Set.Ioc 0 (l j), edgeDeriv hl u j (y, v)‖
        ∂(velocityMeasure vmin vmax) := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    exact integral_congr_ae ((edgeTraceEnd_coeFn hl u j).mono fun _ hv ↦ congrArg norm hv)
  have hint_slice : Integrable
      (fun v ↦ ∫ y in Set.Ioc 0 (l j), ‖edgeDeriv hl u j (y, v)‖)
      (velocityMeasure vmin vmax) := by
    have h1 := (L1.integrable_coeFn (edgeDeriv hl u j)).norm.integral_prod_right
    refine h1.congr (Eventually.of_forall fun v ↦ ?_)
    change (∫ y in Set.Ioo 0 (l j), ‖edgeDeriv hl u j (y, v)‖) = _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hnorm_d : ‖edgeDeriv hl u j‖ =
      ∫ v, (∫ y in Set.Ioc 0 (l j), ‖edgeDeriv hl u j (y, v)‖)
        ∂(velocityMeasure vmin vmax) := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      integral_prod_symm _ (L1.integrable_coeFn (edgeDeriv hl u j)).norm]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    change (∫ y in Set.Ioo 0 (l j), ‖edgeDeriv hl u j (y, v)‖) = _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hnorm_z : ‖edgeTraceZero hl u j‖ =
      ∫ v, ‖edgeTraceZero hl u j v‖ ∂(velocityMeasure vmin vmax) := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rw [hnorm_e, hnorm_z, hnorm_d, ← integral_add (L1.integrable_coeFn _).norm hint_slice]
  refine integral_mono_ae
    ((L1.integrable_coeFn (edgeTraceEnd hl u j)).norm.congr
      ((edgeTraceEnd_coeFn hl u j).mono fun _ hv ↦ congrArg norm hv))
    ((L1.integrable_coeFn _).norm.add hint_slice)
    (Eventually.of_forall fun v ↦ ?_)
  have hint_bd : ‖∫ y in Set.Ioc 0 (l j), edgeDeriv hl u j (y, v)‖ ≤
      ∫ y in Set.Ioc 0 (l j), ‖edgeDeriv hl u j (y, v)‖ := norm_integral_le_integral_norm _
  exact (norm_add_le _ _).trans (add_le_add_right hint_bd _)

private lemma norm_edgeDeriv_le {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (u : EdgeACDomain J l vmin vmax) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    ‖edgeDeriv hl u‖ ≤ vmin⁻¹ *
      (‖edgeTransportOp hl hcoeff ⟨u.1, by rw [edgeTransportOp_domain]; exact u.2⟩‖ +
        max |γ₁| |γ₂| * ‖(u : EdgeSpace J l vmin vmax)‖) := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar : ℝ := max |γ₁| |γ₂|
  let Tu := edgeTransportOp hl hcoeff ⟨u.1, by rw [edgeTransportOp_domain]; exact u.2⟩
  have hdu_sum : HasSum (fun j : J ↦ ‖edgeDeriv hl u j‖) ‖edgeDeriv hl u‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (edgeDeriv hl u)
  have hTu_sum : HasSum (fun j : J ↦ ‖Tu j‖) ‖Tu‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) Tu
  have hu_sum : HasSum (fun j : J ↦ ‖(u : EdgeSpace J l vmin vmax) j‖)
      ‖(u : EdgeSpace J l vmin vmax)‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (u : EdgeSpace J l vmin vmax)
  refine hasSum_le_of_le hdu_sum ((hTu_sum.add (hu_sum.mul_left γbar)).mul_left vmin⁻¹) fun j ↦ ?_
  have hnorm_d : ‖edgeDeriv hl u j‖ =
      ∫ p, ‖edgeDeriv hl u j p‖ ∂(edgeMeasure (l j) vmin vmax) := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  have hnorm_T : ‖Tu j‖ = ∫ p, ‖Tu j p‖ ∂(edgeMeasure (l j) vmin vmax) := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  have hnorm_u : ‖(u : EdgeSpace J l vmin vmax) j‖ =
      ∫ p, ‖(u : EdgeSpace J l vmin vmax) j p‖ ∂(edgeMeasure (l j) vmin vmax) := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rw [hnorm_d, hnorm_T, hnorm_u, ← integral_const_mul γbar,
    ← integral_add (L1.integrable_coeFn _).norm ((L1.integrable_coeFn _).norm.const_mul γbar),
    ← integral_const_mul vmin⁻¹]
  refine integral_mono_ae (L1.integrable_coeFn _).norm
    (((L1.integrable_coeFn _).norm.add
      ((L1.integrable_coeFn _).norm.const_mul γbar)).const_mul vmin⁻¹) ?_
  filter_upwards [edgeTransportOp_coeFn hl hcoeff u j,
    Classical.choose_spec (Classical.choose_spec hcoeff.q_bounded) j,
    ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc)]
    with p htop hqp hpv
  have hv_pos : 0 < p.2 := hvmin.trans_le hpv.1
  have hq_le : |q j p| ≤ γbar := abs_le.mpr
    ⟨by linarith [hqp.1, le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|],
     by linarith [hqp.2, le_abs_self γ₂, le_max_right |γ₁| |γ₂|]⟩
  have heq : edgeDeriv hl u j p =
      -(p.2⁻¹) * (Tu j p + q j p * (u : EdgeSpace J l vmin vmax) j p) := by
    have htop' : Tu j p = -p.2 * edgeDeriv hl u j p - q j p * (u : EdgeSpace J l vmin vmax) j p :=
      htop
    rw [htop']
    field_simp [hv_pos.ne']
    ring
  rw [heq, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hv_pos)]
  have htri : ‖Tu j p + q j p * (u : EdgeSpace J l vmin vmax) j p‖ ≤
      ‖Tu j p‖ + |q j p| * ‖(u : EdgeSpace J l vmin vmax) j p‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc p.2⁻¹ * ‖Tu j p + q j p * (u : EdgeSpace J l vmin vmax) j p‖
      ≤ vmin⁻¹ * (‖Tu j p‖ + |q j p| * ‖(u : EdgeSpace J l vmin vmax) j p‖) :=
        mul_le_mul (inv_anti₀ hvmin hpv.1) htri (norm_nonneg _) (inv_nonneg.mpr hvmin.le)
    _ ≤ vmin⁻¹ * (‖Tu j p‖ + γbar * ‖(u : EdgeSpace J l vmin vmax) j p‖) := by gcongr

private def prNetworkToDom {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    NetworkStateSpace J l r vmin vmax →ₗ[ℝ] (networkMaxOp hl hr hcoeff).domain :=
  let A₀ := kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
  let hres := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam
  { toFun := fun z ↦ ⟨A₀.resolvent lam z,
      ((mem_kerOp_domain_iff _ _).mp (LinearPMap.resolvent_mem_domain hres z)).1⟩
    map_add' := fun z₁ z₂ ↦ Subtype.ext ((A₀.resolvent lam).map_add z₁ z₂)
    map_smul' := fun c z ↦ Subtype.ext ((A₀.resolvent lam).map_smul c z) }

private lemma norm_prNetwork_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ)
    (z : NetworkStateSpace J l r vmin vmax) :
    let P := networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
    let Re := uncoupledEdgeResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam
    let Rθ := uncoupledHistoryResolventCLM (vmin := vmin) (vmax := vmax)
      (fun j ↦ (hr j).le) hr_bdd lam
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    let C_del := max 0 (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin) * varSup η r)
    let C_L := C_del * (|lam| * ‖Rθ‖ + 1)
    let C_F := colNormSup M * (vmin⁻¹ * ((|lam| * ‖Re‖ + 1) + max |γ₁| |γ₂| * ‖Re‖))
    ‖(P.comp (prNetworkToDom hvmin hl hl_bdd hr hr_bdd hcoeff lam)) z‖ ≤ max C_L C_F * ‖z‖ := by
  let A₀ := kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
  let hres := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam
  let Re := uncoupledEdgeResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam
  let Rθ := uncoupledHistoryResolventCLM (vmin := vmin) (vmax := vmax)
    (fun j ↦ (hr j).le) hr_bdd lam
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_del := max 0 (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin) * varSup η r)
  let C_L := C_del * (|lam| * ‖Rθ‖ + 1)
  let C_F := colNormSup M * (vmin⁻¹ * ((|lam| * ‖Re‖ + 1) + max |γ₁| |γ₂| * ‖Re‖))
  have hker_dom := (mem_kerOp_domain_iff (networkMaxOp hl hr hcoeff)
    (networkTraceG hl hr hcoeff)).mp (LinearPMap.resolvent_mem_domain hres z)
  have hdoms := (mem_networkMaxOp_domain_iff hl hr hcoeff (A₀.resolvent lam z)).mp hker_dom.1
  let u_e : EdgeACDomain J l vmin vmax := ⟨(A₀.resolvent lam z).fst, hdoms.1⟩
  let u_θ : HistoryACDomain J r vmin vmax := ⟨(A₀.resolvent lam z).snd, hdoms.2⟩
  have hRz_eq : A₀.resolvent lam z = WithLp.toLp 1 (Re z.fst, Rθ z.snd) := by
    change (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).resolvent lam z = _
    rw [resolvent_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam,
      uncoupledNetworkResolventCLM_apply]
  have hRe_eq : u_e.1 = Re z.fst := by
    change (A₀.resolvent lam z).fst = _; rw [hRz_eq, WithLp.toLp_fst]
  have hRθ_eq : u_θ.1 = Rθ z.snd := by
    change (A₀.resolvent lam z).snd = _; rw [hRz_eq, WithLp.toLp_snd]
  have hG0 : networkTraceG hl hr hcoeff ⟨A₀.resolvent lam z, hker_dom.1⟩ = 0 := hker_dom.2
  rw [networkTraceG_apply] at hG0
  have htr_e0 : edgeTraceZero hl u_e = 0 := congrArg WithLp.fst hG0
  have htr_θ0 : historyTraceZero hr u_θ = 0 := congrArg WithLp.snd hG0
  have happ_res : A₀ ⟨A₀.resolvent lam z, LinearPMap.resolvent_mem_domain hres z⟩ =
      lam • A₀.resolvent lam z - z :=
    LinearPMap.apply_resolvent hres z
  have hmax_eq : networkMaxOp hl hr hcoeff ⟨A₀.resolvent lam z, hker_dom.1⟩ =
      lam • A₀.resolvent lam z - z := happ_res
  rw [networkMaxOp_apply] at hmax_eq
  have hTe_eq : edgeTransportOp hl hcoeff ⟨u_e.1, by rw [edgeTransportOp_domain]; exact u_e.2⟩ =
      lam • Re z.fst - z.fst := by
    have hfst := congrArg WithLp.fst hmax_eq
    dsimp only [WithLp.toLp_fst] at hfst
    change edgeTransportOp hl hcoeff ⟨(A₀.resolvent lam z).fst, _⟩ = _
    rw [hfst, WithLp.sub_fst, WithLp.smul_fst, ← hRe_eq]
  have hTθ_eq : historyDeriv hr u_θ = lam • Rθ z.snd - z.snd := by
    have hsnd := congrArg WithLp.snd hmax_eq
    dsimp only [WithLp.toLp_snd] at hsnd
    change historyDeriv hr ⟨(A₀.resolvent lam z).snd, _⟩ = _
    rw [← historyShiftOp_apply hr ⟨(A₀.resolvent lam z).snd, hdoms.2⟩, hsnd,
      WithLp.sub_snd, WithLp.smul_snd, ← hRθ_eq]
  have h_del_bd : ‖delayOp hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd u_θ‖ ≤
      C_L * ‖z.snd‖ := by
    refine (norm_delayOp_le hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd u_θ).trans ?_
    rw [htr_θ0, norm_zero, zero_add, hTθ_eq]
    have hsub_le : ‖lam • Rθ z.snd - z.snd‖ ≤ |lam| * ‖Rθ‖ * ‖z.snd‖ + ‖z.snd‖ := by
      have hsm : ‖lam • Rθ z.snd‖ ≤ |lam| * ‖Rθ‖ * ‖z.snd‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (Rθ.le_opNorm z.snd) (abs_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add_left hsm _)
    calc C_del * ‖lam • Rθ z.snd - z.snd‖
        ≤ C_del * (|lam| * ‖Rθ‖ * ‖z.snd‖ + ‖z.snd‖) :=
          mul_le_mul_of_nonneg_left hsub_le (le_max_left _ _)
      _ = C_L * ‖z.snd‖ := by dsimp [C_L]; ring
  have h_rout_bd : ‖routingTraceF hl hM u_e‖ ≤ C_F * ‖z.fst‖ := by
    rw [routingTraceF_apply]
    refine ((routingCLM vmin vmax M hM).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_routingCLM_le vmin vmax M hM)
      (norm_nonneg _)).trans ?_
    have h_end_le : ‖edgeTraceEnd hl u_e‖ ≤
        vmin⁻¹ * (((|lam| * ‖Re‖ + 1) + max |γ₁| |γ₂| * ‖Re‖) * ‖z.fst‖) := by
      refine (norm_edgeTraceEnd_le hl u_e).trans ?_
      rw [htr_e0, norm_zero, zero_add]
      refine (norm_edgeDeriv_le hvmin hl hcoeff u_e).trans ?_
      rw [hTe_eq, hRe_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvmin.le)
      have hsub_le : ‖lam • Re z.fst - z.fst‖ ≤ |lam| * (‖Re‖ * ‖z.fst‖) + ‖z.fst‖ := by
        have hsm : ‖lam • Re z.fst‖ ≤ |lam| * (‖Re‖ * ‖z.fst‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Re.le_opNorm _) (abs_nonneg _)
        exact (norm_sub_le _ _).trans (add_le_add_left hsm _)
      have hq_le : max |γ₁| |γ₂| * ‖Re z.fst‖ ≤ max |γ₁| |γ₂| * (‖Re‖ * ‖z.fst‖) :=
        mul_le_mul_of_nonneg_left (Re.le_opNorm _) (le_max_of_le_left (abs_nonneg _))
      calc ‖lam • Re z.fst - z.fst‖ + max |γ₁| |γ₂| * ‖Re z.fst‖
          ≤ (|lam| * (‖Re‖ * ‖z.fst‖) + ‖z.fst‖) + max |γ₁| |γ₂| * (‖Re‖ * ‖z.fst‖) :=
            add_le_add hsub_le hq_le
        _ = ((|lam| * ‖Re‖ + 1) + max |γ₁| |γ₂| * ‖Re‖) * ‖z.fst‖ := by ring
    calc colNormSup M * ‖edgeTraceEnd hl u_e‖
        ≤ colNormSup M *
            (vmin⁻¹ * (((|lam| * ‖Re‖ + 1) + max |γ₁| |γ₂| * ‖Re‖) * ‖z.fst‖)) :=
          mul_le_mul_of_nonneg_left h_end_le (colNormSup_nonneg M hM)
      _ = C_F * ‖z.fst‖ := by dsimp [C_F]; ring
  change ‖networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
    ⟨A₀.resolvent lam z, hker_dom.1⟩‖ ≤ max C_L C_F * ‖z‖
  rw [networkCouplingP_apply, norm_toLp_one_prod, WithLp.prod_norm_eq_of_L1]
  calc ‖delayOp hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd ⟨(A₀.resolvent lam z).snd, _⟩‖ +
        ‖routingTraceF hl hM ⟨(A₀.resolvent lam z).fst, _⟩‖
      ≤ C_L * ‖z.snd‖ + C_F * ‖z.fst‖ := add_le_add h_del_bd h_rout_bd
    _ ≤ max C_L C_F * ‖z.snd‖ + max C_L C_F * ‖z.fst‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = max C_L C_F * (‖z.fst‖ + ‖z.snd‖) := by ring

/-- Bounded operator $P R(\lambda, A_0) : X \toL[\mathbb{R}] Y$ for $\lambda \in \mathbb{R}$. -/
def prNetworkCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ) :
    NetworkStateSpace J l r vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
  let P := networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
  let Re := uncoupledEdgeResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam
  let Rθ := uncoupledHistoryResolventCLM (vmin := vmin) (vmax := vmax)
    (fun j ↦ (hr j).le) hr_bdd lam
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_del := max 0 (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin) * varSup η r)
  let C_L := C_del * (|lam| * ‖Rθ‖ + 1)
  let C_F := colNormSup M * (vmin⁻¹ * ((|lam| * ‖Re‖ + 1) + max |γ₁| |γ₂| * ‖Re‖))
  LinearMap.mkContinuous (P.comp (prNetworkToDom hvmin hl hl_bdd hr hr_bdd hcoeff lam))
    (max C_L C_F) fun z ↦
      norm_prNetwork_le hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam z

/-- Evaluation of `prNetworkCLM`. -/
@[simp, grind =]
theorem prNetworkCLM_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ)
    (z : NetworkStateSpace J l r vmin vmax) :
    prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam z =
      networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
        ⟨(kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).resolvent lam z,
          ((mem_kerOp_domain_iff (networkMaxOp hl hr hcoeff)
            (networkTraceG hl hr hcoeff)).mp
            (LinearPMap.resolvent_mem_domain
              (mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam)
              z)).1⟩ := by
  dsimp only [prNetworkCLM]
  rw [LinearMap.mkContinuous_apply]
  exact congrArg (networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) rfl

/-- Positivity of `prNetworkCLM` when $d\eta_j \ge 0$ and $M_{ij} \ge 0$. -/
theorem prNetworkCLM_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (lam : ℝ) {z : NetworkStateSpace J l r vmin vmax} (hz : 0 ≤ z) :
    0 ≤ prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam z := by
  rw [prNetworkCLM_apply]
  refine networkCouplingP_nonneg hvmin hv hl hr hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos ?_
  change 0 ≤ (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).resolvent lam z
  rw [resolvent_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam]
  exact uncoupledNetworkResolventCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd
    (fun j ↦ (hr j).le) hr_bdd hcoeff lam hz

/-- Candidate coupled resolvent
$R(\lambda, A_0) + D_\lambda (I - P D_\lambda)^{-1} P R(\lambda, A_0)$ on `NetworkStateSpace`. -/
def coupledNetworkResolventCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ) :
    NetworkStateSpace J l r vmin vmax →L[ℝ] NetworkStateSpace J l r vmin vmax :=
  (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).resolvent lam +
    (dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff lam).comp
      ((invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
        hvar_bdd hM lam)).comp
        (prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam))

/-- Definitional evaluation of `coupledNetworkResolventCLM`. -/
theorem coupledNetworkResolventCLM_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ)
    (z : NetworkStateSpace J l r vmin vmax) :
    coupledNetworkResolventCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam z =
      uncoupledNetworkResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam z +
        dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam
          (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
            hvar_bdd hM lam)
            (prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam z)) := by
  dsimp only [coupledNetworkResolventCLM]
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    resolvent_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam]

/-- Positivity of `coupledNetworkResolventCLM` when `gelfandRadius (P D_lam) < 1`, $d\eta_j \ge 0$,
and $M_{ij} \ge 0$. -/
theorem coupledNetworkResolventCLM_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {lam : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam) < 1)
    {z : NetworkStateSpace J l r vmin vmax} (hz : 0 ≤ z) :
    0 ≤ coupledNetworkResolventCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
      lam z := by
  rw [coupledNetworkResolventCLM_apply]
  exact add_nonneg
    (uncoupledNetworkResolventCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd
      (fun j ↦ (hr j).le) hr_bdd hcoeff lam hz)
    (dirichletNetworkCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff lam
      (invOneSub_nonneg_of_gelfandRadius_lt_one
        (fun _ hy ↦ boundaryFeedbackCLM_nonneg hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
          hη hη_pos hvar_bdd hM hM_pos lam hy) hr_lt _
        (prNetworkCLM_nonneg hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos lam hz)))

/-- Exact resolvent characterization `IsResolventAt` for `kineticCoupledOp` whenever
`gelfandRadius (P D_lam) < 1`. -/
theorem isResolventAt_kineticCoupledOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {lam : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam) < 1) :
    LinearPMap.IsResolventAt
      (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) lam
      (coupledNetworkResolventCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
        lam) := by
  let tildeA := networkMaxOp hl hr hcoeff
  let G := networkTraceG hl hr hcoeff
  let P := networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
  let A₀ := kerOp tildeA G
  let hres := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam
  let D_lam := dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
    hcoeff lam
  let PD_lam := boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam
  let R_lam := coupledNetworkResolventCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hvar_bdd hM lam
  have hright_inv : ∀ v : NetworkBoundarySpace J vmin vmax,
      invOneSub PD_lam v - PD_lam (invOneSub PD_lam v) = v := fun v ↦
    congrArg (fun L ↦ L v) (id_sub_comp_invOneSub hr_lt)
  have hleft_inv : ∀ v : NetworkBoundarySpace J vmin vmax,
      invOneSub PD_lam (v - PD_lam v) = v := fun v ↦
    congrArg (fun L ↦ L v) (invOneSub_comp_id_sub hr_lt)
  have hdom : ∀ z : NetworkStateSpace J l r vmin vmax,
      R_lam z ∈ (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).domain := by
    intro z
    rw [mem_kineticCoupledOp_domain_iff]
    let x₁ := A₀.resolvent lam z
    have hx₁_mem := (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hres z)
    let y := invOneSub PD_lam (prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM lam z)
    have hd_mem := dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y
    have hsum_mem : R_lam z ∈ tildeA.domain := tildeA.domain.add_mem hx₁_mem.1 hd_mem
    refine ⟨hsum_mem, ?_⟩
    have hsplit : (⟨R_lam z, hsum_mem⟩ : tildeA.domain) = ⟨x₁, hx₁_mem.1⟩ + ⟨D_lam y, hd_mem⟩ :=
      Subtype.ext rfl
    rw [hsplit, G.map_add, P.map_add, hx₁_mem.2, zero_add,
      networkTraceG_dirichletNetworkCLM, networkCouplingP_dirichletNetworkCLM]
    change y = prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam z +
      PD_lam y
    exact (eq_add_of_sub_eq' (hright_inv _)).trans (add_comm _ _)
  refine ⟨hdom, fun z ↦ ?_, fun w ↦ ?_⟩
  · let x₁ := A₀.resolvent lam z
    have hx₁_mem := (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hres z)
    let y := invOneSub PD_lam (prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM lam z)
    have hd_mem := dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y
    have hsplit : (⟨R_lam z, ((mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη
        hvar_bdd hM).mp (hdom z)).1⟩ : tildeA.domain) = ⟨x₁, hx₁_mem.1⟩ + ⟨D_lam y, hd_mem⟩ :=
      Subtype.ext rfl
    rw [kineticCoupledOp_apply, hsplit, tildeA.map_add, networkMaxOp_dirichletNetworkCLM]
    have hAx₁ : tildeA ⟨x₁, hx₁_mem.1⟩ = lam • x₁ - z := by
      have h1 := LinearPMap.apply_resolvent hres z
      have h2 : A₀ ⟨x₁, LinearPMap.resolvent_mem_domain hres z⟩ = tildeA ⟨x₁, hx₁_mem.1⟩ := rfl
      rwa [h2] at h1
    rw [hAx₁]
    change lam • (x₁ + D_lam y) - ((lam • x₁ - z) + lam • D_lam y) = z
    rw [smul_add]; abel
  · obtain ⟨hw_tilde, hGP⟩ := (mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη
      hvar_bdd hM).mp w.2
    let w_t : tildeA.domain := ⟨w.1, hw_tilde⟩
    let d_val := D_lam (G w_t)
    have hd_mem := dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam (G w_t)
    let d : tildeA.domain := ⟨d_val, hd_mem⟩
    let w₀ : tildeA.domain := w_t - d
    have hw₀_ker : (w₀ : NetworkStateSpace J l r vmin vmax) ∈ A₀.domain := by
      rw [mem_kerOp_domain_iff]
      refine ⟨w₀.2, ?_⟩
      change G (w_t - d) = 0
      rw [G.map_sub, networkTraceG_dirichletNetworkCLM, sub_self]
    have hAw₀ : A₀ ⟨w₀.1, hw₀_ker⟩ = tildeA w_t - lam • d_val := by
      rw [kerOp_apply]
      have heq : (⟨w₀.1, (mem_kerOp_domain_iff tildeA G).mp hw₀_ker |>.1⟩ : tildeA.domain) =
          w_t - d := Subtype.ext rfl
      rw [heq, tildeA.map_sub, networkMaxOp_dirichletNetworkCLM]
    let v : NetworkStateSpace J l r vmin vmax :=
      lam • (w : NetworkStateSpace J l r vmin vmax) -
        kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM w
    have hv_eq : v = lam • (w₀ : NetworkStateSpace J l r vmin vmax) - A₀ ⟨w₀.1, hw₀_ker⟩ := by
      dsimp [v]; rw [kineticCoupledOp_apply, hAw₀]
      have hw₀_val : (w₀ : NetworkStateSpace J l r vmin vmax) = (w : _) - d_val := rfl
      have hsub : (⟨w.1, ((mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη
          hvar_bdd hM).mp w.2).1⟩ : tildeA.domain) = w_t := Subtype.ext rfl
      rw [hw₀_val, smul_sub, hsub]; abel
    have hRv : A₀.resolvent lam v = (w : NetworkStateSpace J l r vmin vmax) - d_val := by
      rw [hv_eq, LinearPMap.resolvent_smul_sub_apply hres ⟨w₀.1, hw₀_ker⟩]; rfl
    have hPRv : prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam v =
        G w_t - PD_lam (G w_t) := by
      rw [prNetworkCLM_apply]
      have hsub_dom : (⟨A₀.resolvent lam v,
          ((mem_kerOp_domain_iff tildeA G).mp
            (LinearPMap.resolvent_mem_domain hres v)).1⟩ : tildeA.domain) = w_t - d :=
        Subtype.ext hRv
      rw [hsub_dom, P.map_sub, ← hGP, networkCouplingP_dirichletNetworkCLM]
    change A₀.resolvent lam v + D_lam (invOneSub PD_lam
      (prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam v)) =
      (w : NetworkStateSpace J l r vmin vmax)
    rw [hRv, hPRv, hleft_inv (G w_t)]
    exact sub_add_cancel _ _

/-- Membership in `(kineticCoupledOp ...).resolventSet` whenever `gelfandRadius (P D_lam) < 1`. -/
theorem mem_resolventSet_kineticCoupledOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {lam : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam) < 1) :
    lam ∈ (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).resolventSet :=
  (isResolventAt_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
    hM hr_lt).mem_resolventSet

/-- Explicit resolvent formula for `kineticCoupledOp`:
$R(\lambda, \mathcal{A}) = R(\lambda, A_0) + D_\lambda (I - P D_\lambda)^{-1} P R(\lambda, A_0)$. -/
theorem resolvent_kineticCoupledOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {lam : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam) < 1) :
    (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).resolvent lam =
      coupledNetworkResolventCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
      hM hr_lt)

/-! ### 3. Density of $D(A_0)$ and $D(\mathcal{A})$ in `NetworkStateSpace` -/

private lemma exists_smooth_compact_approx_interval_prod {a b vmin vmax : ℝ} (hab : a < b)
    (_hv : vmin ≤ vmax)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × ℝ → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ Set.Ioo a b ×ˢ Set.univ ∧
      (∫⁻ p, ‖u p - g p‖ₑ
        ∂((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax))).toReal ≤ ε := by
  let μx := volume.restrict (Set.Ioo a b)
  let μv := velocityMeasure vmin vmax
  let μ := μx.prod μv
  have hfin_μ : IsFiniteMeasure μ := inferInstance
  have hlen : 0 < b - a := sub_pos.mpr hab
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦
    let δ := (b - a) / (4 * ((n : ℝ) + 1))
    Set.Icc (a + δ) (b - δ) ×ˢ Set.Icc vmin vmax
  let T_open : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.univ
  have hT_open : IsOpen T_open := isOpen_Ioo.prod isOpen_univ
  have hK_sub : ∀ n : ℕ, K n ⊆ T_open := fun n p hp ↦ by
    have hδ_pos : 0 < (b - a) / (4 * ((n : ℝ) + 1)) := div_pos hlen (by positivity)
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun _ ↦ isClosed_Icc.prod isClosed_Icc
  have hcomp_meas : ∀ n : ℕ,
      μ (T_open \ K n) ≤ ENNReal.ofReal ((b - a) / (2 * ((n : ℝ) + 1))) * μv Set.univ :=
    fun n ↦ by
      let δ := (b - a) / (4 * ((n : ℝ) + 1))
      have hδ_pos : 0 < δ := div_pos hlen (by positivity)
      have hsub : T_open \ K n ⊆
          ((Set.Ioo a (a + δ) ∪ Set.Ioo (b - δ) b) ×ˢ Set.univ) ∪
            (Set.univ ×ˢ (Set.Icc vmin vmax)ᶜ) := by
        rintro ⟨x, v⟩ ⟨⟨⟨hx1, hx2⟩, -⟩, hnot⟩
        by_cases hv_in : v ∈ Set.Icc vmin vmax
        · refine Or.inl ⟨?_, mem_univ _⟩
          have hx_not : ¬ (a + δ ≤ x ∧ x ≤ b - δ) := fun h ↦ hnot ⟨h, hv_in⟩
          rcases lt_or_ge x (a + δ) with h1 | h1
          · exact Or.inl ⟨hx1, h1⟩
          · exact Or.inr ⟨not_le.mp fun h2 ↦ hx_not ⟨h1, h2⟩, hx2⟩
        · exact Or.inr ⟨mem_univ _, hv_in⟩
      have hnull : μ (Set.univ ×ˢ (Set.Icc vmin vmax)ᶜ) = 0 := by
        rw [Measure.prod_prod]
        have hvc : μv (Set.Icc vmin vmax)ᶜ = 0 := by
          dsimp only [μv]
          rw [velocityMeasure_def, Measure.restrict_apply' measurableSet_Icc,
            Set.compl_inter_self, measure_empty]
        rw [hvc, mul_zero]
      calc μ (T_open \ K n)
          ≤ μ (((Set.Ioo a (a + δ) ∪ Set.Ioo (b - δ) b) ×ˢ Set.univ) ∪
              (Set.univ ×ˢ (Set.Icc vmin vmax)ᶜ)) := measure_mono hsub
        _ ≤ μ ((Set.Ioo a (a + δ) ∪ Set.Ioo (b - δ) b) ×ˢ Set.univ) +
              μ (Set.univ ×ˢ (Set.Icc vmin vmax)ᶜ) := measure_union_le _ _
        _ = μ ((Set.Ioo a (a + δ) ∪ Set.Ioo (b - δ) b) ×ˢ Set.univ) := by rw [hnull, add_zero]
        _ = μx (Set.Ioo a (a + δ) ∪ Set.Ioo (b - δ) b) * μv Set.univ := Measure.prod_prod _ _
        _ ≤ (volume (Set.Ioo a (a + δ)) + volume (Set.Ioo (b - δ) b)) * μv Set.univ := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            exact (Measure.restrict_le_self _).trans (measure_union_le _ _)
        _ = ENNReal.ofReal ((b - a) / (2 * ((n : ℝ) + 1))) * μv Set.univ := by
            rw [Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, sub_sub_cancel,
              ← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]
            congr 2; dsimp [δ]; field_simp; ring
  have hcomp_zero : Tendsto (fun n : ℕ ↦ μ (T_open \ K n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      hcomp_meas
    have htendsto_zero : Tendsto (fun n : ℕ ↦ (b - a) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [ENNReal.ofReal_zero] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htendsto_zero)
        (Or.inr (measure_ne_top μv Set.univ))
  have htail_zero : Tendsto (fun n : ℕ ↦ (∫⁻ p in T_open \ K n, ‖u p‖ₑ ∂μ).toReal)
      atTop (𝓝 0) := by
    have ht := tendsto_setLIntegral_zero (by
      rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
      exact Lp.eLpNorm_ne_top u) hcomp_zero
    have ht2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_zero.eventually (gt_mem_nhds (half_pos hε)))
  let u_N : ℝ × ℝ → ℝ := (K N).indicator u
  have huN_mem : MemLp u_N 1 μ :=
    (Lp.memLp u).indicator (hK_closed N).measurableSet.nullMeasurableSet
  have h_u_sub : (∫⁻ p, ‖u p - u_N p‖ₑ ∂μ).toReal ≤ ε / 2 := by
    have hμ_T : μ (T_openᶜ) = 0 := by
      have h_eq : (T_openᶜ : Set (ℝ × ℝ)) = (Set.Ioo a b)ᶜ ×ˢ Set.univ := by
        ext ⟨x, v⟩; simp [T_open]
      rw [h_eq, Measure.prod_prod]
      have : μx (Set.Ioo a b)ᶜ = 0 := by simp [μx]
      rw [this, zero_mul]
    have hcongr : (fun p ↦ ‖u p - u_N p‖ₑ) =ᵐ[μ] (T_open \ K N).indicator (fun p ↦ ‖u p‖ₑ) := by
      filter_upwards [compl_mem_ae_iff.mpr hμ_T] with p hp
      have hpT : p ∈ T_open := not_not.mp hp
      by_cases hpK : p ∈ K N
      · simp [u_N, hpK, show p ∉ T_open \ K N from fun h ↦ h.2 hpK]
      · simp [u_N, hpK, show p ∈ T_open \ K N from ⟨hpT, hpK⟩]
    rw [lintegral_congr_ae hcongr, lintegral_indicator (hT_open.sdiff (hK_closed N)).measurableSet]
    exact (hN N le_rfl).le
  obtain ⟨g, hg_supp, hg_cd, hg_tsupp, hg_err⟩ :=
    huN_mem.exist_contDiff_tsupport_subset_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
      (hK_closed N) (hT_open.mem_nhdsSet.mpr (hK_sub N))
      (Eventually.of_forall fun p hp ↦ Set.indicator_of_notMem hp _) (half_pos hε)
  have hg_mem : MemLp g 1 μ :=
    Continuous.memLp_of_hasCompactSupport hg_cd.continuous hg_supp
  refine ⟨g, hg_supp, hg_cd, hg_tsupp, ?_⟩
  have h_uN_g : (∫⁻ p, ‖u_N p - g p‖ₑ ∂μ).toReal ≤ ε / 2 := by
    have hcongr_int : (∫⁻ p, ‖u_N p - g p‖ₑ ∂μ) = eLpNorm (u_N - g) 1 μ :=
      (eLpNorm_one_eq_lintegral_eNorm
        (huN_mem.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable)).symm
    rw [hcongr_int]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_err).trans
      (ENNReal.toReal_ofReal (half_pos hε).le).le
  have htri : (∫⁻ p, ‖u p - g p‖ₑ ∂μ) ≤
      (∫⁻ p, ‖u p - u_N p‖ₑ ∂μ) + (∫⁻ p, ‖u_N p - g p‖ₑ ∂μ) := by
    calc ∫⁻ p, ‖u p - g p‖ₑ ∂μ
        ≤ ∫⁻ p, (‖u p - u_N p‖ₑ + ‖u_N p - g p‖ₑ) ∂μ := lintegral_mono fun p ↦ by
          simpa only [sub_add_sub_cancel] using eNorm_add_le (u p - u_N p) (u_N p - g p)
      _ = (∫⁻ p, ‖u p - u_N p‖ₑ ∂μ) + ∫⁻ p, ‖u_N p - g p‖ₑ ∂μ :=
          lintegral_add_left'
            ((Lp.aestronglyMeasurable u).sub huN_mem.aestronglyMeasurable).eNorm _
  have hfin1 : (∫⁻ p, ‖u p - u_N p‖ₑ ∂μ) ≠ ⊤ := by
    have hcongr1 : (∫⁻ p, ‖u p - u_N p‖ₑ ∂μ) = eLpNorm ((u : ℝ × ℝ → ℝ) - u_N) 1 μ :=
      (eLpNorm_one_eq_lintegral_eNorm
        ((Lp.aestronglyMeasurable u).sub huN_mem.aestronglyMeasurable)).symm
    rw [hcongr1]
    exact ((Lp.memLp u).sub huN_mem).eLpNorm_ne_top
  have hfin2 : (∫⁻ p, ‖u_N p - g p‖ₑ ∂μ) ≠ ⊤ := by
    have hcongr2 : (∫⁻ p, ‖u_N p - g p‖ₑ ∂μ) = eLpNorm (u_N - g) 1 μ :=
      (eLpNorm_one_eq_lintegral_eNorm
        (huN_mem.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable)).symm
    rw [hcongr2]
    exact (huN_mem.sub hg_mem).eLpNorm_ne_top
  exact ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) htri).trans_eq
    (ENNReal.toReal_add hfin1 hfin2)).trans (by linarith)

private lemma hasCompactSupport_fderiv_dir_x {g : ℝ × ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0)) :=
  (hg.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) rfl

private lemma lp_finset_sum_single_eval {J : Type*} {E : J → Type*}
    [DecidableEq J] [∀ j, NormedAddCommGroup (E j)]
    (s : Finset J) (u : ∀ j : J, E j) :
    let w : ↥(lp E 1) := ∑ j ∈ s, lp.single (E := E) 1 j (u j)
    (∀ j ∈ s, w j = u j) ∧ (∀ j ∉ s, w j = 0) := by
  intro w
  let eval_j : ∀ j : J, ↥(lp E 1) →+ E j := fun j ↦
    { toFun := (· j), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · change eval_j j (∑ k ∈ s, lp.single (E := E) 1 k (u k)) = u j
    rw [map_sum, Finset.sum_eq_single j]
    · exact lp.single_apply_self (E := E) 1 j (u j)
    · intro k _ hkj; exact lp.single_apply_ne (E := E) 1 k (u k) (Ne.symm hkj)
    · intro hnot; exact absurd hj hnot
  · change eval_j j (∑ k ∈ s, lp.single (E := E) 1 k (u k)) = 0
    rw [map_sum, Finset.sum_eq_zero]
    intro k hk; exact lp.single_apply_ne (E := E) 1 k (u k) (fun heq ↦ hj (heq ▸ hk))

private lemma lp_sub_finset_sum_norm_lt {J : Type*} {E : J → Type*}
    [DecidableEq J] [∀ j, NormedAddCommGroup (E j)]
    (x : ↥(lp E 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset J,
      let δ := ε / (4 * ((s.card : ℝ) + 1))
      0 < δ ∧ ∀ u : ∀ j : J, E j, (∀ j ∈ s, ‖x j - u j‖ ≤ δ) →
        ‖x - ∑ j ∈ s, lp.single (E := E) 1 j (u j)‖ < ε := by
  have hx_sum : Summable (fun j : J ↦ ‖x j‖) := by
    simpa [ENNReal.toReal_one] using
      (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable
  obtain ⟨s, hs⟩ := Summable.vanishing hx_sum (Iio_mem_nhds (half_pos hε))
  refine ⟨s, div_pos hε (by positivity), fun u hu ↦ ?_⟩
  let δ := ε / (4 * ((s.card : ℝ) + 1))
  let w : ↥(lp E 1) := ∑ j ∈ s, lp.single (E := E) 1 j (u j)
  obtain ⟨hw_in, hw_out⟩ := lp_finset_sum_single_eval s u
  have hdiff_sum : HasSum (fun j : J ↦ ‖(x - w) j‖) ‖x - w‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) (x - w)
  have h_fin_le : ∀ t : Finset J, (∑ j ∈ t, ‖(x - w) j‖) ≤ (s.card : ℝ) * δ + (ε / 2) :=
    fun t ↦ by
      have hsplit : ∑ j ∈ t, ‖(x - w) j‖ =
          (∑ j ∈ t.filter (· ∈ s), ‖(x - w) j‖) +
            ∑ j ∈ t.filter (· ∉ s), ‖(x - w) j‖ :=
        (Finset.sum_filter_add_sum_filter_not t (· ∈ s) _).symm
      have h1 : (∑ j ∈ t.filter (· ∈ s), ‖(x - w) j‖) ≤ (s.card : ℝ) * δ := by
        calc ∑ j ∈ t.filter (· ∈ s), ‖(x - w) j‖
            ≤ ∑ j ∈ s, ‖(x - w) j‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ (Finset.mem_filter.mp hj).2)
                fun _ _ _ ↦ norm_nonneg _
          _ ≤ ∑ _ ∈ s, δ := Finset.sum_le_sum fun j hjs ↦ by
              change ‖x j - w j‖ ≤ δ; rw [hw_in j hjs]; exact hu j hjs
          _ = (s.card : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ j ∈ t.filter (· ∉ s), ‖(x - w) j‖) < ε / 2 := by
        have heq : ∑ j ∈ t.filter (· ∉ s), ‖(x - w) j‖ =
            ∑ j ∈ t.filter (· ∉ s), ‖x j‖ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          change ‖x j - w j‖ = ‖x j‖; rw [hw_out j (Finset.mem_filter.mp hj).2, sub_zero]
        rw [heq]
        have hdisj : Disjoint (t.filter (· ∉ s)) s :=
          Finset.disjoint_left.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hvan := hs (t.filter (· ∉ s)) hdisj
        simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using hvan
      linarith
  have hnorm_le : ‖x - w‖ ≤ (s.card : ℝ) * δ + ε / 2 :=
    hdiff_sum.tsum_eq ▸ Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) h_fin_le
  have hcard_lt : (s.card : ℝ) * δ < ε / 2 := by
    dsimp [δ]
    calc (s.card : ℝ) * (ε / (4 * ((s.card : ℝ) + 1)))
        = (ε / 4) * ((s.card : ℝ) / ((s.card : ℝ) + 1)) := by field_simp
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ < ε / 2 := by linarith
  linarith

private lemma dense_edgeACDomain_zero_trace {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (f : EdgeSpace J l vmin vmax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EdgeACDomain J l vmin vmax, edgeTraceZero hl w = 0 ∧ ‖f - w.1‖ < ε := by
  classical
  obtain ⟨s, hδ_pos, hnorm_s⟩ := lp_sub_finset_sum_norm_lt f hε
  let δ : ℝ := ε / (4 * ((s.card : ℝ) + 1))
  let approx_j : ∀ j : J, ∃ (u du : ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax))),
      (∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
        u p = (0 : VelocitySpace vmin vmax) p.2 + ∫ y in Set.Ioc 0 p.1, du (y, p.2)) ∧
      ‖f j - u‖ ≤ δ := fun j ↦ by
    obtain ⟨g, hg_supp, hg_cd, hg_tsupp, hg_err⟩ :=
      exists_smooth_compact_approx_interval_prod (hl j) hv (f j) hδ_pos
    let μ := edgeMeasure (l j) vmin vmax
    let dg : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g p (1, 0)
    have hdg_cont : Continuous dg :=
      ((hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hg_mem : MemLp g 1 μ := Continuous.memLp_of_hasCompactSupport hg_cd.continuous hg_supp
    have hdg_mem : MemLp dg 1 μ :=
      Continuous.memLp_of_hasCompactSupport hdg_cont (hasCompactSupport_fderiv_dir_x hg_supp)
    refine ⟨hg_mem.toLp g, hdg_mem.toLp dg, ?_, ?_⟩
    · filter_upwards [hg_mem.coeFn_toLp,
        ae_edge_of_ae_velocity (lj := l j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
        ae_edge_of_ae_velocity (lj := l j) (ae_slice_eq_of_ae_prod hdg_mem.coeFn_toLp),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp h0 hdg hp1
      have hsub : Set.Ioc 0 p.1 ⊆ Set.Icc 0 (l j) := fun _ hy ↦ ⟨hy.1.le, hy.2.trans hp1.2.le⟩
      have hd_g : ∀ y ∈ Set.uIcc 0 p.1,
          HasDerivAt (fun x : ℝ ↦ g (x, p.2)) (dg (y, p.2)) y := fun y _ ↦
        (hg_cd.differentiable (by simp) (y, p.2)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_id y).prodMk (hasDerivAt_const y p.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_g
        ((hdg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 p.1)
      have hg0 : g (0, p.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ (lt_irrefl 0) (hg_tsupp hmem).1.1
      rw [intervalIntegral.integral_of_le hp1.1.le, hg0, sub_zero] at hftc
      change (hg_mem.toLp g) p = ((0 : VelocitySpace vmin vmax) : ℝ → ℝ) p.2 +
        ∫ y in Set.Ioc 0 p.1, (hdg_mem.toLp dg) (y, p.2)
      have h0' : ((0 : VelocitySpace vmin vmax) : ℝ → ℝ) p.2 = 0 := h0
      rw [hp, h0', zero_add, hdg (Set.Ioc 0 p.1) measurableSet_Ioc hsub, hftc]
    · have hnorm_eq : ‖f j - hg_mem.toLp g‖ = (∫⁻ p, ‖f j p - g p‖ₑ ∂μ).toReal := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f j) (hg_mem.toLp g), hg_mem.coeFn_toLp] with p h1 h2
        rw [h1, Pi.sub_apply, h2]
      exact hnorm_eq.symm ▸ hg_err
  choose uj duj huj_rep huj_err using approx_j
  let w_val : EdgeSpace J l vmin vmax := ∑ j ∈ s, lp.single 1 j (uj j)
  let dw_val : EdgeSpace J l vmin vmax := ∑ j ∈ s, lp.single 1 j (duj j)
  obtain ⟨hw_in, hw_out⟩ := lp_finset_sum_single_eval s uj
  obtain ⟨hdw_in, hdw_out⟩ := lp_finset_sum_single_eval s duj
  have hrep : IsEdgeACRep w_val 0 dw_val := fun j ↦ by
    by_cases hjs : j ∈ s
    · filter_upwards [huj_rep j] with p hp
      change w_val j p = (0 : JunctionSpace J vmin vmax) j p.2 +
        ∫ y in Set.Ioc 0 p.1, dw_val j (y, p.2)
      rw [hw_in j hjs, hdw_in j hjs]; exact hp
    · filter_upwards [IsEdgeACRep.zero (J := J) (l := l) (vmin := vmin) (vmax := vmax) j]
        with p hp
      change w_val j p = (0 : JunctionSpace J vmin vmax) j p.2 +
        ∫ y in Set.Ioc 0 p.1, dw_val j (y, p.2)
      rw [hw_out j hjs, hdw_out j hjs]; exact hp
  obtain ⟨hw_dom, htr_w, _⟩ := edgeTraceZero_and_edgeDeriv_eq_of_isEdgeACRep hl hrep
  exact ⟨⟨w_val, hw_dom⟩, htr_w, hnorm_s uj fun j _ ↦ huj_err j⟩

private lemma dense_historyACDomain_zero_trace {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j) (φ : HistorySpace J r vmin vmax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : HistoryACDomain J r vmin vmax, historyTraceZero hr ψ = 0 ∧ ‖φ - ψ.1‖ < ε := by
  classical
  obtain ⟨s, hδ_pos, hnorm_s⟩ := lp_sub_finset_sum_norm_lt φ hε
  let δ : ℝ := ε / (4 * ((s.card : ℝ) + 1))
  let approx_j : ∀ j : J, ∃ (u du : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax))),
      (∀ᵐ p ∂(historyMeasure (r j) vmin vmax),
        u p = (0 : VelocitySpace vmin vmax) p.2 - ∫ σ in Set.Ioc p.1 0, du (σ, p.2)) ∧
      ‖φ j - u‖ ≤ δ := fun j ↦ by
    obtain ⟨g, hg_supp, hg_cd, hg_tsupp, hg_err⟩ :=
      exists_smooth_compact_approx_interval_prod (neg_lt_zero.mpr (hr j)) hv (φ j) hδ_pos
    let μ := historyMeasure (r j) vmin vmax
    let dg : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g p (1, 0)
    have hdg_cont : Continuous dg :=
      ((hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hg_mem : MemLp g 1 μ := Continuous.memLp_of_hasCompactSupport hg_cd.continuous hg_supp
    have hdg_mem : MemLp dg 1 μ :=
      Continuous.memLp_of_hasCompactSupport hdg_cont (hasCompactSupport_fderiv_dir_x hg_supp)
    refine ⟨hg_mem.toLp g, hdg_mem.toLp dg, ?_, ?_⟩
    · filter_upwards [hg_mem.coeFn_toLp,
        ae_history_of_ae_velocity (rj := r j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
        ae_history_of_ae_velocity (rj := r j) (ae_slice_eq_of_ae_prod hdg_mem.coeFn_toLp),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp h0 hdg hp1
      have hsub : Set.Ioc p.1 0 ⊆ Set.Icc (-(r j)) 0 := fun _ hσ ↦ ⟨hp1.1.le.trans hσ.1.le, hσ.2⟩
      have hd_g : ∀ σ ∈ Set.uIcc p.1 0,
          HasDerivAt (fun s : ℝ ↦ g (s, p.2)) (dg (σ, p.2)) σ := fun σ _ ↦
        (hg_cd.differentiable (by simp) (σ, p.2)).hasFDerivAt.comp_hasDerivAt σ
          ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ p.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_g
        ((hdg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable p.1 0)
      have hg0 : g (0, p.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ (lt_irrefl 0) (hg_tsupp hmem).1.2
      rw [intervalIntegral.integral_of_le hp1.2.le, hg0, zero_sub] at hftc
      change (hg_mem.toLp g) p = ((0 : VelocitySpace vmin vmax) : ℝ → ℝ) p.2 -
        ∫ σ in Set.Ioc p.1 0, (hdg_mem.toLp dg) (σ, p.2)
      have h0' : ((0 : VelocitySpace vmin vmax) : ℝ → ℝ) p.2 = 0 := h0
      rw [hp, h0', zero_sub, hdg (Set.Ioc p.1 0) measurableSet_Ioc hsub, hftc, neg_neg]
    · have hnorm_eq : ‖φ j - hg_mem.toLp g‖ = (∫⁻ p, ‖φ j p - g p‖ₑ ∂μ).toReal := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (φ j) (hg_mem.toLp g), hg_mem.coeFn_toLp] with p h1 h2
        rw [h1, Pi.sub_apply, h2]
      exact hnorm_eq.symm ▸ hg_err
  choose uj duj huj_rep huj_err using approx_j
  let ψ_val : HistorySpace J r vmin vmax := ∑ j ∈ s, lp.single 1 j (uj j)
  let dψ_val : HistorySpace J r vmin vmax := ∑ j ∈ s, lp.single 1 j (duj j)
  obtain ⟨hψ_in, hψ_out⟩ := lp_finset_sum_single_eval s uj
  obtain ⟨hdψ_in, hdψ_out⟩ := lp_finset_sum_single_eval s duj
  have hrep : IsHistoryACRep ψ_val 0 dψ_val := fun j ↦ by
    by_cases hjs : j ∈ s
    · filter_upwards [huj_rep j] with p hp
      change ψ_val j p = (0 : JunctionSpace J vmin vmax) j p.2 -
        ∫ σ in Set.Ioc p.1 0, dψ_val j (σ, p.2)
      rw [hψ_in j hjs, hdψ_in j hjs]; exact hp
    · filter_upwards [IsHistoryACRep.zero (J := J) (r := r) (vmin := vmin) (vmax := vmax) j]
        with p hp
      change ψ_val j p = (0 : JunctionSpace J vmin vmax) j p.2 -
        ∫ σ in Set.Ioc p.1 0, dψ_val j (σ, p.2)
      rw [hψ_out j hjs, hdψ_out j hjs]; exact hp
  obtain ⟨hψ_dom, htr_ψ, _⟩ := historyTraceZero_and_historyDeriv_eq_of_isHistoryACRep hr hrep
  exact ⟨⟨ψ_val, hψ_dom⟩, htr_ψ, hnorm_s uj fun j _ ↦ huj_err j⟩

/-- Density of the uncoupled domain $D(A_0) = \ker G \subset D(\tilde{A})$ in
`NetworkStateSpace`. -/
theorem dense_uncoupledNetworkOp_domain {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    Dense ((kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).domain :
      Set (NetworkStateSpace J l r vmin vmax)) := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨w, hw0, hw_lt⟩ := dense_edgeACDomain_zero_trace hv hl z.fst (half_pos hε)
  obtain ⟨ψ, hψ0, hψ_lt⟩ := dense_historyACDomain_zero_trace hv hr z.snd (half_pos hε)
  let ζ : NetworkStateSpace J l r vmin vmax := WithLp.toLp 1 (w.1, ψ.1)
  have hζ_mem : ζ ∈ (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).domain := by
    rw [mem_kerOp_domain_iff]
    refine ⟨(mem_networkMaxOp_domain_iff hl hr hcoeff ζ).mpr ⟨w.2, ψ.2⟩, ?_⟩
    rw [networkTraceG_apply]
    exact WithLp.ofLp_injective 1 <| Prod.ext hw0 hψ0
  refine ⟨ζ, ?_, hζ_mem⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
  have h1 : (z - ζ).fst = z.fst - w.1 := rfl
  have h2 : (z - ζ).snd = z.snd - ψ.1 := rfl
  rw [h1, h2]
  linarith

/-- Density of the coupled closed-loop domain $D(\mathcal{A}) = \ker(G - P) \subset D(\tilde{A})$
in `NetworkStateSpace`. -/
theorem dense_kineticCoupledOp_domain {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    Dense ((kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).domain :
      Set (NetworkStateSpace J l r vmin vmax)) := by
  obtain ⟨lam₁, C_inv, hlam₁_nn, _, hlam₁_spec⟩ :=
    exists_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hvar_bdd hM
  let tildeA := networkMaxOp hl hr hcoeff
  let G := networkTraceG hl hr hcoeff
  let P := networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar : ℝ := max |γ₁| |γ₂|
  have hsub : ((kerOp tildeA G).domain : Set (NetworkStateSpace J l r vmin vmax)) ⊆
      closure ((kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).domain :
        Set (NetworkStateSpace J l r vmin vmax)) := by
    intro x hx
    obtain ⟨hx_max, hGx⟩ := (mem_kerOp_domain_iff tildeA G).mp hx
    let x_dom : tildeA.domain := ⟨x, hx_max⟩
    let y₀ : NetworkBoundarySpace J vmin vmax := P x_dom
    have hD_tend : Tendsto (fun lam : ℝ ↦
        ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam‖) atTop (𝓝 0) := by
      have hlim : Tendsto (fun lam : ℝ ↦ max (2 * vmax / lam) (1 / lam)) atTop (𝓝 (max 0 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).max
          (tendsto_const_nhds.div_atTop tendsto_id)
      rw [max_self] at hlim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (max (2 * γbar) 0)] with lam hlam
      have hγbar_nn : 0 ≤ γbar := le_max_of_le_left (abs_nonneg γ₁)
      have hlam_gt : max 0 γbar < lam := by
        refine lt_of_le_of_lt (max_le (le_max_right _ _) ?_) hlam
        calc γbar ≤ 2 * γbar := by linarith
          _ ≤ max (2 * γbar) 0 := le_max_left _ _
      have hlam_pos : 0 < lam := (le_max_right _ _).trans_lt hlam
      have h2g : 2 * γbar < lam := (le_max_left _ _).trans_lt hlam
      have h_est := norm_dirichletNetworkCLM_le_of_gt hvmin hv hl hl_bdd hr hr_bdd hcoeff hlam_gt
      refine h_est.trans (max_le_max ?_ le_rfl)
      have hsub_pos : 0 < lam - γbar := by linarith
      rw [div_le_div_iff₀ hsub_pos hlam_pos]
      have hvmax_nn : 0 ≤ vmax := hvmin.le.trans hv
      nlinarith
    have hseq_tend : Tendsto (fun lam : ℝ ↦
        dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam
          (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
            hvar_bdd hM lam) y₀)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hD_tend.mul_const (C_inv * ‖y₀‖))
      filter_upwards [eventually_ge_atTop lam₁] with lam hlam
      have hinv := (hlam₁_spec lam hlam).2.2
      calc ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
              hcoeff lam
              (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
                hvar_bdd hM lam) y₀)‖
          ≤ ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
                hcoeff lam‖ *
              (‖invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
                hvar_bdd hM lam)‖ * ‖y₀‖) :=
            ((dirichletNetworkCLM _ _ _ _ _ _ lam).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((invOneSub _).le_opNorm y₀) (norm_nonneg _))
        _ ≤ ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
                hcoeff lam‖ * (C_inv * ‖y₀‖) := by gcongr
    have hx_tend : Tendsto (fun lam : ℝ ↦
        x + dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam
          (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
            hvar_bdd hM lam) y₀)) atTop (𝓝 x) := by
      simpa only [add_zero] using tendsto_const_nhds.add hseq_tend
    refine mem_closure_of_tendsto hx_tend ?_
    filter_upwards [eventually_ge_atTop lam₁] with lam hlam
    have hr_lt := (hlam₁_spec lam hlam).2.1
    change _ ∈ (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).domain
    rw [mem_kineticCoupledOp_domain_iff]
    let y_lam := invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM lam) y₀
    have hd_mem := dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam y_lam
    refine ⟨tildeA.domain.add_mem hx_max hd_mem, ?_⟩
    have hsplit : (⟨x + dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd
        (fun j ↦ (hr j).le) hr_bdd hcoeff lam y_lam,
        tildeA.domain.add_mem hx_max hd_mem⟩ : tildeA.domain) = x_dom + ⟨_, hd_mem⟩ :=
      Subtype.ext rfl
    rw [hsplit, G.map_add, P.map_add, hGx, zero_add,
      networkTraceG_dirichletNetworkCLM, networkCouplingP_dirichletNetworkCLM]
    have hright := congrArg (fun L ↦ L y₀) (id_sub_comp_invOneSub hr_lt)
    change y_lam = y₀ + boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM lam y_lam
    exact (eq_add_of_sub_eq' hright).trans (add_comm _ _)
  exact fun x ↦ closure_minimal hsub isClosed_closure
    (dense_uncoupledNetworkOp_domain hv hl hr hcoeff x)

end Papers.arxiv_2604_11031

end
