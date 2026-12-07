module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07206.MobiusBridge
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential

/-!
# Observable Readout Transfer, Reduction--Möbius Noncommutation, and Analytical Examples

This module formalizes observable readout interaction transfer, reduction--Möbius noncommutation,
the fiber-constant commuting case, and the scalar quadratic and coupled adaptive diagonal
preconditioner examples from Section 5 and Appendices B.4 and B.6 of Zavier Li, *Causal Optimizer
Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions*
(`arXiv:2607.07206v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07206.readoutSection`, `firstHiddenResponse`, `secondHiddenResponse`,
  `IsRegularHiddenRelaxation.coordDeriv_minimizer`,
  `IsRegularHiddenRelaxation.coordDeriv2_minimizer`,
  `IsRegularHiddenRelaxation.coordDeriv2_readoutSection`,
  `IsRegularHiddenRelaxation.booleanEffect_readoutSection_pair`,
  `IsRegularHiddenRelaxation.coordDeriv2_gradHidden_affine`,
  `IsRegularHiddenRelaxation.coordDeriv_hessianHidden_affine`, `map_booleanEffect`,
  `IsRegularHiddenRelaxation.map_booleanEffect_readoutSection_pair`,
  `exists_readout_pos_and_neg_interaction`: second hidden response, five-term readout interaction
  transfer, Boolean pair integral, affine simplification, Hilbert-valued functional
  specialization, and sign non-universality.
* `Papers.arxiv_2607_07206.noncommutingQuadEnergy`, `prop_reduction_mobius_noncommutation`,
  `fiberConstant_minimizer_iff`, `fiberConstant_sInf_eq`, `fiberConstant_booleanEffect_singleton`,
  `fiberConstant_booleanEffect_eq_zero_of_two_le_card`,
  `fiberConstant_reduction_commutes_booleanEffect`: noncommutation witness and fiber-constant
  commutation laws.
* `Papers.arxiv_2607_07206.scalarQuadEnergy`, `scalarQuadMinimizer`,
  `scalarQuadEnergy_isRegular`, `scalarQuadEnergy_reducedEnergy`,
  `scalarQuadEnergy_booleanEffect_pair`: exact scalar quadratic relaxation example.
* `Papers.arxiv_2607_07206.coupledHessianMatrix`, `coupledHessianInvMatrix`, `coupledEnergy`,
  `coupledMinimizer`, `diagPrecond`, `coupledUpdate`, `coupledHessianMatrix_posDef`,
  `diagPrecond_posDef`, `coupledEnergy_isRegular`, `coupledEnergy_reducedEnergy`,
  `coupledEnergy_booleanEffect_pair`, `coupledUpdate_coord0_eq`,
  `coupledUpdate_coord0_booleanEffect_pair`,
  `coupledUpdate_coord0_booleanEffect_pair_ne_zero_iff`: coupled adaptive diagonal preconditioner
  example.

## Source correspondence

* `sections/05_hidden_relaxation.tex`, `appendix/b_interaction_proof.tex` (B.4, B.6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open Set Filter Topology MeasureTheory Finset Matrix MultiIndex
open NumberTheory.BracketingCover (closedUnitCube mem_closedUnitCube_iff)
open TauCeti (hessianOperator fderiv_gradient)
open scoped RealInnerProductSpace ContDiff Gradient

/-! ### 1. Observable readout interaction transfer (Theorem 3, Appendix B.4) -/

/-- Observed readout section $F_R(u) = R(u, \sigma_\star(y, u))$ for fixed visible parameter
`y`. -/
def readoutSection {E_Y E_S F : Type*} {m : ℕ}
    (R : (Fin m → ℝ) → E_S → F) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (y : E_Y) (u : Fin m → ℝ) : F :=
  R u (σStar (y, u))

/-- Definitional unfolding of `readoutSection`. -/
theorem readoutSection_def {E_Y E_S F : Type*} {m : ℕ}
    (R : (Fin m → ℝ) → E_S → F) (σStar : E_Y × (Fin m → ℝ) → E_S) (y : E_Y) :
    readoutSection R σStar y = fun u ↦ R u (σStar (y, u)) := by rfl

/-- Evaluation formula for `readoutSection`. -/
@[simp]
theorem readoutSection_apply {E_Y E_S F : Type*} {m : ℕ}
    (R : (Fin m → ℝ) → E_S → F) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (y : E_Y) (u : Fin m → ℝ) :
    readoutSection R σStar y u = R u (σStar (y, u)) := by rfl

/-- First hidden response vector
$v_i = -H(y, u)^{-1} E_{\sigma u_i}(y, \sigma_\star(y, u), u)$. -/
noncomputable def firstHiddenResponse {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (y : E_Y) (u : Fin m → ℝ) (i : Fin m) : E_S :=
  -(hessianHidden E y (σStar (y, u)) u).inverse
    (coordDeriv ℝ i (fun u' ↦ gradHidden E y (σStar (y, u)) u') u)

/-- Definitional unfolding of `firstHiddenResponse`. -/
theorem firstHiddenResponse_def {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (y : E_Y) (u : Fin m → ℝ) (i : Fin m) :
    firstHiddenResponse E σStar y u i =
      -(hessianHidden E y (σStar (y, u)) u).inverse
        (coordDeriv ℝ i (fun u' ↦ gradHidden E y (σStar (y, u)) u') u) := by rfl

/-- Second hidden response vector
$w_{ij} = -H^{-1}(E_{\sigma\sigma\sigma}[v_i, v_j] + E_{\sigma\sigma u_i} v_j +
E_{\sigma\sigma u_j} v_i + E_{\sigma u_i u_j})$. -/
noncomputable def secondHiddenResponse {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (y : E_Y) (u : Fin m → ℝ) (i j : Fin m) : E_S :=
  let σ₀ := σStar (y, u);
  let v_i := firstHiddenResponse E σStar y u i;
  let v_j := firstHiddenResponse E σStar y u j;
  -(hessianHidden E y σ₀ u).inverse
    (fderiv ℝ (fun σ' ↦ hessianHidden E y σ' u) σ₀ v_i v_j +
      coordDeriv ℝ i (fun u' ↦ hessianHidden E y σ₀ u') u v_j +
      coordDeriv ℝ j (fun u' ↦ hessianHidden E y σ₀ u') u v_i +
      coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ gradHidden E y σ₀ u')) u)

/-- Definitional unfolding of `secondHiddenResponse`. -/
theorem secondHiddenResponse_def {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (y : E_Y) (u : Fin m → ℝ) (i j : Fin m) :
    secondHiddenResponse E σStar y u i j =
      let σ₀ := σStar (y, u);
      let v_i := firstHiddenResponse E σStar y u i;
      let v_j := firstHiddenResponse E σStar y u j;
      -(hessianHidden E y σ₀ u).inverse
        (fderiv ℝ (fun σ' ↦ hessianHidden E y σ' u) σ₀ v_i v_j +
          coordDeriv ℝ i (fun u' ↦ hessianHidden E y σ₀ u') u v_j +
          coordDeriv ℝ j (fun u' ↦ hessianHidden E y σ₀ u') u v_i +
          coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ gradHidden E y σ₀ u')) u) := by rfl

private theorem coordDeriv_comp_section {E_S G : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : (Fin m → ℝ) × E_S → G} {σ : (Fin m → ℝ) → E_S} {u : Fin m → ℝ}
    (hg : DifferentiableAt ℝ g (u, σ u)) (hσ : DifferentiableAt ℝ σ u) (i : Fin m) :
    coordDeriv ℝ i (fun u' ↦ g (u', σ u')) u =
      coordDeriv ℝ i (fun u' ↦ g (u', σ u)) u +
        fderiv ℝ (fun s ↦ g (u, s)) (σ u) (coordDeriv ℝ i σ u) := by
  have hcomp : HasFDerivAt (fun u' ↦ g (u', σ u'))
      (fderiv ℝ g (u, σ u) ∘L ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u))) u :=
    hg.hasFDerivAt.comp u ((hasFDerivAt_id u).prodMk hσ.hasFDerivAt)
  have hinl : HasFDerivAt (fun u' ↦ g (u', σ u))
      (fderiv ℝ g (u, σ u) ∘L ContinuousLinearMap.inl ℝ (Fin m → ℝ) E_S) u :=
    hg.hasFDerivAt.comp u (hasFDerivAt_prodMk_left u (σ u))
  have hinr : HasFDerivAt (fun s ↦ g (u, s))
      (fderiv ℝ g (u, σ u) ∘L ContinuousLinearMap.inr ℝ (Fin m → ℝ) E_S) (σ u) :=
    hg.hasFDerivAt.comp (σ u) (hasFDerivAt_prodMk_right u (σ u))
  rw [coordDeriv_apply, coordDeriv_apply, coordDeriv_apply, hcomp.fderiv, hinl.fderiv,
    hinr.fderiv]
  have hsplit : ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u)) (Pi.single i 1) =
      ContinuousLinearMap.inl ℝ (Fin m → ℝ) E_S (Pi.single i 1) +
        ContinuousLinearMap.inr ℝ (Fin m → ℝ) E_S (fderiv ℝ σ u (Pi.single i 1)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, hsplit, map_add]

private theorem coordDeriv2_comp_section {E_S G : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : (Fin m → ℝ) × E_S → G} {σ : (Fin m → ℝ) → E_S} {u : Fin m → ℝ}
    (hg : ContDiffAt ℝ 2 g (u, σ u)) (hσ : ContDiffAt ℝ 2 σ u) (i j : Fin m) :
    coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ g (u', σ u'))) u =
      coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ g (u', σ u))) u +
        fderiv ℝ (fun s ↦ coordDeriv ℝ i (fun u' ↦ g (u', s)) u) (σ u) (coordDeriv ℝ j σ u) +
        coordDeriv ℝ j (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ u)) u (coordDeriv ℝ i σ u) +
        fderiv ℝ (fderiv ℝ (fun s ↦ g (u, s))) (σ u) (coordDeriv ℝ i σ u) (coordDeriv ℝ j σ u) +
        fderiv ℝ (fun s ↦ g (u, s)) (σ u) (coordDeriv ℝ j (coordDeriv ℝ i σ) u) := by
  let inl := ContinuousLinearMap.inl ℝ (Fin m → ℝ) E_S
  let inr := ContinuousLinearMap.inr ℝ (Fin m → ℝ) E_S
  let projL := (ContinuousLinearMap.compL ℝ (Fin m → ℝ) ((Fin m → ℝ) × E_S) G).flip inl
  let projR := (ContinuousLinearMap.compL ℝ E_S ((Fin m → ℝ) × E_S) G).flip inr
  let ev_i := ContinuousLinearMap.apply ℝ G (Pi.single i (1 : ℝ) : Fin m → ℝ)
  let Ψ₁ : (Fin m → ℝ) × E_S → G := fun p ↦ ev_i (projL (fderiv ℝ g p))
  let Ψ₂ : (Fin m → ℝ) × E_S → (E_S →L[ℝ] G) := fun p ↦ projR (fderiv ℝ g p)
  have htend_u : Tendsto (fun u' : Fin m → ℝ ↦ (u', σ u')) (𝓝 u) (𝓝 (u, σ u)) :=
    continuousAt_id.prodMk hσ.continuousAt
  have htend_u0 : Tendsto (fun u' : Fin m → ℝ ↦ (u', σ u)) (𝓝 u) (𝓝 (u, σ u)) :=
    continuousAt_id.prodMk continuousAt_const
  have htend_s : Tendsto (fun s : E_S ↦ (u, s)) (𝓝 (σ u)) (𝓝 (u, σ u)) :=
    continuousAt_const.prodMk continuousAt_id
  have h1 : coordDeriv ℝ i (fun u' ↦ g (u', σ u')) =ᶠ[𝓝 u]
      fun u' ↦ Ψ₁ (u', σ u') + Ψ₂ (u', σ u') (coordDeriv ℝ i σ u') := by
    filter_upwards [htend_u.eventually (hg.eventually (by norm_num)),
      hσ.eventually (by norm_num)] with u' hgp hσp
    have hdg := ContDiffAt.differentiableAt hgp (by norm_num)
    have hdσ := ContDiffAt.differentiableAt hσp (by norm_num)
    rw [coordDeriv_comp_section hdg hdσ i]
    have hinl : fderiv ℝ (fun w ↦ g (w, σ u')) u' = projL (fderiv ℝ g (u', σ u')) :=
      (HasFDerivAt.comp (g := g) (f := fun w ↦ (w, σ u')) u'
        hdg.hasFDerivAt (hasFDerivAt_prodMk_left u' (σ u'))).fderiv
    have hinr : fderiv ℝ (fun s ↦ g (u', s)) (σ u') = Ψ₂ (u', σ u') :=
      (HasFDerivAt.comp (g := g) (f := fun s ↦ (u', s)) (σ u')
        hdg.hasFDerivAt (hasFDerivAt_prodMk_right u' (σ u'))).fderiv
    rw [coordDeriv_apply, hinl, hinr]; rfl
  have hd_fg : DifferentiableAt ℝ (fderiv ℝ g) (u, σ u) :=
    (hg.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
  have hdσ₀ : DifferentiableAt ℝ σ u := hσ.differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (coordDeriv ℝ i σ) u := by
    let evS := ContinuousLinearMap.apply ℝ E_S (Pi.single i (1 : ℝ) : Fin m → ℝ)
    rw [show coordDeriv ℝ i σ = fun w ↦ evS (fderiv ℝ σ w) from
      funext fun w ↦ coordDeriv_apply i σ w]
    exact evS.differentiableAt.comp u
      ((hσ.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero)
  have hΨ₁_fd : HasFDerivAt Ψ₁ ((ev_i ∘L projL) ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) (u, σ u) :=
    ((ev_i ∘L projL).hasFDerivAt (x := fderiv ℝ g (u, σ u))).comp (u, σ u) hd_fg.hasFDerivAt
  have hΨ₂_fd : HasFDerivAt Ψ₂ (projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) (u, σ u) :=
    (projR.hasFDerivAt (x := fderiv ℝ g (u, σ u))).comp (u, σ u) hd_fg.hasFDerivAt
  have hA_fd : HasFDerivAt (fun u' ↦ Ψ₁ (u', σ u'))
      (((ev_i ∘L projL) ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L
        ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u))) u :=
    HasFDerivAt.comp (g := Ψ₁) (f := fun u' ↦ (u', σ u')) u hΨ₁_fd
      ((hasFDerivAt_id u).prodMk hdσ₀.hasFDerivAt)
  have hΨ₂u_fd : HasFDerivAt (fun u' ↦ Ψ₂ (u', σ u'))
      ((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L
        ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u))) u :=
    HasFDerivAt.comp (g := Ψ₂) (f := fun u' ↦ (u', σ u')) u hΨ₂_fd
      ((hasFDerivAt_id u).prodMk hdσ₀.hasFDerivAt)
  have hB_fd := hΨ₂u_fd.clm_apply hdv.hasFDerivAt
  have hPsi2_eq : Ψ₂ (u, σ u) = fderiv ℝ (fun s ↦ g (u, s)) (σ u) :=
    (HasFDerivAt.comp (g := g) (f := fun s ↦ (u, s)) (σ u)
      (hg.differentiableAt (by norm_num)).hasFDerivAt
      (hasFDerivAt_prodMk_right u (σ u))).fderiv.symm
  have hRuij : coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ g (u', σ u))) u =
      fderiv ℝ (fderiv ℝ g) (u, σ u) (Pi.single j 1, 0) (Pi.single i 1, 0) := by
    have hev : coordDeriv ℝ i (fun u' ↦ g (u', σ u)) =ᶠ[𝓝 u] fun u' ↦ Ψ₁ (u', σ u) := by
      filter_upwards [htend_u0.eventually (hg.eventually (by norm_num))] with u' hgp
      have hinl : fderiv ℝ (fun w ↦ g (w, σ u)) u' = projL (fderiv ℝ g (u', σ u)) :=
        (HasFDerivAt.comp (g := g) (f := fun w ↦ (w, σ u)) u'
          (ContDiffAt.differentiableAt hgp (by norm_num)).hasFDerivAt
          (hasFDerivAt_prodMk_left u' (σ u))).fderiv
      rw [coordDeriv_apply, hinl]; rfl
    have hc : HasFDerivAt (fun u' ↦ Ψ₁ (u', σ u))
        (((ev_i ∘L projL) ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L inl) u :=
      HasFDerivAt.comp (g := Ψ₁) (f := fun u' ↦ (u', σ u)) u hΨ₁_fd
        (hasFDerivAt_prodMk_left u (σ u))
    rw [coordDeriv_apply, hev.fderiv_eq, hc.fderiv]; rfl
  have hRuis : fderiv ℝ (fun s ↦ coordDeriv ℝ i (fun u' ↦ g (u', s)) u) (σ u)
        (coordDeriv ℝ j σ u) =
      fderiv ℝ (fderiv ℝ g) (u, σ u) (0, coordDeriv ℝ j σ u) (Pi.single i 1, 0) := by
    have hev : (fun s ↦ coordDeriv ℝ i (fun u' ↦ g (u', s)) u) =ᶠ[𝓝 (σ u)]
        fun s ↦ Ψ₁ (u, s) := by
      filter_upwards [htend_s.eventually (hg.eventually (by norm_num))] with s hgp
      have hinl : fderiv ℝ (fun w ↦ g (w, s)) u = projL (fderiv ℝ g (u, s)) :=
        (HasFDerivAt.comp (g := g) (f := fun w ↦ (w, s)) u
          (ContDiffAt.differentiableAt hgp (by norm_num)).hasFDerivAt
          (hasFDerivAt_prodMk_left u s)).fderiv
      rw [coordDeriv_apply, hinl]; rfl
    have hc : HasFDerivAt (fun s ↦ Ψ₁ (u, s))
        (((ev_i ∘L projL) ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L inr) (σ u) :=
      hΨ₁_fd.comp (σ u) (hasFDerivAt_prodMk_right u (σ u))
    rw [hev.fderiv_eq, hc.fderiv]; rfl
  have hRsuj : coordDeriv ℝ j (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ u)) u
        (coordDeriv ℝ i σ u) =
      fderiv ℝ (fderiv ℝ g) (u, σ u) (Pi.single j 1, 0) (0, coordDeriv ℝ i σ u) := by
    have hev : (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ u)) =ᶠ[𝓝 u] fun u' ↦ Ψ₂ (u', σ u) := by
      filter_upwards [htend_u0.eventually (hg.eventually (by norm_num))] with u' hgp
      exact (HasFDerivAt.comp (g := g) (f := fun s ↦ (u', s)) (σ u)
        (ContDiffAt.differentiableAt hgp (by norm_num)).hasFDerivAt
        (hasFDerivAt_prodMk_right u' (σ u))).fderiv
    have hc : HasFDerivAt (fun u' ↦ Ψ₂ (u', σ u))
        ((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L inl) u :=
      HasFDerivAt.comp (g := Ψ₂) (f := fun u' ↦ (u', σ u)) u hΨ₂_fd
        (hasFDerivAt_prodMk_left u (σ u))
    rw [coordDeriv_apply, hev.fderiv_eq, hc.fderiv]; rfl
  have hRss : fderiv ℝ (fderiv ℝ (fun s ↦ g (u, s))) (σ u)
        (coordDeriv ℝ i σ u) (coordDeriv ℝ j σ u) =
      fderiv ℝ (fderiv ℝ g) (u, σ u) (0, coordDeriv ℝ j σ u) (0, coordDeriv ℝ i σ u) := by
    have hev : fderiv ℝ (fun s ↦ g (u, s)) =ᶠ[𝓝 (σ u)] fun s ↦ Ψ₂ (u, s) := by
      filter_upwards [htend_s.eventually (hg.eventually (by norm_num))] with s hgp
      exact (HasFDerivAt.comp (g := g) (f := fun s' ↦ (u, s')) s
        (ContDiffAt.differentiableAt hgp (by norm_num)).hasFDerivAt
        (hasFDerivAt_prodMk_right u s)).fderiv
    have hc : HasFDerivAt (fun s ↦ Ψ₂ (u, s))
        ((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L inr) (σ u) :=
      hΨ₂_fd.comp (σ u) (hasFDerivAt_prodMk_right u (σ u))
    rw [hev.fderiv_eq, hc.fderiv]
    exact hg.isSymmSndFDerivAt (by norm_num) (0, coordDeriv ℝ i σ u) (0, coordDeriv ℝ j σ u)
  have hsum_fd : HasFDerivAt (fun u' ↦ Ψ₁ (u', σ u') + Ψ₂ (u', σ u') (coordDeriv ℝ i σ u'))
      ((((ev_i ∘L projL) ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L
          ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u))) +
        (Ψ₂ (u, σ u) ∘L fderiv ℝ (coordDeriv ℝ i σ) u +
          ((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L
            ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u))).flip
            (coordDeriv ℝ i σ u))) u :=
    hA_fd.add hB_fd
  rw [coordDeriv_apply, h1.fderiv_eq, hsum_fd.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, add_apply]
  have hsplit : ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u)) (Pi.single j 1) =
      (Pi.single j 1, (0 : E_S)) + ((0 : Fin m → ℝ), coordDeriv ℝ j σ u) := by
    ext <;> simp [coordDeriv_apply]
  have hA_term : ((ev_i ∘L projL) ∘L fderiv ℝ (fderiv ℝ g) (u, σ u))
        (((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u)) (Pi.single j 1)) =
      coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ g (u', σ u))) u +
        fderiv ℝ (fun s ↦ coordDeriv ℝ i (fun u' ↦ g (u', s)) u) (σ u) (coordDeriv ℝ j σ u) := by
    rw [hsplit, map_add, hRuij, hRuis]; rfl
  have hB1_term : ((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u))
        (((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u)) (Pi.single j 1)))
        (coordDeriv ℝ i σ u) =
      coordDeriv ℝ j (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ u)) u (coordDeriv ℝ i σ u) +
        fderiv ℝ (fderiv ℝ (fun s ↦ g (u, s))) (σ u) (coordDeriv ℝ i σ u)
          (coordDeriv ℝ j σ u) := by
    rw [hsplit, map_add, add_apply, hRsuj, hRss]; rfl
  have hB2_term : Ψ₂ (u, σ u) (fderiv ℝ (coordDeriv ℝ i σ) u (Pi.single j 1)) =
      fderiv ℝ (fun s ↦ g (u, s)) (σ u) (coordDeriv ℝ j (coordDeriv ℝ i σ) u) := by
    rw [hPsi2_eq, coordDeriv_apply]
  change _ + (_ + _) = _
  rw [hA_term,
    show (((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u)) ∘L
          ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u))).flip
          (coordDeriv ℝ i σ u)) (Pi.single j 1) =
        ((projR ∘L fderiv ℝ (fderiv ℝ g) (u, σ u))
          (((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (fderiv ℝ σ u)) (Pi.single j 1)))
          (coordDeriv ℝ i σ u) by rfl,
    show (Ψ₂ (u, σ u) ∘L fderiv ℝ (coordDeriv ℝ i σ) u) (Pi.single j 1) =
        Ψ₂ (u, σ u) (fderiv ℝ (coordDeriv ℝ i σ) u (Pi.single j 1)) by rfl,
    hB1_term, hB2_term]
  abel

namespace IsRegularHiddenRelaxation

variable {E_Y E_S : Type*} {m : ℕ}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {Y_set : Set E_Y} {S_set : Set E_S} {U : Set (Fin m → ℝ)} {r : ℕ}
  {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}

/-- First hidden response identity
$\partial_{u_i} \sigma_\star(y, u) = -H(y, u)^{-1} E_{\sigma u_i}(y, \sigma_\star(y, u), u)$. -/
theorem coordDeriv_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i : Fin m) :
    coordDeriv ℝ i (fun u' ↦ σStar (y, u')) u = firstHiddenResponse E σStar y u i := by
  have hz : (y, u) ∈ Y_set ×ˢ U := ⟨hy, hu⟩
  have hds := (h.contDiffAt_and_strictFDeriv_minimizer hz).2.differentiableAt.hasFDerivAt
  have hcu : HasFDerivAt (fun u' ↦ σStar (y, u'))
      (fderiv ℝ σStar (y, u) ∘L ContinuousLinearMap.inr ℝ E_Y (Fin m → ℝ)) u :=
    hds.comp u (hasFDerivAt_prodMk_right y u)
  have hdg : DifferentiableAt ℝ
      (fun z : E_Y × (Fin m → ℝ) ↦ gradHidden E z.1 (σStar (y, u)) z.2) (y, u) := by
    have hE := contDiffAt_gradient_uncurry (h.contDiffAt_E_at_minimizer hz)
    have hd_E := hE.differentiableAt
      (by exact_mod_cast (by have := h.two_le_r; omega : r ≠ 0))
    have hc : HasFDerivAt
        (fun z : E_Y × (Fin m → ℝ) ↦ ∇ (fun σ' ↦ E z.1 σ' z.2) (σStar (y, u)))
        (fderiv ℝ (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ ∇ (fun s ↦ E p.1.1 s p.1.2) p.2)
          ((y, u), σStar (y, u)) ∘L
          ContinuousLinearMap.inl ℝ (E_Y × (Fin m → ℝ)) E_S) (y, u) :=
      HasFDerivAt.comp
        (g := fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ ∇ (fun s ↦ E p.1.1 s p.1.2) p.2)
        (f := fun z : E_Y × (Fin m → ℝ) ↦ (z, σStar (y, u)))
        (y, u) hd_E.hasFDerivAt (hasFDerivAt_prodMk_left (y, u) (σStar (y, u)))
    simpa only [gradHidden_apply] using hc.differentiableAt
  have hgu : HasFDerivAt (fun u' ↦ gradHidden E y (σStar (y, u)) u')
      (mixedHiddenParam E y (σStar (y, u)) u ∘L ContinuousLinearMap.inr ℝ E_Y (Fin m → ℝ)) u := by
    rw [mixedHiddenParam_def]
    exact hdg.hasFDerivAt.comp u (hasFDerivAt_prodMk_right y u)
  rw [coordDeriv_apply, hcu.fderiv, ContinuousLinearMap.comp_apply,
    h.fderiv_minimizer hz, neg_apply, ContinuousLinearMap.comp_apply,
    firstHiddenResponse_def, coordDeriv_apply, hgu.fderiv]; rfl

/-- First-order differentiated stationarity $H v_i + E_{\sigma u_i} = 0$. -/
theorem hessianHidden_coordDeriv_minimizer_add
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i : Fin m) :
    hessianHidden E y (σStar (y, u)) u (coordDeriv ℝ i (fun u' ↦ σStar (y, u')) u) +
      coordDeriv ℝ i (fun u' ↦ gradHidden E y (σStar (y, u)) u') u = 0 := by
  rw [h.coordDeriv_minimizer hy hu i, firstHiddenResponse_def, map_neg]
  rcases comp_inverse_of_isInvertible (h.isInvertible_hessianHidden (z := (y, u)) ⟨hy, hu⟩) with
    ⟨hR, _⟩
  dsimp only at hR
  have happly :
      hessianHidden E y (σStar (y, u)) u ((hessianHidden E y (σStar (y, u)) u).inverse
        (coordDeriv ℝ i (fun u' ↦ gradHidden E y (σStar (y, u)) u') u)) =
      coordDeriv ℝ i (fun u' ↦ gradHidden E y (σStar (y, u)) u') u :=
    congrArg (fun L : E_S →L[ℝ] E_S ↦
      L (coordDeriv ℝ i (fun u' ↦ gradHidden E y (σStar (y, u)) u') u)) hR
  rw [happly, neg_add_cancel]

/-- Second hidden response formula $\partial^2_{u_i u_j} \sigma_\star(y, u) = w_{ij}$
(`eq:second-hidden-response`). -/
theorem coordDeriv2_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i j : Fin m) :
    coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ σStar (y, u'))) u =
      secondHiddenResponse E σStar y u i j := by
  let σ_y : (Fin m → ℝ) → E_S := fun u' ↦ σStar (y, u')
  let g : (Fin m → ℝ) × E_S → E_S := fun p ↦ gradHidden E y p.2 p.1
  have hσ_at : ContDiffAt ℝ (2 : ℕ∞ω) σStar (y, u) :=
    (h.contDiffAt_minimizer (z := (y, u)) ⟨hy, hu⟩).of_le
      (by exact_mod_cast (h.two_le_r : (2 : ℕ) ≤ r))
  have hσ2 : ContDiffAt ℝ 2 σ_y u := hσ_at.comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hg2 : ContDiffAt ℝ 2 g (u, σ_y u) := by
    have hE2 : ContDiffAt ℝ (2 : ℕ∞ω)
        (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ ∇ (fun σ ↦ E p.1.1 σ p.1.2) p.2)
        ((y, u), σStar (y, u)) :=
      (contDiffAt_gradient_uncurry
        (h.contDiffAt_E_at_minimizer (z := (y, u)) ⟨hy, hu⟩)).of_le
        (by exact_mod_cast (h.two_le_r : (2 : ℕ) ≤ r))
    have hcomp := hE2.comp (u, σ_y u)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
    simpa only [Function.comp_def, gradHidden_apply, g] using hcomp
  have hcomp_zero : coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ g (u', σ_y u'))) u = 0 := by
    have hev : (fun u' ↦ g (u', σ_y u')) =ᶠ[𝓝 u] fun _ ↦ (0 : E_S) := by
      filter_upwards [h.isOpen_U.mem_nhds hu] with u' hu'
      exact h.gradHidden_eq_zero (z := (y, u')) ⟨hy, hu'⟩
    have hev1 : coordDeriv ℝ i (fun u' ↦ g (u', σ_y u')) =ᶠ[𝓝 u] fun _ ↦ (0 : E_S) := by
      filter_upwards [hev.eventually_nhds] with w (hw : (fun x ↦ g (x, σ_y x)) =ᶠ[𝓝 w] _)
      rw [coordDeriv_apply, hw.fderiv_eq, fderiv_const_apply, zero_apply]
    rw [coordDeriv_apply, hev1.fderiv_eq, fderiv_const_apply, zero_apply]
  have hkey := coordDeriv2_comp_section hg2 hσ2 i j
  rw [hcomp_zero] at hkey
  have hsymm_mix : fderiv ℝ (fun s ↦ coordDeriv ℝ i (fun u' ↦ g (u', s)) u) (σ_y u)
        (coordDeriv ℝ j σ_y u) =
      coordDeriv ℝ i (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ_y u)) u (coordDeriv ℝ j σ_y u) := by
    let inl := ContinuousLinearMap.inl ℝ (Fin m → ℝ) E_S
    let inr := ContinuousLinearMap.inr ℝ (Fin m → ℝ) E_S
    have htend_s : Tendsto (fun s : E_S ↦ (u, s)) (𝓝 (σ_y u)) (𝓝 (u, σ_y u)) :=
      continuousAt_const.prodMk continuousAt_id
    have htend_u : Tendsto (fun u' : Fin m → ℝ ↦ (u', σ_y u)) (𝓝 u) (𝓝 (u, σ_y u)) :=
      continuousAt_id.prodMk continuousAt_const
    have hd_fg := (hg2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have hev1 : (fun s ↦ coordDeriv ℝ i (fun u' ↦ g (u', s)) u) =ᶠ[𝓝 (σ_y u)]
        fun s ↦ fderiv ℝ g (u, s) (Pi.single i 1, 0) := by
      filter_upwards [htend_s.eventually (hg2.eventually (by norm_num))] with s hs
      have hc : HasFDerivAt (fun u' ↦ g (u', s)) (fderiv ℝ g (u, s) ∘L inl) u :=
        HasFDerivAt.comp (g := g) (f := fun u' ↦ (u', s)) u
          (ContDiffAt.differentiableAt hs (by norm_num)).hasFDerivAt
          (hasFDerivAt_prodMk_left u s)
      rw [coordDeriv_apply, hc.fderiv]; rfl
    have hev2 : (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ_y u)) =ᶠ[𝓝 u]
        fun u' ↦ fderiv ℝ g (u', σ_y u) ∘L inr := by
      filter_upwards [htend_u.eventually (hg2.eventually (by norm_num))] with u' hu'
      exact ((ContDiffAt.differentiableAt hu' (by norm_num)).hasFDerivAt.comp (σ_y u)
        (hasFDerivAt_prodMk_right u' (σ_y u))).fderiv
    let ev1 := ContinuousLinearMap.apply ℝ E_S ((Pi.single i (1 : ℝ) : Fin m → ℝ), (0 : E_S))
    have hc1 : HasFDerivAt (fun s ↦ fderiv ℝ g (u, s) (Pi.single i 1, 0))
        ((ev1 ∘L fderiv ℝ (fderiv ℝ g) (u, σ_y u)) ∘L inr) (σ_y u) :=
      ((ev1.hasFDerivAt (x := fderiv ℝ g (u, σ_y u))).comp (u, σ_y u)
        hd_fg.hasFDerivAt).comp (σ_y u) (hasFDerivAt_prodMk_right u (σ_y u))
    let compR := (ContinuousLinearMap.compL ℝ E_S ((Fin m → ℝ) × E_S) E_S).flip inr
    have hc2 : HasFDerivAt (fun u' ↦ fderiv ℝ g (u', σ_y u) ∘L inr)
        ((compR ∘L fderiv ℝ (fderiv ℝ g) (u, σ_y u)) ∘L inl) u :=
      HasFDerivAt.comp (g := fun p : (Fin m → ℝ) × E_S ↦ compR (fderiv ℝ g p))
        (f := fun u' ↦ (u', σ_y u)) u
        ((compR.hasFDerivAt (x := fderiv ℝ g (u, σ_y u))).comp (u, σ_y u)
          hd_fg.hasFDerivAt) (hasFDerivAt_prodMk_left u (σ_y u))
    rw [hev1.fderiv_eq, hc1.fderiv,
      coordDeriv_apply i (fun u' ↦ fderiv ℝ (fun s ↦ g (u', s)) (σ_y u)) u,
      hev2.fderiv_eq, hc2.fderiv]
    exact hg2.isSymmSndFDerivAt (by norm_num) (0, coordDeriv ℝ j σ_y u) (Pi.single i 1, 0)
  have hhess : ∀ u' : Fin m → ℝ, ∀ s : E_S,
      fderiv ℝ (fun s' ↦ g (u', s')) s = hessianHidden E y s u' := fun u' s ↦ by
    simp only [g, gradHidden_apply, hessianHidden_apply, fderiv_gradient]
  have hH_apply : ∀ w : E_S,
      (hessianHidden E y (σ_y u) u).inverse (hessianHidden E y (σ_y u) u w) = w := fun w ↦ by
    rcases comp_inverse_of_isInvertible (h.isInvertible_hessianHidden (z := (y, u)) ⟨hy, hu⟩) with
      ⟨_, hL⟩
    exact congrArg (fun L : E_S →L[ℝ] E_S ↦ L w) hL
  rw [hsymm_mix] at hkey
  simp only [hhess] at hkey
  simp only [g, gradHidden_apply] at hkey
  rw [h.coordDeriv_minimizer hy hu i, h.coordDeriv_minimizer hy hu j] at hkey
  have hsum_eq : hessianHidden E y (σ_y u) u (coordDeriv ℝ j (coordDeriv ℝ i σ_y) u) =
      -(fderiv ℝ (fun σ' ↦ hessianHidden E y σ' u) (σ_y u)
          (firstHiddenResponse E σStar y u i) (firstHiddenResponse E σStar y u j) +
        coordDeriv ℝ i (fun u' ↦ hessianHidden E y (σ_y u) u') u
          (firstHiddenResponse E σStar y u j) +
        coordDeriv ℝ j (fun u' ↦ hessianHidden E y (σ_y u) u') u
          (firstHiddenResponse E σStar y u i) +
        coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ gradHidden E y (σ_y u) u')) u) := by
    refine eq_neg_of_add_eq_zero_left ?_
    calc _ = coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ ∇ (fun σ' ↦ E y σ' u') (σ_y u))) u +
          coordDeriv ℝ i (fun u' ↦ hessianHidden E y (σ_y u) u') u
            (firstHiddenResponse E σStar y u j) +
          coordDeriv ℝ j (fun u' ↦ hessianHidden E y (σ_y u) u') u
            (firstHiddenResponse E σStar y u i) +
          fderiv ℝ (fderiv ℝ (fun s ↦ ∇ (fun σ' ↦ E y σ' u) s)) (σ_y u)
            (firstHiddenResponse E σStar y u i) (firstHiddenResponse E σStar y u j) +
          hessianHidden E y (σ_y u) u (coordDeriv ℝ j (coordDeriv ℝ i σ_y) u) := by
            have hhess_fn : (fun σ' ↦ hessianHidden E y σ' u) =
                fderiv ℝ (fun s ↦ ∇ (fun σ' ↦ E y σ' u) s) :=
              funext fun σ' ↦ (hessianHidden_apply E y σ' u).trans (fderiv_gradient _ σ').symm
            rw [hhess_fn]; simp only [gradHidden_apply]; abel
      _ = 0 := hkey.symm
  rw [← hH_apply (coordDeriv ℝ j (coordDeriv ℝ i σ_y) u), hsum_eq, map_neg,
    secondHiddenResponse_def]

/-- Smoothness of `readoutSection R σStar y` on `U` whenever `R` is $C^k$ on
$U \times S_{\mathrm{set}}$ with $k \le r$. -/
theorem contDiffOn_readoutSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {R : (Fin m → ℝ) → E_S → F} {k : ℕ} (hkr : k ≤ r)
    (hR : ContDiffOn ℝ ((k : ℕ) : ℕ∞ω) (fun p : (Fin m → ℝ) × E_S ↦ R p.1 p.2) (U ×ˢ S_set))
    {y : E_Y} (hy : y ∈ Y_set) :
    ContDiffOn ℝ ((k : ℕ) : ℕ∞ω) (readoutSection R σStar y) U := by
  have hσk : ContDiffOn ℝ ((k : ℕ) : ℕ∞ω) (fun u ↦ σStar (y, u)) U :=
    (h.contDiffOn_minimizer.of_le (by exact_mod_cast hkr)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hy, hu⟩
  exact hR.comp (contDiffOn_id.prodMk hσk) fun u hu ↦ ⟨hu, h.mapsTo_σStar ⟨hy, hu⟩⟩

/-- First-order readout chain rule $\partial_{u_i} F_R(u) = R_{u_i} + R_\sigma v_i$. -/
theorem coordDeriv_readoutSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {R : (Fin m → ℝ) → E_S → F}
    (hR : ContDiffOn ℝ 2 (fun p : (Fin m → ℝ) × E_S ↦ R p.1 p.2) (U ×ˢ S_set))
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i : Fin m) :
    coordDeriv ℝ i (readoutSection R σStar y) u =
      coordDeriv ℝ i (fun u' ↦ R u' (σStar (y, u))) u +
        fderiv ℝ (fun σ' ↦ R u σ') (σStar (y, u)) (firstHiddenResponse E σStar y u i) := by
  have hm : (u, σStar (y, u)) ∈ U ×ˢ S_set :=
    ⟨hu, h.mapsTo_σStar (show (y, u) ∈ Y_set ×ˢ U from ⟨hy, hu⟩)⟩
  have hR_at :=
    (hR.contDiffAt ((h.isOpen_U.prod h.isOpen_S).mem_nhds hm)).differentiableAt (by norm_num)
  have hσ_at : DifferentiableAt ℝ (fun u' ↦ σStar (y, u')) u :=
    ((h.contDiffAt_minimizer (z := (y, u)) ⟨hy, hu⟩).comp u
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by exact_mod_cast (by have := h.two_le_r; omega : r ≠ 0))
  have hsec := coordDeriv_comp_section hR_at hσ_at i
  dsimp only at hsec
  rw [readoutSection_def, hsec, h.coordDeriv_minimizer hy hu i]

/-- Five-term observable readout interaction transfer law (`eq:readout-interaction-transfer`):
$\partial^2_{u_i u_j} F_R = R_{u_i u_j} + R_{u_i \sigma} v_j + R_{\sigma u_j} v_i +
R_{\sigma\sigma}[v_i, v_j] + R_\sigma w_{ij}$. -/
theorem coordDeriv2_readoutSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {R : (Fin m → ℝ) → E_S → F}
    (hR : ContDiffOn ℝ 2 (fun p : (Fin m → ℝ) × E_S ↦ R p.1 p.2) (U ×ˢ S_set))
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i j : Fin m) :
    coordDeriv ℝ j (coordDeriv ℝ i (readoutSection R σStar y)) u =
      coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ R u' (σStar (y, u)))) u +
        fderiv ℝ (fun σ' ↦ coordDeriv ℝ i (fun u' ↦ R u' σ') u) (σStar (y, u))
          (firstHiddenResponse E σStar y u j) +
        coordDeriv ℝ j (fun u' ↦ fderiv ℝ (fun σ' ↦ R u' σ') (σStar (y, u))) u
          (firstHiddenResponse E σStar y u i) +
        fderiv ℝ (fderiv ℝ (fun σ' ↦ R u σ')) (σStar (y, u))
          (firstHiddenResponse E σStar y u i) (firstHiddenResponse E σStar y u j) +
        fderiv ℝ (fun σ' ↦ R u σ') (σStar (y, u)) (secondHiddenResponse E σStar y u i j) := by
  have hm : (u, σStar (y, u)) ∈ U ×ˢ S_set :=
    ⟨hu, h.mapsTo_σStar (show (y, u) ∈ Y_set ×ˢ U from ⟨hy, hu⟩)⟩
  have hR_at : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × E_S ↦ R p.1 p.2) (u, σStar (y, u)) :=
    hR.contDiffAt ((h.isOpen_U.prod h.isOpen_S).mem_nhds hm)
  have hσ_at : ContDiffAt ℝ 2 (fun u' ↦ σStar (y, u')) u :=
    ((h.contDiffAt_minimizer (z := (y, u)) ⟨hy, hu⟩).of_le
      (by exact_mod_cast (h.two_le_r : (2 : ℕ) ≤ r))).comp u
        (contDiffAt_const.prodMk contDiffAt_id)
  rw [readoutSection_def, coordDeriv2_comp_section hR_at hσ_at i j,
    h.coordDeriv_minimizer hy hu i, h.coordDeriv_minimizer hy hu j,
    h.coordDeriv2_minimizer hy hu i j]

/-- Readout Boolean pair integral (`eq:readout-mobius-integral`):
$\zeta_{\{i, j\}}^R = \int_0^1 \int_0^1 \partial^2_{u_i u_j} F_R(s e_i + t e_j)\,
\mathrm{d}s\,\mathrm{d}t$. -/
theorem booleanEffect_readoutSection_pair
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {R : (Fin m → ℝ) → E_S → ℝ}
    (hR : ContDiffOn ℝ 2 (fun p : (Fin m → ℝ) × E_S ↦ R p.1 p.2) (U ×ˢ S_set))
    {y : E_Y} (hy : y ∈ Y_set) {i j : Fin m} (hij : i ≠ j) :
    booleanEffect (fun A ↦ readoutSection R σStar y (booleanVertex A)) {i, j} =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        coordDeriv ℝ j (coordDeriv ℝ i (readoutSection R σStar y))
          (s • Pi.single i 1 + t • Pi.single j 1) :=
  booleanEffect_pair_eq_double_integral h.isOpen_U h.closedUnitCube_subset_U
    (h.contDiffOn_readoutSection h.two_le_r hR hy) hij

private theorem gradHidden_affine_near (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {σ : E_S} (hσ : σ ∈ S_set) {u : Fin m → ℝ} (hu : u ∈ U) :
    (∀ᶠ u' in 𝓝 u, gradHidden E y σ u' =
      ∇ (E₀ y) σ + affinePerturbationMap Δ y σ u') ∧
    DifferentiableAt ℝ (∇ (E₀ y)) σ ∧
    (∀ k : Fin m, DifferentiableAt ℝ (∇ (Δ k y)) σ) ∧
    (∀ u' ∈ U, (fun s ↦ gradHidden E y s u') =ᶠ[𝓝 σ]
      fun s ↦ ∇ (E₀ y) s + ∑ k : Fin m, u' k • ∇ (Δ k y) s) := by
  have h0U : (0 : Fin m → ℝ) ∈ U := h.closedUnitCube_subset_U (by simp [mem_closedUnitCube_iff])
  have hekU : ∀ k : Fin m, Pi.single k (1 : ℝ) ∈ U := fun k ↦
    h.closedUnitCube_subset_U
      (by rw [mem_closedUnitCube_iff]; intro idx; by_cases hki : idx = k <;> simp [hki])
  have hE₀_eq : ∀ s ∈ S_set, E₀ y s = E y s 0 :=
    fun s hs ↦ by simpa using (hAff y hy s hs 0 h0U).symm
  have hΔ_eq : ∀ k : Fin m, ∀ s ∈ S_set, Δ k y s = E y s (Pi.single k 1) - E y s 0 :=
    fun k s hs ↦ by
      have h1 := hAff y hy s hs (Pi.single k 1) (hekU k)
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))] at h1
      simp only [Pi.single_eq_same, one_mul, hE₀_eq s hs] at h1; linarith
  have hc_sl : ∀ v ∈ U, ∀ s ∈ S_set, ContDiffAt ℝ 2 (fun s' ↦ E y s' v) s := fun v hv s hs ↦ by
    have hE_at : ContDiffAt ℝ 2
        (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((y, v), s) :=
      (h.contDiffOn_E.contDiffAt
        ((h.isOpen_param.prod h.isOpen_S).mem_nhds ⟨⟨hy, hv⟩, hs⟩)).of_le
        ((by exact_mod_cast (by have := h.two_le_r; omega : (2 : ℕ) ≤ r + 1)) :
          (2 : ℕ∞ω) ≤ ((r + 1 : ℕ) : ℕ∞ω))
    exact ContDiffAt.comp (g := fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2)
      (f := fun s' ↦ ((y, v), s')) s hE_at (contDiffAt_const.prodMk contDiffAt_id)
  have hd_sl : ∀ v ∈ U, ∀ s ∈ S_set, DifferentiableAt ℝ (fun s' ↦ E y s' v) s :=
    fun v hv s hs ↦ (hc_sl v hv s hs).differentiableAt (by norm_num)
  have hfd_sum : ∀ s ∈ S_set, ∀ (u' : Fin m → ℝ) (S : Finset (Fin m)),
      HasFDerivAt (fun s' ↦ ∑ k ∈ S, u' k * Δ k y s')
        (∑ k ∈ S, u' k • fderiv ℝ (Δ k y) s) s := fun s hs u' S ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) s
    | cons k S' hk ih =>
      have hdΔ : DifferentiableAt ℝ (Δ k y) s :=
        ((hd_sl (Pi.single k 1) (hekU k) s hs).sub (hd_sl 0 h0U s hs)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hs) (hΔ_eq k))
      simp only [Finset.sum_cons]
      exact ((hdΔ.hasFDerivAt.const_mul (u' k)).add ih)
  have hgrad_pt : ∀ u' ∈ U, ∀ s ∈ S_set,
      gradHidden E y s u' = ∇ (E₀ y) s + ∑ k : Fin m, u' k • ∇ (Δ k y) s :=
    fun u' hu' s hs ↦ by
      have hdE₀ : DifferentiableAt ℝ (E₀ y) s :=
        (hd_sl 0 h0U s hs).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hs) hE₀_eq)
      have hev_s : (fun s' ↦ E y s' u') =ᶠ[𝓝 s] fun s' ↦ E₀ y s' + ∑ k : Fin m, u' k * Δ k y s' :=
        Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hs) fun s' hs' ↦ hAff y hy s' hs' u' hu'
      have hfd_tot : HasFDerivAt
          (fun s' ↦ E₀ y s' + ∑ k : Fin m, u' k * Δ k y s')
          (fderiv ℝ (E₀ y) s + ∑ k : Fin m, u' k • fderiv ℝ (Δ k y) s) s :=
        hdE₀.hasFDerivAt.add (hfd_sum s hs u' Finset.univ)
      apply ext_inner_right ℝ; intro w
      rw [gradHidden_apply, inner_gradient_left, hev_s.fderiv_eq, hfd_tot.fderiv, add_apply,
        sum_apply, inner_add_left, inner_gradient_left, sum_inner]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, smul_apply, inner_gradient_left, smul_eq_mul]
  let dualSymm : StrongDual ℝ E_S →L[ℝ] E_S :=
    (InnerProductSpace.toDual ℝ E_S).symm.toLinearIsometry.toContinuousLinearMap
  have hd_gE₀ : DifferentiableAt ℝ (∇ (E₀ y)) σ := by
    have hev : (fun s ↦ ∇ (E₀ y) s) =ᶠ[𝓝 σ]
        fun s ↦ dualSymm (fderiv ℝ (fun s' ↦ E y s' 0) s) := by
      filter_upwards [h.isOpen_S.mem_nhds hσ] with s hs
      rw [gradient,
        (Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hs) hE₀_eq).fderiv_eq]; rfl
    rw [hev.differentiableAt_iff]
    exact (dualSymm.contDiff.contDiffAt.comp σ
      ((hc_sl 0 h0U σ hσ).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num))).differentiableAt
        one_ne_zero
  have hd_gΔ : ∀ k : Fin m, DifferentiableAt ℝ (∇ (Δ k y)) σ := fun k ↦ by
    have hev : (fun s ↦ ∇ (Δ k y) s) =ᶠ[𝓝 σ]
        fun s ↦ dualSymm (fderiv ℝ (fun s' ↦ E y s' (Pi.single k 1)) s) -
          dualSymm (fderiv ℝ (fun s' ↦ E y s' 0) s) := by
      filter_upwards [h.isOpen_S.mem_nhds hσ] with s hs
      have hsub : fderiv ℝ (fun x ↦ E y x (Pi.single k 1) - E y x 0) s =
          fderiv ℝ (fun s' ↦ E y s' (Pi.single k 1)) s - fderiv ℝ (fun s' ↦ E y s' 0) s :=
        ((hd_sl (Pi.single k 1) (hekU k) s hs).hasFDerivAt.sub
          (hd_sl 0 h0U s hs).hasFDerivAt).fderiv
      rw [gradient,
        (Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hs) (hΔ_eq k)).fderiv_eq, hsub, map_sub]
      rfl
    rw [hev.differentiableAt_iff]
    have hc1 := dualSymm.contDiff.contDiffAt.comp σ
      ((hc_sl (Pi.single k 1) (hekU k) σ hσ).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num))
    have hc0 := dualSymm.contDiff.contDiffAt.comp σ
      ((hc_sl 0 h0U σ hσ).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num))
    exact (hc1.differentiableAt one_ne_zero).sub (hc0.differentiableAt one_ne_zero)
  refine ⟨?_, hd_gE₀, hd_gΔ, fun u' hu' ↦
    Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hσ) (hgrad_pt u' hu')⟩
  filter_upwards [h.isOpen_U.mem_nhds hu] with u' hu'
  rw [hgrad_pt u' hu' σ hσ, affinePerturbationMap_apply]

/-- Under affine interventions $E = E_0 + \sum_k u_k \Delta_k$, the mixed third derivative
$E_{\sigma u_i u_j}$ vanishes identically. -/
theorem coordDeriv2_gradHidden_affine
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {σ : E_S} (hσ : σ ∈ S_set) {u : Fin m → ℝ} (hu : u ∈ U)
    (i j : Fin m) :
    coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ gradHidden E y σ u')) u = 0 := by
  have hev_g := (gradHidden_affine_near h hAff hy hσ hu).1
  have hev_cd : coordDeriv ℝ i (fun u' ↦ gradHidden E y σ u') =ᶠ[𝓝 u]
      fun _ ↦ ∇ (Δ i y) σ := by
    filter_upwards [hev_g.eventually_nhds] with u'
      (hu' : (fun w ↦ gradHidden E y σ w) =ᶠ[𝓝 u'] _)
    have hlin : HasFDerivAt (fun w ↦ ∇ (E₀ y) σ + affinePerturbationMap Δ y σ w)
        (affinePerturbationMap Δ y σ) u' :=
      ((affinePerturbationMap Δ y σ).hasFDerivAt (x := u')).const_add _
    rw [coordDeriv_apply, hu'.fderiv_eq, hlin.fderiv, affinePerturbationMap_single]
  rw [coordDeriv_apply, hev_cd.fderiv_eq, fderiv_const_apply, zero_apply]

/-- Under affine interventions $E = E_0 + \sum_k u_k \Delta_k$, the mixed third derivative
$E_{\sigma\sigma u_i}$ equals $D^2_{\sigma\sigma} \Delta_i(y, \sigma)$. -/
theorem coordDeriv_hessianHidden_affine
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {σ : E_S} (hσ : σ ∈ S_set) {u : Fin m → ℝ} (hu : u ∈ U)
    (i : Fin m) :
    coordDeriv ℝ i (fun u' ↦ hessianHidden E y σ u') u = hessianOperator (Δ i y) σ := by
  rcases gradHidden_affine_near h hAff hy hσ hu with ⟨_, hd_gE₀, hd_gΔ, hgrad_nhds⟩
  have hsum_hess : ∀ u' : Fin m → ℝ, ∀ S : Finset (Fin m),
      HasFDerivAt (fun s ↦ ∑ k ∈ S, u' k • ∇ (Δ k y) s)
        (∑ k ∈ S, u' k • hessianOperator (Δ k y) σ) σ := fun u' S ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using hasFDerivAt_const (0 : E_S) σ
    | cons k S' hk ih =>
      simp only [Finset.sum_cons]
      have hterm : HasFDerivAt (fun s ↦ u' k • ∇ (Δ k y) s)
          (u' k • hessianOperator (Δ k y) σ) σ := by
        rw [← fderiv_gradient]; exact (hd_gΔ k).hasFDerivAt.const_smul (u' k)
      have hgoal : HasFDerivAt
          (fun s ↦ u' k • ∇ (Δ k y) s + ∑ j ∈ S', u' j • ∇ (Δ j y) s)
          (u' k • hessianOperator (Δ k y) σ + ∑ j ∈ S', u' j • hessianOperator (Δ j y) σ) σ :=
        hterm.add ih
      exact hgoal
  let H_aff : (Fin m → ℝ) →L[ℝ] (E_S →L[ℝ] E_S) :=
    ∑ k : Fin m, (ContinuousLinearMap.proj (R := ℝ) k).smulRight (hessianOperator (Δ k y) σ)
  have hev_H : (fun u' : Fin m → ℝ ↦ hessianHidden E y σ u') =ᶠ[𝓝 u]
      fun u' ↦ hessianOperator (E₀ y) σ + H_aff u' := by
    filter_upwards [h.isOpen_U.mem_nhds hu] with u' hu'
    have hfd_g : HasFDerivAt
        (fun s ↦ ∇ (E₀ y) s + ∑ k : Fin m, u' k • ∇ (Δ k y) s)
        (hessianOperator (E₀ y) σ + ∑ k : Fin m, u' k • hessianOperator (Δ k y) σ) σ := by
      rw [← fderiv_gradient]; exact hd_gE₀.hasFDerivAt.add (hsum_hess u' Finset.univ)
    rw [hessianHidden_apply, ← fderiv_gradient,
      show (∇ fun σ' ↦ E y σ' u') = (fun s ↦ gradHidden E y s u') from
        funext fun s ↦ (gradHidden_apply E y s u').symm,
      (hgrad_nhds u' hu').fderiv_eq, hfd_g.fderiv]
    ext v; simp [H_aff, sum_apply, ← fderiv_gradient]
  have hlin : HasFDerivAt (fun u' ↦ hessianOperator (E₀ y) σ + H_aff u') H_aff u :=
    (H_aff.hasFDerivAt (x := u)).const_add _
  rw [coordDeriv_apply, hev_H.fderiv_eq, hlin.fderiv]
  simp only [H_aff, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end IsRegularHiddenRelaxation

/-- Any continuous linear functional commutes with `booleanEffect`. -/
theorem map_booleanEffect {ι H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (φ : H →L[ℝ] K) (F : Finset ι → H) (T : Finset ι) :
    φ (booleanEffect F T) = booleanEffect (fun A ↦ φ (F A)) T := by
  simp only [booleanEffect_apply, map_sum, map_zsmul]

namespace IsRegularHiddenRelaxation

variable {E_Y E_S : Type*} {m : ℕ}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {Y_set : Set E_Y} {S_set : Set E_S} {U : Set (Fin m → ℝ)} {r : ℕ}
  {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}

/-- Hilbert-valued update specialization: composing a $C^2$ vector-valued readout `Q` with any
continuous linear functional $\varphi \in \mathbb{H}^*$ yields the double-integral Boolean pair
effect formula. -/
theorem map_booleanEffect_readoutSection_pair {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {Q : (Fin m → ℝ) → E_S → H}
    (hQ : ContDiffOn ℝ 2 (fun p : (Fin m → ℝ) × E_S ↦ Q p.1 p.2) (U ×ˢ S_set))
    (φ : H →L[ℝ] ℝ) {y : E_Y} (hy : y ∈ Y_set) {i j : Fin m} (hij : i ≠ j) :
    φ (booleanEffect (fun A ↦ readoutSection Q σStar y (booleanVertex A)) {i, j}) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        coordDeriv ℝ j (coordDeriv ℝ i (fun u ↦ φ (readoutSection Q σStar y u)))
          (s • Pi.single i 1 + t • Pi.single j 1) := by
  have hR : ContDiffOn ℝ 2 (fun p : (Fin m → ℝ) × E_S ↦ φ (Q p.1 p.2)) (U ×ˢ S_set) :=
    (φ.contDiff.contDiffOn.of_le le_top).comp hQ fun _ _ ↦ Set.mem_univ _
  rw [map_booleanEffect φ]
  exact h.booleanEffect_readoutSection_pair (R := fun u s ↦ φ (Q u s)) hR hy hij

end IsRegularHiddenRelaxation

/-! ### 2. Scalar quadratic example and non-universality of readout sign -/

/-- Exact analytical scalar quadratic energy
$E(y, \sigma, u) = \frac{h}{2}\sigma^2 + u_0 a\sigma + u_1 b\sigma$. -/
noncomputable def scalarQuadEnergy (a b h : ℝ) (_ : ℝ) (σ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (h / 2) * σ ^ 2 + u 0 * a * σ + u 1 * b * σ

/-- Evaluation lemma for `scalarQuadEnergy`. -/
@[simp]
theorem scalarQuadEnergy_apply (a b h y σ : ℝ) (u : Fin 2 → ℝ) :
    scalarQuadEnergy a b h y σ u = (h / 2) * σ ^ 2 + u 0 * a * σ + u 1 * b * σ := by rfl

/-- Unique closed-form minimizer $\sigma_\star(y, u) = -(a u_0 + b u_1) / h$ for
`scalarQuadEnergy`. -/
noncomputable def scalarQuadMinimizer (a b h : ℝ) (z : ℝ × (Fin 2 → ℝ)) : ℝ :=
  -(a * z.2 0 + b * z.2 1) / h

/-- Evaluation lemma for `scalarQuadMinimizer`. -/
@[simp]
theorem scalarQuadMinimizer_apply (a b h : ℝ) (z : ℝ × (Fin 2 → ℝ)) :
    scalarQuadMinimizer a b h z = -(a * z.2 0 + b * z.2 1) / h := by rfl

private theorem scalarQuadEnergy_sq_diff (a b h y σ : ℝ) (u : Fin 2 → ℝ) (hh : h ≠ 0) :
    scalarQuadEnergy a b h y σ u -
        scalarQuadEnergy a b h y (scalarQuadMinimizer a b h (y, u)) u =
      (h / 2) * (σ - scalarQuadMinimizer a b h (y, u)) ^ 2 := by
  simp only [scalarQuadEnergy_apply, scalarQuadMinimizer_apply]; field_simp [hh]; ring

/-- Closed-form reduced energy $\bar{E}(y, u) = -(a u_0 + b u_1)^2 / (2h)$ for
`scalarQuadEnergy`. -/
theorem scalarQuadEnergy_reducedEnergy (a b h y : ℝ) (u : Fin 2 → ℝ) (hh : h ≠ 0) :
    reducedEnergy (scalarQuadEnergy a b h) (scalarQuadMinimizer a b h) (y, u) =
      -(a * u 0 + b * u 1) ^ 2 / (2 * h) := by
  simp only [reducedEnergy_apply, scalarQuadEnergy_apply, scalarQuadMinimizer_apply]
  field_simp [hh]; ring

/-- Closed-form Boolean pair contrast $\zeta_{\{0, 1\}} = -ab / h$ for `scalarQuadEnergy`. -/
theorem scalarQuadEnergy_booleanEffect_pair (a b h y : ℝ) (hh : h ≠ 0) :
    booleanEffect
        (fun A ↦ reducedEnergy (scalarQuadEnergy a b h) (scalarQuadMinimizer a b h)
          (y, booleanVertex A)) {0, 1} =
      -(a * b) / h := by
  rw [booleanEffect_pair _ (by decide : (0 : Fin 2) ≠ 1)]
  simp only [scalarQuadEnergy_reducedEnergy a b h y _ hh, booleanVertex_apply,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
  norm_num; field_simp [hh]; ring

/-- Verification of `IsRegularHiddenRelaxation` for `scalarQuadEnergy` whenever $h > 0$ and
$r \ge 2$. -/
theorem scalarQuadEnergy_isRegular (a b : ℝ) {h : ℝ} (hh : 0 < h) {r : ℕ} (hr : 2 ≤ r) :
    IsRegularHiddenRelaxation Set.univ Set.univ Set.univ r
      (scalarQuadEnergy a b h) (scalarQuadMinimizer a b h) := by
  refine
    { isOpen_Y := isOpen_univ
      isOpen_S := isOpen_univ
      isOpen_U := isOpen_univ
      closedUnitCube_subset_U := Set.subset_univ _
      two_le_r := hr
      contDiffOn_E := ?_
      infCompact := ?_
      mapsTo_σStar := mapsTo_univ _ _
      isMinimizer := fun z _ σ _ ↦ ?_
      uniqueMinimizer := fun z _ σ _ hle ↦ ?_
      posDef_hessian := fun z _ v hv ↦ ?_ }
  · have hc : ContDiff ℝ ∞
        (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ scalarQuadEnergy a b h p.1.1 p.2 p.1.2) := by
      simp only [scalarQuadEnergy_apply]; fun_prop
    exact hc.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  · rw [isLocallyUniformlyInfCompactOn_iff]
    intro K _ hK c
    rcases K.eq_empty_or_nonempty with rfl | _
    · refine ⟨∅, subset_univ _, isCompact_empty, fun σ ⟨_, z, hz, _⟩ ↦ hz.elim⟩
    have hcont_abs : Continuous (fun z : ℝ × (Fin 2 → ℝ) ↦ |a * z.2 0 + b * z.2 1|) := by
      fun_prop
    obtain ⟨M₁, hM₁⟩ := (hK.image hcont_abs).bddAbove
    let M := max 0 M₁
    have hM : ∀ z ∈ K, |a * z.2 0 + b * z.2 1| ≤ M := fun z hz ↦
      (hM₁ ⟨z, hz, rfl⟩).trans (le_max_right _ _)
    let R : ℝ := max 1 (2 * (M + |c| + 1) / h)
    refine ⟨Set.Icc (-R) R, subset_univ _, isCompact_Icc, ?_⟩
    rintro σ ⟨_, z, hzK, hEz⟩
    rw [Set.mem_Icc, ← abs_le]
    by_contra! hσ_abs
    have h1 : 1 < |σ| := lt_of_le_of_lt (le_max_left _ _) hσ_abs
    have h2 : 2 * (M + |c| + 1) / h < |σ| := lt_of_le_of_lt (le_max_right _ _) hσ_abs
    have hlin : -M * |σ| ≤ (z.2 0 * a + z.2 1 * b) * σ := by
      have habs : |(z.2 0 * a + z.2 1 * b) * σ| ≤ M * |σ| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using hM z hzK) (abs_nonneg σ)
      linarith [neg_abs_le ((z.2 0 * a + z.2 1 * b) * σ)]
    have hquad : (h / 2) * σ ^ 2 - M * |σ| ≤ scalarQuadEnergy a b h z.1 σ z.2 := by
      simp only [scalarQuadEnergy_apply]; linarith
    have hmul : 2 * (M + |c| + 1) < h * |σ| := by linarith [(div_lt_iff₀ hh).mp h2]
    have h3 : (M + |c| + 1) * |σ| < (h / 2) * σ ^ 2 := by
      have h3a : (M + |c| + 1) * |σ| < (h / 2) * |σ| ^ 2 := by nlinarith [abs_nonneg σ]
      rwa [sq_abs] at h3a
    have h4 : c < (|c| + 1) * |σ| := by nlinarith [le_abs_self c, abs_nonneg c]
    linarith
  · have hd := scalarQuadEnergy_sq_diff a b h z.1 σ z.2 hh.ne'
    have hnonneg : 0 ≤ (h / 2) * (σ - scalarQuadMinimizer a b h (z.1, z.2)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have hd := scalarQuadEnergy_sq_diff a b h z.1 σ z.2 hh.ne'
    have hle' : (h / 2) * (σ - scalarQuadMinimizer a b h (z.1, z.2)) ^ 2 ≤ 0 := by linarith
    have hsq : (σ - scalarQuadMinimizer a b h (z.1, z.2)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle' (by linarith)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · have hgrad : ∀ s : ℝ,
        ∇ (fun σ' ↦ scalarQuadEnergy a b h z.1 σ' z.2) s =
          h * s + z.2 0 * a + z.2 1 * b := fun s ↦ by
      have hid := hasFDerivAt_id (𝕜 := ℝ) (E := ℝ) s
      have htot : HasFDerivAt (fun σ' ↦ scalarQuadEnergy a b h z.1 σ' z.2) _ s :=
        (((hid.mul hid).const_mul (h / 2)).add
          ((hid.const_mul (z.2 0 * a)).add (hid.const_mul (z.2 1 * b)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun σ' ↦ by simp [scalarQuadEnergy_apply]; ring)
      have hin : ⟪∇ (fun σ' ↦ scalarQuadEnergy a b h z.1 σ' z.2) s, 1⟫ = _ := inner_gradient_left
      rw [htot.fderiv] at hin; simp [-scalarQuadEnergy_apply] at hin; linarith
    have hhess : hessianHidden (scalarQuadEnergy a b h) z.1 (scalarQuadMinimizer a b h z) z.2 v =
        h * v := by
      rw [hessianHidden_apply, ← fderiv_gradient,
        show (∇ fun σ' ↦ scalarQuadEnergy a b h z.1 σ' z.2) =
          fun s ↦ h * s + z.2 0 * a + z.2 1 * b from funext hgrad]
      have hfd :
          HasFDerivAt (fun s ↦ h * s + z.2 0 * a + z.2 1 * b) _ (scalarQuadMinimizer a b h z) :=
        (((hasFDerivAt_id (𝕜 := ℝ) (E := ℝ) (scalarQuadMinimizer a b h z)).const_mul h).add_const
          (z.2 0 * a)).add_const (z.2 1 * b)
      rw [hfd.fderiv]; simp
    rw [hhess]; change 0 < (h * v) * v; nlinarith [sq_pos_of_ne_zero hv]

/-- Unlike the reduced-value curvature law, an observable readout has no universal sign: on the
same regular hidden relaxation, smooth readouts can have strictly positive or strictly negative
mixed derivative and Boolean pair contrast. -/
theorem exists_readout_pos_and_neg_interaction :
    ∃ (E : ℝ → ℝ → (Fin 2 → ℝ) → ℝ) (σStar : ℝ × (Fin 2 → ℝ) → ℝ)
      (R_pos R_neg : (Fin 2 → ℝ) → ℝ → ℝ),
      IsRegularHiddenRelaxation Set.univ Set.univ Set.univ 2 E σStar ∧
      ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ ↦ R_pos p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ ↦ R_neg p.1 p.2) ∧
      (∀ u : Fin 2 → ℝ,
        0 < coordDeriv ℝ 1 (coordDeriv ℝ 0 (readoutSection R_pos σStar 0)) u) ∧
      0 < booleanEffect (fun A ↦ readoutSection R_pos σStar 0 (booleanVertex A)) {0, 1} ∧
      (∀ u : Fin 2 → ℝ,
        coordDeriv ℝ 1 (coordDeriv ℝ 0 (readoutSection R_neg σStar 0)) u < 0) ∧
      booleanEffect (fun A ↦ readoutSection R_neg σStar 0 (booleanVertex A)) {0, 1} < 0 := by
  let E := scalarQuadEnergy 1 1 1
  let σStar := scalarQuadMinimizer 1 1 1
  let R_pos : (Fin 2 → ℝ) → ℝ → ℝ := fun _ σ ↦ (1 / 2 : ℝ) * σ ^ 2
  let R_neg : (Fin 2 → ℝ) → ℝ → ℝ := fun _ σ ↦ -(1 / 2 : ℝ) * σ ^ 2
  have hcd : ∀ (c : ℝ) (u : Fin 2 → ℝ),
      coordDeriv ℝ 1 (coordDeriv ℝ 0 (fun w : Fin 2 → ℝ ↦ c * (-(1 * w 0 + 1 * w 1) / 1) ^ 2))
        u = 2 * c := fun c u ↦ by
    have hd0 : coordDeriv ℝ 0 (fun w : Fin 2 → ℝ ↦ c * (-(1 * w 0 + 1 * w 1) / 1) ^ 2) =
        fun w ↦ 2 * c * (w 0 + w 1) := by
      ext w; rw [coordDeriv_apply]
      have hp0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)
      have hp1 := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)
      have hsq : HasFDerivAt (fun w' : Fin 2 → ℝ ↦ c * (-(1 * w' 0 + 1 * w' 1) / 1) ^ 2) _ w :=
        (((hp0.add hp1).mul (hp0.add hp1)).const_mul c).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w' : Fin 2 → ℝ ↦ by
            change c * (-(1 * w' 0 + 1 * w' 1) / 1) ^ 2 = c * ((w' 0 + w' 1) * (w' 0 + w' 1))
            ring)
      rw [hsq.fderiv]; simp; ring
    rw [hd0, coordDeriv_apply]
    have hp0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)
    have hp1 := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)
    have hlin : HasFDerivAt (fun w' : Fin 2 → ℝ ↦ 2 * c * (w' 0 + w' 1)) _ u :=
      ((hp0.add hp1).const_mul (2 * c)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w' : Fin 2 → ℝ ↦ by simp)
    rw [hlin.fderiv]; simp
  refine ⟨E, σStar, R_pos, R_neg, scalarQuadEnergy_isRegular 1 1 one_pos le_rfl,
    by dsimp [R_pos]; fun_prop, by dsimp [R_neg]; fun_prop, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [show readoutSection R_pos σStar 0 = fun w ↦ (1 / 2 : ℝ) * (-(1 * w 0 + 1 * w 1) / 1) ^ 2
      from rfl, hcd (1 / 2) u]; norm_num
  · rw [booleanEffect_pair _ (by decide : (0 : Fin 2) ≠ 1)]
    simp [readoutSection_apply, R_pos, σStar, scalarQuadMinimizer_apply, booleanVertex_apply]
    norm_num
  · intro u
    rw [show readoutSection R_neg σStar 0 = fun w ↦ -(1 / 2 : ℝ) * (-(1 * w 0 + 1 * w 1) / 1) ^ 2
      from rfl, hcd (-(1 / 2)) u]; norm_num
  · rw [booleanEffect_pair _ (by decide : (0 : Fin 2) ≠ 1)]
    simp [readoutSection_apply, R_neg, σStar, scalarQuadMinimizer_apply, booleanVertex_apply]
    norm_num

/-! ### 3. Reduction--Möbius noncommutation and fiber-constant commutation (Proposition 1) -/

/-- Counterexample family $E_0(\sigma) = \sigma^2$, $E_1(\sigma) = (\sigma - 1)^2$ showing that
hidden reduction and Möbius transformation do not commute in general. -/
def noncommutingQuadEnergy (A : Finset (Fin 1)) (σ : ℝ) : ℝ :=
  if (0 : Fin 1) ∈ A then (σ - 1) ^ 2 else σ ^ 2

/-- Evaluation lemma for `noncommutingQuadEnergy`. -/
@[simp]
theorem noncommutingQuadEnergy_apply (A : Finset (Fin 1)) (σ : ℝ) :
    noncommutingQuadEnergy A σ = if (0 : Fin 1) ∈ A then (σ - 1) ^ 2 else σ ^ 2 := by rfl

/-- Every reduced fiber infimum of `noncommutingQuadEnergy` equals `0`. -/
theorem noncommutingQuadEnergy_sInf (A : Finset (Fin 1)) :
    sInf (Set.range (noncommutingQuadEnergy A)) = 0 :=
  IsLeast.csInf_eq
    ⟨if h0 : (0 : Fin 1) ∈ A then ⟨1, by simp [h0]⟩ else ⟨0, by simp [h0]⟩,
     by rintro _ ⟨σ, rfl⟩; simp only [noncommutingQuadEnergy_apply]; split_ifs <;> positivity⟩

/-- Proposition 1 (`prop:reduction-mobius-noncommutation`): for $E_0(\sigma) = \sigma^2$ and
$E_1(\sigma) = (\sigma - 1)^2$, the reduced singleton effect vanishes while the pointwise
singleton difference $E_1(\sigma) - E_0(\sigma) = 1 - 2\sigma$ is unbounded below. -/
theorem prop_reduction_mobius_noncommutation :
    booleanEffect (fun A ↦ sInf (Set.range (noncommutingQuadEnergy A))) ({0} : Finset (Fin 1)) =
      0 ∧
    (∀ σ : ℝ, booleanEffect (fun A ↦ noncommutingQuadEnergy A σ) ({0} : Finset (Fin 1)) =
      1 - 2 * σ) ∧
    ¬ BddBelow (Set.range (fun σ : ℝ ↦
      booleanEffect (fun A ↦ noncommutingQuadEnergy A σ) ({0} : Finset (Fin 1)))) := by
  have hdiff : ∀ σ : ℝ,
      booleanEffect (fun A ↦ noncommutingQuadEnergy A σ) ({0} : Finset (Fin 1)) = 1 - 2 * σ := by
    intro σ; rw [booleanEffect_singleton]; simp [noncommutingQuadEnergy_apply]; ring
  refine ⟨?_, hdiff, fun hbdd ↦ ?_⟩
  · rw [booleanEffect_singleton, noncommutingQuadEnergy_sInf, noncommutingQuadEnergy_sInf,
      sub_self]
  · rcases hbdd with ⟨M, hM⟩
    have hle := hM ⟨(1 - M) / 2 + 1, rfl⟩
    dsimp only at hle; rw [hdiff] at hle; linarith

private theorem booleanEffect_const_eq_zero {ι : Type*} {T : Finset ι} (hT : T.Nonempty)
    (a : ℝ) : booleanEffect (fun _ : Finset ι ↦ a) T = 0 := by
  classical
  rcases hT with ⟨i, hi⟩
  rw [← Finset.insert_erase hi, booleanEffect_insert _ (Finset.notMem_erase i T)]
  simp [booleanEffect_apply]

private theorem booleanEffect_const_add_sum_single {ι : Type*} (a₀ : ℝ) (c : ι → ℝ) (i : ι) :
    booleanEffect (fun A ↦ a₀ + ∑ k ∈ A, c k) {i} = c i := by
  rw [booleanEffect_singleton]; simp

private theorem booleanEffect_const_add_sum_ge_two {ι : Type*} (a₀ : ℝ) (c : ι → ℝ)
    {T : Finset ι} (hT : 2 ≤ T.card) :
    booleanEffect (fun A ↦ a₀ + ∑ k ∈ A, c k) T = 0 := by
  classical
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨i, hi⟩
  have hT'_ne : (T.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  rw [← Finset.insert_erase hi, booleanEffect_insert _ (Finset.notMem_erase i T),
    booleanEffect_apply]
  have hterm : ∀ B ∈ (T.erase i).powerset,
      ((a₀ + ∑ k ∈ insert i B, c k) - (a₀ + ∑ k ∈ B, c k)) = c i := fun B hB ↦ by
    rw [Finset.sum_insert (fun h ↦ Finset.notMem_erase i T (Finset.mem_powerset.mp hB h))]; ring
  rw [Finset.sum_congr rfl fun B hB ↦ by rw [hterm B hB]]
  simpa [booleanEffect_apply] using booleanEffect_const_eq_zero hT'_ne (c i)

/-- Under fiber-constant increments $E_A(\sigma) = E_0(\sigma) + \sum_{i \in A} c_i$, the set of
global minimizers is unchanged across interventions. -/
theorem fiberConstant_minimizer_iff {S ι : Type*} (E₀ : S → ℝ) (c : ι → ℝ)
    {E : Finset ι → S → ℝ} (hE : ∀ A σ, E A σ = E₀ σ + ∑ i ∈ A, c i)
    (A : Finset ι) (σ₀ : S) :
    (∀ σ : S, E₀ σ₀ ≤ E₀ σ) ↔ (∀ σ : S, E A σ₀ ≤ E A σ) := by
  simp only [hE, add_le_add_iff_right]

/-- Under fiber-constant increments and `BddBelow (Set.range E₀)`, the reduced response is
additive: $\inf_\sigma E_A(\sigma) = \inf_\sigma E_0(\sigma) + \sum_{i \in A} c_i$. -/
theorem fiberConstant_sInf_eq {S ι : Type*} [Nonempty S] (E₀ : S → ℝ) (c : ι → ℝ)
    {E : Finset ι → S → ℝ} (hE : ∀ A σ, E A σ = E₀ σ + ∑ i ∈ A, c i)
    (hBdd : BddBelow (Set.range E₀)) (A : Finset ι) :
    sInf (Set.range (E A)) = sInf (Set.range E₀) + ∑ i ∈ A, c i := by
  have hBddA : BddBelow (Set.range (E A)) := by
    rcases hBdd with ⟨M, hM⟩; refine ⟨M + ∑ i ∈ A, c i, ?_⟩
    rintro _ ⟨σ, rfl⟩; rw [hE]; linarith [hM ⟨σ, rfl⟩]
  refine le_antisymm ?_ ?_
  · have h1 : sInf (Set.range (E A)) - ∑ i ∈ A, c i ≤ sInf (Set.range E₀) := by
      refine le_csInf (Set.range_nonempty E₀) ?_
      rintro _ ⟨σ, rfl⟩; have hle := csInf_le hBddA ⟨σ, rfl⟩; rw [hE] at hle; linarith
    linarith
  · refine le_csInf (Set.range_nonempty (E A)) ?_
    rintro _ ⟨σ, rfl⟩; rw [hE]; linarith [csInf_le hBdd ⟨σ, rfl⟩]

/-- Singleton reduced effect equals $c_i$ under fiber-constant increments. -/
theorem fiberConstant_booleanEffect_singleton {S ι : Type*} [Nonempty S]
    (E₀ : S → ℝ) (c : ι → ℝ) {E : Finset ι → S → ℝ}
    (hE : ∀ A σ, E A σ = E₀ σ + ∑ i ∈ A, c i)
    (hBdd : BddBelow (Set.range E₀)) (i : ι) :
    booleanEffect (fun A ↦ sInf (Set.range (E A))) {i} = c i := by
  rw [show (fun A ↦ sInf (Set.range (E A))) = fun A ↦ sInf (Set.range E₀) + ∑ k ∈ A, c k from
    funext (fiberConstant_sInf_eq E₀ c hE hBdd)]
  exact booleanEffect_const_add_sum_single _ c i

/-- All higher-order ($|T| \ge 2$) reduced effects vanish under fiber-constant increments. -/
theorem fiberConstant_booleanEffect_eq_zero_of_two_le_card {S ι : Type*} [Nonempty S]
    (E₀ : S → ℝ) (c : ι → ℝ) {E : Finset ι → S → ℝ}
    (hE : ∀ A σ, E A σ = E₀ σ + ∑ i ∈ A, c i)
    (hBdd : BddBelow (Set.range E₀)) {T : Finset ι} (hT : 2 ≤ T.card) :
    booleanEffect (fun A ↦ sInf (Set.range (E A))) T = 0 := by
  rw [show (fun A ↦ sInf (Set.range (E A))) = fun A ↦ sInf (Set.range E₀) + ∑ k ∈ A, c k from
    funext (fiberConstant_sInf_eq E₀ c hE hBdd)]
  exact booleanEffect_const_add_sum_ge_two _ c hT

/-- Under fiber-constant increments and `BddBelow (Set.range E₀)`, hidden reduction commutes with
the Boolean Möbius transformation for every nonempty `T`. -/
theorem fiberConstant_reduction_commutes_booleanEffect {S ι : Type*} [Nonempty S]
    (E₀ : S → ℝ) (c : ι → ℝ) {E : Finset ι → S → ℝ}
    (hE : ∀ A σ, E A σ = E₀ σ + ∑ i ∈ A, c i)
    (hBdd : BddBelow (Set.range E₀)) {T : Finset ι} (hT : T.Nonempty) :
    booleanEffect (fun A ↦ sInf (Set.range (E A))) T =
      sInf (Set.range (fun σ ↦ booleanEffect (fun A ↦ E A σ) T)) := by
  rcases (by have := Finset.card_pos.mpr hT; omega : T.card = 1 ∨ 2 ≤ T.card) with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
    rw [fiberConstant_booleanEffect_singleton E₀ c hE hBdd i]
    have hpt : (fun σ ↦ booleanEffect (fun A ↦ E A σ) {i}) = fun _ ↦ c i := by
      ext σ; rw [show (fun A ↦ E A σ) = fun A ↦ E₀ σ + ∑ k ∈ A, c k from funext (fun A ↦ hE A σ)]
      exact booleanEffect_const_add_sum_single (E₀ σ) c i
    rw [hpt, Set.range_const, csInf_singleton]
  · rw [fiberConstant_booleanEffect_eq_zero_of_two_le_card E₀ c hE hBdd h2]
    have hpt : (fun σ ↦ booleanEffect (fun A ↦ E A σ) T) = fun _ ↦ (0 : ℝ) := by
      ext σ; rw [show (fun A ↦ E A σ) = fun A ↦ E₀ σ + ∑ k ∈ A, c k from funext (fun A ↦ hE A σ)]
      exact booleanEffect_const_add_sum_ge_two (E₀ σ) c h2
    rw [hpt, Set.range_const, csInf_singleton]

/-! ### 4. Coupled adaptive diagonal-preconditioner example (Section 5, Appendix B.6) -/

/-- Coupled $2 \times 2$ Hessian penalty matrix
$\begin{pmatrix} h & \rho \\ \rho & h \end{pmatrix}$. -/
def coupledHessianMatrix (h ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then h else ρ

/-- Entry formula for `coupledHessianMatrix`. -/
@[simp]
theorem coupledHessianMatrix_apply (h ρ : ℝ) (i j : Fin 2) :
    coupledHessianMatrix h ρ i j = if i = j then h else ρ := by rfl

/-- Explicit inverse matrix
$\frac{1}{h^2 - \rho^2} \begin{pmatrix} h & -\rho \\ -\rho & h \end{pmatrix}$. -/
noncomputable def coupledHessianInvMatrix (h ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ (if i = j then h else -ρ) / (h ^ 2 - ρ ^ 2)

/-- Entry formula for `coupledHessianInvMatrix`. -/
@[simp]
theorem coupledHessianInvMatrix_apply (h ρ : ℝ) (i j : Fin 2) :
    coupledHessianInvMatrix h ρ i j = (if i = j then h else -ρ) / (h ^ 2 - ρ ^ 2) := by rfl

private theorem sq_sub_sq_ne_zero {h ρ : ℝ} (hρ : |ρ| < h) : h ^ 2 - ρ ^ 2 ≠ 0 := by
  have hlt : ρ ^ 2 < h ^ 2 := by
    rw [← sq_abs ρ, ← sq_abs h]; nlinarith [abs_nonneg ρ, le_abs_self h]
  linarith

/-- Right and left inverse identities for `coupledHessianMatrix` and `coupledHessianInvMatrix`
whenever $|\rho| < h$. -/
theorem coupledHessianMatrix_mul_inv {h ρ : ℝ} (hρ : |ρ| < h) :
    coupledHessianMatrix h ρ * coupledHessianInvMatrix h ρ = 1 ∧
      coupledHessianInvMatrix h ρ * coupledHessianMatrix h ρ = 1 := by
  have hD := sq_sub_sq_ne_zero hρ
  constructor <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, coupledHessianMatrix_apply,
        coupledHessianInvMatrix_apply] <;> field_simp [hD] <;> ring

/-- Equality `coupledHessianInvMatrix h ρ = (coupledHessianMatrix h ρ)⁻¹` for $|\rho| < h$. -/
theorem coupledHessianInvMatrix_eq_inv {h ρ : ℝ} (hρ : |ρ| < h) :
    coupledHessianInvMatrix h ρ = (coupledHessianMatrix h ρ)⁻¹ :=
  (Matrix.inv_eq_right_inv (coupledHessianMatrix_mul_inv hρ).1).symm

/-- Quadratic coercivity lower bound $v^\top H v \ge (h - |\rho|) (v_0^2 + v_1^2)$. -/
theorem coupledHessianMatrix_quad_lower {h ρ : ℝ} (v : Fin 2 → ℝ) :
    (h - |ρ|) * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ (coupledHessianMatrix h ρ) *ᵥ v := by
  have hmul : v ⬝ᵥ (coupledHessianMatrix h ρ) *ᵥ v =
      h * (v 0 ^ 2 + v 1 ^ 2) + 2 * ρ * (v 0 * v 1) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, coupledHessianMatrix_apply]; ring
  rw [hmul]
  have habs : 2 * (|ρ| * |v 0 * v 1|) ≤ |ρ| * (v 0 ^ 2 + v 1 ^ 2) := by
    have hsq : 0 ≤ (|v 0| - |v 1|) ^ 2 := sq_nonneg _
    have h2 : 2 * (|v 0| * |v 1|) ≤ |v 0| ^ 2 + |v 1| ^ 2 := by linarith
    rw [← abs_mul, sq_abs, sq_abs] at h2; nlinarith [abs_nonneg ρ]
  have hneg : -(|ρ| * (v 0 ^ 2 + v 1 ^ 2)) ≤ 2 * ρ * (v 0 * v 1) := by
    have h1 : |2 * ρ * (v 0 * v 1)| ≤ |ρ| * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]; exact habs
    linarith [neg_abs_le (2 * ρ * (v 0 * v 1))]
  linarith

private theorem ne_zero_vec2_sq_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ hv ?_
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  ext i; fin_cases i <;> simp [hv0, hv1]

/-- Positive definiteness of `coupledHessianMatrix` whenever $|\rho| < h$. -/
theorem coupledHessianMatrix_posDef {h ρ : ℝ} (hρ : |ρ| < h) :
    (coupledHessianMatrix h ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coupledHessianMatrix_apply]
  · simp only [star_trivial]
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hρ) (ne_zero_vec2_sq_pos hv))
      (coupledHessianMatrix_quad_lower v)

/-- Regularized log-second-moment selection energy
$E(g, \sigma, u) = \frac{1}{2} \sigma^\top H \sigma - b(g)^\top \sigma + u_0 \sigma_0 +
u_1 \sigma_1$. -/
noncomputable def coupledEnergy (b : (Fin 2 → ℝ) → Fin 2 → ℝ) (h ρ : ℝ) (g : Fin 2 → ℝ)
    (σ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σ.ofLp ⬝ᵥ (coupledHessianMatrix h ρ) *ᵥ σ.ofLp) - (b g ⬝ᵥ σ.ofLp) +
    u 0 * σ 0 + u 1 * σ 1

/-- Evaluation lemma for `coupledEnergy`. -/
@[simp]
theorem coupledEnergy_apply (b : (Fin 2 → ℝ) → Fin 2 → ℝ) (h ρ : ℝ) (g : Fin 2 → ℝ)
    (σ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℝ) :
    coupledEnergy b h ρ g σ u =
      (1 / 2 : ℝ) * (σ.ofLp ⬝ᵥ (coupledHessianMatrix h ρ) *ᵥ σ.ofLp) - (b g ⬝ᵥ σ.ofLp) +
        u 0 * σ 0 + u 1 * σ 1 := by rfl

/-- Closed-form unique hidden minimizer $\sigma_\star(g, u) = H^{-1}(b(g) - u)$. -/
noncomputable def coupledMinimizer (b : (Fin 2 → ℝ) → Fin 2 → ℝ) (h ρ : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (coupledHessianInvMatrix h ρ *ᵥ (b z.1 - z.2))

/-- Evaluation lemma for `coupledMinimizer`. -/
@[simp]
theorem coupledMinimizer_apply (b : (Fin 2 → ℝ) → Fin 2 → ℝ) (h ρ : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coupledMinimizer b h ρ z =
      WithLp.toLp 2 (coupledHessianInvMatrix h ρ *ᵥ (b z.1 - z.2)) := by rfl

/-- Positive diagonal preconditioner $P(\sigma) = \mathrm{diag}(e^{-\sigma_0 / 2},
e^{-\sigma_1 / 2})$. -/
noncomputable def diagPrecond (σ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ Real.exp (-σ i / 2)

/-- Evaluation lemma for `diagPrecond`. -/
@[simp]
theorem diagPrecond_apply (σ : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    diagPrecond σ i j = if i = j then Real.exp (-σ i / 2) else 0 := by
  simp [diagPrecond, Matrix.diagonal_apply]

/-- Positive definiteness of the diagonal preconditioner $P(\sigma)$ for all $\sigma$. -/
theorem diagPrecond_posDef (σ : EuclideanSpace ℝ (Fin 2)) : (diagPrecond σ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagPrecond_apply]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, diagPrecond_apply]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, h01.symm, ↓reduceIte, zero_mul, add_zero, zero_add]
    have he0 := Real.exp_pos (-σ 0 / 2); have he1 := Real.exp_pos (-σ 1 / 2)
    have hpos := ne_zero_vec2_sq_pos hv
    rcases ne_or_eq (v 0) 0 with hv0 | hv0
    · nlinarith [mul_pos he0 (sq_pos_of_ne_zero hv0), mul_nonneg he1.le (sq_nonneg (v 1))]
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ by rw [hv0, h1] at hpos; norm_num at hpos
      nlinarith [mul_pos he1 (sq_pos_of_ne_zero hv1), sq_nonneg (v 0)]

/-- Preconditioned gradient update $q(\sigma, g) = -P(\sigma) g$. -/
noncomputable def coupledUpdate (σ : EuclideanSpace ℝ (Fin 2)) (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -(diagPrecond σ *ᵥ g)

/-- Evaluation lemma for `coupledUpdate`. -/
@[simp]
theorem coupledUpdate_apply (σ : EuclideanSpace ℝ (Fin 2)) (g : Fin 2 → ℝ) (i : Fin 2) :
    coupledUpdate σ g i = -Real.exp (-σ i / 2) * g i := by
  simp [coupledUpdate, diagPrecond, Matrix.mulVec_diagonal, neg_mul]

private theorem coupledEnergy_complete_square (b : (Fin 2 → ℝ) → Fin 2 → ℝ) {h ρ : ℝ}
    (hρ : |ρ| < h) (g : Fin 2 → ℝ) (σ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℝ) :
    coupledEnergy b h ρ g σ u +
        (1 / 2 : ℝ) * ((b g - u) ⬝ᵥ (coupledHessianInvMatrix h ρ *ᵥ (b g - u))) =
      (1 / 2 : ℝ) *
        ((σ - coupledMinimizer b h ρ (g, u)).ofLp ⬝ᵥ
          (coupledHessianMatrix h ρ) *ᵥ (σ - coupledMinimizer b h ρ (g, u)).ofLp) := by
  have hD := sq_sub_sq_ne_zero hρ
  simp [coupledEnergy_apply, coupledMinimizer_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    coupledHessianMatrix_apply, coupledHessianInvMatrix_apply]
  field_simp [hD]; ring

/-- Closed-form reduced scalar calibration energy
$\bar{E}(g, u) = -\frac{1}{2} (b(g) - u)^\top H^{-1} (b(g) - u)$. -/
theorem coupledEnergy_reducedEnergy (b : (Fin 2 → ℝ) → Fin 2 → ℝ) {h ρ : ℝ} (hρ : |ρ| < h)
    (g u : Fin 2 → ℝ) :
    reducedEnergy (coupledEnergy b h ρ) (coupledMinimizer b h ρ) (g, u) =
      -(1 / 2 : ℝ) * ((b g - u) ⬝ᵥ (coupledHessianInvMatrix h ρ *ᵥ (b g - u))) := by
  have hsq := coupledEnergy_complete_square b hρ g (coupledMinimizer b h ρ (g, u)) u
  rw [sub_self] at hsq
  have hz : (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := rfl
  rw [hz, Matrix.mulVec_zero, dotProduct_zero, mul_zero] at hsq
  rw [reducedEnergy_apply]; linarith

/-- Closed-form Boolean pair contrast $\zeta_{\{0, 1\}} = \rho / (h^2 - \rho^2)$ for
`coupledEnergy`. -/
theorem coupledEnergy_booleanEffect_pair (b : (Fin 2 → ℝ) → Fin 2 → ℝ) {h ρ : ℝ}
    (hρ : |ρ| < h) (g : Fin 2 → ℝ) :
    booleanEffect
        (fun A ↦ reducedEnergy (coupledEnergy b h ρ) (coupledMinimizer b h ρ)
          (g, booleanVertex A)) {0, 1} =
      ρ / (h ^ 2 - ρ ^ 2) := by
  have hD := sq_sub_sq_ne_zero hρ
  rw [booleanEffect_pair _ (by decide : (0 : Fin 2) ≠ 1)]
  simp only [coupledEnergy_reducedEnergy b hρ g, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    coupledHessianInvMatrix_apply, Pi.sub_apply, booleanVertex_apply, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty]
  norm_num; field_simp [hD]; ring

/-- Verification of `IsRegularHiddenRelaxation` for `coupledEnergy` whenever $|\rho| < h$, $r \ge
2$, and `b` is $C^{r+1}$ on an open set `Y_set`. -/
theorem coupledEnergy_isRegular {Y_set : Set (Fin 2 → ℝ)} (hY : IsOpen Y_set)
    {b : (Fin 2 → ℝ) → Fin 2 → ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hb : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) b Y_set) {h ρ : ℝ} (hρ : |ρ| < h) :
    IsRegularHiddenRelaxation Y_set Set.univ Set.univ r
      (coupledEnergy b h ρ) (coupledMinimizer b h ρ) := by
  refine
    { isOpen_Y := hY
      isOpen_S := isOpen_univ
      isOpen_U := isOpen_univ
      closedUnitCube_subset_U := Set.subset_univ _
      two_le_r := hr
      contDiffOn_E := ?_
      infCompact := ?_
      mapsTo_σStar := mapsTo_univ _ _
      isMinimizer := fun z _ σ _ ↦ ?_
      uniqueMinimizer := fun z _ σ _ hle ↦ ?_
      posDef_hessian := fun z _ v hv ↦ ?_ }
  · let S_dom : Set (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2)) :=
      (Y_set ×ˢ Set.univ) ×ˢ Set.univ
    have hcoord_σ : ∀ i : Fin 2, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω)
        (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i) := fun i ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff.comp
          contDiff_snd).of_le le_top
    have hcoord_u : ∀ i : Fin 2, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω)
        (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦ p.1.2 i) := fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp
        (contDiff_snd.comp contDiff_fst)).of_le le_top
    have hb_comp : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
        (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦ b p.1.1) S_dom :=
      hb.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun p hp ↦ hp.1.1
    have hcoord_b : ∀ i : Fin 2, ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
        (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦ b p.1.1 i)
        S_dom := fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffOn.of_le
        le_top).comp hb_comp fun _ _ ↦ Set.mem_univ _
    have hexpand :
        (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
          coupledEnergy b h ρ p.1.1 p.2 p.1.2) =
        fun p ↦ (1 / 2 : ℝ) * (h * p.2 0 ^ 2 + 2 * ρ * (p.2 0 * p.2 1) + h * p.2 1 ^ 2) -
          (b p.1.1 0 * p.2 0 + b p.1.1 1 * p.2 1) + p.1.2 0 * p.2 0 + p.1.2 1 * p.2 1 := by
      ext p; simp [coupledEnergy_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        coupledHessianMatrix_apply]; ring
    rw [hexpand]
    have hs0 := (hcoord_σ 0).contDiffOn (s := S_dom)
    have hs1 := (hcoord_σ 1).contDiffOn (s := S_dom)
    have hu0 := (hcoord_u 0).contDiffOn (s := S_dom)
    have hu1 := (hcoord_u 1).contDiffOn (s := S_dom)
    exact ((((contDiffOn_const.mul (((contDiffOn_const.mul (hs0.pow 2)).add
      (contDiffOn_const.mul (hs0.mul hs1))).add (contDiffOn_const.mul (hs1.pow 2)))).sub
        (((hcoord_b 0).mul hs0).add ((hcoord_b 1).mul hs1))).add
          (hu0.mul hs0)).add (hu1.mul hs1))
  · rw [isLocallyUniformlyInfCompactOn_iff]
    intro K hKY hK c
    rcases K.eq_empty_or_nonempty with rfl | _
    · refine ⟨∅, subset_univ _, isCompact_empty, fun σ ⟨_, z, hz, _⟩ ↦ hz.elim⟩
    have hcont_b : ContinuousOn b (Prod.fst '' K) :=
      hb.continuousOn.mono (by rintro g ⟨z, hz, rfl⟩; exact (hKY hz).1)
    have hcont_lin : ContinuousOn (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ‖b z.1 - z.2‖) K :=
      ((hcont_b.comp continuous_fst.continuousOn fun z hz ↦ ⟨z, hz, rfl⟩).sub
        continuous_snd.continuousOn).norm
    obtain ⟨M₁, hM₁⟩ := (hK.image_of_continuousOn hcont_lin).bddAbove
    let M₀ := max 0 M₁
    have hgap : 0 < h - |ρ| := sub_pos.mpr hρ
    let A : ℝ := 4 * (|c| + 4 * M₀ ^ 2 / (h - |ρ|)) / (h - |ρ|)
    have hA_nn : 0 ≤ A := by positivity
    refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (A + 1), subset_univ _,
      isCompact_closedBall _ _, ?_⟩
    rintro σ ⟨_, z, hzK, hEz⟩
    rw [mem_closedBall_zero_iff]
    have hquad := coupledHessianMatrix_quad_lower (h := h) (ρ := ρ) σ.ofLp
    have hnorm_sq : ‖σ‖ ^ 2 = σ 0 ^ 2 + σ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hlin_bd : |(b z.1 - z.2) ⬝ᵥ σ.ofLp| ≤ 2 * M₀ * ‖σ‖ := by
      have hM_le : ‖b z.1 - z.2‖ ≤ M₀ := (hM₁ ⟨z, hzK, rfl⟩).trans (le_max_right _ _)
      have hc : ∀ i : Fin 2, |(b z.1 - z.2) i * σ i| ≤ M₀ * ‖σ‖ := fun i ↦ by
        rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm _ i).trans hM_le)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le σ i)
          (abs_nonneg _) (le_max_left _ _)
      simp only [dotProduct, Fin.sum_univ_two]
      linarith [abs_add_le ((b z.1 - z.2) 0 * σ 0) ((b z.1 - z.2) 1 * σ 1), hc 0, hc 1]
    have hE_eq : coupledEnergy b h ρ z.1 σ z.2 =
        (1 / 2 : ℝ) * (σ.ofLp ⬝ᵥ (coupledHessianMatrix h ρ) *ᵥ σ.ofLp) -
          (b z.1 - z.2) ⬝ᵥ σ.ofLp := by
      simp [coupledEnergy_apply, dotProduct, Fin.sum_univ_two]; ring
    have hE_low : ((h - |ρ|) / 2) * ‖σ‖ ^ 2 - 2 * M₀ * ‖σ‖ ≤ coupledEnergy b h ρ z.1 σ z.2 := by
      rw [hE_eq, hnorm_sq]; linarith [le_abs_self ((b z.1 - z.2) ⬝ᵥ σ.ofLp)]
    have hcs : ((h - |ρ|) / 4) * ‖σ‖ ^ 2 - 4 * M₀ ^ 2 / (h - |ρ|) ≤
        ((h - |ρ|) / 2) * ‖σ‖ ^ 2 - 2 * M₀ * ‖σ‖ := by
      have hdiv : 0 ≤ ((h - |ρ|) * ‖σ‖ - 4 * M₀) ^ 2 / (4 * (h - |ρ|)) := by positivity
      linarith [show ((h - |ρ|) * ‖σ‖ - 4 * M₀) ^ 2 / (4 * (h - |ρ|)) =
          ((h - |ρ|) / 4) * ‖σ‖ ^ 2 - 2 * M₀ * ‖σ‖ + 4 * M₀ ^ 2 / (h - |ρ|) by
        field_simp [hgap.ne']; ring]
    have h_quad_c : ((h - |ρ|) / 4) * ‖σ‖ ^ 2 ≤ c + 4 * M₀ ^ 2 / (h - |ρ|) := by linarith
    have h2 : ‖σ‖ ^ 2 ≤ A := by rw [le_div_iff₀ hgap]; nlinarith [le_abs_self c]
    exact ((sq_lt_sq₀ (norm_nonneg σ) (by positivity)).mp (lt_of_le_of_lt h2 (by nlinarith))).le
  · have hsq := coupledEnergy_complete_square b hρ z.1 σ z.2
    have hred := coupledEnergy_reducedEnergy b hρ z.1 z.2; rw [reducedEnergy_apply] at hred
    have hpos := le_trans (mul_nonneg (sub_pos.mpr hρ).le (by positivity))
      (coupledHessianMatrix_quad_lower (h := h) (ρ := ρ)
        (σ - coupledMinimizer b h ρ (z.1, z.2)).ofLp)
    linarith
  · have hsq := coupledEnergy_complete_square b hρ z.1 σ z.2
    have hred := coupledEnergy_reducedEnergy b hρ z.1 z.2; rw [reducedEnergy_apply] at hred
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (coupledHessianMatrix_posDef hρ)).2
      (x := (σ - coupledMinimizer b h ρ (z.1, z.2)).ofLp)
    by_contra hne
    have hlt := hpos (fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)))
    simp only [star_trivial] at hlt; linarith
  · let p_ (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    let L_H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
        (((coupledHessianMatrix h ρ).mulVecLin.toContinuousLinearMap).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)
    have hgrad : ∀ s : EuclideanSpace ℝ (Fin 2),
        ∇ (fun σ' ↦ coupledEnergy b h ρ z.1 σ' z.2) s =
          L_H s + WithLp.toLp 2 (-(b z.1 - z.2)) := fun s ↦ by
      have hp0 := (p_ 0).hasFDerivAt (x := s); have hp1 := (p_ 1).hasFDerivAt (x := s)
      have hfd :
          HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ coupledEnergy b h ρ z.1 x z.2) _ s :=
        (((((hp0.mul hp0).const_mul (h / 2)).add
          ((hp0.mul hp1).const_mul ρ)).add ((hp1.mul hp1).const_mul (h / 2))).sub
            ((hp0.const_mul (b z.1 0 - z.2 0)).add
              (hp1.const_mul (b z.1 1 - z.2 1)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            simp [coupledEnergy_apply, p_, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
              coupledHessianMatrix_apply]; ring)
      apply ext_inner_right ℝ; intro w
      rw [inner_gradient_left, hfd.fderiv, EuclideanSpace.inner_eq_star_dotProduct]
      simp [L_H, p_, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        coupledHessianMatrix_apply]; ring
    have hhess :
        hessianHidden (coupledEnergy b h ρ) z.1 (coupledMinimizer b h ρ z) z.2 = L_H := by
      rw [hessianHidden_apply, ← fderiv_gradient,
        show (∇ fun σ' ↦ coupledEnergy b h ρ z.1 σ' z.2) =
          fun s ↦ L_H s + WithLp.toLp 2 (-(b z.1 - z.2)) from funext hgrad]
      exact ((L_H.hasFDerivAt (x := coupledMinimizer b h ρ z)).add_const _).fderiv
    rw [hhess]
    have hpos_v := (Matrix.posDef_iff_dotProduct_mulVec.mp (coupledHessianMatrix_posDef hρ)).2
      (x := v.ofLp) (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
    have hin_eq : ⟪v, L_H v⟫ = star v.ofLp ⬝ᵥ (coupledHessianMatrix h ρ) *ᵥ v.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [L_H, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        coupledHessianMatrix_apply]; ring
    rw [hin_eq]; exact hpos_v

/-- Explicit exponential formula for the first coordinate of `coupledUpdate`:
$q_0(g, u) = q_0(g, 0) \exp\bigl(\frac{h}{2(h^2-\rho^2)} u_0 - \frac{\rho}{2(h^2-\rho^2)}
u_1\bigr)$. -/
theorem coupledUpdate_coord0_eq (b : (Fin 2 → ℝ) → Fin 2 → ℝ) {h ρ : ℝ} (hρ : |ρ| < h)
    (g u : Fin 2 → ℝ) :
    coupledUpdate (coupledMinimizer b h ρ (g, u)) g 0 =
      coupledUpdate (coupledMinimizer b h ρ (g, 0)) g 0 *
        Real.exp (h / (2 * (h ^ 2 - ρ ^ 2)) * u 0 - ρ / (2 * (h ^ 2 - ρ ^ 2)) * u 1) := by
  have hD := sq_sub_sq_ne_zero hρ
  have hexp : Real.exp (-coupledMinimizer b h ρ (g, u) 0 / 2) =
      Real.exp (-coupledMinimizer b h ρ (g, 0) 0 / 2) *
        Real.exp (h / (2 * (h ^ 2 - ρ ^ 2)) * u 0 - ρ / (2 * (h ^ 2 - ρ ^ 2)) * u 1) := by
    rw [← Real.exp_add]; congr 1
    simp only [coupledMinimizer_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coupledHessianInvMatrix_apply, Pi.sub_apply, Pi.zero_apply]
    norm_num; field_simp [hD]; ring
  rw [coupledUpdate_apply, coupledUpdate_apply, hexp]; ring

/-- Closed-form Boolean pair contrast for the first coordinate of the adaptive diagonal
preconditioner update (`eq:coupled-update-readout-pair`). -/
theorem coupledUpdate_coord0_booleanEffect_pair (b : (Fin 2 → ℝ) → Fin 2 → ℝ) {h ρ : ℝ}
    (hρ : |ρ| < h) (g : Fin 2 → ℝ) :
    booleanEffect
        (fun A ↦ coupledUpdate (coupledMinimizer b h ρ (g, booleanVertex A)) g 0) {0, 1} =
      coupledUpdate (coupledMinimizer b h ρ (g, 0)) g 0 *
        (Real.exp (h / (2 * (h ^ 2 - ρ ^ 2))) - 1) *
        (Real.exp (-ρ / (2 * (h ^ 2 - ρ ^ 2))) - 1) := by
  have hbv0 : booleanVertex (∅ : Finset (Fin 2)) = 0 := by ext; simp
  have hv_all : booleanVertex ({0, 1} : Finset (Fin 2)) 0 = 1 ∧
      booleanVertex ({0, 1} : Finset (Fin 2)) 1 = 1 ∧
      booleanVertex ({0} : Finset (Fin 2)) 0 = 1 ∧ booleanVertex ({0} : Finset (Fin 2)) 1 = 0 ∧
      booleanVertex ({1} : Finset (Fin 2)) 0 = 0 ∧
      booleanVertex ({1} : Finset (Fin 2)) 1 = 1 := by simp [booleanVertex_apply]
  rw [booleanEffect_pair _ (by decide : (0 : Fin 2) ≠ 1), hbv0,
    coupledUpdate_coord0_eq b hρ g (booleanVertex {0, 1}),
    coupledUpdate_coord0_eq b hρ g (booleanVertex {0}),
    coupledUpdate_coord0_eq b hρ g (booleanVertex {1}), hv_all.1, hv_all.2.1, hv_all.2.2.1,
    hv_all.2.2.2.1, hv_all.2.2.2.2.1, hv_all.2.2.2.2.2]
  simp only [mul_one, mul_zero, sub_zero, zero_sub]
  rw [show h / (2 * (h ^ 2 - ρ ^ 2)) - ρ / (2 * (h ^ 2 - ρ ^ 2)) =
      h / (2 * (h ^ 2 - ρ ^ 2)) + -(ρ / (2 * (h ^ 2 - ρ ^ 2))) by ring,
    Real.exp_add, neg_div]
  ring

/-- The Boolean pair readout contrast of $q_0$ is nonzero if and only if $g_0 \ne 0$ and
$\rho \ne 0$. -/
theorem coupledUpdate_coord0_booleanEffect_pair_ne_zero_iff (b : (Fin 2 → ℝ) → Fin 2 → ℝ)
    {h ρ : ℝ} (hρ : |ρ| < h) (g : Fin 2 → ℝ) :
    booleanEffect
        (fun A ↦ coupledUpdate (coupledMinimizer b h ρ (g, booleanVertex A)) g 0) {0, 1} ≠ 0 ↔
      g 0 ≠ 0 ∧ ρ ≠ 0 := by
  have hD_pos : 0 < h ^ 2 - ρ ^ 2 := by
    rw [← sq_abs ρ, ← sq_abs h]; nlinarith [abs_nonneg ρ, le_abs_self h]
  have hh_pos : 0 < h := lt_of_le_of_lt (abs_nonneg ρ) hρ
  rw [coupledUpdate_coord0_booleanEffect_pair b hρ g, coupledUpdate_apply]
  have hexp1 : Real.exp (h / (2 * (h ^ 2 - ρ ^ 2))) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (div_pos hh_pos (by positivity))).ne'
  have hexp2 : Real.exp (-ρ / (2 * (h ^ 2 - ρ ^ 2))) - 1 = 0 ↔ ρ = 0 := by
    rw [sub_eq_zero, Real.exp_eq_one_iff, div_eq_zero_iff, neg_eq_zero]
    exact ⟨fun h0 ↦ h0.resolve_right (by positivity), fun h0 ↦ Or.inl h0⟩
  simp only [ne_eq, mul_eq_zero, not_or, neg_eq_zero, (Real.exp_pos _).ne', false_or, hexp2]
  exact ⟨fun ⟨hg0, hρ0⟩ ↦ ⟨hg0.1, hρ0⟩, fun ⟨hg0, hρ0⟩ ↦ ⟨⟨hg0, hexp1⟩, hρ0⟩⟩

end Papers.arxiv_2607_07206
