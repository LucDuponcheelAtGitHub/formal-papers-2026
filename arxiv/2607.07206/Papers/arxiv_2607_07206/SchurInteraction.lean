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

public import Papers.arxiv_2607_07206.HiddenRelaxation
public import PaperLib.Data.Fin.MonomialCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Schur-Complement Hessian and Affine Interaction Curvature

This module formalizes reduced-value Schur-complement curvature, smooth hidden-coordinate
reparameterization invariance, negative-semidefinite Gram curvature under affine interventions,
non-smooth concavity, and factorization non-uniqueness from Section 5 and Appendix B.2--B.3 of
Zavier Li, *Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable
Interventions* (`arXiv:2607.07206v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07206.reducedEnergy`, `schurBilin`,
  `IsRegularHiddenRelaxation.fderiv_reducedEnergy`,
  `IsRegularHiddenRelaxation.fderiv2_reducedEnergy_eq_schur`,
  `schurComplement_reparam_invariant`: reduced energy, Schur-complement Hessian, and smooth
  hidden-coordinate invariance.
* `Papers.arxiv_2607_07206.affinePerturbationMap`, `affineGramOp`,
  `IsRegularHiddenRelaxation.fderiv2_reducedEnergy_u_affine`,
  `IsRegularHiddenRelaxation.inner_affineGramOp_eq_fderiv2`,
  `IsRegularHiddenRelaxation.interaction_curvature_nonpos`,
  `IsRegularHiddenRelaxation.coordDeriv2_reducedEnergy_affine`, `concaveOn_sInf_affine`,
  `gram_factorization_nonunique`: affine intervention curvature, non-smooth concavity, and Gram
  non-uniqueness.

## Source correspondence

* `sections/05_hidden_relaxation.tex`, `appendix/b_interaction_proof.tex` (B.2--B.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open Set Filter Topology Finset MultiIndex
open NumberTheory.BracketingCover (closedUnitCube mem_closedUnitCube_iff)
open TauCeti (hessianOperator fderiv_gradient gradient_eq_zero_iff)
open scoped RealInnerProductSpace ContDiff Gradient

/-! ### 1. Reduced energy, Schur-complement Hessian, and reparameterization invariance -/

/-- Reduced intervention energy $\bar{E}(y, u) = E(y, \sigma_\star(y, u), u)$. -/
def reducedEnergy {E_Y E_S : Type*} {m : ℕ}
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (z : E_Y × (Fin m → ℝ)) : ℝ :=
  E z.1 (σStar z) z.2

/-- Definitional unfolding of `reducedEnergy`. -/
@[simp]
theorem reducedEnergy_apply {E_Y E_S : Type*} {m : ℕ}
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S)
    (z : E_Y × (Fin m → ℝ)) : reducedEnergy E σStar z = E z.1 (σStar z) z.2 := by rfl

/-- Schur-complement bilinear form $E_{zz}[\delta z_1, \delta z_2] - \langle E_{\sigma z} \delta
z_1, H^{-1} E_{\sigma z} \delta z_2 \rangle$. -/
noncomputable def schurBilin {E_Z E_S : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (F : E_Z × E_S → ℝ) (z : E_Z) (σ : E_S) (δz₁ δz₂ : E_Z) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun z' ↦ F (z', σ))) z δz₁ δz₂ -
    ⟪fderiv ℝ (fun z' ↦ ∇ (fun s ↦ F (z', s)) σ) z δz₁,
      (hessianOperator (fun s ↦ F (z, s)) σ).inverse
        (fderiv ℝ (fun z' ↦ ∇ (fun s ↦ F (z', s)) σ) z δz₂)⟫

namespace IsRegularHiddenRelaxation

variable {E_Y E_S : Type*} {m : ℕ}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {Y_set : Set E_Y} {S_set : Set E_S} {U : Set (Fin m → ℝ)} {r : ℕ}
  {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}

/-- Equality of `reducedEnergy` with the fiberwise infimum over `S_set`. -/
theorem reducedEnergy_eq_sInf (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    reducedEnergy E σStar z = sInf ((fun σ ↦ E z.1 σ z.2) '' S_set) := by
  have hL : IsLeast ((fun σ ↦ E z.1 σ z.2) '' S_set) (reducedEnergy E σStar z) :=
    ⟨⟨σStar z, h.mapsTo_σStar hz, rfl⟩, by rintro _ ⟨σ, hσ, rfl⟩; exact h.isMinimizer z hz σ hσ⟩
  exact hL.csInf_eq.symm

/-- Global $C^r$ smoothness of `reducedEnergy` on $Y_{\mathrm{set}} \times U$. -/
theorem contDiffOn_reducedEnergy (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar) :
    ContDiffOn ℝ ((r : ℕ) : ℕ∞ω) (reducedEnergy E σStar) (Y_set ×ˢ U) :=
  (h.contDiffOn_E.of_le (by exact_mod_cast Nat.le_succ r)).comp
    (contDiffOn_id.prodMk h.contDiffOn_minimizer) fun _ hz ↦ ⟨hz, h.mapsTo_σStar hz⟩

/-- Envelope identity $D_{(y,u)} \bar{E}(y, u) = E_{(y,u)}(y, \sigma_\star(y, u), u)$. -/
theorem fderiv_reducedEnergy (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    fderiv ℝ (reducedEnergy E σStar) z =
      fderiv ℝ (fun z' : E_Y × (Fin m → ℝ) ↦ E z'.1 (σStar z) z'.2) z := by
  let Z := E_Y × (Fin m → ℝ); let E_unc : Z × E_S → ℝ := fun p ↦ E p.1.1 p.2 p.1.2
  have hdE := (h.contDiffAt_E_at_minimizer hz).differentiableAt
    (by exact_mod_cast Nat.succ_ne_zero r)
  have hdS := (h.contDiffAt_and_strictFDeriv_minimizer hz).2.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (reducedEnergy E σStar)
      (fderiv ℝ E_unc (z, σStar z) ∘L ((ContinuousLinearMap.id ℝ Z).prod (fderiv ℝ σStar z))) z :=
    HasFDerivAt.comp (g := E_unc) (f := fun z' : Z ↦ (z', σStar z')) z
      hdE.hasFDerivAt ((hasFDerivAt_id z).prodMk hdS)
  have hinl : HasFDerivAt (fun z' : Z ↦ E z'.1 (σStar z) z'.2)
      (fderiv ℝ E_unc (z, σStar z) ∘L ContinuousLinearMap.inl ℝ Z E_S) z :=
    HasFDerivAt.comp (g := E_unc) (f := fun z' : Z ↦ (z', σStar z)) z
      hdE.hasFDerivAt (hasFDerivAt_prodMk_left z (σStar z))
  have hinr : fderiv ℝ E_unc (z, σStar z) ∘L ContinuousLinearMap.inr ℝ Z E_S = 0 := by
    have hfd_eq : fderiv ℝ (E_unc ∘ fun σ : E_S ↦ (z, σ)) (σStar z) =
        fderiv ℝ (fun σ ↦ E z.1 σ z.2) (σStar z) := rfl
    rw [← (HasFDerivAt.comp (g := E_unc) (f := fun σ : E_S ↦ (z, σ)) (σStar z)
      hdE.hasFDerivAt (hasFDerivAt_prodMk_right z (σStar z))).fderiv, hfd_eq,
      h.fderiv_hidden_eq_zero hz]
  rw [hcomp.fderiv, hinl.fderiv]
  refine ContinuousLinearMap.ext fun δz ↦ ?_
  have hsp : ((ContinuousLinearMap.id ℝ Z).prod (fderiv ℝ σStar z)) δz =
      ContinuousLinearMap.inl ℝ Z E_S δz + ContinuousLinearMap.inr ℝ Z E_S (fderiv ℝ σStar z δz) :=
    by ext <;> simp
  have h0 := congrArg (fun L : E_S →L[ℝ] ℝ ↦ L (fderiv ℝ σStar z δz)) hinr
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
  change fderiv ℝ E_unc (z, σStar z) (((ContinuousLinearMap.id ℝ Z).prod (fderiv ℝ σStar z)) δz) = _
  rw [hsp, map_add, h0, add_zero]; rfl

/-- Effective Schur-complement second derivative
$D^2_{(y,u)(y,u)} \bar{E} = E_{(y,u)(y,u)} - E_{(y,u)\sigma} H^{-1} E_{\sigma(y,u)}$. -/
theorem fderiv2_reducedEnergy_eq_schur (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) (δz₁ δz₂ : E_Y × (Fin m → ℝ)) :
    fderiv ℝ (fderiv ℝ (reducedEnergy E σStar)) z δz₁ δz₂ =
      fderiv ℝ (fderiv ℝ (fun z' : E_Y × (Fin m → ℝ) ↦ E z'.1 (σStar z) z'.2)) z δz₁ δz₂ -
        ⟪mixedHiddenParam E z.1 (σStar z) z.2 δz₁,
           (hessianHidden E z.1 (σStar z) z.2).inverse
             (mixedHiddenParam E z.1 (σStar z) z.2 δz₂)⟫ := by
  let Z := E_Y × (Fin m → ℝ)
  let E_unc : Z × E_S → ℝ := fun p ↦ E p.1.1 p.2 p.1.2
  let p₀ : Z × E_S := (z, σStar z)
  let projL := (ContinuousLinearMap.compL ℝ Z (Z × E_S) ℝ).flip (ContinuousLinearMap.inl ℝ Z E_S)
  let projR := (ContinuousLinearMap.compL ℝ E_S (Z × E_S) ℝ).flip (ContinuousLinearMap.inr ℝ Z E_S)
  let Ψ : Z × E_S → (Z →L[ℝ] ℝ) := fun p ↦ projL (fderiv ℝ E_unc p)
  have hE_at : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) E_unc p₀ := h.contDiffAt_E_at_minimizer hz
  have hE2 : ContDiffAt ℝ 2 E_unc p₀ :=
    hE_at.of_le (by exact_mod_cast (by linarith [h.two_le_r] : (2 : ℕ) ≤ r + 1))
  have hd_fE := (hE2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
  have hdΨ : HasFDerivAt Ψ (projL ∘L fderiv ℝ (fderiv ℝ E_unc) p₀) p₀ :=
    (projL.hasFDerivAt (x := fderiv ℝ E_unc p₀)).comp p₀ hd_fE.hasFDerivAt
  have hev_fd : fderiv ℝ (reducedEnergy E σStar) =ᶠ[𝓝 z] fun z' ↦ Ψ (z', σStar z') := by
    filter_upwards [h.isOpen_param.mem_nhds hz] with z' hz'
    rw [h.fderiv_reducedEnergy hz']
    have hd' := (h.contDiffAt_E_at_minimizer hz').differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero r)
    exact (HasFDerivAt.comp (g := E_unc) (f := fun w : Z ↦ (w, σStar z')) z'
      hd'.hasFDerivAt (hasFDerivAt_prodMk_left z' (σStar z'))).fderiv
  have hdS := (h.contDiffAt_and_strictFDeriv_minimizer hz).2.differentiableAt.hasFDerivAt
  have hfd2 : fderiv ℝ (fderiv ℝ (reducedEnergy E σStar)) z =
      (projL ∘L fderiv ℝ (fderiv ℝ E_unc) p₀) ∘L
        ((ContinuousLinearMap.id ℝ Z).prod (fderiv ℝ σStar z)) := by
    rw [hev_fd.fderiv_eq]
    exact (HasFDerivAt.comp (g := Ψ) (f := fun z' : Z ↦ (z', σStar z')) z
      hdΨ ((hasFDerivAt_id z).prodMk hdS)).fderiv
  have htend : Tendsto (fun z' : Z ↦ (z', σStar z)) (𝓝 z) (𝓝 p₀) :=
    continuousAt_id.prodMk continuousAt_const
  have hev_slice : fderiv ℝ (fun z' : Z ↦ E z'.1 (σStar z) z'.2) =ᶠ[𝓝 z]
      fun z' ↦ Ψ (z', σStar z) := by
    filter_upwards [htend.eventually (hE_at.eventually (by simp))] with z' hp
    have hp' : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) E_unc (z', σStar z) := hp
    have hd : DifferentiableAt ℝ E_unc (z', σStar z) :=
      hp'.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
    exact (HasFDerivAt.comp (g := E_unc) (f := fun w : Z ↦ (w, σStar z)) z'
      hd.hasFDerivAt (hasFDerivAt_prodMk_left z' (σStar z))).fderiv
  have hzz : fderiv ℝ (fderiv ℝ (fun z' : Z ↦ E z'.1 (σStar z) z'.2)) z δz₁ δz₂ =
      fderiv ℝ (fderiv ℝ E_unc) p₀ (δz₁, 0) (δz₂, 0) := by
    rw [hev_slice.fderiv_eq]
    have hc : HasFDerivAt (fun z' : Z ↦ Ψ (z', σStar z))
        ((projL ∘L fderiv ℝ (fderiv ℝ E_unc) p₀) ∘L ContinuousLinearMap.inl ℝ Z E_S) z :=
      HasFDerivAt.comp (g := Ψ) (f := fun z' : Z ↦ (z', σStar z)) z
        hdΨ (hasFDerivAt_prodMk_left z (σStar z))
    rw [hc.fderiv]; rfl
  have hmix : ∀ (δz : Z) (v : E_S),
      ⟪mixedHiddenParam E z.1 (σStar z) z.2 δz, v⟫ =
        fderiv ℝ (fderiv ℝ E_unc) p₀ (δz, 0) (0, v) := fun δz v ↦ by
    let dualSymm : StrongDual ℝ E_S →L[ℝ] E_S :=
      (InnerProductSpace.toDual ℝ E_S).symm.toLinearIsometry.toContinuousLinearMap
    have hev_g : (fun z' : Z ↦ gradHidden E z'.1 (σStar z) z'.2) =ᶠ[𝓝 z]
        fun z' ↦ (dualSymm ∘L projR) (fderiv ℝ E_unc (z', σStar z)) := by
      filter_upwards [htend.eventually (hE_at.eventually (by simp))] with z' hp
      have hp' : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) E_unc (z', σStar z) := hp
      have hd : DifferentiableAt ℝ E_unc (z', σStar z) :=
        hp'.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
      have hc : HasFDerivAt (fun s : E_S ↦ E z'.1 s z'.2) (projR (fderiv ℝ E_unc (z', σStar z)))
          (σStar z) :=
        HasFDerivAt.comp (g := E_unc) (f := fun s : E_S ↦ (z', s)) (σStar z)
          hd.hasFDerivAt (hasFDerivAt_prodMk_right z' (σStar z))
      rw [gradHidden_apply, gradient, hc.fderiv]; rfl
    have hdm : mixedHiddenParam E z.1 (σStar z) z.2 =
        ((dualSymm ∘L projR) ∘L fderiv ℝ (fderiv ℝ E_unc) p₀) ∘L
          ContinuousLinearMap.inl ℝ Z E_S := by
      rw [mixedHiddenParam_def, hev_g.fderiv_eq]
      have hg0 : HasFDerivAt (fun p : Z × E_S ↦ (dualSymm ∘L projR) (fderiv ℝ E_unc p))
          ((dualSymm ∘L projR) ∘L fderiv ℝ (fderiv ℝ E_unc) p₀) p₀ :=
        ((dualSymm ∘L projR).hasFDerivAt (x := fderiv ℝ E_unc p₀)).comp p₀ hd_fE.hasFDerivAt
      exact (HasFDerivAt.comp (g := fun p : Z × E_S ↦ (dualSymm ∘L projR) (fderiv ℝ E_unc p))
        (f := fun z' : Z ↦ (z', σStar z)) z hg0 (hasFDerivAt_prodMk_left z (σStar z))).fderiv
    rw [hdm]; exact InnerProductSpace.toDual_symm_apply
  rw [hfd2, hzz]
  have hsplit : ((ContinuousLinearMap.id ℝ Z).prod (fderiv ℝ σStar z)) δz₁ =
      (δz₁, (0 : E_S)) + ((0 : Z), fderiv ℝ σStar z δz₁) := by ext <;> simp
  change fderiv ℝ (fderiv ℝ E_unc) p₀
      (((ContinuousLinearMap.id ℝ Z).prod (fderiv ℝ σStar z)) δz₁) (δz₂, 0) = _
  rw [hsplit, map_add, add_apply,
    hE2.isSymmSndFDerivAt (by norm_num) ((0 : Z), fderiv ℝ σStar z δz₁) (δz₂, (0 : E_S)),
    ← hmix δz₂ (fderiv ℝ σStar z δz₁), h.fderiv_minimizer hz]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right]
  rw [real_inner_comm, (h.symm_and_posDef_hessianHidden_inverse hz).1]; ring

end IsRegularHiddenRelaxation

/-- Hidden-coordinate reparameterization invariance of `schurBilin` at a critical point. -/
theorem schurComplement_reparam_invariant {E_Z E_S E_S' : Type*}
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    [NormedAddCommGroup E_S'] [InnerProductSpace ℝ E_S'] [FiniteDimensional ℝ E_S']
    {E_loc : E_Z × E_S → ℝ} {ψ : E_S' → E_S} {z₀ : E_Z} {τ₀ : E_S'} {σ₀ : E_S}
    (hψ₀ : ψ τ₀ = σ₀) (hE : ContDiffAt ℝ 2 E_loc (z₀, σ₀)) (hψ : ContDiffAt ℝ 2 ψ τ₀)
    (hInvψ : (fderiv ℝ ψ τ₀).IsInvertible)
    (hStat : fderiv ℝ (fun σ ↦ E_loc (z₀, σ)) σ₀ = 0)
    (hPos : ∀ v : E_S, v ≠ 0 → 0 < ⟪v, hessianOperator (fun σ ↦ E_loc (z₀, σ)) σ₀ v⟫)
    (δz₁ δz₂ : E_Z) :
    schurBilin (fun p : E_Z × E_S' ↦ E_loc (p.1, ψ p.2)) z₀ τ₀ δz₁ δz₂ =
      schurBilin E_loc z₀ σ₀ δz₁ δz₂ := by
  let E_τ : E_Z × E_S' → ℝ := fun p ↦ E_loc (p.1, ψ p.2)
  have hzz : fderiv ℝ (fderiv ℝ (fun z' ↦ E_τ (z', τ₀))) z₀ =
      fderiv ℝ (fderiv ℝ (fun z' ↦ E_loc (z', σ₀))) z₀ := by simp only [E_τ, hψ₀]
  have hgrad_rel : ∀ z : E_Z, ∀ τ : E_S',
      DifferentiableAt ℝ (fun σ ↦ E_loc (z, σ)) (ψ τ) → DifferentiableAt ℝ ψ τ →
      ∇ (fun τ' ↦ E_τ (z, τ')) τ =
        (fderiv ℝ ψ τ).adjoint (∇ (fun σ ↦ E_loc (z, σ)) (ψ τ)) := fun z τ hdE hdψ ↦ by
    apply ext_inner_right ℝ; intro w
    have hc : HasFDerivAt (fun τ' ↦ E_τ (z, τ'))
        (fderiv ℝ (fun σ ↦ E_loc (z, σ)) (ψ τ) ∘L fderiv ℝ ψ τ) τ :=
      hdE.hasFDerivAt.comp τ hdψ.hasFDerivAt
    rw [inner_gradient_left, hc.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  let A : E_S' →L[ℝ] E_S := fderiv ℝ ψ τ₀
  have hdψ₀ : DifferentiableAt ℝ ψ τ₀ := hψ.differentiableAt (by norm_num)
  have hmix_rel : fderiv ℝ (fun z' ↦ ∇ (fun τ' ↦ E_τ (z', τ')) τ₀) z₀ =
      A.adjoint ∘L fderiv ℝ (fun z' ↦ ∇ (fun σ ↦ E_loc (z', σ)) σ₀) z₀ := by
    have htend : Tendsto (fun z' : E_Z ↦ (z', σ₀)) (𝓝 z₀) (𝓝 (z₀, σ₀)) :=
      continuousAt_id.prodMk continuousAt_const
    have hev : (fun z' ↦ ∇ (fun τ' ↦ E_τ (z', τ')) τ₀) =ᶠ[𝓝 z₀]
        fun z' ↦ A.adjoint (∇ (fun σ ↦ E_loc (z', σ)) σ₀) := by
      filter_upwards [htend.eventually (hE.eventually (by norm_num))] with z' hp
      simpa [A, hψ₀] using hgrad_rel z' τ₀ (by
        rw [hψ₀]; exact (ContDiffAt.differentiableAt hp (by norm_num)).comp σ₀
          (hasFDerivAt_prodMk_right z' σ₀).differentiableAt) hdψ₀
    rw [hev.fderiv_eq]
    have hd_g := ((contDiffAt_gradient_uncurry (r := 1) hE).comp z₀
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
    have hc : HasFDerivAt (fun z' ↦ A.adjoint (∇ (fun σ ↦ E_loc (z', σ)) σ₀))
        (A.adjoint ∘L fderiv ℝ (fun z' ↦ ∇ (fun σ ↦ E_loc (z', σ)) σ₀) z₀) z₀ :=
      (A.adjoint.hasFDerivAt (x := ∇ (fun σ ↦ E_loc (z₀, σ)) σ₀)).comp z₀
        hd_g.hasFDerivAt
    exact hc.fderiv
  let H_σ : E_S →L[ℝ] E_S := hessianOperator (fun σ ↦ E_loc (z₀, σ)) σ₀
  have hHess_rel : hessianOperator (fun τ' ↦ E_τ (z₀, τ')) τ₀ = A.adjoint ∘L H_σ ∘L A := by
    have htend : Tendsto (fun τ : E_S' ↦ (z₀, ψ τ)) (𝓝 τ₀) (𝓝 (z₀, σ₀)) := by
      rw [← hψ₀]; exact continuousAt_const.prodMk hdψ₀.continuousAt
    have hev : (fun τ ↦ ∇ (fun τ' ↦ E_τ (z₀, τ')) τ) =ᶠ[𝓝 τ₀]
        fun τ ↦ (fderiv ℝ ψ τ).adjoint (∇ (fun σ ↦ E_loc (z₀, σ)) (ψ τ)) := by
      filter_upwards [htend.eventually (hE.eventually (by norm_num)),
        hψ.eventually (by norm_num)] with τ hpE hpψ
      exact hgrad_rel z₀ τ ((ContDiffAt.differentiableAt hpE (by norm_num)).comp (ψ τ)
        (hasFDerivAt_prodMk_right z₀ (ψ τ)).differentiableAt)
        (ContDiffAt.differentiableAt hpψ (by norm_num))
    rw [← fderiv_gradient, hev.fderiv_eq]
    let adjCLM : (E_S' →L[ℝ] E_S) →L[ℝ] (E_S →L[ℝ] E_S') :=
      (ContinuousLinearMap.adjoint :
        (E_S' →L[ℝ] E_S) ≃ₗᵢ⋆[ℝ] (E_S →L[ℝ] E_S')).toLinearIsometry.toContinuousLinearMap
    have hd1 : DifferentiableAt ℝ (fun τ ↦ (fderiv ℝ ψ τ).adjoint) τ₀ :=
      adjCLM.differentiableAt.comp τ₀
        ((hψ.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero)
    have hE_u : ContDiffAt ℝ 2 (fun p : Unit × E_S ↦ E_loc (z₀, p.2)) ((), σ₀) :=
      hE.comp ((), σ₀) (contDiffAt_const.prodMk contDiffAt_snd)
    have hd_gσ : DifferentiableAt ℝ (∇ (fun σ ↦ E_loc (z₀, σ))) σ₀ :=
      ((contDiffAt_gradient_uncurry (r := 1) hE_u).comp σ₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
    have hd_gψ : HasFDerivAt (∇ (fun σ ↦ E_loc (z₀, σ))) H_σ (ψ τ₀) := by
      dsimp only [H_σ]; rw [hψ₀, ← fderiv_gradient]; exact hd_gσ.hasFDerivAt
    have hd2 : HasFDerivAt (fun τ ↦ ∇ (fun σ ↦ E_loc (z₀, σ)) (ψ τ)) (H_σ ∘L A) τ₀ :=
      hd_gψ.comp τ₀ hdψ₀.hasFDerivAt
    have hclm := hd1.hasFDerivAt.clm_apply hd2
    rw [show ∇ (fun σ ↦ E_loc (z₀, σ)) (ψ τ₀) = 0 by
      rw [hψ₀]; exact gradient_eq_zero_iff.mpr hStat] at hclm
    rw [hclm.fderiv]; ext v; simp [A]
  rcases hInvψ with ⟨eA, heA⟩
  rcases comp_inverse_of_isInvertible (isInvertible_of_posDef hPos) with ⟨hHR, hHL⟩
  let A_inv : E_S →L[ℝ] E_S' := eA.symm.toContinuousLinearMap
  have hAR_app : ∀ x : E_S, A (A_inv x) = x := fun x ↦ by dsimp only [A, A_inv]; rw [← heA]; simp
  have hAL_app : ∀ x : E_S', A_inv (A x) = x := fun x ↦ by dsimp only [A, A_inv]; rw [← heA]; simp
  have hHR_app : ∀ x : E_S, H_σ (H_σ.inverse x) = x :=
    fun x ↦ congrArg (fun L : E_S →L[ℝ] E_S ↦ L x) hHR
  have hHL_app : ∀ x : E_S, H_σ.inverse (H_σ x) = x :=
    fun x ↦ congrArg (fun L : E_S →L[ℝ] E_S ↦ L x) hHL
  have hAdjR_app : ∀ x : E_S', A.adjoint (A_inv.adjoint x) = x := fun x ↦ by
    apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hAL_app]
  have hAdjL_app : ∀ x : E_S, A_inv.adjoint (A.adjoint x) = x := fun x ↦ by
    apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hAR_app]
  let G_inv : E_S' →L[ℝ] E_S' := A_inv ∘L H_σ.inverse ∘L A_inv.adjoint
  have hHτ_inv : (A.adjoint ∘L H_σ ∘L A).inverse = G_inv := by
    apply ContinuousLinearMap.inverse_eq
    · ext x; simp [G_inv, hAR_app, hHR_app, hAdjR_app]
    · ext x; simp [G_inv, hAdjL_app, hHL_app, hAL_app]
  unfold schurBilin
  change fderiv ℝ (fderiv ℝ (fun z' ↦ E_τ (z', τ₀))) z₀ δz₁ δz₂ -
      ⟪(fderiv ℝ (fun z' ↦ ∇ (fun τ' ↦ E_τ (z', τ')) τ₀) z₀) δz₁,
        (hessianOperator (fun τ' ↦ E_τ (z₀, τ')) τ₀).inverse
          ((fderiv ℝ (fun z' ↦ ∇ (fun τ' ↦ E_τ (z', τ')) τ₀) z₀) δz₂)⟫ = _
  rw [hzz, hmix_rel, hHess_rel, hHτ_inv]; congr 1
  simp only [G_inv, ContinuousLinearMap.comp_apply, hAdjL_app]
  rw [ContinuousLinearMap.adjoint_inner_left, hAR_app]

/-! ### 2. Affine interventions, Gram interaction curvature, and non-smooth concavity -/

/-- Vertical perturbation operator $G(y, \sigma) : (\mathrm{Fin}\,m \to \mathbb{R}) \to_L E_S$
sending $a \mapsto \sum_i a_i D_\sigma \Delta_i(y, \sigma)$. -/
noncomputable def affinePerturbationMap {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (Δ : Fin m → E_Y → E_S → ℝ) (y : E_Y) (σ : E_S) : (Fin m → ℝ) →L[ℝ] E_S :=
  ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (∇ (Δ i y) σ)

/-- Coordinate expansion of `affinePerturbationMap`. -/
@[simp]
theorem affinePerturbationMap_apply {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (Δ : Fin m → E_Y → E_S → ℝ) (y : E_Y) (σ : E_S) (a : Fin m → ℝ) :
    affinePerturbationMap Δ y σ a = ∑ i : Fin m, a i • ∇ (Δ i y) σ := by
  simp [affinePerturbationMap]

/-- Evaluation of `affinePerturbationMap` on a coordinate basis vector $e_i$. -/
theorem affinePerturbationMap_single {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (Δ : Fin m → E_Y → E_S → ℝ) (y : E_Y) (σ : E_S) (i : Fin m) :
    affinePerturbationMap Δ y σ (Pi.single i 1) = ∇ (Δ i y) σ := by
  rw [affinePerturbationMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Negative-semidefinite Hilbert adjoint Gram operator $-G^* H^{-1} G$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$. -/
noncomputable def affineGramOp {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (Δ : Fin m → E_Y → E_S → ℝ) (H : E_S →L[ℝ] E_S) (y : E_Y) (σ : E_S) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let G_e : EuclideanSpace ℝ (Fin m) →L[ℝ] E_S :=
    affinePerturbationMap Δ y σ ∘L (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap;
  (-G_e.adjoint) ∘L H.inverse ∘L G_e

namespace IsRegularHiddenRelaxation

variable {E_Y E_S : Type*} {m : ℕ}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {Y_set : Set E_Y} {S_set : Set E_S} {U : Set (Fin m → ℝ)} {r : ℕ}
  {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}

private theorem mixedHiddenParam_u_affine (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ i : Fin m, u i * Δ i y σ)
    {y : E_Y} (hy : y ∈ Y_set) {σ : E_S} (hσ : σ ∈ S_set) {u : Fin m → ℝ} (hu : u ∈ U)
    (a : Fin m → ℝ) :
    mixedHiddenParam E y σ u (0, a) = affinePerturbationMap Δ y σ a := by
  have h0U : (0 : Fin m → ℝ) ∈ U :=
    h.closedUnitCube_subset_U (by simp [mem_closedUnitCube_iff])
  have hejU : ∀ j : Fin m, Pi.single j (1 : ℝ) ∈ U := fun j ↦
    h.closedUnitCube_subset_U (by
      rw [mem_closedUnitCube_iff]; intro k; by_cases hkj : k = j <;> simp [hkj])
  have hE₀_eq : ∀ s ∈ S_set, E₀ y s = E y s 0 :=
    fun s hs ↦ by simpa using (hAff y hy s hs 0 h0U).symm
  have hΔ_eq : ∀ j : Fin m, ∀ s ∈ S_set, Δ j y s = E y s (Pi.single j 1) - E y s 0 :=
    fun j s hs ↦ by
      have h1 := hAff y hy s hs (Pi.single j 1) (hejU j)
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j)))] at h1
      simp only [Pi.single_eq_same, one_mul, hE₀_eq s hs] at h1; linarith
  have hd_sl : ∀ v ∈ U, DifferentiableAt ℝ (fun s ↦ E y s v) σ := fun v hv ↦
    ((h.contDiffOn_E.contDiffAt
      ((h.isOpen_param.prod h.isOpen_S).mem_nhds ⟨⟨hy, hv⟩, hσ⟩)).differentiableAt
        (by exact_mod_cast Nat.succ_ne_zero r)).comp σ
          (hasFDerivAt_prodMk_right (y, v) σ).differentiableAt
  have hdE₀ : DifferentiableAt ℝ (E₀ y) σ :=
    (hd_sl 0 h0U).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hσ) hE₀_eq)
  have hdΔ : ∀ j : Fin m, DifferentiableAt ℝ (Δ j y) σ := fun j ↦
    ((hd_sl (Pi.single j 1) (hejU j)).sub (hd_sl 0 h0U)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hσ) (hΔ_eq j))
  have hfd_finset : ∀ (u' : Fin m → ℝ) (S : Finset (Fin m)),
      HasFDerivAt (fun s ↦ ∑ i ∈ S, u' i * Δ i y s)
        (∑ i ∈ S, u' i • fderiv ℝ (Δ i y) σ) σ := fun u' S ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) σ
    | cons j S' hj ih =>
      simp only [Finset.sum_cons]
      exact (((hdΔ j).hasFDerivAt.const_mul (u' j)).add ih)
  have hev_g : (fun u' : Fin m → ℝ ↦ gradHidden E y σ u') =ᶠ[𝓝 u]
      fun u' ↦ ∇ (E₀ y) σ + affinePerturbationMap Δ y σ u' := by
    filter_upwards [h.isOpen_U.mem_nhds hu] with u' hu'
    have hev_s : (fun s ↦ E y s u') =ᶠ[𝓝 σ] fun s ↦ E₀ y s + ∑ i : Fin m, u' i * Δ i y s :=
      Filter.eventuallyEq_of_mem (h.isOpen_S.mem_nhds hσ) fun s hs ↦ hAff y hy s hs u' hu'
    have hfd_tot : HasFDerivAt (fun s ↦ E₀ y s + ∑ i : Fin m, u' i * Δ i y s)
        (fderiv ℝ (E₀ y) σ + ∑ i : Fin m, u' i • fderiv ℝ (Δ i y) σ) σ :=
      hdE₀.hasFDerivAt.add (hfd_finset u' Finset.univ)
    apply ext_inner_right ℝ; intro w
    rw [gradHidden_apply, inner_gradient_left, hev_s.fderiv_eq, hfd_tot.fderiv, add_apply,
      sum_apply, inner_add_left, inner_gradient_left, affinePerturbationMap_apply, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  have hd_z : DifferentiableAt ℝ (fun z : E_Y × (Fin m → ℝ) ↦ gradHidden E z.1 σ z.2) (y, u) := by
    have h2 := h.two_le_r
    have hd_comp : DifferentiableAt ℝ
        ((fun p : (E_Y × (Fin m → ℝ)) × E_S ↦
          ∇ (fun σ' ↦ E p.1.1 σ' p.1.2) p.2) ∘ (fun z : E_Y × (Fin m → ℝ) ↦ (z, σ)))
        (y, u) :=
      ((contDiffAt_gradient_uncurry (h.contDiffOn_E.contDiffAt
        ((h.isOpen_param.prod h.isOpen_S).mem_nhds ⟨⟨hy, hu⟩, hσ⟩))).comp (y, u)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))
    simpa only [Function.comp_def, gradHidden_apply] using hd_comp
  have hcomp : HasFDerivAt (fun u' : Fin m → ℝ ↦ gradHidden E y σ u')
      (mixedHiddenParam E y σ u ∘L ContinuousLinearMap.inr ℝ E_Y (Fin m → ℝ)) u := by
    rw [mixedHiddenParam_def]
    exact hd_z.hasFDerivAt.comp u (hasFDerivAt_prodMk_right y u)
  have hlin := (((affinePerturbationMap Δ y σ).hasFDerivAt (x := u)).const_add
    (∇ (E₀ y) σ)).fderiv
  have heq : mixedHiddenParam E y σ u ∘L ContinuousLinearMap.inr ℝ E_Y (Fin m → ℝ) =
      affinePerturbationMap Δ y σ := by rw [← hcomp.fderiv, hev_g.fderiv_eq, hlin]
  exact congrArg (fun L : (Fin m → ℝ) →L[ℝ] E_S ↦ L a) heq

/-- Under affine interventions, $D^2_{uu} \bar{E}(y, u)[a, b] = -\langle Ga, H(y, u)^{-1} Gb
\rangle$. -/
theorem fderiv2_reducedEnergy_u_affine (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ i : Fin m, u i * Δ i y σ)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (a b : Fin m → ℝ) :
    fderiv ℝ (fderiv ℝ (fun u' ↦ reducedEnergy E σStar (y, u'))) u a b =
      -⟪affinePerturbationMap Δ y (σStar (y, u)) a,
          (hessianHidden E y (σStar (y, u)) u).inverse
            (affinePerturbationMap Δ y (σStar (y, u)) b)⟫ := by
  have hz : (y, u) ∈ Y_set ×ˢ U := ⟨hy, hu⟩
  have hS_pt : σStar (y, u) ∈ S_set := h.mapsTo_σStar hz
  let inrY := ContinuousLinearMap.inr ℝ E_Y (Fin m → ℝ)
  let projR := (ContinuousLinearMap.compL ℝ (Fin m → ℝ) (E_Y × (Fin m → ℝ)) ℝ).flip inrY
  have hslice2 : ∀ {F : E_Y × (Fin m → ℝ) → ℝ}, ContDiffAt ℝ 2 F (y, u) →
      fderiv ℝ (fderiv ℝ (fun u' ↦ F (y, u'))) u a b =
        fderiv ℝ (fderiv ℝ F) (y, u) (0, a) (0, b) := fun {F} hAt ↦ by
    have htend : Tendsto (fun u' : Fin m → ℝ ↦ (y, u')) (𝓝 u) (𝓝 (y, u)) :=
      continuousAt_const.prodMk continuousAt_id
    have hev1 : fderiv ℝ (fun u' ↦ F (y, u')) =ᶠ[𝓝 u] fun u' ↦ projR (fderiv ℝ F (y, u')) := by
      filter_upwards [htend.eventually (hAt.eventually (by norm_num))] with u' hp
      have hc : HasFDerivAt (fun v ↦ F (y, v)) (projR (fderiv ℝ F (y, u'))) u' :=
        (ContDiffAt.differentiableAt hp (by norm_num)).hasFDerivAt.comp u'
          (hasFDerivAt_prodMk_right y u')
      exact hc.fderiv
    have hd_f := (hAt.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have hc2 : HasFDerivAt (fun u' ↦ projR (fderiv ℝ F (y, u')))
        ((projR ∘L fderiv ℝ (fderiv ℝ F) (y, u)) ∘L inrY) u :=
      ((projR.hasFDerivAt (x := fderiv ℝ F (y, u))).comp (y, u) hd_f.hasFDerivAt).comp u
        (hasFDerivAt_prodMk_right y u)
    rw [hev1.fderiv_eq, hc2.fderiv]; rfl
  have hR2 : ContDiffAt ℝ 2 (reducedEnergy E σStar) (y, u) :=
    (h.contDiffOn_reducedEnergy.of_le (by exact_mod_cast h.two_le_r)).contDiffAt
      (h.isOpen_param.mem_nhds hz)
  have hF2 : ContDiffAt ℝ 2 (fun z' : E_Y × (Fin m → ℝ) ↦ E z'.1 (σStar (y, u)) z'.2) (y, u) :=
    ((h.contDiffAt_E_at_minimizer hz).comp (y, u) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (by exact_mod_cast (by linarith [h.two_le_r] : (2 : ℕ) ≤ r + 1))
  have hEuu : fderiv ℝ (fderiv ℝ (fun u' ↦ E y (σStar (y, u)) u')) u = 0 := by
    let g_lin : (Fin m → ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (Δ i y (σStar (y, u)))
    have hev1 : fderiv ℝ (fun u' ↦ E y (σStar (y, u)) u') =ᶠ[𝓝 u] fun _ ↦ g_lin := by
      filter_upwards [h.isOpen_U.mem_nhds hu] with u' hu'
      have hev2 : (fun v ↦ E y (σStar (y, u)) v) =ᶠ[𝓝 u']
          fun v ↦ E₀ y (σStar (y, u)) + g_lin v := by
        filter_upwards [h.isOpen_U.mem_nhds hu'] with v hv
        simpa [g_lin, smul_eq_mul] using hAff y hy (σStar (y, u)) hS_pt v hv
      rw [hev2.fderiv_eq, ((g_lin.hasFDerivAt (x := u')).const_add (E₀ y (σStar (y, u)))).fderiv]
    rw [hev1.fderiv_eq, fderiv_const_apply]
  rw [hslice2 hR2, h.fderiv2_reducedEnergy_eq_schur hz (0, a) (0, b), ← hslice2 hF2, hEuu]
  simp [h.mixedHiddenParam_u_affine hAff hy hS_pt hu]

/-- Adjoint Gram operator identity $\langle a, (-G^* H^{-1} G) b \rangle = D^2_{uu} \bar{E}[a,
b]$. -/
theorem inner_affineGramOp_eq_fderiv2 (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ i : Fin m, u i * Δ i y σ)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U)
    (a b : EuclideanSpace ℝ (Fin m)) :
    ⟪a, affineGramOp Δ (hessianHidden E y (σStar (y, u)) u) y (σStar (y, u)) b⟫ =
      fderiv ℝ (fderiv ℝ (fun u' ↦ reducedEnergy E σStar (y, u'))) u a.ofLp b.ofLp := by
  rw [h.fderiv2_reducedEnergy_u_affine hAff hy hu]
  unfold affineGramOp
  simp only [ContinuousLinearMap.comp_apply, neg_apply, inner_neg_right]
  rw [ContinuousLinearMap.adjoint_inner_right]; rfl

/-- Negative-semidefinite interaction curvature $D^2_{uu} \bar{E}(y, u)[a, a] \le 0$. -/
theorem interaction_curvature_nonpos (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ i : Fin m, u i * Δ i y σ)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (a : Fin m → ℝ) :
    fderiv ℝ (fderiv ℝ (fun u' ↦ reducedEnergy E σStar (y, u'))) u a a ≤ 0 := by
  rw [h.fderiv2_reducedEnergy_u_affine hAff hy hu a a, neg_nonpos]
  set v := affinePerturbationMap Δ y (σStar (y, u)) a
  by_cases hv : v = 0
  · simp [hv]
  · exact ((h.symm_and_posDef_hessianHidden_inverse (z := (y, u)) ⟨hy, hu⟩).2 v hv).le

/-- Componentwise mixed curvature $\partial^2_{u_i u_j} \bar{E}(y, u) = -\langle D_\sigma \Delta_i,
H(y, u)^{-1} D_\sigma \Delta_j \rangle$. -/
theorem coordDeriv2_reducedEnergy_affine (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ i : Fin m, u i * Δ i y σ)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i j : Fin m) :
    coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ reducedEnergy E σStar (y, u'))) u =
      -⟪∇ (Δ i y) (σStar (y, u)),
          (hessianHidden E y (σStar (y, u)) u).inverse
            (∇ (Δ j y) (σStar (y, u)))⟫ := by
  let f_y : (Fin m → ℝ) → ℝ := fun u' ↦ reducedEnergy E σStar (y, u')
  have hf2 : ContDiffAt ℝ 2 f_y u :=
    ((h.contDiffOn_reducedEnergy.of_le (by exact_mod_cast h.two_le_r)).contDiffAt
      (h.isOpen_param.mem_nhds ⟨hy, hu⟩)).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hd_f := (hf2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
  let ev_i := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin m → ℝ)
  have hc : HasFDerivAt (coordDeriv ℝ i f_y) (ev_i ∘L fderiv ℝ (fderiv ℝ f_y) u) u :=
    (ev_i.hasFDerivAt (x := fderiv ℝ f_y u)).comp u hd_f.hasFDerivAt
  have hcd2 : coordDeriv ℝ j (coordDeriv ℝ i f_y) u =
      fderiv ℝ (fderiv ℝ f_y) u (Pi.single j 1) (Pi.single i 1) := by
    rw [coordDeriv_apply, hc.fderiv]; rfl
  rw [hcd2, hf2.isSymmSndFDerivAt (by norm_num),
    h.fderiv2_reducedEnergy_u_affine hAff hy hu (Pi.single i 1) (Pi.single j 1),
    affinePerturbationMap_single, affinePerturbationMap_single]

/-- Pointwise vanishing of $\partial^2_{u_i u_j} \bar{E}(y, u)$ iff $D_\sigma \Delta_i$ and
$D_\sigma \Delta_j$ are $H(y, u)^{-1}$-orthogonal. -/
theorem coordDeriv2_reducedEnergy_eq_zero_iff
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ i : Fin m, u i * Δ i y σ)
    {y : E_Y} (hy : y ∈ Y_set) {u : Fin m → ℝ} (hu : u ∈ U) (i j : Fin m) :
    coordDeriv ℝ j (coordDeriv ℝ i (fun u' ↦ reducedEnergy E σStar (y, u'))) u = 0 ↔
      ⟪∇ (Δ i y) (σStar (y, u)),
        (hessianHidden E y (σStar (y, u)) u).inverse
          (∇ (Δ j y) (σStar (y, u)))⟫ = 0 := by
  rw [h.coordDeriv2_reducedEnergy_affine hAff hy hu i j, neg_eq_zero]

end IsRegularHiddenRelaxation

/-- Non-smooth concavity of $\inf_{\sigma \in S_{\mathrm{set}}} (E_0(\sigma) + \sum_i u_i
\Delta_i(\sigma))$ over any convex intervention domain $U$. -/
theorem concaveOn_sInf_affine {S : Type*} {m : ℕ} {S_set : Set S} (hS : S_set.Nonempty)
    {U : Set (Fin m → ℝ)} (hU : Convex ℝ U) (E₀ : S → ℝ) (Δ : Fin m → S → ℝ)
    (hBdd : ∀ u ∈ U, BddBelow ((fun σ ↦ E₀ σ + ∑ i : Fin m, u i * Δ i σ) '' S_set)) :
    ConcaveOn ℝ U (fun u ↦ sInf ((fun σ ↦ E₀ σ + ∑ i : Fin m, u i * Δ i σ) '' S_set)) := by
  refine ⟨hU, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ le_csInf (hS.image _) ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have h1 := csInf_le (hBdd u₁ hu₁) ⟨σ, hσ, rfl⟩
  have h2 := csInf_le (hBdd u₂ hu₂) ⟨σ, hσ, rfl⟩
  calc
    a • sInf ((fun s ↦ E₀ s + ∑ i : Fin m, u₁ i * Δ i s) '' S_set) +
        b • sInf ((fun s ↦ E₀ s + ∑ i : Fin m, u₂ i * Δ i s) '' S_set)
      ≤ a * (E₀ σ + ∑ i : Fin m, u₁ i * Δ i σ) + b * (E₀ σ + ∑ i : Fin m, u₂ i * Δ i σ) := by
          simp only [smul_eq_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * E₀ σ + ∑ i : Fin m, (a * (u₁ i * Δ i σ) + b * (u₂ i * Δ i σ)) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ = E₀ σ + ∑ i : Fin m, (a • u₁ + b • u₂) i * Δ i σ := by
          rw [hab, one_mul]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Non-uniqueness of the $(H, G)$ factorization in the Gram interaction law: for any positive
scalar $c \ne 1$, $(c^2 H, c G)$ induces the identical Gram bilinear form while $c^2 H \ne H$. -/
theorem gram_factorization_nonunique {E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S] [Nontrivial E_S]
    {H : E_S →L[ℝ] E_S} (hPos : ∀ v : E_S, v ≠ 0 → 0 < ⟪v, H v⟫)
    (G : (Fin m → ℝ) →L[ℝ] E_S) {c : ℝ} (hc_pos : 0 < c) (hc_ne : c ≠ 1) :
    ((c ^ 2) • H ≠ H) ∧
      ∀ a b : Fin m → ℝ,
        -⟪(c • G) a, ((c ^ 2) • H).inverse ((c • G) b)⟫ = -⟪G a, H.inverse (G b)⟫ := by
  rcases comp_inverse_of_isInvertible (isInvertible_of_posDef hPos) with ⟨hHR, hHL⟩
  have hHR_app : ∀ x : E_S, H (H.inverse x) = x :=
    fun x ↦ congrArg (fun L : E_S →L[ℝ] E_S ↦ L x) hHR
  have hHL_app : ∀ x : E_S, H.inverse (H x) = x :=
    fun x ↦ congrArg (fun L : E_S →L[ℝ] E_S ↦ L x) hHL
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
  have hinv_scale : ((c ^ 2) • H).inverse = (c ^ 2)⁻¹ • H.inverse := by
    apply ContinuousLinearMap.inverse_eq
    · ext x; simp [smul_smul, inv_mul_cancel₀ hc2, hHR_app]
    · ext x; simp [smul_smul, mul_inv_cancel₀ hc2, hHL_app]
  refine ⟨fun heq ↦ ?_, fun a b ↦ ?_⟩
  · rcases exists_ne (0 : E_S) with ⟨v, hv⟩
    have hlt := hPos v hv
    have hv_eq : ((c ^ 2) • H) v = H v := congrArg (fun L : E_S →L[ℝ] E_S ↦ L v) heq
    have h_in : (c ^ 2) * ⟪v, H v⟫ = 1 * ⟪v, H v⟫ := by
      calc (c ^ 2) * ⟪v, H v⟫ = ⟪v, ((c ^ 2) • H) v⟫ := by rw [smul_apply, real_inner_smul_right]
        _ = 1 * ⟪v, H v⟫ := by rw [hv_eq, one_mul]
    rcases sq_eq_one_iff.mp (mul_right_cancel₀ hlt.ne' h_in) with rfl | rfl
    · exact hc_ne rfl
    · linarith
  · rw [hinv_scale, smul_apply, smul_apply, smul_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    congr 1; field_simp [hc_pos.ne']

end Papers.arxiv_2607_07206
