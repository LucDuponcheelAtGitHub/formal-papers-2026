module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08746.WeightSite

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Universal Kronecker Core and Self-Referential Bias for Weight-Based Implicit Models

This module formalizes the Schur-complement inversion of the lifted weight-based state Jacobian,
the universal Kronecker-core factorization of the Global-State Empirical Neural Tangent Kernel, the
repaired $(1, 3)$ block propagator formula (with a concrete $2 \times 2$ counterexample to the
literal $D_h \mathcal{F}$ term in Appendix Equation `(14)`), and the self-referential bias
adjoint-alignment law of `arXiv:2605.08746v2` under standard Lean axioms.

Building on `Papers.arxiv_2605_08746.WeightSite`, we establish:

1. **Schur complement, repaired $(1, 3)$ block inverse, and universal Kronecker core**:
   identification of $D_h \mathcal{F}$ with `liftedSchurComplement` ($C$), block invertibility of
   $D_{h_{\mathrm{aug}}} \mathcal{F}_{\mathrm{aug}}$, the exact $(1, 3)$ block propagator
   `corePropagator`, the factorization
   $\mathrm{NTK}_S = \mathcal{P}_{\mathrm{core}} (V V^\top \otimes I_n)
   \mathcal{P}_{\mathrm{core}}^*$, projection from $\mathrm{NTK}_{S_{\mathrm{aug}}}$, the rank
   bound $\mathrm{rank}(\mathrm{NTK}_S) \le n \cdot \mathrm{rank}(V)$, and the Banach Implicit
   Function Theorem weight-site solver `implicitWeightSiteMap`.
2. **Counterexample to the literal $D_h \mathcal{F}$ term in Appendix Equation `(14)`**:
   a non-degenerate $2 \times 2$ weight-based system (`counterexample_eqn_newp_fin_two`) satisfying
   every standing regularity, equilibrium, and invertibility hypothesis on which the true $(1, 3)$
   block inverse `corePropagator` has leading term $-D_Q \mathcal{G}_h$ rather than
   $D_h \mathcal{F}$.
3. **Self-referential bias via adjoint alignment**: the quadratic-form identity
   $\langle \mathrm{NTK}_S\,\mathrm{err}(h), \mathrm{err}(h) \rangle =
   \|V^\top \mathrm{adj}(h)\|_F^2 = \|(V^\top \otimes I_n)\,\mathrm{adj}(h)\|_2^2$ and the
   weight-site kernel filter
   $\mathrm{NTK}_S\,\mathrm{err}(h) = 0 \iff V^\top \mathrm{adj}(h) = 0$.

## Main declarations

- `Papers.arxiv_2605_08746.weightSiteBlockJacobian`,
  `Papers.arxiv_2605_08746.liftedSchurComplement`,
  `Papers.arxiv_2605_08746.corePropagator`,
  `Papers.arxiv_2605_08746.stateJacobian_eq_liftedSchurComplement`,
  `Papers.arxiv_2605_08746.corePropagator_eq`: Schur complement identity $D_h \mathcal{F} = C$
  and repaired $(1, 3)$ block inverse formula.
- `Papers.arxiv_2605_08746.globalNTK_eq_corePropagator_kroneckerCore`,
  `Papers.arxiv_2605_08746.globalNTK_eq_projected_augmentedConstraint`,
  `Papers.arxiv_2605_08746.finrank_range_globalNTK_le`,
  `Papers.arxiv_2605_08746.implicitWeightSiteMap`,
  `Papers.arxiv_2605_08746.globalNTK_reducedWeightConstraint_eq`: universal Kronecker-core
  theorem and rank bottleneck.
- `Papers.arxiv_2605_08746.counterexample_eqn_newp_fin_two`: concrete $2 \times 2$ witness
  separating the true $(1, 3)$ block inverse from the literal $D_h \mathcal{F}$ term in Appendix
  Equation `(14)`.
- `Papers.arxiv_2605_08746.coreAdjointState`,
  `Papers.arxiv_2605_08746.inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint`,
  `Papers.arxiv_2605_08746.inner_ntk_eq_frobenius_norm_sq_kronecker`,
  `Papers.arxiv_2605_08746.inner_globalNTK_globalError_eq_frobenius_norm_sq_weightSite_adjoint`,
  `Papers.arxiv_2605_08746.ntk_apply_eq_zero_iff_transpose_mul_coreAdjointState_eq_zero`:
  self-referential bias via adjoint alignment.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`), Section 4,
Section 4.2, and Appendix A.3.2:
- `\label{thm:core}` and `\label{proof:core}` (`main_arxiv.tex:343-399`, `983-1136`):
  `stateJacobian_augmentedConstraint_eq_blockOp`, `stateJacobian_eq_liftedSchurComplement`,
  `isInvertible_stateJacobian_augmentedConstraint`, `corePropagator_eq`,
  `propagator_comp_paramJacobian_eq_corePropagator_comp_weightAction`,
  `projected_globalNTK_augmentedConstraint`, `globalNTK_eq_corePropagator_kroneckerCore`,
  `globalNTK_eq_projected_augmentedConstraint`, `finrank_range_globalNTK_le`,
  `implicitWeightSiteMap`, `globalNTK_reducedWeightConstraint_eq`.
- `\label{eqn:newp}` (`main_arxiv.tex:1116-1128`): `corePropagator_eq`,
  `counterexample_eqn_newp_fin_two`.
- `\label{corr:adjointalign}` (`main_arxiv.tex:474-495`): `coreAdjointState`,
  `inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint`, `inner_ntk_eq_frobenius_norm_sq_kronecker`,
  `inner_globalNTK_globalError_eq_frobenius_norm_sq_weightSite_adjoint`,
  `ntk_apply_eq_zero_iff_transpose_mul_coreAdjointState_eq_zero`,
  `globalNTK_globalError_eq_zero_iff`.

## Formalization Notes

In Appendix A.3.2, Equation `(14)` (`\label{eqn:newp}`, `main_arxiv.tex:1118-1127`) writes the
leading term inside the $(1, 3)$ block inverse $\mathcal{P}_{\mathrm{aug}, 1, 3}$ as
$D_h \mathcal{F}$ rather than $-D_Q \mathcal{G}_h$. Block inversion of the $3 \times 3$ state
Jacobian (lines `1081-1087`) yields
$\mathcal{P}_{\mathrm{aug}, 1, 3} = \mathcal{P}\bigl(-D_Q \mathcal{G}_h + [D_V \mathcal{G}_h +
D_Q \mathcal{G}_h (W \otimes I_k)][D_V \mathcal{G}_V + D_Q \mathcal{G}_V (W \otimes I_k)]^{-1}
D_Q \mathcal{G}_V\bigr)$ (`corePropagator_eq`), whereas replacing $-D_Q \mathcal{G}_h$ by
$D_h \mathcal{F}$ disagrees on $2 \times 2$ linear systems (`counterexample_eqn_newp_fin_two`).
This affects only the explicit formula in Equation `(14)`; Theorem `\ref{thm:core}` itself holds
verbatim with $\mathcal{P}_{\mathrm{core}} := \mathcal{P}_{\mathrm{aug}, 1, 3}$.
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open Filter InnerProductSpace
open scoped ContDiff Kronecker Matrix RealInnerProductSpace Topology

/-! ### 1. Schur Complement, Repaired Block Inverse, and Universal Kronecker Core -/

section SchurAndCore

variable {S X κ μ ν : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Fintype κ] [Fintype μ] [Fintype ν]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype κ] [Fintype μ] [Fintype ν] in
/-- Uncurried evaluation of a three-block map $G(h, V, Q, x)$ on `AugmentedState S κ μ ν` for a
fixed input $x \in X$. -/
def uncurriedAugMap {T : Type*} (G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T) (x : X)
    (hAug : AugmentedState S κ μ ν) : T :=
  G hAug.fst hAug.snd.fst hAug.snd.snd x

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype κ] [Fintype μ] [Fintype ν] in
@[simp, grind =]
theorem uncurriedAugMap_mkAugmentedState {T : Type*}
    (G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T) (x : X)
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) :
    uncurriedAugMap G x (mkAugmentedState h V Q) = G h V Q x :=
  rfl

/-- Partial Fréchet derivative $D_h G(h, V, Q, x) : S \to_L T$. -/
noncomputable def augPartialState {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T)
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) (x : X) : S →L[ℝ] T :=
  fderiv ℝ (fun h' ↦ G h' V Q x) h

/-- Partial Fréchet derivative $D_V G(h, V, Q, x) : \mathbb{R}^{k \times m} \to_L T$. -/
noncomputable def augPartialSite {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T)
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) (x : X) : Matrix κ μ ℝ →L[ℝ] T :=
  fderiv ℝ (fun V' ↦ G h V' Q x) V

/-- Partial Fréchet derivative $D_Q G(h, V, Q, x) : \mathbb{R}^{k \times n} \to_L T$. -/
noncomputable def augPartialImage {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T)
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) (x : X) : Matrix κ ν ℝ →L[ℝ] T :=
  fderiv ℝ (fun Q' ↦ G h V Q' x) Q

/-- Total Fréchet derivative decomposition of `uncurriedAugMap G x` into its three block partials
$D_h G \circ \mathrm{augFst} + D_V G \circ \mathrm{augSnd} + D_Q G \circ \mathrm{augThd}$. -/
theorem hasFDerivAt_uncurriedAugMap {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T} {h : S} {V : Matrix κ μ ℝ} {Q : Matrix κ ν ℝ}
    {x : X} (hDiff : DifferentiableAt ℝ (uncurriedAugMap G x) (mkAugmentedState h V Q)) :
    HasFDerivAt (uncurriedAugMap G x)
      ((augPartialState G h V Q x).comp augFst + (augPartialSite G h V Q x).comp augSnd +
        (augPartialImage G h V Q x).comp augThd) (mkAugmentedState h V Q) := by
  let hAug₀ := mkAugmentedState h V Q
  have h₁ : HasFDerivAt (fun h' : S ↦ mkAugmentedState h' V Q) augInl₁ h := by
    have hfun : (fun h' : S ↦ mkAugmentedState h' V Q) =
        fun h' ↦ augInl₁ h' + (augInl₂ V + augInl₃ Q) := by
      ext h'; rw [mkAugmentedState_eq_add, add_assoc]
    rw [hfun]; exact augInl₁.hasFDerivAt.add_const _
  have h₂ : HasFDerivAt (fun V' : Matrix κ μ ℝ ↦ mkAugmentedState h V' Q) augInl₂ V := by
    have hfun : (fun V' : Matrix κ μ ℝ ↦ mkAugmentedState h V' Q) =
        fun V' ↦ augInl₂ V' + (augInl₁ h + augInl₃ Q) := by
      ext V'; rw [mkAugmentedState_eq_add]; abel
    rw [hfun]; exact augInl₂.hasFDerivAt.add_const _
  have h₃ : HasFDerivAt (fun Q' : Matrix κ ν ℝ ↦ mkAugmentedState h V Q') augInl₃ Q := by
    have hfun : (fun Q' : Matrix κ ν ℝ ↦ mkAugmentedState h V Q') =
        fun Q' ↦ (augInl₁ h + augInl₂ V) + augInl₃ Q' := by
      ext Q'; exact mkAugmentedState_eq_add h V Q'
    rw [hfun]; exact augInl₃.hasFDerivAt.const_add _
  have hp₁ : (fderiv ℝ (uncurriedAugMap G x) hAug₀).comp augInl₁ = augPartialState G h V Q x :=
    ((hDiff.hasFDerivAt.comp h h₁).fderiv).symm
  have hp₂ : (fderiv ℝ (uncurriedAugMap G x) hAug₀).comp augInl₂ = augPartialSite G h V Q x :=
    ((hDiff.hasFDerivAt.comp V h₂).fderiv).symm
  have hp₃ : (fderiv ℝ (uncurriedAugMap G x) hAug₀).comp augInl₃ = augPartialImage G h V Q x :=
    ((hDiff.hasFDerivAt.comp Q h₃).fderiv).symm
  refine hDiff.hasFDerivAt.congr_fderiv ?_
  calc
    fderiv ℝ (uncurriedAugMap G x) hAug₀
        = (fderiv ℝ (uncurriedAugMap G x) hAug₀).comp
            (augInl₁.comp augFst + augInl₂.comp augSnd + augInl₃.comp augThd) := by
          rw [augInl_comp_augProj_sum, ContinuousLinearMap.comp_id]
    _ = (augPartialState G h V Q x).comp augFst + (augPartialSite G h V Q x).comp augSnd +
          (augPartialImage G h V Q x).comp augThd := by
          simp only [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hp₁, hp₂, hp₃]

/-- Three-argument chain rule through `uncurriedAugMap G x`. -/
private theorem hasFDerivAt_uncurriedAugMap_comp {Y T : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {G : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → T} {f₁ : Y → S} {f₂ : Y → Matrix κ μ ℝ}
    {f₃ : Y → Matrix κ ν ℝ} {df₁ : Y →L[ℝ] S} {df₂ : Y →L[ℝ] Matrix κ μ ℝ}
    {df₃ : Y →L[ℝ] Matrix κ ν ℝ} {y₀ : Y} {x : X}
    (hDiff : DifferentiableAt ℝ (uncurriedAugMap G x)
      (mkAugmentedState (f₁ y₀) (f₂ y₀) (f₃ y₀)))
    (hf₁ : HasFDerivAt f₁ df₁ y₀) (hf₂ : HasFDerivAt f₂ df₂ y₀) (hf₃ : HasFDerivAt f₃ df₃ y₀) :
    HasFDerivAt (fun y ↦ G (f₁ y) (f₂ y) (f₃ y) x)
      ((augPartialState G (f₁ y₀) (f₂ y₀) (f₃ y₀) x).comp df₁ +
        (augPartialSite G (f₁ y₀) (f₂ y₀) (f₃ y₀) x).comp df₂ +
        (augPartialImage G (f₁ y₀) (f₂ y₀) (f₃ y₀) x).comp df₃) y₀ := by
  have hlift : HasFDerivAt (fun y ↦ mkAugmentedState (f₁ y) (f₂ y) (f₃ y))
      (augInl₁.comp df₁ + augInl₂.comp df₂ + augInl₃.comp df₃) y₀ := by
    have hfun : (fun y ↦ mkAugmentedState (f₁ y) (f₂ y) (f₃ y)) =
        fun y ↦ augInl₁ (f₁ y) + augInl₂ (f₂ y) + augInl₃ (f₃ y) := by
      ext y; exact mkAugmentedState_eq_add _ _ _
    rw [hfun]
    exact ((augInl₁.hasFDerivAt.comp y₀ hf₁).add (augInl₂.hasFDerivAt.comp y₀ hf₂)).add
      (augInl₃.hasFDerivAt.comp y₀ hf₃)
  refine ((hasFDerivAt_uncurriedAugMap hDiff).comp y₀ hlift).congr_fderiv ?_
  ext dy
  simp

/-- Weight-site reduced Jacobian $B_V := D_V \mathcal{G}_V + D_Q \mathcal{G}_V (W \otimes I_k)$
evaluated at $(h, V, V W^\top)$. -/
noncomputable def weightSiteBlockJacobian
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (x : X) (W : Matrix ν μ ℝ) :
    Matrix κ μ ℝ →L[ℝ] Matrix κ μ ℝ :=
  augPartialSite G_V h V (V * Wᵀ) x +
    (augPartialImage G_V h V (V * Wᵀ) x).comp (rightMulTransposeCLM W)

/-- Combined weight-site sensitivity $B_h := D_V \mathcal{G}_h + D_Q \mathcal{G}_h (W \otimes I_k)$
of $\mathcal{G}_h$ at $(h, V, V W^\top)$. -/
noncomputable def stateSiteCoupling
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (h : S) (V : Matrix κ μ ℝ) (x : X) (W : Matrix ν μ ℝ) :
    Matrix κ μ ℝ →L[ℝ] S :=
  augPartialSite G_h h V (V * Wᵀ) x +
    (augPartialImage G_h h V (V * Wᵀ) x).comp (rightMulTransposeCLM W)

/-- Schur complement $C := D_h \mathcal{G}_h - [D_V \mathcal{G}_h + D_Q \mathcal{G}_h
(W \otimes I_k)][D_V \mathcal{G}_V + D_Q \mathcal{G}_V (W \otimes I_k)]^{-1} D_h \mathcal{G}_V$
of the lifted state Jacobian at $(h, V, V W^\top)$. -/
noncomputable def liftedSchurComplement
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (x : X) (W : Matrix ν μ ℝ) : S →L[ℝ] S :=
  augPartialState G_h h V (V * Wᵀ) x -
    (stateSiteCoupling G_h h V x W).comp
      ((weightSiteBlockJacobian G_V h V x W).inverse.comp
        (augPartialState G_V h V (V * Wᵀ) x))

/-- Induced $(1, 3)$ block propagator $\mathcal{P}_{\mathrm{core}} := \mathcal{P}_{\mathrm{aug},1,3}
= \mathrm{augFst} \circ \mathcal{P}_{\mathrm{aug}} \circ \mathrm{augInl}_3 :
\mathbb{R}^{k \times n} \to_L S$ at $(h, V, V W^\top)$. -/
noncomputable def corePropagator
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (x : X) (W : Matrix ν μ ℝ) : Matrix κ ν ℝ →L[ℝ] S :=
  augFst.comp
    ((propagator (augmentedConstraint G_h G_V) (mkAugmentedState h V (V * Wᵀ)) x W).comp augInl₃)

theorem corePropagator_def
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (x : X) (W : Matrix ν μ ℝ) :
    corePropagator G_h G_V h V x W =
      augFst.comp ((propagator (augmentedConstraint G_h G_V)
        (mkAugmentedState h V (V * Wᵀ)) x W).comp augInl₃) :=
  rfl

/-- Exact $2 \times 2$ nested block decomposition of $D_{h_{\mathrm{aug}}}
\mathcal{F}_{\mathrm{aug}}$ at $(h, V, V W^\top)$. -/
theorem stateJacobian_augmentedConstraint_eq_blockOp
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ))) :
    stateJacobian (augmentedConstraint G_h G_V) (mkAugmentedState h V (V * Wᵀ)) x W =
      ContinuousLinearMap.blockOp
        (augPartialState G_h h V (V * Wᵀ) x)
        ((augPartialSite G_h h V (V * Wᵀ) x).comp (WithLp.fstL 2 ℝ _ _) +
          (augPartialImage G_h h V (V * Wᵀ) x).comp (WithLp.sndL 2 ℝ _ _))
        ((WithLp.inlL 2 ℝ _ _).comp (augPartialState G_V h V (V * Wᵀ) x))
        (ContinuousLinearMap.blockOp
          (augPartialSite G_V h V (V * Wᵀ) x)
          (augPartialImage G_V h V (V * Wᵀ) x)
          (-rightMulTransposeCLM W)
          (ContinuousLinearMap.id ℝ (Matrix κ ν ℝ))) := by
  let Q := V * Wᵀ
  let hAug₀ := mkAugmentedState h V Q
  let linQ : AugmentedState S κ μ ν →L[ℝ] Matrix κ ν ℝ :=
    augThd (S := S) (κ := κ) (μ := μ) (ν := ν) -
      (rightMulTransposeCLM (κ := κ) W).comp (augSnd (S := S) (κ := κ) (μ := μ) (ν := ν))
  have hfun : (fun hAug ↦ augmentedConstraint G_h G_V hAug x W) =
      fun hAug ↦ augInl₁ (uncurriedAugMap G_h x hAug) + augInl₂ (uncurriedAugMap G_V x hAug) +
        augInl₃ (linQ hAug) := by
    ext hAug; exact mkAugmentedState_eq_add _ _ _
  have hd : HasFDerivAt (fun hAug ↦ augmentedConstraint G_h G_V hAug x W)
      (augInl₁.comp ((augPartialState G_h h V Q x).comp augFst +
          (augPartialSite G_h h V Q x).comp augSnd +
          (augPartialImage G_h h V Q x).comp augThd) +
        augInl₂.comp ((augPartialState G_V h V Q x).comp augFst +
          (augPartialSite G_V h V Q x).comp augSnd +
          (augPartialImage G_V h V Q x).comp augThd) +
        (augInl₃ (S := S) (κ := κ) (μ := μ) (ν := ν)).comp linQ) hAug₀ := by
    rw [hfun]
    exact ((augInl₁.hasFDerivAt.comp hAug₀ (hasFDerivAt_uncurriedAugMap hGh)).add
      (augInl₂.hasFDerivAt.comp hAug₀ (hasFDerivAt_uncurriedAugMap hGV))).add
      ((augInl₃ (S := S) (κ := κ) (μ := μ) (ν := ν)).comp linQ).hasFDerivAt
  rw [stateJacobian_def, hd.fderiv]
  ext δ
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_)
  · simp [linQ, Q, add_assoc]
  · simp [linQ, Q, add_assoc]
  · simp [linQ, sub_eq_neg_add]

/-- Block-Schur invertibility and explicit inverse formula for
$D_{h_{\mathrm{aug}}} \mathcal{F}_{\mathrm{aug}}$ whenever `weightSiteBlockJacobian` and
`liftedSchurComplement` are invertible. -/
private theorem augmented_schur_inversion
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hC : (liftedSchurComplement G_h G_V h V x W).IsInvertible) :
    (stateJacobian (augmentedConstraint G_h G_V) (mkAugmentedState h V (V * Wᵀ)) x W).IsInvertible ∧
      corePropagator G_h G_V h V x W =
        (liftedSchurComplement G_h G_V h V x W).inverse.comp
          (-augPartialImage G_h h V (V * Wᵀ) x +
            (stateSiteCoupling G_h h V x W).comp
              ((weightSiteBlockJacobian G_V h V x W).inverse.comp
                (augPartialImage G_V h V (V * Wᵀ) x))) := by
  let Q := V * Wᵀ
  let BV := weightSiteBlockJacobian G_V h V x W
  let C := liftedSchurComplement G_h G_V h V x W
  let D_blk := ContinuousLinearMap.blockOp
    (augPartialSite G_V h V Q x) (augPartialImage G_V h V Q x)
    (-rightMulTransposeCLM W) (ContinuousLinearMap.id ℝ (Matrix κ ν ℝ))
  let D_inv := ContinuousLinearMap.opSchurInv22
    (augPartialImage G_V h V Q x) (-rightMulTransposeCLM W)
    (ContinuousLinearMap.id ℝ (Matrix κ ν ℝ)) BV.inverse
  have hS_D : ContinuousLinearMap.opSchurComplement22
      (augPartialSite G_V h V Q x) (augPartialImage G_V h V Q x)
      (-rightMulTransposeCLM W) (ContinuousLinearMap.id ℝ (Matrix κ ν ℝ)) = BV := by
    ext ΔV; simp [ContinuousLinearMap.opSchurComplement22_apply, BV, Q, weightSiteBlockJacobian]
  have hD_right : D_blk ∘L D_inv = 1 :=
    ContinuousLinearMap.blockOp_comp_opSchurInv22 (ContinuousLinearMap.comp_id _)
      (by rw [hS_D]; exact hBV.self_comp_inverse)
  have hD_left : D_inv ∘L D_blk = 1 :=
    ContinuousLinearMap.opSchurInv22_comp_blockOp (ContinuousLinearMap.id_comp _)
      (by rw [hS_D]; exact hBV.inverse_comp_self)
  let B_blk := (augPartialSite G_h h V Q x).comp (WithLp.fstL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ)) +
    (augPartialImage G_h h V Q x).comp (WithLp.sndL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))
  let C_blk := (WithLp.inlL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ)).comp (augPartialState G_V h V Q x)
  have hS_C : ContinuousLinearMap.opSchurComplement22
      (augPartialState G_h h V Q x) B_blk C_blk D_inv = C := by
    ext u
    dsimp only [B_blk, C_blk, D_inv, BV, C, Q]
    simp [ContinuousLinearMap.opSchurComplement22_apply, ContinuousLinearMap.opSchurInv22_def,
      liftedSchurComplement, stateSiteCoupling]
  let J_inv := ContinuousLinearMap.opSchurInv22 B_blk C_blk D_inv C.inverse
  have hJ_right :
      stateJacobian (augmentedConstraint G_h G_V) (mkAugmentedState h V Q) x W ∘L J_inv = 1 := by
    rw [stateJacobian_augmentedConstraint_eq_blockOp hGh hGV]
    exact ContinuousLinearMap.blockOp_comp_opSchurInv22 hD_right
      (by rw [hS_C]; exact hC.self_comp_inverse)
  have hJ_left :
      J_inv ∘L stateJacobian (augmentedConstraint G_h G_V) (mkAugmentedState h V Q) x W = 1 := by
    rw [stateJacobian_augmentedConstraint_eq_blockOp hGh hGV]
    exact ContinuousLinearMap.opSchurInv22_comp_blockOp hD_left
      (by rw [hS_C]; exact hC.inverse_comp_self)
  have hInv :
      (stateJacobian (augmentedConstraint G_h G_V) (mkAugmentedState h V Q) x W).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hJ_right hJ_left
  have hProp :
      propagator (augmentedConstraint G_h G_V) (mkAugmentedState h V Q) x W = J_inv := by
    rw [propagator_def]
    exact ContinuousLinearMap.inverse_eq hJ_right hJ_left
  refine ⟨hInv, ?_⟩
  rw [corePropagator_def, hProp]
  ext Z
  dsimp only [J_inv, B_blk, C_blk, D_inv, BV, C, Q]
  simp only [ContinuousLinearMap.comp_apply, augInl₃_apply, augFst_apply,
    ContinuousLinearMap.opSchurInv22_def, ContinuousLinearMap.fst_blockOp_apply,
    ContinuousLinearMap.snd_blockOp_apply, fst_mkAugmentedState, snd_mkAugmentedState,
    WithLp.toLp_fst, WithLp.toLp_snd, map_zero, zero_add, neg_apply, add_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, ContinuousLinearMap.id_apply, map_add, map_neg,
    stateSiteCoupling]
  abel

/-- **Schur complement identity ($D_h \mathcal{F} = C$)**: when
$\mathcal{G}_V(h', \hat{V}(h', W'), \hat{V}(h', W') W'^\top, x) = 0$ locally defines a
differentiable weight-site map $\hat{V}$ with $\hat{V}(h, W) = V$ and reduced model
$\mathcal{F}(h', x, W') = \mathcal{G}_h(h', \hat{V}(h', W'), \hat{V}(h', W') W'^\top, x)$, the
reduced state Jacobian equals `liftedSchurComplement`. -/
theorem stateJacobian_eq_liftedSchurComplement
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V)
    (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible) :
    stateJacobian F h x W = liftedSchurComplement G_h G_V h V x W := by
  let Dh_V : S →L[ℝ] Matrix κ μ ℝ := (fderiv ℝ VHat (h, W)).comp (ContinuousLinearMap.inl ℝ S _)
  have hinl : HasFDerivAt (fun h' : S ↦ (h', W)) (ContinuousLinearMap.inl ℝ S _) h :=
    (hasFDerivAt_id h).prodMk (hasFDerivAt_const W h)
  have hV_h : HasFDerivAt (fun h' : S ↦ VHat (h', W)) Dh_V h := hVDiff.hasFDerivAt.comp h hinl
  have hQ_h : HasFDerivAt (fun h' : S ↦ VHat (h', W) * Wᵀ)
      ((rightMulTransposeCLM (κ := κ) W).comp Dh_V) h :=
    (rightMulTransposeCLM (κ := κ) W).hasFDerivAt.comp h hV_h
  have hGh' : DifferentiableAt ℝ (uncurriedAugMap G_h x)
      (mkAugmentedState h (VHat (h, W)) (VHat (h, W) * Wᵀ)) := by rwa [hV₀]
  have hGV' : DifferentiableAt ℝ (uncurriedAugMap G_V x)
      (mkAugmentedState h (VHat (h, W)) (VHat (h, W) * Wᵀ)) := by rwa [hV₀]
  have hdGV := hasFDerivAt_uncurriedAugMap_comp hGV'
    (hasFDerivAt_id h : HasFDerivAt (fun y ↦ y) _ h) hV_h hQ_h
  have hzero : HasFDerivAt (fun h' : S ↦ G_V h' (VHat (h', W)) (VHat (h', W) * Wᵀ) x)
      (0 : S →L[ℝ] Matrix κ μ ℝ) h := by
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : Matrix κ μ ℝ) h).congr_of_eventuallyEq ?_
    exact hinl.continuousAt.eventually hVSol
  have hrel : augPartialState G_V h V (V * Wᵀ) x +
      (weightSiteBlockJacobian G_V h V x W).comp Dh_V = 0 := by
    have hu := hdGV.unique hzero
    dsimp only [id] at hu
    rw [hV₀] at hu
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      weightSiteBlockJacobian, add_assoc] using DFunLike.congr_fun hu u
  have hDh_V : Dh_V = -(weightSiteBlockJacobian G_V h V x W).inverse.comp
      (augPartialState G_V h V (V * Wᵀ) x) := by
    have hact : (weightSiteBlockJacobian G_V h V x W).comp Dh_V =
        -augPartialState G_V h V (V * Wᵀ) x := eq_neg_of_add_eq_zero_right hrel
    calc
      Dh_V = ((weightSiteBlockJacobian G_V h V x W).inverse.comp
          (weightSiteBlockJacobian G_V h V x W)).comp Dh_V := by
            rw [hBV.inverse_comp_self, ContinuousLinearMap.id_comp]
      _ = (weightSiteBlockJacobian G_V h V x W).inverse.comp
          ((weightSiteBlockJacobian G_V h V x W).comp Dh_V) :=
            ContinuousLinearMap.comp_assoc _ _ _
      _ = -(weightSiteBlockJacobian G_V h V x W).inverse.comp
          (augPartialState G_V h V (V * Wᵀ) x) := by
            rw [hact, ContinuousLinearMap.comp_neg]
  have hdGh := (hasFDerivAt_uncurriedAugMap_comp hGh'
    (hasFDerivAt_id h : HasFDerivAt (fun y ↦ y) _ h) hV_h
    hQ_h).congr_of_eventuallyEq (hinl.continuousAt.eventually hFEq)
  dsimp only [id] at hdGh
  rw [stateJacobian_def, hdGh.fderiv, hV₀, hDh_V]
  ext u
  simp [liftedSchurComplement, stateSiteCoupling, sub_eq_add_neg, add_assoc]
  abel

/-- Invertibility of `stateJacobian F h x W` implies invertibility of the lifted augmented state
Jacobian `stateJacobian (augmentedConstraint G_h G_V) (mkAugmentedState h V (V * Wᵀ)) x W`. -/
theorem isInvertible_stateJacobian_augmentedConstraint
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    (stateJacobian (augmentedConstraint G_h G_V)
      (mkAugmentedState h V (V * Wᵀ)) x W).IsInvertible := by
  have hC : (liftedSchurComplement G_h G_V h V x W).IsInvertible := by
    rwa [← stateJacobian_eq_liftedSchurComplement hGh hGV hV₀ hVDiff hVSol hFEq hBV]
  exact (augmented_schur_inversion hGh hGV hBV hC).1

/-- **Repaired $(1, 3)$ block inverse formula**:
$\mathcal{P}_{\mathrm{core}} = \mathcal{P}\bigl(-D_Q \mathcal{G}_h + [D_V \mathcal{G}_h +
D_Q \mathcal{G}_h (W \otimes I_k)][D_V \mathcal{G}_V + D_Q \mathcal{G}_V (W \otimes I_k)]^{-1}
D_Q \mathcal{G}_V\bigr)$. -/
theorem corePropagator_eq
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    corePropagator G_h G_V h V x W =
      (propagator F h x W).comp
        (-augPartialImage G_h h V (V * Wᵀ) x +
          (augPartialSite G_h h V (V * Wᵀ) x +
            (augPartialImage G_h h V (V * Wᵀ) x).comp (rightMulTransposeCLM W)).comp
            ((weightSiteBlockJacobian G_V h V x W).inverse.comp
              (augPartialImage G_V h V (V * Wᵀ) x))) := by
  have hSJ := stateJacobian_eq_liftedSchurComplement hGh hGV hV₀ hVDiff hVSol hFEq hBV
  have hC : (liftedSchurComplement G_h G_V h V x W).IsInvertible := hSJ ▸ hInv
  rw [(augmented_schur_inversion hGh hGV hBV hC).2, propagator_def, hSJ, stateSiteCoupling]

/-- **Chain-rule propagator equivalence**: $\mathcal{P} \circ D_W \mathcal{F} =
\mathcal{P}_{\mathrm{core}} \circ \mathrm{weightActionCLM}(V)$. -/
theorem propagator_comp_paramJacobian_eq_corePropagator_comp_weightAction
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    (propagator F h x W).comp (paramJacobian F h x W) =
      (corePropagator G_h G_V h V x W).comp (weightActionCLM V) := by
  let DW_V : Matrix ν μ ℝ →L[ℝ] Matrix κ μ ℝ :=
    (fderiv ℝ VHat (h, W)).comp (ContinuousLinearMap.inr ℝ S _)
  have hinr : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ (h, W')) (ContinuousLinearMap.inr ℝ S _) W :=
    (hasFDerivAt_const h W).prodMk (hasFDerivAt_id W)
  have hV_W : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ VHat (h, W')) DW_V W :=
    hVDiff.hasFDerivAt.comp W hinr
  have hQ_W : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ VHat (h, W') * W'ᵀ)
      ((rightMulTransposeCLM (κ := κ) W).comp DW_V - weightActionCLM V) W := by
    let gPair : Matrix ν μ ℝ → Matrix κ μ ℝ × Matrix ν μ ℝ := fun W' ↦ (VHat (h, W'), W')
    have hpair : HasFDerivAt gPair (DW_V.prod (ContinuousLinearMap.id ℝ _)) W :=
      hV_W.prodMk (hasFDerivAt_id W)
    have hbil : HasFDerivAt (fun p : Matrix κ μ ℝ × Matrix ν μ ℝ ↦ p.1 * p.2ᵀ)
        ((rightMulTransposeCLM (κ := κ) W).comp (ContinuousLinearMap.fst ℝ _ _) -
          (weightActionCLM V).comp (ContinuousLinearMap.snd ℝ _ _)) (gPair W) := by
      dsimp only [gPair]
      rw [hV₀]
      exact hasFDerivAt_mul_transpose_prod V W
    refine (hbil.comp W hpair).congr_fderiv ?_
    ext ΔW; simp
  have hGh' : DifferentiableAt ℝ (uncurriedAugMap G_h x)
      (mkAugmentedState h (VHat (h, W)) (VHat (h, W) * Wᵀ)) := by rwa [hV₀]
  have hGV' : DifferentiableAt ℝ (uncurriedAugMap G_V x)
      (mkAugmentedState h (VHat (h, W)) (VHat (h, W) * Wᵀ)) := by rwa [hV₀]
  have hdGV := hasFDerivAt_uncurriedAugMap_comp hGV' (hasFDerivAt_const h W) hV_W hQ_W
  have hzero : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ G_V h (VHat (h, W')) (VHat (h, W') * W'ᵀ) x)
      (0 : Matrix ν μ ℝ →L[ℝ] Matrix κ μ ℝ) W :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Matrix κ μ ℝ) W).congr_of_eventuallyEq
      (hinr.continuousAt.eventually hVSol)
  have hrel : (weightSiteBlockJacobian G_V h V x W).comp DW_V -
      (augPartialImage G_V h V (V * Wᵀ) x).comp (weightActionCLM V) = 0 := by
    have hu := hdGV.unique hzero
    rw [hV₀] at hu
    refine ContinuousLinearMap.ext fun ΔW ↦ ?_
    simpa only [ContinuousLinearMap.comp_zero, zero_add, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub, weightSiteBlockJacobian, add_sub_assoc] using
      DFunLike.congr_fun hu ΔW
  have hDW_V : DW_V = (weightSiteBlockJacobian G_V h V x W).inverse.comp
      ((augPartialImage G_V h V (V * Wᵀ) x).comp (weightActionCLM V)) := by
    have hact := sub_eq_zero.mp hrel
    calc
      DW_V = ((weightSiteBlockJacobian G_V h V x W).inverse.comp
          (weightSiteBlockJacobian G_V h V x W)).comp DW_V := by
            rw [hBV.inverse_comp_self, ContinuousLinearMap.id_comp]
      _ = (weightSiteBlockJacobian G_V h V x W).inverse.comp
          ((weightSiteBlockJacobian G_V h V x W).comp DW_V) :=
            ContinuousLinearMap.comp_assoc _ _ _
      _ = (weightSiteBlockJacobian G_V h V x W).inverse.comp
          ((augPartialImage G_V h V (V * Wᵀ) x).comp (weightActionCLM V)) := by rw [hact]
  have hdGh := (hasFDerivAt_uncurriedAugMap_comp hGh' (hasFDerivAt_const h W) hV_W
    hQ_W).congr_of_eventuallyEq (hinr.continuousAt.eventually hFEq)
  have hPJ : paramJacobian F h x W =
      (-augPartialImage G_h h V (V * Wᵀ) x +
        (augPartialSite G_h h V (V * Wᵀ) x +
          (augPartialImage G_h h V (V * Wᵀ) x).comp (rightMulTransposeCLM W)).comp
          ((weightSiteBlockJacobian G_V h V x W).inverse.comp
            (augPartialImage G_V h V (V * Wᵀ) x))).comp (weightActionCLM V) := by
    rw [paramJacobian_def, hdGh.fderiv, hV₀, hDW_V]
    ext ΔW
    simp only [ContinuousLinearMap.comp_zero, zero_add, add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, neg_apply, map_sub]
    abel
  rw [hPJ, corePropagator_eq hGh hGV hV₀ hVDiff hVSol hFEq hBV hInv,
    ContinuousLinearMap.comp_assoc]

end SchurAndCore

section UniversalKroneckerCore

variable {S X κ μ ν : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [Fintype κ] [Fintype μ] [Fintype ν]

/-- Restriction of the lifted augmented NTK $\mathrm{NTK}_{S_{\mathrm{aug}}}$ to the original state
space $S$ always equals $\mathcal{P}_{\mathrm{core}} (V V^\top \otimes I_n)
\mathcal{P}_{\mathrm{core}}^*$. -/
theorem projected_globalNTK_augmentedConstraint
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (x : X) (W : Matrix ν μ ℝ) :
    augFst.comp
        ((globalNTK (augmentedConstraint G_h G_V) (mkAugmentedState h V (V * Wᵀ)) x W).comp
          augInl₁) =
      (corePropagator G_h G_V h V x W).comp
        ((kroneckerCoreCLM V).comp
          (ContinuousLinearMap.adjoint (corePropagator G_h G_V h V x W))) := by
  rw [globalNTK_def, paramKernel_augmentedConstraint, snd_fst_mkAugmentedState, corePropagator_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_augFst,
    adjoint_augInl₃]
  ext u
  simp

/-- **Universal Kronecker Core Factorization**: for any locally well-posed weight-based implicit
model, $\mathrm{NTK}_S = \mathcal{P}_{\mathrm{core}} \circ \mathrm{kroneckerCoreCLM}(V) \circ
\mathcal{P}_{\mathrm{core}}^*$. -/
theorem globalNTK_eq_corePropagator_kroneckerCore
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    globalNTK F h x W =
      (corePropagator G_h G_V h V x W).comp
        ((kroneckerCoreCLM V).comp
          (ContinuousLinearMap.adjoint (corePropagator G_h G_V h V x W))) := by
  have hchain :=
    propagator_comp_paramJacobian_eq_corePropagator_comp_weightAction
      hGh hGV hV₀ hVDiff hVSol hFEq hBV hInv
  have hadj := congr_arg ContinuousLinearMap.adjoint hchain
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
  calc
    globalNTK F h x W
        = ((propagator F h x W).comp (paramJacobian F h x W)).comp
            ((ContinuousLinearMap.adjoint (paramJacobian F h x W)).comp
              (ContinuousLinearMap.adjoint (propagator F h x W))) := by
          rw [globalNTK_def, paramKernel_def]
          ext u; simp
    _ = ((corePropagator G_h G_V h V x W).comp (weightActionCLM V)).comp
          ((ContinuousLinearMap.adjoint (weightActionCLM V)).comp
            (ContinuousLinearMap.adjoint (corePropagator G_h G_V h V x W))) := by
          rw [hchain, hadj]
    _ = (corePropagator G_h G_V h V x W).comp
          ((kroneckerCoreCLM V).comp
            (ContinuousLinearMap.adjoint (corePropagator G_h G_V h V x W))) := by
          rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (weightActionCLM V),
            weightActionCLM_comp_adjoint]

/-- **Projected Augmented NTK Identity**: the reduced global-state NTK $\mathrm{NTK}_S$ equals the
upper-left $(S, S)$ block of the lifted augmented NTK $\mathrm{NTK}_{S_{\mathrm{aug}}}$. -/
theorem globalNTK_eq_projected_augmentedConstraint
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    globalNTK F h x W =
      augFst.comp
        ((globalNTK (augmentedConstraint G_h G_V) (mkAugmentedState h V (V * Wᵀ)) x W).comp
          augInl₁) := by
  rw [projected_globalNTK_augmentedConstraint,
    globalNTK_eq_corePropagator_kroneckerCore hGh hGV hV₀ hVDiff hVSol hFEq hBV hInv]

/-- **Weight-Site Rank Bottleneck**: on any real Hilbert state space $S$, the rank of
`globalNTK F h x W` is at most $n \cdot \mathrm{rank}(V)$. -/
theorem finrank_range_globalNTK_le
    {F : S → X → Matrix ν μ ℝ → S}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    Module.finrank ℝ (LinearMap.range (globalNTK F h x W : S →ₗ[ℝ] S)) ≤
      Fintype.card ν * V.rank := by
  rw [globalNTK_eq_corePropagator_kroneckerCore hGh hGV hV₀ hVDiff hVSol hFEq hBV hInv]
  exact finrank_range_comp_kroneckerCoreCLM_le (corePropagator G_h G_V h V x W) V

end UniversalKroneckerCore

section ImplicitWeightSite

variable {S X κ μ ν : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [Fintype κ] [Fintype μ] [Fintype ν]

omit [CompleteSpace S] in
/-- Smoothness of the lifted evaluation map $((h', W'), V') \mapsto (h', V', V' W'^\top)$ feeding
the Banach Implicit Function Theorem for implicit weight sites. -/
theorem contDiffAt_weightSiteEquation
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ))) :
    ContDiffAt ℝ 1
      (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ G_V q.1.1 q.2 (q.2 * q.1.2ᵀ) x)
      ((h, W), V) := by
  let i₁ := augInl₁ (S := S) (κ := κ) (μ := μ) (ν := ν)
  let i₂ := augInl₂ (S := S) (κ := κ) (μ := μ) (ν := ν)
  let i₃ := augInl₃ (S := S) (κ := κ) (μ := μ) (ν := ν)
  have hlift : ContDiff ℝ 1
      (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦
        mkAugmentedState q.1.1 q.2 (q.2 * q.1.2ᵀ)) := by
    have hfun :
        (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦
          mkAugmentedState q.1.1 q.2 (q.2 * q.1.2ᵀ)) =
        fun q ↦ i₁ q.1.1 + i₂ q.2 + i₃ (q.2 * q.1.2ᵀ) := by
      ext q; exact mkAugmentedState_eq_add _ _ _
    rw [hfun]
    have hfst : ContDiff ℝ 1 (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ q.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hsnd : ContDiff ℝ 1 (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ q.2) :=
      contDiff_snd
    have hw : ContDiff ℝ 1 (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ q.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hmul : ContDiff ℝ 1 (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ q.2 * q.1.2ᵀ) :=
      (isBoundedBilinearMap_mul_transpose (κ := κ) (μ := μ) (ν := ν)).contDiff.comp
        (hsnd.prodMk hw)
    exact ((i₁.contDiff.comp hfst).add (i₂.contDiff.comp hsnd)).add (i₃.contDiff.comp hmul)
  exact cdfV.comp ((h, W), V) hlift.contDiffAt

omit [CompleteSpace S] in
/-- Partial-derivative invertibility of the implicit weight-site equation with respect to `V'`. -/
theorem isInvertible_weightSiteEquation_inr
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible) :
    ((fderiv ℝ (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ G_V q.1.1 q.2 (q.2 * q.1.2ᵀ) x)
      ((h, W), V)).comp (ContinuousLinearMap.inr ℝ _ _)).IsInvertible := by
  have hDiff := (contDiffAt_weightSiteEquation cdfV).differentiableAt one_ne_zero
  have hinr : HasFDerivAt (fun V' : Matrix κ μ ℝ ↦ ((h, W), V'))
      (ContinuousLinearMap.inr ℝ (S × Matrix ν μ ℝ) (Matrix κ μ ℝ)) V :=
    (hasFDerivAt_const (h, W) V).prodMk (hasFDerivAt_id V)
  have hcomp :
      ((fderiv ℝ (fun q : (S × Matrix ν μ ℝ) × Matrix κ μ ℝ ↦ G_V q.1.1 q.2 (q.2 * q.1.2ᵀ) x)
        ((h, W), V)).comp (ContinuousLinearMap.inr ℝ _ _)) =
      weightSiteBlockJacobian G_V h V x W := by
    have hd₁ := hDiff.hasFDerivAt.comp V hinr
    have hd₂ := hasFDerivAt_uncurriedAugMap_comp (cdfV.differentiableAt one_ne_zero)
      (hasFDerivAt_const h V) (hasFDerivAt_id V : HasFDerivAt (fun y ↦ y) _ V)
      (hasFDerivAt_mul_transpose_left V W)
    refine (hd₁.unique hd₂).trans ?_
    ext ΔV; simp [weightSiteBlockJacobian]
  rwa [hcomp]

/-- Canonical $C^1$ local implicit weight-site map $\hat{V} : S \times \mathbb{R}^{n \times m} \to
\mathbb{R}^{k \times m}$ solving $\mathcal{G}_V(h', \hat{V}(h', W'), \hat{V}(h', W') W'^\top, x)
= 0$ near $((h, W), V)$ when `weightSiteBlockJacobian` is invertible. -/
noncomputable def implicitWeightSiteMap
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible) :
    S × Matrix ν μ ℝ → Matrix κ μ ℝ :=
  (contDiffAt_weightSiteEquation cdfV).implicitFunction one_ne_zero
    (isInvertible_weightSiteEquation_inr cdfV hBV)

@[simp, grind =]
theorem implicitWeightSiteMap_self
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible) :
    implicitWeightSiteMap cdfV hBV (h, W) = V :=
  (contDiffAt_weightSiteEquation cdfV).implicitFunction_apply_self one_ne_zero
    (isInvertible_weightSiteEquation_inr cdfV hBV)

theorem contDiffAt_implicitWeightSiteMap
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible) :
    ContDiffAt ℝ 1 (implicitWeightSiteMap cdfV hBV) (h, W) :=
  (contDiffAt_weightSiteEquation cdfV).contDiffAt_implicitFunction one_ne_zero
    (isInvertible_weightSiteEquation_inr cdfV hBV)

theorem eventually_implicitWeightSiteMap_eq_zero
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGV₀ : G_V h V (V * Wᵀ) x = 0)
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible) :
    ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      G_V p.1 (implicitWeightSiteMap cdfV hBV p)
        (implicitWeightSiteMap cdfV hBV p * p.2ᵀ) x = 0 := by
  filter_upwards [(contDiffAt_weightSiteEquation cdfV).eventually_apply_implicitFunction
    one_ne_zero (isInvertible_weightSiteEquation_inr cdfV hBV)] with p hp
  rw [implicitWeightSiteMap]
  simpa only [hGV₀] using hp

/-- Reduced weight-based constraint $\mathcal{F}(h', x', W') := \mathcal{G}_h(h', \hat{V}(h', W'),
\hat{V}(h', W') W'^\top, x')$ induced by `implicitWeightSiteMap` for $C^1$ lifted data. -/
noncomputable def reducedWeightConstraint
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (h' : S) (x' : X) (W' : Matrix ν μ ℝ) : S :=
  G_h h' (implicitWeightSiteMap cdfV hBV (h', W'))
    (implicitWeightSiteMap cdfV hBV (h', W') * W'ᵀ) x'

end ImplicitWeightSite

section ReducedWeightCore

variable {S X κ μ ν : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [Fintype κ] [Fintype μ] [Fintype ν]

/-- **Universal Kronecker Core for $C^1$ Lifted Constraints**: without supplying $\hat{V}$
externally, any $C^1$ lifted system $(\mathcal{G}_h, \mathcal{G}_V)$ at an equilibrium
$(h, V, V W^\top)$ with invertible `weightSiteBlockJacobian` and invertible reduced state Jacobian
satisfies the Kronecker-core factorization and projected augmented NTK identity. -/
theorem globalNTK_reducedWeightConstraint_eq
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGV₀ : G_V h V (V * Wᵀ) x = 0)
    (cdfh : ContDiffAt ℝ 1 (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian (reducedWeightConstraint G_h cdfV hBV) h x W).IsInvertible) :
    globalNTK (reducedWeightConstraint G_h cdfV hBV) h x W =
      (corePropagator G_h G_V h V x W).comp
        ((kroneckerCoreCLM V).comp
          (ContinuousLinearMap.adjoint (corePropagator G_h G_V h V x W))) :=
  globalNTK_eq_corePropagator_kroneckerCore
    (cdfh.differentiableAt one_ne_zero) (cdfV.differentiableAt one_ne_zero)
    (implicitWeightSiteMap_self cdfV hBV)
    ((contDiffAt_implicitWeightSiteMap cdfV hBV).differentiableAt one_ne_zero)
    (eventually_implicitWeightSiteMap_eq_zero hGV₀ cdfV hBV)
    (Eventually.of_forall fun _ ↦ rfl) hBV hInv

end ReducedWeightCore

/-! ### 2. Counterexample to the $D_h \mathcal{F}$ Term in Appendix Equation (14) -/

section CounterexampleEqn14

/-- Concrete non-degenerate $2 \times 2$ weight-based system (`S = Matrix (Fin 2) (Fin 2) ℝ`,
`κ = μ = ν = Fin 2`) with $\mathcal{G}_h(h, V, Q, x) = h - 2 Q$, $\mathcal{G}_V(h, V, Q, x) =
V - I_2$, $W = I_2$, $V = I_2$, $Q = I_2$, and $h = 2 I_2$ verifying that:
1. Every regularity, equilibrium, and invertibility hypothesis of the universal Kronecker-core
   theorem holds simultaneously;
2. The true $(1, 3)$ block inverse is `corePropagator = 2 • id` and `globalNTK = 4 • id`;
3. Replacing $-D_Q \mathcal{G}_h$ by $D_h \mathcal{F}$ as written in Appendix Equation `(14)` gives
   `1 • id ≠ corePropagator` and `1 • id ≠ globalNTK`. -/
theorem counterexample_eqn_newp_fin_two :
    let G_h : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →
        Matrix (Fin 2) (Fin 2) ℝ → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
      fun h _ Q _ ↦ h - (2 : ℝ) • Q
    let G_V : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →
        Matrix (Fin 2) (Fin 2) ℝ → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ V _ _ ↦ V - 1
    let VHat : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ →
        Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let F : Matrix (Fin 2) (Fin 2) ℝ → Unit → Matrix (Fin 2) (Fin 2) ℝ →
        Matrix (Fin 2) (Fin 2) ℝ :=
      fun h' x W' ↦ G_h h' (VHat (h', W')) (VHat (h', W') * W'ᵀ) x
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let eqn14Propagator : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      (propagator F h₀ () W₀).comp
        (stateJacobian F h₀ () W₀ +
          (augPartialSite G_h h₀ V₀ (V₀ * W₀ᵀ) () +
            (augPartialImage G_h h₀ V₀ (V₀ * W₀ᵀ) ()).comp (rightMulTransposeCLM W₀)).comp
            ((weightSiteBlockJacobian G_V h₀ V₀ () W₀).inverse.comp
              (augPartialImage G_V h₀ V₀ (V₀ * W₀ᵀ) ())))
    augmentedConstraint G_h G_V (mkAugmentedState h₀ V₀ (V₀ * W₀ᵀ)) () W₀ = 0 ∧
      F h₀ () W₀ = 0 ∧
      ContDiffAt ℝ 1 (uncurriedAugMap G_h ()) (mkAugmentedState h₀ V₀ (V₀ * W₀ᵀ)) ∧
      ContDiffAt ℝ 1 (uncurriedAugMap G_V ()) (mkAugmentedState h₀ V₀ (V₀ * W₀ᵀ)) ∧
      (weightSiteBlockJacobian G_V h₀ V₀ () W₀).IsInvertible ∧
      (stateJacobian F h₀ () W₀).IsInvertible ∧
      corePropagator G_h G_V h₀ V₀ () W₀ =
        (2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) ∧
      globalNTK F h₀ () W₀ =
        (4 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) ∧
      eqn14Propagator =
        (1 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) ∧
      eqn14Propagator ≠ corePropagator G_h G_V h₀ V₀ () W₀ ∧
      eqn14Propagator.comp
          ((kroneckerCoreCLM V₀).comp (ContinuousLinearMap.adjoint eqn14Propagator)) ≠
        globalNTK F h₀ () W₀ := by
  intro G_h G_V VHat F W₀ V₀ h₀ eqn14Propagator
  have hQ₀ : V₀ * W₀ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [V₀, W₀]
  have hAug0 : augmentedConstraint G_h G_V (mkAugmentedState h₀ V₀ (V₀ * W₀ᵀ)) () W₀ = 0 := by
    rw [augmentedConstraint_eq_zero_iff]
    exact ⟨by simp [G_h, h₀, hQ₀], by simp [G_V, V₀], rfl⟩
  have hF0 : F h₀ () W₀ = 0 := by simp [F, G_h, VHat, h₀, W₀]
  have cdfh : ContDiffAt ℝ 1 (uncurriedAugMap G_h ()) (mkAugmentedState h₀ V₀ (V₀ * W₀ᵀ)) :=
    ((augFst (S := Matrix (Fin 2) (Fin 2) ℝ) (κ := Fin 2) (μ := Fin 2) (ν := Fin 2) -
      (2 : ℝ) • augThd).contDiff).contDiffAt
  have cdfV : ContDiffAt ℝ 1 (uncurriedAugMap G_V ()) (mkAugmentedState h₀ V₀ (V₀ * W₀ᵀ)) :=
    ((augSnd (S := Matrix (Fin 2) (Fin 2) ℝ) (κ := Fin 2) (μ := Fin 2)
      (ν := Fin 2)).contDiff.sub contDiff_const).contDiffAt
  have hDV_GV : augPartialSite G_V h₀ V₀ (V₀ * W₀ᵀ) () =
      ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ((hasFDerivAt_id V₀).sub_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).fderiv
  have hDQ_GV : augPartialImage G_V h₀ V₀ (V₀ * W₀ᵀ) () = 0 :=
    (hasFDerivAt_const (V₀ - 1) (V₀ * W₀ᵀ)).fderiv
  have hDQ_Gh : augPartialImage G_h h₀ V₀ (V₀ * W₀ᵀ) () =
      -(2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [augPartialImage]
    exact (((((2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ)).hasFDerivAt
      (x := V₀ * W₀ᵀ)).const_sub h₀).congr_fderiv (by simp [neg_smul])).fderiv
  have hBV_eq : weightSiteBlockJacobian G_V h₀ V₀ () W₀ =
      ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [weightSiteBlockJacobian, hDV_GV, hDQ_GV]
  have hBV : (weightSiteBlockJacobian G_V h₀ V₀ () W₀).IsInvertible := by
    rw [hBV_eq]
    exact ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ (Matrix (Fin 2) (Fin 2) ℝ))
  have hSJ : stateJacobian F h₀ () W₀ =
      ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [stateJacobian_def]
    exact ((hasFDerivAt_id h₀).sub_const
      ((2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * W₀ᵀ))).fderiv
  have hInv : (stateJacobian F h₀ () W₀).IsInvertible := by
    rw [hSJ]
    exact ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ (Matrix (Fin 2) (Fin 2) ℝ))
  have hProp : propagator F h₀ () W₀ =
      ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [propagator_def, hSJ, ContinuousLinearMap.inverse_id]
  have hCore : corePropagator G_h G_V h₀ V₀ () W₀ =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [corePropagator_eq (cdfh.differentiableAt one_ne_zero) (cdfV.differentiableAt one_ne_zero)
      rfl (differentiableAt_const (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Eventually.of_forall fun _ ↦ sub_self (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Eventually.of_forall fun _ ↦ rfl) hBV hInv, hProp, hDQ_Gh, hDQ_GV]
    ext Z i j
    simp
  have hKC : kroneckerCoreCLM V₀ = ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    ext Z i j; simp [V₀]
  have hNTK : globalNTK F h₀ () W₀ =
      (4 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [globalNTK_eq_corePropagator_kroneckerCore (cdfh.differentiableAt one_ne_zero)
      (cdfV.differentiableAt one_ne_zero) rfl
      (differentiableAt_const (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Eventually.of_forall fun _ ↦ sub_self (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Eventually.of_forall fun _ ↦ rfl) hBV hInv, hCore, hKC]
    ext Z i j
    simp only [ContinuousLinearMap.comp_apply, map_smul, ContinuousLinearMap.adjoint_id,
      smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    norm_num
  have hEqn14 : eqn14Propagator =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [eqn14Propagator]
    rw [hProp, hSJ, hDQ_GV]
    ext Z i j
    simp
  have hEqn14NTK :
      eqn14Propagator.comp
        ((kroneckerCoreCLM V₀).comp (ContinuousLinearMap.adjoint eqn14Propagator)) =
        (1 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hEqn14, hKC, one_smul, ContinuousLinearMap.adjoint_id]
    ext Z i j
    simp
  have hne₂ :
      (1 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) ≠
        (2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    intro heq
    have hval := congr_arg (fun T : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ ↦
      T 1 0 0) heq
    simp at hval
  have hne₄ :
      (1 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) ≠
        (4 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    intro heq
    have hval := congr_arg (fun T : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ ↦
      T 1 0 0) heq
    simp at hval
  exact ⟨hAug0, hF0, cdfh, cdfV, hBV, hInv, hCore, hNTK, hEqn14,
    by rwa [hEqn14, hCore], by rwa [hEqn14NTK, hNTK]⟩

end CounterexampleEqn14

/-! ### 3. Self-Referential Bias via Adjoint Alignment -/

section AdjointAlignment

variable {S X κ μ ν : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [Fintype κ] [Fintype μ] [Fintype ν]

/-- Global adjoint sensitivity state $\mathrm{adj}(h) := \mathcal{P}_{\mathrm{core}}^*(\mathrm{err})
\in \mathbb{R}^{k \times n}$ induced by a core propagator $\mathcal{P}_{\mathrm{core}} :
\mathbb{R}^{k \times n} \to_L S$. -/
noncomputable def coreAdjointState (P_core : Matrix κ ν ℝ →L[ℝ] S) (err : S) : Matrix κ ν ℝ :=
  ContinuousLinearMap.adjoint P_core err

theorem coreAdjointState_def (P_core : Matrix κ ν ℝ →L[ℝ] S) (err : S) :
    coreAdjointState P_core err = ContinuousLinearMap.adjoint P_core err :=
  rfl

/-- **Self-Referential Bias via Adjoint Alignment**: for any operator factoring through the
Kronecker core $\mathrm{NTK}_S = \mathcal{P}_{\mathrm{core}} \circ \mathrm{kroneckerCoreCLM}(V)
\circ \mathcal{P}_{\mathrm{core}}^*$, the loss-decrease alignment quadratic form equals the squared
Frobenius norm $\|V^\top \mathrm{adj}\|_F^2$. -/
theorem inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint
    (P_core : Matrix κ ν ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) (err : S) :
    ⟪P_core.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_core)) err, err⟫ =
      ‖Vᵀ * coreAdjointState P_core err‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← coreAdjointState_def,
    ← weightActionCLM_comp_adjoint, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    adjoint_weightActionCLM_apply, norm_neg, ← Matrix.frobenius_norm_transpose (Vᵀ * _),
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Vectorized Kronecker form of adjoint alignment:
$\langle \mathrm{NTK}_S\,\mathrm{err}, \mathrm{err} \rangle =
\|(V^\top \otimes I_n)\,\mathrm{adj}\|_2^2$. -/
theorem inner_ntk_eq_frobenius_norm_sq_kronecker [DecidableEq ν]
    (P_core : Matrix κ ν ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) (err : S) :
    ⟪P_core.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_core)) err, err⟫ =
      ‖rowMajorLinearIsometry.symm
        (WithLp.toLp 2 ((Vᵀ ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ
          ⇑(rowMajorLinearIsometry (coreAdjointState P_core err))))‖ ^ 2 := by
  rw [inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint, ← rowMajorLinearIsometry_transpose_mul,
    LinearIsometryEquiv.symm_apply_apply]

/-- Weight-site filter characterization: $\mathrm{NTK}_S(\mathrm{err}) = 0$ holds if and only if
$V^\top \mathrm{adj} = 0$, removing all adjoint components orthogonal to the column space of
$V$. -/
theorem ntk_apply_eq_zero_iff_transpose_mul_coreAdjointState_eq_zero
    (P_core : Matrix κ ν ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) (err : S) :
    P_core.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_core)) err = 0 ↔
      Vᵀ * coreAdjointState P_core err = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hsq : ‖Vᵀ * coreAdjointState P_core err‖ ^ 2 = 0 := by
      rw [← inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint, h0, inner_zero_left]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · simp only [ContinuousLinearMap.comp_apply, kroneckerCoreCLM_apply, ← coreAdjointState_def,
      Matrix.mul_assoc, h0, Matrix.mul_zero]
    exact map_zero P_core

/-- **Adjoint Alignment for Weight-Based Global-State NTK**: specializing self-referential bias to
`globalNTK F h x W` and `globalError L h` for any locally well-posed weight-based model. -/
theorem inner_globalNTK_globalError_eq_frobenius_norm_sq_weightSite_adjoint
    {F : S → X → Matrix ν μ ℝ → S} {L : S → ℝ}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    ⟪globalNTK F h x W (globalError L h), globalError L h⟫ =
      ‖Vᵀ * coreAdjointState (corePropagator G_h G_V h V x W) (globalError L h)‖ ^ 2 := by
  rw [globalNTK_eq_corePropagator_kroneckerCore hGh hGV hV₀ hVDiff hVSol hFEq hBV hInv]
  exact inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint _ V _

/-- Vanishing criterion for the first-order gradient-descent state update on a weight-based model:
`globalNTK F h x W (globalError L h) = 0` if and only if
`Vᵀ * coreAdjointState (corePropagator G_h G_V h V x W) (globalError L h) = 0`. -/
theorem globalNTK_globalError_eq_zero_iff
    {F : S → X → Matrix ν μ ℝ → S} {L : S → ℝ}
    {G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S}
    {G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ}
    {VHat : S × Matrix ν μ ℝ → Matrix κ μ ℝ}
    {h : S} {V : Matrix κ μ ℝ} {x : X} {W : Matrix ν μ ℝ}
    (hGh : DifferentiableAt ℝ (uncurriedAugMap G_h x) (mkAugmentedState h V (V * Wᵀ)))
    (hGV : DifferentiableAt ℝ (uncurriedAugMap G_V x) (mkAugmentedState h V (V * Wᵀ)))
    (hV₀ : VHat (h, W) = V) (hVDiff : DifferentiableAt ℝ VHat (h, W))
    (hVSol : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W), G_V p.1 (VHat p) (VHat p * p.2ᵀ) x = 0)
    (hFEq : ∀ᶠ p : S × Matrix ν μ ℝ in 𝓝 (h, W),
      F p.1 x p.2 = G_h p.1 (VHat p) (VHat p * p.2ᵀ) x)
    (hBV : (weightSiteBlockJacobian G_V h V x W).IsInvertible)
    (hInv : (stateJacobian F h x W).IsInvertible) :
    globalNTK F h x W (globalError L h) = 0 ↔
      Vᵀ * coreAdjointState (corePropagator G_h G_V h V x W) (globalError L h) = 0 := by
  rw [globalNTK_eq_corePropagator_kroneckerCore hGh hGV hV₀ hVDiff hVSol hFEq hBV hInv]
  exact ntk_apply_eq_zero_iff_transpose_mul_coreAdjointState_eq_zero _ V _

end AdjointAlignment

end Papers.arxiv_2605_08746
