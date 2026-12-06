module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2607_25950.Bump
public import Papers.arxiv_2607_25950.WeakKoopman

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Deterministic Linear Systems and Diagonalized WEDMD Pencil Identities

This module formalizes the deterministic linear-system analysis from Section 2.3 (ll. 319–356)
of Christopher W. Curtis and David M. Bortz, *Weak-form Extended Dynamic Mode Decomposition*
(`arXiv:2607.25950v1`):

1. **Linear ODE flow and canonical coordinate dictionary**: `linearSystemFlow`
   ($\mathbf{y}(t) = e^{t \mathbf{A}} \mathbf{x}$) as a smooth semiflow solving
   $\dot{\mathbf{y}} = \mathbf{A} \mathbf{y}$ on `EuclideanSpace ℝ (Fin d)`, together with the
   canonical coordinate observable dictionary `canonicalCoordDict` ($f_l(\mathbf{x}) = x_l$).
2. **Exact weak-form matrix identity and exact Koopman recovery**: for any $C^1$ test functions
   vanishing at $0$ and $t_f$, the continuous-time WEDMD Gram and derivative matrices satisfy
   $\mathbf{D} = -\mathbf{G} \mathbf{A}^T$. Under full column rank
   (`Function.Injective G.mulVec`), Moore–Penrose reduction recovers $\mathbf{G}^+ \mathbf{D} =
   -\mathbf{A}^T$, $-(\mathbf{G}^+ \mathbf{D})^T = \mathbf{A}$, and the exact Koopman propagator
   $e^{-t (\mathbf{G}^+ \mathbf{D})^T} = e^{t \mathbf{A}}$.
3. **Diagonalizable systems and rescaled bump formulas**: under $\mathbf{A} = \mathbf{V}
   \boldsymbol{\Lambda} \mathbf{V}^{-1}$ with $\tilde{\mathbf{x}} = \mathbf{V}^{-1} \mathbf{x}$,
   establishes $\mathbf{G} = \tilde{\mathbf{G}} \mathbf{V}^T$,
   $\mathbf{D} = \tilde{\mathbf{D}} \mathbf{V}^T$, the transformed pencil equivalence
   $\mathbf{G} \mathbf{W} \boldsymbol{\Lambda} = -\mathbf{D} \mathbf{W} \iff
   \tilde{\mathbf{G}} \tilde{\mathbf{W}} \boldsymbol{\Lambda} = -\tilde{\mathbf{D}}
   \tilde{\mathbf{W}}$ with $\tilde{\mathbf{W}} = \mathbf{V}^T \mathbf{W}$, the explicit rescaled
   bump integrals on $[-1, 1]$, the modal relation $\tilde{\mathbf{D}}_{kn} =
   -\lambda_n \tilde{\mathbf{G}}_{kn}$, a concrete $2 \times 2$ full-rank witness, and an explicit
   counterexample refuting the index typos $\tilde{x}_j$ and $e^{\lambda_j c_k}$ on ll. 348–349.

## Main declarations

- `canonicalCoordDict`, `linearSystemFlow`, `isSemiflow_linearSystemFlow`,
  `hasDerivAt_linearSystemFlow`.
- `wedmdDerivMatrix_linearSystem_eq`, `wedmdDerivMatrix_linearSystem_eq_real`,
  `pinv_gram_mul_deriv_linearSystem_eq`, `neg_transpose_pinv_gram_mul_deriv_linearSystem_eq`,
  `exp_linearSystem_recovered_eq`, `linearSystem_pencil_of_transpose_eigenvector`.
- `linearDiagCoord`, `wedmdDiagGram`, `wedmdDiagDeriv`,
  `wedmdGramMatrix_linearSystem_eq_diag_mul_transpose`,
  `wedmdDerivMatrix_linearSystem_eq_diag_mul_transpose`,
  `linearSystem_pencil_iff_diag_pencil`, `wedmdDiagGram_testFunc_eq`,
  `wedmdDiagDeriv_testFunc_eq`, `wedmdDiagDeriv_eq_neg_lam_mul_diagGram`.
- `linearSystem_two_by_two_joint_witness`,
  `wedmdGramMatrix_pinv_deriv_typo_counterexample`,
  `wedmdDiagDeriv_index_typo_counterexample`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.1, full-column-rank Moore–Penrose reduction and prose slip `D.pinv` vs. `G.pinv`
  (l. 258): `wedmdGramMatrix_pinv_deriv_typo_counterexample`.
- Section 2.3, linear system $\dot{\mathbf{y}} = \mathbf{A} \mathbf{y}$ and canonical observables
  $f_l(\mathbf{x}) = x_l$ (ll. 320–327, 355–356): `canonicalCoordDict`, `linearSystemFlow`,
  `isSemiflow_linearSystemFlow`, `hasDerivAt_linearSystemFlow`, `wedmdDerivMatrix_linearSystem_eq`,
  `pinv_gram_mul_deriv_linearSystem_eq`, `exp_linearSystem_recovered_eq`.
- Section 2.3, diagonalizable reduction $\mathbf{A} = \mathbf{V} \boldsymbol{\Lambda}
  \mathbf{V}^{-1}$, $\tilde{\mathbf{G}}, \tilde{\mathbf{D}}$, rescaled bump formulas, and
  $\tilde{\mathbf{D}}_{kn} = -\lambda_n \tilde{\mathbf{G}}_{kn}$ (ll. 329–354):
  `linearDiagCoord`, `wedmdDiagGram`, `wedmdDiagDeriv`,
  `wedmdGramMatrix_linearSystem_eq_diag_mul_transpose`,
  `wedmdDerivMatrix_linearSystem_eq_diag_mul_transpose`, `linearSystem_pencil_iff_diag_pencil`,
  `wedmdDiagGram_testFunc_eq`, `wedmdDiagDeriv_testFunc_eq`,
  `wedmdDiagDeriv_eq_neg_lam_mul_diagGram`.

## Formalization Notes

- In `arXiv:2607.25950v1`, Section 2.1 (p. 6, l. 258), the prose following
  $\mathbf{G}^{-P}\mathbf{D}\mathbf{w} = -\lambda\mathbf{w}$ states that $\mathbf{G}^{-P}$ is the
  Moore–Penrose pseudoinverse of $\mathbf{D}$ rather than $\mathbf{G}$
  (`wedmdGramMatrix_pinv_deriv_typo_counterexample`).
- In `arXiv:2607.25950v1`, Section 2.3 (p. 7, ll. 348–349), the displayed entry formulas for
  $\tilde{\mathbf{D}}_{kn}$ contain two typographical index slips: $\tilde{x}_j$ on l. 348 and
  $e^{\lambda_j c_k}$ on l. 349 instead of $\tilde{x}_n$ and $e^{\lambda_n c_k}$
  (`wedmdDiagDeriv_testFunc_eq`, `wedmdDiagDeriv_index_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2607_25950

open Dynamics Matrix MeasureTheory Set WithLp
open scoped Topology

/-! ### 1. Linear ODE Flow and Canonical Coordinate Dictionary -/

section LinearFlowAndDict

/-- Canonical coordinate observable dictionary $f_l(\mathbf{x}) = x_l$ lifted into `[RCLike 𝕜]`.
-/
@[nolint defsWithUnderscore]
def canonicalCoordDict {d : ℕ} (𝕜 : Type*) [RCLike 𝕜] (x : EuclideanSpace ℝ (Fin d))
    (l : Fin d) : 𝕜 :=
  algebraMap ℝ 𝕜 (x l)

lemma canonicalCoordDict_def {d : ℕ} (𝕜 : Type*) [RCLike 𝕜] (x : EuclideanSpace ℝ (Fin d))
    (l : Fin d) :
    canonicalCoordDict 𝕜 x l = algebraMap ℝ 𝕜 (x l) := by rfl

@[simp, grind =] lemma canonicalCoordDict_apply {d : ℕ} (𝕜 : Type*) [RCLike 𝕜]
    (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    canonicalCoordDict 𝕜 x l = algebraMap ℝ 𝕜 (x l) := by rfl

lemma canonicalCoordDict_real_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    canonicalCoordDict ℝ x l = x l := by rfl

/-- Exact continuous-time linear ODE trajectory $\Phi_t(\mathbf{x}) = e^{t \mathbf{A}}
\mathbf{x}$ on `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def linearSystemFlow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin (NormedSpace.exp (t • A)) x

lemma linearSystemFlow_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearSystemFlow A t x = Matrix.toEuclideanLin (NormedSpace.exp (t • A)) x := by rfl

@[simp, grind =] lemma linearSystemFlow_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    linearSystemFlow A t x i = (NormedSpace.exp (t • A) *ᵥ ⇑x) i := by
  simp [linearSystemFlow_def, Matrix.toLpLin_apply]

@[simp] lemma linearSystemFlow_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : linearSystemFlow A 0 x = x := by
  simp [linearSystemFlow_def]

/-- Matrix multiplication compatibility for `Matrix.toEuclideanLin`:
`toEuclideanLin (M * N) x = toEuclideanLin M (toEuclideanLin N x)`. -/
lemma toEuclideanLin_mul_apply {d m n : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Flow semigroup law $e^{(s + t)\mathbf{A}} \mathbf{x} = e^{s \mathbf{A}}
(e^{t \mathbf{A}} \mathbf{x})$. -/
theorem linearSystemFlow_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearSystemFlow A (s + t) x = linearSystemFlow A s (linearSystemFlow A t x) := by
  have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  rw [linearSystemFlow_def, add_smul, Matrix.exp_add_of_commute _ _ hcomm, toEuclideanLin_mul_apply]
  rfl

/-- `linearSystemFlow A` is a dynamical semiflow on `EuclideanSpace ℝ (Fin d)`. -/
theorem isSemiflow_linearSystemFlow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Semigroup.IsSemiflow (linearSystemFlow A) :=
  ⟨linearSystemFlow_zero A, fun s t _ _ x ↦ linearSystemFlow_add A s t x⟩

private lemma hasDerivAt_matrixExp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  open scoped Matrix.Norms.Operator in
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  have hcomm : Commute A (NormedSpace.exp (t • A)) :=
    ((Commute.refl A).smul_right t).exp_right
  simpa only [hcomm.eq] using hderiv

/-- Continuous dependence of `t ↦ linearSystemFlow A t x` on $\mathbb{R}$. -/
theorem continuous_linearSystemFlow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Continuous (fun t : ℝ ↦ linearSystemFlow A t x) := by
  open scoped Matrix.Norms.Operator in
  have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous
  have hcoord : Continuous (fun t (i : Fin d) ↦ ∑ j : Fin d, NormedSpace.exp (t • A) i j * x j) :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      (hexp.matrix_elem i j).mul continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hcoord

/-- `linearSystemFlow A · x` satisfies the linear ODE $\dot{\mathbf{y}}(t) =
\mathbf{A}\mathbf{y}(t)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_linearSystemFlow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linearSystemFlow A s x)
      (Matrix.toEuclideanLin A (linearSystemFlow A t x)) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap :=
        { toFun := fun M ↦ Matrix.toEuclideanLin M x
          map_add' := fun M N ↦ by ext i; simp [Matrix.toLpLin_apply]
          map_smul' := fun r M ↦ by ext i; simp [Matrix.toLpLin_apply] }
      cont := by
        have hc : Continuous (fun (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) ↦
            ∑ j : Fin d, M i j * x j) :=
          continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
            (continuous_id.matrix_elem i j).mul continuous_const
        exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc }
  refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrixExp_smul A t)).congr_deriv ?_
  change Matrix.toEuclideanLin (A * NormedSpace.exp (t • A)) x =
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin (NormedSpace.exp (t • A)) x)
  exact toEuclideanLin_mul_apply A (NormedSpace.exp (t • A)) x

/-- Entrywise derivative along the linear ODE trajectory:
$\frac{d}{dt}(e^{t A} x)_l = \sum_m A_{l m} (e^{t A} x)_m$. -/
theorem hasDerivAt_canonicalCoordDict_linearSystemFlow {d : ℕ} (𝕜 : Type*) [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ canonicalCoordDict 𝕜 (linearSystemFlow A s x) l)
      (∑ m : Fin d, algebraMap ℝ 𝕜 (A l m) *
        canonicalCoordDict 𝕜 (linearSystemFlow A t x) m) t := by
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝕜 :=
    (RCLike.ofRealCLM (K := 𝕜)).comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  refine (P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearSystemFlow A x t)).congr_deriv ?_
  change algebraMap ℝ 𝕜 ((Matrix.toEuclideanLin A (linearSystemFlow A t x)) l) = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, canonicalCoordDict]

/-- Continuity of `t ↦ canonicalCoordDict 𝕜 (linearSystemFlow A t x)` on $\mathbb{R}$. -/
theorem continuous_canonicalCoordDict_linearSystemFlow {d : ℕ} (𝕜 : Type*) [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ canonicalCoordDict 𝕜 (linearSystemFlow A t x)) :=
  continuous_pi fun l ↦ RCLike.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).comp (continuous_linearSystemFlow A x))

/-- Koopman generator action on canonical coordinate observables along `Matrix.toEuclideanLin A`:
$(\mathcal{L}_A f_l)(x) = (A x)_l = \sum_m A_{l m} f_m(x)$. -/
theorem vecFieldKoopmanGen_canonicalCoordDict {d : ℕ} (𝕜 : Type*) [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    vecFieldKoopmanGen (Matrix.toEuclideanLin A)
        (fun z ↦ canonicalCoordDict 𝕜 z l) x =
      ∑ m : Fin d, algebraMap ℝ 𝕜 (A l m) * canonicalCoordDict 𝕜 x m := by
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝕜 :=
    (RCLike.ofRealCLM (K := 𝕜)).comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  have hP_eq : (fun z ↦ canonicalCoordDict 𝕜 z l) = ⇑P := by rfl
  rw [hP_eq, vecFieldKoopmanGen_eq_of_hasFDerivAt (P.hasFDerivAt (x := x))]
  change algebraMap ℝ 𝕜 ((Matrix.toEuclideanLin A x) l) = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]

end LinearFlowAndDict

/-! ### 2. Exact Weak-Form Matrix Identity $D = -G A^T$ and Exact Koopman Recovery -/

section DeterministicLinearRecovery

open scoped ComplexOrder

/-- **Exact WEDMD linear-system identity ($\mathbf{D} = -\mathbf{G}\mathbf{A}^T$).** For any
linear ODE $\dot{\mathbf{y}} = \mathbf{A}\mathbf{y}$ on `EuclideanSpace ℝ (Fin d)`, canonical
coordinate observables $f_l(\mathbf{x}) = x_l$, and any $C^1$ test functions $\psi_k$ vanishing at
$0$ and $t_f$, the continuous-time WEDMD derivative and Gram matrices satisfy
`D = -(G * Aᵀ.map (algebraMap ℝ 𝕜))`. -/
theorem wedmdDerivMatrix_linearSystem_eq {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {tf : ℝ} {ψ : κ → ℝ → ℝ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0) :
    wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) =
      -(wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) *
        (Aᵀ).map (algebraMap ℝ 𝕜)) := by
  let y := fun t ↦ linearSystemFlow A t x
  ext k l
  rw [wedmdDerivMatrix_apply, Matrix.neg_apply, Matrix.mul_apply]
  have hy_cont : Continuous (fun t ↦ canonicalCoordDict 𝕜 (y t)) :=
    continuous_canonicalCoordDict_linearSystemFlow 𝕜 A x
  have hterm : ∀ m : Fin d,
      wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) y k m *
        ((Aᵀ).map (algebraMap ℝ 𝕜)) m l =
      ∫ t in (0 : ℝ)..tf,
        (ψ k t) • (algebraMap ℝ 𝕜 (A l m) * canonicalCoordDict 𝕜 (y t) m) := by
    intro m
    rw [wedmdGramMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_mul_assoc, mul_comm (canonicalCoordDict 𝕜 (y t) m) (algebraMap ℝ 𝕜 (A l m))]
  have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable
        (fun t ↦ (ψ k t) • (algebraMap ℝ 𝕜 (A l m) * canonicalCoordDict 𝕜 (y t) m)) volume 0 tf :=
    fun m _ ↦ ((hψ k).continuous.smul (continuous_const.mul ((continuous_apply m).comp hy_cont)))
      |>.intervalIntegrable 0 tf
  have hsum_int :
      ∑ m : Fin d, wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) y k m *
        ((Aᵀ).map (algebraMap ℝ 𝕜)) m l =
      ∫ t in (0 : ℝ)..tf,
        (ψ k t) • ∑ m : Fin d, algebraMap ℝ 𝕜 (A l m) * canonicalCoordDict 𝕜 (y t) m := by
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum hint_m]
    exact intervalIntegral.integral_congr fun t _ ↦ (Finset.smul_sum).symm
  rw [hsum_int]
  let g : ℝ → 𝕜 := fun t ↦ canonicalCoordDict 𝕜 (y t) l
  let g' : ℝ → 𝕜 := fun t ↦ ∑ m : Fin d, algebraMap ℝ 𝕜 (A l m) * canonicalCoordDict 𝕜 (y t) m
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    hasDerivAt_canonicalCoordDict_linearSystemFlow 𝕜 A x l
  have hprod_deriv : ∀ t ∈ uIcc 0 tf,
      HasDerivAt (fun s ↦ (ψ k s) • g s) ((deriv (ψ k) t) • g t + (ψ k t) • g' t) t := by
    intro t _
    exact (((hψ k).differentiable_one t).hasDerivAt.smul (hg_deriv t)).congr_deriv (add_comm _ _)
  have hg'_cont : Continuous g' :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul ((continuous_apply m).comp hy_cont)
  have hint1 : IntervalIntegrable (fun t ↦ (deriv (ψ k) t) • g t) volume 0 tf :=
    ((hψ k).continuous_deriv_one.smul ((continuous_apply l).comp hy_cont)).intervalIntegrable 0 tf
  have hint2 : IntervalIntegrable (fun t ↦ (ψ k t) • g' t) volume 0 tf :=
    ((hψ k).continuous.smul hg'_cont).intervalIntegrable 0 tf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  rw [hψtf k, hψ0 k, zero_smul, zero_smul, sub_self, intervalIntegral.integral_add hint1 hint2]
    at hftc
  exact eq_neg_of_add_eq_zero_left hftc

/-- Real-valued specialization of `wedmdDerivMatrix_linearSystem_eq`: $\mathbf{D} =
-\mathbf{G}\mathbf{A}^T$. -/
theorem wedmdDerivMatrix_linearSystem_eq_real {d : ℕ} {κ : Type*}
    {tf : ℝ} {ψ : κ → ℝ → ℝ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0) :
    wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) =
      -(wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) * Aᵀ) := by
  simpa using wedmdDerivMatrix_linearSystem_eq (𝕜 := ℝ) A x hψ hψ0 hψtf

/-- **Moore–Penrose recovery of $-\mathbf{A}^T$ from $(\mathbf{G}, \mathbf{D})$.** When the
continuous-time Gram matrix $\mathbf{G}$ has full column rank (`Function.Injective G.mulVec`),
`G.pinv * D = -(Aᵀ).map (algebraMap ℝ 𝕜)`. -/
theorem pinv_gram_mul_deriv_linearSystem_eq {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [Fintype κ] [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (hG : Function.Injective
      (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).mulVec) :
    (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).pinv *
        wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) =
      -((Aᵀ).map (algebraMap ℝ 𝕜)) := by
  rw [wedmdDerivMatrix_linearSystem_eq A x hψ hψ0 hψtf, Matrix.mul_neg, ← Matrix.mul_assoc,
    pinv_mul_self_of_mulVec_injective hG, Matrix.one_mul]

/-- **Exact state-matrix recovery $\mathbf{A} = -(\mathbf{G}^+ \mathbf{D})^T$.** Under full column
rank of $\mathbf{G}$, transposing and negating `G.pinv * D` recovers `A` identically. -/
theorem neg_transpose_pinv_gram_mul_deriv_linearSystem_eq {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [Fintype κ] [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (hG : Function.Injective
      (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).mulVec) :
    -((wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).pinv *
        wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x))ᵀ =
      A.map (algebraMap ℝ 𝕜) := by
  rw [pinv_gram_mul_deriv_linearSystem_eq A x hψ hψ0 hψtf hG, Matrix.transpose_neg, neg_neg,
    ← Matrix.transpose_map, Matrix.transpose_transpose]

/-- **Exact Koopman propagator recovery $e^{-t(\mathbf{G}^+ \mathbf{D})^T} = e^{t \mathbf{A}}$.**
Under full column rank of $\mathbf{G}$ and vanishing boundary conditions on $\psi_k$, the
continuous-time WEDMD method recovers the exact matrix exponential flow propagator for all
$t \in \mathbb{R}$. -/
theorem exp_linearSystem_recovered_eq {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [Fintype κ] [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (hG : Function.Injective
      (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).mulVec)
    (t : ℝ) :
    NormedSpace.exp (t • (-((wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜)
        (fun s ↦ linearSystemFlow A s x)).pinv *
        wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun s ↦ linearSystemFlow A s x))ᵀ)) =
      NormedSpace.exp (t • A.map (algebraMap ℝ 𝕜)) := by
  rw [neg_transpose_pinv_gram_mul_deriv_linearSystem_eq A x hψ hψ0 hψtf hG]

/-- Real-valued exact Koopman flow recovery: the reconstructed propagator
`exp (t • -(G.pinv * D)ᵀ)` acts on every state `z` identically to `linearSystemFlow A t z`. -/
theorem linearSystemFlow_eq_recovered_exp {d : ℕ} {κ : Type*} [Fintype κ]
    {tf : ℝ} {ψ : κ → ℝ → ℝ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (hG : Function.Injective
      (wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x)).mulVec)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (NormedSpace.exp (t • (-((wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
        (fun s ↦ linearSystemFlow A s x)).pinv *
        wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun s ↦ linearSystemFlow A s x))ᵀ))) z =
      linearSystemFlow A t z := by
  rw [exp_linearSystem_recovered_eq (𝕜 := ℝ) A x hψ hψ0 hψtf hG t]
  simp [linearSystemFlow_def]

/-- Any eigenvector $\mathbf{w}$ of $\mathbf{A}^T$ with eigenvalue $\lambda$ defines a linear
Koopman generator eigenfunction $g(\mathbf{z}) = \sum_l w_l z_l$, solves the continuous-time WEDMD
pencil $\lambda \mathbf{G} \mathbf{w} = -\mathbf{D} \mathbf{w}$, and under full column rank of
$\mathbf{G}$ solves $(\mathbf{G}^+ \mathbf{D}) \mathbf{w} = (-\lambda)\mathbf{w}$. -/
theorem linearSystem_pencil_of_transpose_eigenvector {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [Fintype κ] [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    {w : Fin d → 𝕜} {lam : 𝕜}
    (heig : (Aᵀ).map (algebraMap ℝ 𝕜) *ᵥ w = lam • w) :
    Semigroup.IsKoopmanGenEigenfunction (linearSystemFlow A)
        (fun z ↦ ∑ l : Fin d, w l * canonicalCoordDict 𝕜 z l) lam ∧
      lam • (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) *ᵥ w) =
        -(wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) *ᵥ w) ∧
      (Function.Injective
        (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).mulVec →
          ((wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)).pinv *
            wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)) *ᵥ w =
              (-lam) • w) := by
  let G := wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)
  let D := wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝕜 :=
    ∑ l : Fin d, w l • ((RCLike.ofRealCLM (K := 𝕜)).comp (EuclideanSpace.proj (𝕜 := ℝ) l))
  have hL_ev_pt : ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ l : Fin d, w l * canonicalCoordDict 𝕜 u l = L u := fun u ↦ by
    simp [L, smul_eq_mul]
  have hgen : ∀ z, L (Matrix.toEuclideanLin A z) = lam * L z := by
    intro z
    have hL_ev : L (Matrix.toEuclideanLin A z) =
        ∑ l : Fin d, w l * algebraMap ℝ 𝕜 ((Matrix.toEuclideanLin A z) l) := by
      simp [L, smul_eq_mul]
    have hlhs : ∑ l : Fin d, w l * algebraMap ℝ 𝕜 ((Matrix.toEuclideanLin A z) l) =
        ∑ m : Fin d, ((Aᵀ).map (algebraMap ℝ 𝕜) *ᵥ w) m * canonicalCoordDict 𝕜 z m := by
      simp_rw [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum,
        canonicalCoordDict_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.map_apply, Matrix.transpose_apply, mul_comm]
    rw [hL_ev, hlhs, heig, ← hL_ev_pt z]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hiseig : Semigroup.IsKoopmanGenEigenfunction (linearSystemFlow A)
      (fun z ↦ ∑ l : Fin d, w l * canonicalCoordDict 𝕜 z l) lam := by
    refine Semigroup.isKoopmanGenEigenfunction_iff_forall.mpr fun z ↦ ?_
    simp_rw [hL_ev_pt]
    have hderiv := (L.hasFDerivAt (x := linearSystemFlow A 0 z)).comp_hasDerivAt 0
      (hasDerivAt_linearSystemFlow A z 0)
    rw [linearSystemFlow_zero, hgen z] at hderiv
    exact hderiv.hasDerivWithinAt
  have hpencil : lam • (G *ᵥ w) = -(D *ᵥ w) := by
    have hD : D = -(G * (Aᵀ).map (algebraMap ℝ 𝕜)) :=
      wedmdDerivMatrix_linearSystem_eq A x hψ hψ0 hψtf
    rw [hD, Matrix.neg_mulVec, neg_neg, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  exact ⟨hiseig, hpencil, fun hG ↦ pinv_mul_mulVec_eq_neg_smul_of_pencil hG hpencil⟩

end DeterministicLinearRecovery

/-! ### 3. Diagonalizable Linear Systems and Rescaled Bump Integrals -/

section DiagonalizableLinearSystems

/-- Modal initial-coordinate vector $\tilde{\mathbf{x}} = \mathbf{V}^{-1}\mathbf{x}$ for a
similarity diagonalization $\mathbf{A} = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def linearDiagCoord {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] (V : Matrix (Fin d) (Fin d) 𝕜)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → 𝕜 :=
  V⁻¹ *ᵥ fun i ↦ canonicalCoordDict 𝕜 x i

lemma linearDiagCoord_def {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] (V : Matrix (Fin d) (Fin d) 𝕜)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearDiagCoord V x = V⁻¹ *ᵥ fun i ↦ canonicalCoordDict 𝕜 x i := by rfl

@[simp, grind =] lemma linearDiagCoord_apply {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (V : Matrix (Fin d) (Fin d) 𝕜) (x : EuclideanSpace ℝ (Fin d)) (n : Fin d) :
    linearDiagCoord V x n = (V⁻¹ *ᵥ fun i ↦ canonicalCoordDict 𝕜 x i) n := by rfl

/-- Diagonalized weak Gram matrix $\tilde{\mathbf{G}} = \int_0^{t_f} \boldsymbol{\Psi}(t)
\tilde{\mathbf{x}}^T e^{\boldsymbol{\Lambda} t}\,dt$ with entries
$\tilde{\mathbf{G}}_{k n} = \int_0^{t_f} \psi_k(t)\,\tilde{x}_n e^{\lambda_n t}\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDiagGram {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (tf : ℝ) (ψ : κ → ℝ → ℝ) (lam xTilde : Fin d → 𝕜) : Matrix κ (Fin d) 𝕜 :=
  Matrix.of fun k n ↦ ∫ t in (0 : ℝ)..tf, (ψ k t) • (xTilde n * NormedSpace.exp ((t : 𝕜) * lam n))

lemma wedmdDiagGram_def {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (tf : ℝ) (ψ : κ → ℝ → ℝ) (lam xTilde : Fin d → 𝕜) :
    wedmdDiagGram tf ψ lam xTilde =
      Matrix.of fun k n ↦
        ∫ t in (0 : ℝ)..tf, (ψ k t) • (xTilde n * NormedSpace.exp ((t : 𝕜) * lam n)) := by rfl

@[simp, grind =] lemma wedmdDiagGram_apply {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (tf : ℝ) (ψ : κ → ℝ → ℝ) (lam xTilde : Fin d → 𝕜) (k : κ) (n : Fin d) :
    wedmdDiagGram tf ψ lam xTilde k n =
      ∫ t in (0 : ℝ)..tf, (ψ k t) • (xTilde n * NormedSpace.exp ((t : 𝕜) * lam n)) := by rfl

/-- Diagonalized weak derivative matrix $\tilde{\mathbf{D}} = \int_0^{t_f}
\dot{\boldsymbol{\Psi}}(t) \tilde{\mathbf{x}}^T e^{\boldsymbol{\Lambda} t}\,dt$ with entries
$\tilde{\mathbf{D}}_{k n} = \int_0^{t_f} \dot{\psi}_k(t)\,\tilde{x}_n e^{\lambda_n t}\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDiagDeriv {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (tf : ℝ) (ψ : κ → ℝ → ℝ) (lam xTilde : Fin d → 𝕜) : Matrix κ (Fin d) 𝕜 :=
  Matrix.of fun k n ↦
    ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • (xTilde n * NormedSpace.exp ((t : 𝕜) * lam n))

lemma wedmdDiagDeriv_def {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (tf : ℝ) (ψ : κ → ℝ → ℝ) (lam xTilde : Fin d → 𝕜) :
    wedmdDiagDeriv tf ψ lam xTilde =
      Matrix.of fun k n ↦
        ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • (xTilde n * NormedSpace.exp ((t : 𝕜) * lam n)) := by
  rfl

@[simp, grind =] lemma wedmdDiagDeriv_apply {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (tf : ℝ) (ψ : κ → ℝ → ℝ) (lam xTilde : Fin d → 𝕜) (k : κ) (n : Fin d) :
    wedmdDiagDeriv tf ψ lam xTilde k n =
      ∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • (xTilde n * NormedSpace.exp ((t : 𝕜) * lam n)) := by rfl

/-- Similarity exponential formula: if `A.map (algebraMap ℝ 𝕜) = V * diagonal lam * V⁻¹` with
`IsUnit V`, then `exp (t • A.map (algebraMap ℝ 𝕜)) = V * diagonal (fun n ↦ exp ((t : 𝕜) * lam n))
* V⁻¹`. -/
theorem linearSystem_exp_conj {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) 𝕜) (lam : Fin d → 𝕜)
    (hV : IsUnit V) (hdiag : A.map (algebraMap ℝ 𝕜) = V * Matrix.diagonal lam * V⁻¹) (t : ℝ) :
    NormedSpace.exp (t • A.map (algebraMap ℝ 𝕜)) =
      V * Matrix.diagonal (fun n ↦ NormedSpace.exp ((t : 𝕜) * lam n)) * V⁻¹ := by
  have hcoe : ∀ M : Matrix (Fin d) (Fin d) 𝕜, t • M = (t : 𝕜) • M := fun M ↦ by
    ext i j; simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hsmul : t • A.map (algebraMap ℝ 𝕜) = V * (t • Matrix.diagonal lam) * V⁻¹ := by
    rw [hdiag, hcoe, hcoe, ← smul_mul_assoc, ← mul_smul_comm]
  have hdiag_smul : t • Matrix.diagonal lam = Matrix.diagonal (fun n ↦ (t : 𝕜) * lam n) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [hsmul, hdiag_smul, Matrix.exp_conj V (Matrix.diagonal fun n ↦ (t : 𝕜) * lam n) hV,
    Matrix.exp_diagonal, Pi.exp_def]

open scoped Matrix.Norms.Operator in
private lemma matrix_exp_map_ofReal {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (NormedSpace.exp M).map (algebraMap ℝ 𝕜) = NormedSpace.exp (M.map (algebraMap ℝ 𝕜)) := by
  let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) 𝕜 :=
    (algebraMap ℝ 𝕜).mapMatrix
  have hf_cont : Continuous f := continuous_pi fun i ↦ continuous_pi fun j ↦
    RCLike.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have hf_smul : ∀ (c : ℝ) (X : Matrix (Fin d) (Fin d) ℝ), f (c • X) = c • f X := by
    intro c X; ext i j
    simp [f, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hsum1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map f hf_cont
  have hsum2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f M)
  have hcongr : (f ∘ fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • M ^ n) =
      fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (f M) ^ n := by
    ext n i j; simp [hf_smul, map_pow]
  rw [hcongr] at hsum1
  exact hsum1.unique hsum2

/-- Trajectory coordinate identity under diagonalization: for every $t \in \mathbb{R}$,
`canonicalCoordDict 𝕜 (linearSystemFlow A t x) l = ∑ n, V l n * (xTilde n * exp ((t : 𝕜) * lam n))`.
-/
theorem canonicalCoordDict_linearSystemFlow_eq_diag {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) 𝕜) (lam : Fin d → 𝕜)
    (hV : IsUnit V) (hdiag : A.map (algebraMap ℝ 𝕜) = V * Matrix.diagonal lam * V⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (l : Fin d) :
    canonicalCoordDict 𝕜 (linearSystemFlow A t x) l =
      ∑ n : Fin d, V l n * (linearDiagCoord V x n * NormedSpace.exp ((t : 𝕜) * lam n)) := by
  have hsmul_map : (t • A).map (algebraMap ℝ 𝕜) = t • A.map (algebraMap ℝ 𝕜) := by
    ext i j; simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hmap_exp : (NormedSpace.exp (t • A)).map (algebraMap ℝ 𝕜) =
      NormedSpace.exp (t • A.map (algebraMap ℝ 𝕜)) := by
    rw [matrix_exp_map_ofReal, hsmul_map]
  have hvec : (fun i ↦ canonicalCoordDict 𝕜 (linearSystemFlow A t x) i) =
      (NormedSpace.exp (t • A)).map (algebraMap ℝ 𝕜) *ᵥ (fun i ↦ canonicalCoordDict 𝕜 x i) := by
    ext i
    simp [linearSystemFlow_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, canonicalCoordDict]
  have hdiag_mv :
      (Matrix.diagonal (fun n ↦ NormedSpace.exp ((t : 𝕜) * lam n)) *ᵥ linearDiagCoord V x) =
      fun n ↦ NormedSpace.exp ((t : 𝕜) * lam n) * linearDiagCoord V x n := by
    ext n; simp [Matrix.mulVec_diagonal]
  have hrow := congrFun hvec l
  rw [hmap_exp, linearSystem_exp_conj A V lam hV hdiag t, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hrow
  change _ = (V *ᵥ (Matrix.diagonal (fun n ↦ NormedSpace.exp ((t : 𝕜) * lam n)) *ᵥ
    linearDiagCoord V x)) l at hrow
  rw [hdiag_mv] at hrow
  refine hrow.trans ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma wedmdMatrix_linearSystem_eq_diag_mul_transpose_aux {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [RCLike 𝕜] {tf : ℝ} {φ : κ → ℝ → ℝ} (hφ : ∀ k : κ, Continuous (φ k))
    (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) 𝕜) (lam : Fin d → 𝕜)
    (hV : IsUnit V) (hdiag : A.map (algebraMap ℝ 𝕜) = V * Matrix.diagonal lam * V⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..tf,
        (φ k t) • canonicalCoordDict 𝕜 (linearSystemFlow A t x) l) =
      (Matrix.of fun k n ↦ ∫ t in (0 : ℝ)..tf,
        (φ k t) • (linearDiagCoord V x n * NormedSpace.exp ((t : 𝕜) * lam n))) * Vᵀ := by
  ext k l
  rw [Matrix.of_apply, Matrix.mul_apply]
  have hcongr : (fun t : ℝ ↦ (φ k t) • canonicalCoordDict 𝕜 (linearSystemFlow A t x) l) =
      fun t ↦ ∑ n : Fin d, V l n * ((φ k t) •
        (linearDiagCoord V x n * NormedSpace.exp ((t : 𝕜) * lam n))) := by
    ext t
    rw [canonicalCoordDict_linearSystemFlow_eq_diag A V lam hV hdiag x t l, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
    ring
  have hint_n : ∀ n ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable (fun t ↦ V l n * ((φ k t) •
        (linearDiagCoord V x n * NormedSpace.exp ((t : 𝕜) * lam n)))) volume 0 tf := by
    intro n _
    have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) * lam n)) :=
      NormedSpace.exp_continuous.comp ((RCLike.continuous_ofReal).mul continuous_const)
    exact (continuous_const.mul ((hφ k).smul (continuous_const.mul hexp_cont))).intervalIntegrable
      0 tf
  rw [hcongr, intervalIntegral.integral_finsetSum hint_n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.of_apply, Matrix.transpose_apply, intervalIntegral.integral_const_mul, mul_comm]

/-- **Similarity factorization of the WEDMD Gram matrix** ($\mathbf{G} =
\tilde{\mathbf{G}}\mathbf{V}^T$). -/
theorem wedmdGramMatrix_linearSystem_eq_diag_mul_transpose {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ} (hψ : ∀ k : κ, Continuous (ψ k))
    (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) 𝕜) (lam : Fin d → 𝕜)
    (hV : IsUnit V) (hdiag : A.map (algebraMap ℝ 𝕜) = V * Matrix.diagonal lam * V⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) =
      wedmdDiagGram tf ψ lam (linearDiagCoord V x) * Vᵀ := by
  rw [wedmdGramMatrix_def, wedmdDiagGram_def]
  exact wedmdMatrix_linearSystem_eq_diag_mul_transpose_aux hψ A V lam hV hdiag x

/-- **Similarity factorization of the WEDMD derivative matrix** ($\mathbf{D} =
\tilde{\mathbf{D}}\mathbf{V}^T$). -/
theorem wedmdDerivMatrix_linearSystem_eq_diag_mul_transpose {d : ℕ} {κ : Type*} {𝕜 : Type*}
    [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ} (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) 𝕜) (lam : Fin d → 𝕜)
    (hV : IsUnit V) (hdiag : A.map (algebraMap ℝ 𝕜) = V * Matrix.diagonal lam * V⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) =
      wedmdDiagDeriv tf ψ lam (linearDiagCoord V x) * Vᵀ := by
  rw [wedmdDerivMatrix_def, wedmdDiagDeriv_def]
  exact wedmdMatrix_linearSystem_eq_diag_mul_transpose_aux
    (fun k ↦ (hψ k).continuous_deriv_one) A V lam hV hdiag x

/-- **Transformed generalized eigenvalue pencil equivalence (ll. 331–335).** Under $\mathbf{A} =
\mathbf{V} \boldsymbol{\Lambda} \mathbf{V}^{-1}$, $\mathbf{G}\mathbf{W}\boldsymbol{\Lambda} =
-\mathbf{D}\mathbf{W}$ holds if and only if $\tilde{\mathbf{G}}\tilde{\mathbf{W}}
\boldsymbol{\Lambda} = -\tilde{\mathbf{D}}\tilde{\mathbf{W}}$ with $\tilde{\mathbf{W}} =
\mathbf{V}^T \mathbf{W}$. -/
theorem linearSystem_pencil_iff_diag_pencil {d : ℕ} {κ μ : Type*} {𝕜 : Type*} [Fintype μ]
    [RCLike 𝕜] {tf : ℝ} {ψ : κ → ℝ → ℝ} (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) 𝕜) (lam : Fin d → 𝕜)
    (hV : IsUnit V) (hdiag : A.map (algebraMap ℝ 𝕜) = V * Matrix.diagonal lam * V⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) (W : Matrix (Fin d) μ 𝕜) (Λ : Matrix μ μ 𝕜) :
    (wedmdGramMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) * W) * Λ =
        -(wedmdDerivMatrix tf ψ (canonicalCoordDict 𝕜) (fun t ↦ linearSystemFlow A t x) * W) ↔
      (wedmdDiagGram tf ψ lam (linearDiagCoord V x) * (Vᵀ * W)) * Λ =
        -(wedmdDiagDeriv tf ψ lam (linearDiagCoord V x) * (Vᵀ * W)) := by
  rw [wedmdGramMatrix_linearSystem_eq_diag_mul_transpose (fun k ↦ (hψ k).continuous) A V lam hV
      hdiag x,
    wedmdDerivMatrix_linearSystem_eq_diag_mul_transpose hψ A V lam hV hdiag x,
    Matrix.mul_assoc _ Vᵀ W, Matrix.mul_assoc _ Vᵀ W]

/-- **Rescaled $[-1, 1]$ entry formula for $\tilde{\mathbf{G}}_{kn}$ (ll. 343–344).** For any
$p > 0$, $r > 0$, and bump center $c_k \in [r/2, t_f - r/2]$,
$\tilde{\mathbf{G}}_{kn} = \tilde{x}_n \int_0^{t_f} \psi_k(t) e^{\lambda_n t}\,dt =
\frac{r \tilde{x}_n}{2} e^{\lambda_n c_k} \int_{-1}^1 \tilde{\psi}_p(\tau)
e^{r \lambda_n \tau / 2}\,d\tau$. -/
theorem wedmdDiagGram_testFunc_eq {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {p r tf : ℝ} (hp : 0 < p) (hr : 0 < r) (c : κ → ℝ)
    (hc_lo : ∀ k : κ, r / 2 ≤ c k) (hc_hi : ∀ k : κ, c k ≤ tf - r / 2)
    (lam xTilde : Fin d → 𝕜) (k : κ) (n : Fin d) :
    wedmdDiagGram tf (fun j ↦ wedmdTestFunc p r (c j)) lam xTilde k n =
      ((r / 2 : ℝ) • (xTilde n * NormedSpace.exp ((c k : 𝕜) * lam n))) *
        ∫ τ in (-1 : ℝ)..1,
          (wedmdRefBump p τ) • NormedSpace.exp (((r / 2 * τ : ℝ) : 𝕜) * lam n) := by
  rw [wedmdDiagGram_apply]
  have hcont : ContinuousOn (fun t : ℝ ↦ xTilde n * NormedSpace.exp ((t : 𝕜) * lam n))
      (Set.Icc 0 tf) :=
    (continuous_const.mul (NormedSpace.exp_continuous.comp
      ((RCLike.continuous_ofReal).mul continuous_const))).continuousOn
  rw [integral_wedmdTestFunc_smul_eq hp hr (hc_lo k) (hc_hi k) hcont]
  have hcongr :
      (fun τ : ℝ ↦ (wedmdRefBump p τ) •
        (xTilde n * NormedSpace.exp (((c k + r / 2 * τ : ℝ) : 𝕜) * lam n))) =
      fun τ : ℝ ↦ (xTilde n * NormedSpace.exp ((c k : 𝕜) * lam n)) *
        ((wedmdRefBump p τ) • NormedSpace.exp (((r / 2 * τ : ℝ) : 𝕜) * lam n)) := by
    ext τ
    have hsplit : ((c k + r / 2 * τ : ℝ) : 𝕜) * lam n =
        (c k : 𝕜) * lam n + ((r / 2 * τ : ℝ) : 𝕜) * lam n := by
      push_cast; ring
    rw [hsplit, NormedSpace.exp_add_of_commute (Commute.all _ _),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← smul_mul_assoc]

/-- **Rescaled $[-1, 1]$ entry formula for $\tilde{\mathbf{D}}_{kn}$ (ll. 348–349, corrected
indices).** For $1 < p$, $r > 0$, and $c_k \in [r/2, t_f - r/2]$,
$\tilde{\mathbf{D}}_{kn} = \tilde{x}_n \int_0^{t_f} \dot{\psi}_k(t) e^{\lambda_n t}\,dt =
\tilde{x}_n e^{\lambda_n c_k} \int_{-1}^1 \dot{\tilde{\psi}}_p(\tau)
e^{r \lambda_n \tau / 2}\,d\tau$. -/
theorem wedmdDiagDeriv_testFunc_eq {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {p r tf : ℝ} (hp : 1 < p) (hr : 0 < r) (c : κ → ℝ)
    (hc_lo : ∀ k : κ, r / 2 ≤ c k) (hc_hi : ∀ k : κ, c k ≤ tf - r / 2)
    (lam xTilde : Fin d → 𝕜) (k : κ) (n : Fin d) :
    wedmdDiagDeriv tf (fun j ↦ wedmdTestFunc p r (c j)) lam xTilde k n =
      (xTilde n * NormedSpace.exp ((c k : 𝕜) * lam n)) *
        ∫ τ in (-1 : ℝ)..1,
          (deriv (wedmdRefBump p) τ) • NormedSpace.exp (((r / 2 * τ : ℝ) : 𝕜) * lam n) := by
  rw [wedmdDiagDeriv_apply]
  have hcont : ContinuousOn (fun t : ℝ ↦ xTilde n * NormedSpace.exp ((t : 𝕜) * lam n))
      (Set.Icc 0 tf) :=
    (continuous_const.mul (NormedSpace.exp_continuous.comp
      ((RCLike.continuous_ofReal).mul continuous_const))).continuousOn
  rw [integral_deriv_wedmdTestFunc_smul_eq hp hr (hc_lo k) (hc_hi k) hcont]
  have hcongr :
      (fun τ : ℝ ↦ (deriv (wedmdRefBump p) τ) •
        (xTilde n * NormedSpace.exp (((c k + r / 2 * τ : ℝ) : 𝕜) * lam n))) =
      fun τ : ℝ ↦ (xTilde n * NormedSpace.exp ((c k : 𝕜) * lam n)) *
        ((deriv (wedmdRefBump p) τ) • NormedSpace.exp (((r / 2 * τ : ℝ) : 𝕜) * lam n)) := by
    ext τ
    have hsplit : ((c k + r / 2 * τ : ℝ) : 𝕜) * lam n =
        (c k : 𝕜) * lam n + ((r / 2 * τ : ℝ) : 𝕜) * lam n := by
      push_cast; ring
    rw [hsplit, NormedSpace.exp_add_of_commute (Commute.all _ _),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- **Modal integration-by-parts identity $\tilde{\mathbf{D}}_{kn} =
-\lambda_n \tilde{\mathbf{G}}_{kn}$ (l. 353).** Whenever $\psi_k \in C^1(\mathbb{R})$ satisfies
$\psi_k(0) = \psi_k(t_f) = 0$, $\tilde{\mathbf{D}}_{kn} = -\lambda_n \tilde{\mathbf{G}}_{kn}$. -/
theorem wedmdDiagDeriv_eq_neg_lam_mul_diagGram {d : ℕ} {κ : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {tf : ℝ} {ψ : κ → ℝ → ℝ} (hψ : ∀ k : κ, ContDiff ℝ 1 (ψ k))
    (hψ0 : ∀ k : κ, ψ k 0 = 0) (hψtf : ∀ k : κ, ψ k tf = 0)
    (lam xTilde : Fin d → 𝕜) (k : κ) (n : Fin d) :
    wedmdDiagDeriv tf ψ lam xTilde k n = -lam n * wedmdDiagGram tf ψ lam xTilde k n := by
  let e : ℝ → 𝕜 := fun t ↦ xTilde n * NormedSpace.exp ((t : 𝕜) * lam n)
  have he_deriv : ∀ t : ℝ, HasDerivAt e (lam n * e t) t := by
    intro t
    have hexp0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • lam n))
        (NormedSpace.exp (t • lam n) * lam n) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (lam n) t
    have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • lam n)) =
        fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) * lam n) := by
      ext s; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
    rw [hfun] at hexp0
    refine (hexp0.const_mul (xTilde n)).congr_deriv ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
    dsimp only [e]
    ring
  have he_cont : Continuous e :=
    continuous_const.mul (NormedSpace.exp_continuous.comp
      ((RCLike.continuous_ofReal).mul continuous_const))
  have hprod : ∀ t ∈ uIcc 0 tf,
      HasDerivAt (fun s ↦ (ψ k s) • e s)
        ((deriv (ψ k) t) • e t + (ψ k t) • (lam n * e t)) t := fun t _ ↦
    (((hψ k).differentiable_one t).hasDerivAt.smul (he_deriv t)).congr_deriv (add_comm _ _)
  have hint1 : IntervalIntegrable (fun t ↦ (deriv (ψ k) t) • e t) volume 0 tf :=
    ((hψ k).continuous_deriv_one.smul he_cont).intervalIntegrable 0 tf
  have hint2 : IntervalIntegrable (fun t ↦ (ψ k t) • (lam n * e t)) volume 0 tf :=
    ((hψ k).continuous.smul (continuous_const.mul he_cont)).intervalIntegrable 0 tf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [hψtf k, hψ0 k, zero_smul, zero_smul, sub_self, intervalIntegral.integral_add hint1 hint2]
    at hftc
  have hcomm : (∫ t in (0 : ℝ)..tf, (ψ k t) • (lam n * e t)) =
      lam n * wedmdDiagGram tf ψ lam xTilde k n := by
    rw [wedmdDiagGram_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
    ring
  rw [wedmdDiagDeriv_apply]
  change (∫ t in (0 : ℝ)..tf, (deriv (ψ k) t) • e t) = _
  rw [eq_neg_of_add_eq_zero_left hftc, hcomm]
  ring

end DiagonalizableLinearSystems

/-! ### 4. Joint Witness and Index-Typo Counterexample -/

section LinearWitnessAndErratum

open scoped ComplexOrder

private lemma planarBumpTest_contDiff (k : Fin 2) : ContDiff ℝ 1 (planarBumpTest k) := by
  fin_cases k
  · change ContDiff ℝ 1 (planarBumpTest 0)
    rw [show planarBumpTest 0 = fun t : ℝ ↦ t ^ 2 * (1 - t) ^ 2 from
      funext planarBumpTest_zero_apply]
    fun_prop
  · change ContDiff ℝ 1 (planarBumpTest 1)
    rw [show planarBumpTest 1 = fun t : ℝ ↦ t ^ 3 * (1 - t) ^ 2 from
      funext planarBumpTest_one_apply]
    fun_prop

private lemma planarBumpTest_zero (k : Fin 2) : planarBumpTest k 0 = 0 := by
  fin_cases k <;> simp

private lemma planarBumpTest_one (k : Fin 2) : planarBumpTest k 1 = 0 := by
  fin_cases k <;> simp

private lemma planarBumpTest_nonneg (k : Fin 2) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    0 ≤ planarBumpTest k t := by
  fin_cases k
  · change 0 ≤ planarBumpTest 0 t
    rw [planarBumpTest_zero_apply]
    exact mul_nonneg (sq_nonneg t) (sq_nonneg _)
  · change 0 ≤ planarBumpTest 1 t
    rw [planarBumpTest_one_apply]
    exact mul_nonneg (pow_nonneg ht.1 3) (sq_nonneg _)

/-- **Full-rank $2 \times 2$ deterministic linear-system joint witness.** On
`EuclideanSpace ℝ (Fin 2)` with $\mathbf{A} = \mathrm{diag}(-1, -2)$, $\mathbf{x} = (1, 1)$, and
test pair `planarBumpTest` on $[0, 1]$:
1. $\mathbf{G}$ has linearly independent columns (`Function.Injective G.mulVec`);
2. $\mathbf{D} = -\mathbf{G} \mathbf{A}^T$;
3. $\mathbf{G}^+ \mathbf{D} = -\mathbf{A}^T$, $-(\mathbf{G}^+ \mathbf{D})^T = \mathbf{A}$, and
   $e^{-t(\mathbf{G}^+ \mathbf{D})^T} = e^{t \mathbf{A}}$ for all $t \in \mathbb{R}$. -/
theorem linearSystem_two_by_two_joint_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let x : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
    let G :=
      wedmdGramMatrix 1 planarBumpTest (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x)
    let D :=
      wedmdDerivMatrix 1 planarBumpTest (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x)
    Function.Injective G.mulVec ∧
      D = -(G * Aᵀ) ∧
      G.pinv * D = -Aᵀ ∧
      -(G.pinv * D)ᵀ = A ∧
      ∀ t : ℝ, NormedSpace.exp (t • (-(G.pinv * D)ᵀ)) = NormedSpace.exp (t • A) := by
  intro A x G D
  have hD_eq : D = -(G * Aᵀ) :=
    wedmdDerivMatrix_linearSystem_eq_real A x planarBumpTest_contDiff planarBumpTest_zero
      planarBumpTest_one
  have hG_inj : Function.Injective G.mulVec := by
    intro u w huw
    suffices hv0 : u - w = 0 from sub_eq_zero.mp hv0
    set v : Fin 2 → ℝ := u - w
    have hv : G *ᵥ v = 0 := by
      change G *ᵥ (u - w) = 0
      rw [Matrix.mulVec_sub, huw, sub_self]
    have hdiag_t : ∀ t : ℝ, (t • A) = Matrix.diagonal ![(-t : ℝ), -(2 : ℝ) * t] := fun t ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; ring
    have hcoord0 : ∀ t : ℝ,
        canonicalCoordDict ℝ (linearSystemFlow A t x) 0 = Real.exp (-t) := fun t ↦ by
      rw [canonicalCoordDict_real_apply, linearSystemFlow_apply, hdiag_t t, Matrix.exp_diagonal,
        Pi.exp_def]
      simp [x, Real.exp_eq_exp_ℝ, Matrix.mulVec_diagonal]
    have hcoord1 : ∀ t : ℝ,
        canonicalCoordDict ℝ (linearSystemFlow A t x) 1 = Real.exp (-(2 : ℝ) * t) := fun t ↦ by
      rw [canonicalCoordDict_real_apply, linearSystemFlow_apply, hdiag_t t, Matrix.exp_diagonal,
        Pi.exp_def]
      simp [x, Real.exp_eq_exp_ℝ, Matrix.mulVec_diagonal]
    have hrow : ∀ k : Fin 2,
        ∫ t in (0 : ℝ)..1, planarBumpTest k t * (v 0 * Real.exp (-t) + v 1 * Real.exp (-2 * t)) =
          0 := by
      intro k
      have hk := congrFun hv k
      simp only [Pi.zero_apply] at hk
      rw [wedmdGramMatrix_mulVec_apply zero_le_one
        (continuous_canonicalCoordDict_linearSystemFlow ℝ A x).continuousOn
        (planarBumpTest_contDiff k).continuous.continuousOn v] at hk
      refine hk.symm.trans ?_ |>.symm
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Fin.sum_univ_two, hcoord0 t, hcoord1 t, smul_eq_mul]
    let f : ℝ → ℝ := fun t ↦ v 0 * Real.exp (-t) + v 1 * Real.exp (-2 * t)
    have hf_cont : Continuous f := by fun_prop
    have hv1 : v 1 = 0 := by
      by_contra hv1_ne
      set α : ℝ := -v 0 / v 1
      have hf_eq : ∀ t : ℝ, f t = v 1 * Real.exp (-t) * (Real.exp (-t) - α) := fun t ↦ by
        have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [f, α, hexp2]
        field_simp [hv1_ne]
        ring
      by_cases hlo : α ≤ Real.exp (-1)
      · have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
            planarBumpTest 0 t * Real.exp (-t) * (Real.exp (-t) - α) := by
          refine intervalIntegral.integral_pos zero_lt_one
            (((planarBumpTest_contDiff 0).continuous.mul
              (Real.continuous_exp.comp continuous_neg)).mul
              ((Real.continuous_exp.comp continuous_neg).sub continuous_const)).continuousOn
            (fun t ht ↦ ?_) ⟨1 / 2, by norm_num, ?_⟩
          · exact mul_nonneg (mul_nonneg (planarBumpTest_nonneg 0 t (Set.Ioc_subset_Icc_self ht))
              (Real.exp_nonneg _))
              (sub_nonneg.mpr (hlo.trans (Real.exp_le_exp.mpr (by linarith [ht.2]))))
          · refine mul_pos (mul_pos (by simp; norm_num) (Real.exp_pos _)) ?_
            exact sub_pos.mpr (hlo.trans_lt (Real.exp_lt_exp.mpr (by norm_num)))
        have hzero : v 1 * ∫ t in (0 : ℝ)..1,
            planarBumpTest 0 t * Real.exp (-t) * (Real.exp (-t) - α) = 0 := by
          rw [← intervalIntegral.integral_const_mul]
          have hcongr : (fun t : ℝ ↦ v 1 *
              (planarBumpTest 0 t * Real.exp (-t) * (Real.exp (-t) - α))) =
              fun t ↦ planarBumpTest 0 t * f t := funext fun t ↦ by rw [hf_eq t]; ring
          simpa only [hcongr] using hrow 0
        exact (mul_ne_zero hv1_ne hint_pos.ne') hzero
      · by_cases hhi : 1 ≤ α
        · have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
              planarBumpTest 0 t * Real.exp (-t) * (α - Real.exp (-t)) := by
            refine intervalIntegral.integral_pos zero_lt_one
              (((planarBumpTest_contDiff 0).continuous.mul
                (Real.continuous_exp.comp continuous_neg)).mul
                (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).continuousOn
              (fun t ht ↦ ?_) ⟨1 / 2, by norm_num, ?_⟩
            · exact mul_nonneg (mul_nonneg (planarBumpTest_nonneg 0 t (Set.Ioc_subset_Icc_self ht))
                (Real.exp_nonneg _))
                (sub_nonneg.mpr ((Real.exp_le_exp.mpr (by linarith [ht.1])).trans
                  (Real.exp_zero.symm ▸ hhi)))
            · refine mul_pos (mul_pos (by simp; norm_num) (Real.exp_pos _)) ?_
              have hlt1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
              linarith
          have hzero : (-v 1) * ∫ t in (0 : ℝ)..1,
              planarBumpTest 0 t * Real.exp (-t) * (α - Real.exp (-t)) = 0 := by
            rw [← intervalIntegral.integral_const_mul]
            have hcongr : (fun t : ℝ ↦ (-v 1) *
                (planarBumpTest 0 t * Real.exp (-t) * (α - Real.exp (-t)))) =
                fun t ↦ planarBumpTest 0 t * f t := funext fun t ↦ by rw [hf_eq t]; ring
            simpa only [hcongr] using hrow 0
          exact (mul_ne_zero (neg_ne_zero.mpr hv1_ne) hint_pos.ne') hzero
        · push Not at hlo hhi
          have hα_pos : 0 < α := (Real.exp_pos (-1)).trans hlo
          let ts : ℝ := -Real.log α
          have hts_eq : Real.exp (-ts) = α := by simp [ts, Real.exp_log hα_pos]
          have hcomb : ∫ t in (0 : ℝ)..1, (t - ts) * planarBumpTest 0 t * f t = 0 := by
            have hid : (fun t : ℝ ↦ (t - ts) * planarBumpTest 0 t * f t) =
                fun t ↦ planarBumpTest 1 t * f t - ts * (planarBumpTest 0 t * f t) := by
              ext t; simp; ring
            have ha : IntervalIntegrable (fun t ↦ planarBumpTest 1 t * f t) volume 0 1 :=
              ((planarBumpTest_contDiff 1).continuous.mul hf_cont).intervalIntegrable 0 1
            have hb : IntervalIntegrable (fun t ↦ ts * (planarBumpTest 0 t * f t)) volume 0 1 :=
              (continuous_const.mul ((planarBumpTest_contDiff 0).continuous.mul
                hf_cont)).intervalIntegrable 0 1
            rw [hid, intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul,
              hrow 1, hrow 0, mul_zero, sub_self]
          have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
              planarBumpTest 0 t * Real.exp (-t) * ((ts - t) * (Real.exp (-t) - α)) := by
            have hw_pos : ∃ w ∈ Set.Ioo (0 : ℝ) 1,
                0 < planarBumpTest 0 w * Real.exp (-w) * ((ts - w) * (Real.exp (-w) - α)) := by
              by_cases hts_half : ts ≤ 1 / 2
              · refine ⟨3 / 4, by norm_num, ?_⟩
                have hneg1 : ts - (3 / 4 : ℝ) < 0 := by linarith
                have hneg2 : Real.exp (-(3 / 4 : ℝ)) - α < 0 := by
                  rw [← hts_eq]; exact sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))
                exact mul_pos (mul_pos (by simp; norm_num) (Real.exp_pos _))
                  (mul_pos_of_neg_of_neg hneg1 hneg2)
              · refine ⟨1 / 4, by norm_num, ?_⟩
                have hpos1 : 0 < ts - (1 / 4 : ℝ) := by linarith
                have hpos2 : 0 < Real.exp (-(1 / 4 : ℝ)) - α := by
                  rw [← hts_eq]; exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
                exact mul_pos (mul_pos (by simp; norm_num) (Real.exp_pos _))
                  (mul_pos hpos1 hpos2)
            obtain ⟨w, hw_mem, hw⟩ := hw_pos
            refine intervalIntegral.integral_pos zero_lt_one
              (((planarBumpTest_contDiff 0).continuous.mul
                (Real.continuous_exp.comp continuous_neg)).mul
                ((continuous_const.sub continuous_id).mul
                ((Real.continuous_exp.comp continuous_neg).sub continuous_const))).continuousOn
              (fun t ht ↦ ?_) ⟨w, Set.Ioo_subset_Icc_self hw_mem, hw⟩
            refine mul_nonneg (mul_nonneg (planarBumpTest_nonneg 0 t (Set.Ioc_subset_Icc_self ht))
              (Real.exp_nonneg _)) ?_
            rcases le_total t ts with hle | hge
            · exact mul_nonneg (sub_nonneg.mpr hle)
                (sub_nonneg.mpr (hts_eq ▸ Real.exp_le_exp.mpr (by linarith)))
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge)
                (sub_nonpos.mpr (hts_eq ▸ Real.exp_le_exp.mpr (by linarith)))
          have hzero : (-v 1) * ∫ t in (0 : ℝ)..1,
              planarBumpTest 0 t * Real.exp (-t) * ((ts - t) * (Real.exp (-t) - α)) = 0 := by
            rw [← intervalIntegral.integral_const_mul]
            have hcongr : (fun t : ℝ ↦ (-v 1) *
                (planarBumpTest 0 t * Real.exp (-t) * ((ts - t) * (Real.exp (-t) - α)))) =
                fun t ↦ (t - ts) * planarBumpTest 0 t * f t := funext fun t ↦ by rw [hf_eq t]; ring
            simpa only [hcongr] using hcomb
          exact (mul_ne_zero (neg_ne_zero.mpr hv1_ne) hint_pos.ne') hzero
    have hv0 : v 0 = 0 := by
      have h0 := hrow 0
      simp only [hv1, zero_mul, add_zero] at h0
      have hcongr : (fun t : ℝ ↦ planarBumpTest 0 t * (v 0 * Real.exp (-t))) =
          fun t ↦ v 0 * (planarBumpTest 0 t * Real.exp (-t)) := funext fun t ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul] at h0
      have hint_pos : 0 < ∫ t in (0 : ℝ)..1, planarBumpTest 0 t * Real.exp (-t) :=
        intervalIntegral.integral_pos zero_lt_one
          ((planarBumpTest_contDiff 0).continuous.mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn
          (fun t ht ↦ mul_nonneg (planarBumpTest_nonneg 0 t (Set.Ioc_subset_Icc_self ht))
            (Real.exp_nonneg _))
          ⟨1 / 2, by norm_num, mul_pos (by simp; norm_num) (Real.exp_pos _)⟩
      exact (mul_eq_zero.mp h0).resolve_right hint_pos.ne'
    ext i; fin_cases i <;> assumption
  have hpinv := pinv_gram_mul_deriv_linearSystem_eq (𝕜 := ℝ) A x planarBumpTest_contDiff
    planarBumpTest_zero planarBumpTest_one hG_inj
  have hnegT :=
    neg_transpose_pinv_gram_mul_deriv_linearSystem_eq (𝕜 := ℝ) A x planarBumpTest_contDiff
      planarBumpTest_zero planarBumpTest_one hG_inj
  have hexp := exp_linearSystem_recovered_eq (𝕜 := ℝ) A x planarBumpTest_contDiff
    planarBumpTest_zero planarBumpTest_one hG_inj
  exact ⟨hG_inj, hD_eq, by simpa using hpinv, by simpa using hnegT, by simpa using hexp⟩

/-- **Counterexample refuting the prose slip on Section 2.1, l. 258 (`D.pinv` vs. `G.pinv`).**
On the full-column-rank $2 \times 2$ linear system $\mathbf{A} = \mathrm{diag}(-1, -2)$,
$\mathbf{x} = (1, 1)$ with test pair `planarBumpTest`, eigenvector $\mathbf{w} = (0, 1)$, and
eigenvalue $\lambda = -2$:
1. $\mathbf{G}$ has full column rank (`Function.Injective G.mulVec`) and satisfies the exact WEDMD
   pencil $\lambda (\mathbf{G} \mathbf{w}) = -\mathbf{D} \mathbf{w}$;
2. Left-multiplying by `G.pinv` recovers
   $(\mathbf{G}^+ \mathbf{D}) \mathbf{w} = -\lambda \mathbf{w}$;
3. Substituting the Moore–Penrose pseudoinverse `D.pinv` of $\mathbf{D}$ fails:
   $(\mathbf{D}^+ \mathbf{D}) \mathbf{w} \ne -\lambda \mathbf{w}$. -/
theorem wedmdGramMatrix_pinv_deriv_typo_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let x : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
    let G :=
      wedmdGramMatrix 1 planarBumpTest (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x)
    let D :=
      wedmdDerivMatrix 1 planarBumpTest (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x)
    let w : Fin 2 → ℝ := ![0, 1]
    let lam : ℝ := -2
    Function.Injective G.mulVec ∧
      lam • (G *ᵥ w) = -(D *ᵥ w) ∧
      (G.pinv * D) *ᵥ w = (-lam) • w ∧
      (D.pinv * D) *ᵥ w ≠ (-lam) • w := by
  intro A x G D w lam
  have hG_inj : Function.Injective G.mulVec := linearSystem_two_by_two_joint_witness.1
  have hD_eq : D = -(G * Aᵀ) := linearSystem_two_by_two_joint_witness.2.1
  have hAw : Aᵀ *ᵥ w = lam • w := by
    ext i; fin_cases i <;> simp [A, w, lam, Matrix.mulVec_diagonal]
  have hpencil : lam • (G *ᵥ w) = -(D *ᵥ w) := by
    rw [hD_eq, Matrix.neg_mulVec, neg_neg, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul]
  have hGpinv : (G.pinv * D) *ᵥ w = (-lam) • w :=
    pinv_mul_mulVec_eq_neg_smul_of_pencil hG_inj hpencil
  refine ⟨hG_inj, hpencil, hGpinv, fun hDpinv ↦ ?_⟩
  have hDw_eq : D *ᵥ w = (2 : ℝ) • (D *ᵥ w) := by
    calc D *ᵥ w
        = (D * D.pinv * D) *ᵥ w := by rw [Matrix.mul_pinv_mul_self]
      _ = D *ᵥ ((D.pinv * D) *ᵥ w) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = D *ᵥ ((-lam) • w) := by rw [hDpinv]
      _ = (2 : ℝ) • (D *ᵥ w) := by rw [Matrix.mulVec_smul]; norm_num [lam]
  have hDw0 : D *ᵥ w = 0 := by
    ext i
    have hi := congrFun hDw_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    change (D *ᵥ w) i = 0
    linarith
  have hGw0 : G *ᵥ w = 0 := by
    have hsmul0 : (-2 : ℝ) • (G *ᵥ w) = 0 := by
      simpa [lam, hDw0] using hpencil
    exact (smul_eq_zero.mp hsmul0).resolve_left (by norm_num)
  have hw0 : w = 0 := hG_inj (by rw [hGw0, Matrix.mulVec_zero])
  have hw1 : (1 : ℝ) = 0 := by simpa [w] using congrFun hw0 1
  norm_num at hw1

/-- **Counterexample refuting the typographical index slips on ll. 348–349.** Taking $d = 2$,
$V = I_2$, $\lambda = (-1, -2)$, $\tilde{\mathbf{x}} = (1, 0)$, $p = 2 > 1$, $r = 1$, $t_f = 2$,
$c = (1/2, 3/2)$, $k = 1$, $n = 0$, and $j = 1$:
1. The true entry $\tilde{\mathbf{D}}_{1,0} = -\lambda_0 \tilde{\mathbf{G}}_{1,0} =
   \tilde{\mathbf{G}}_{1,0}$ is strictly positive;
2. Substituting $\tilde{x}_j$ for $\tilde{x}_n$ (l. 348) yields $0 \ne \tilde{\mathbf{D}}_{1,0}$;
3. Substituting $e^{\lambda_j c_k}$ for $e^{\lambda_n c_k}$ (l. 349) scales the true value by
   $e^{(\lambda_1 - \lambda_0) c_1} = e^{-3/2} < 1$, yielding a strictly smaller value
   $\ne \tilde{\mathbf{D}}_{1,0}$. -/
theorem wedmdDiagDeriv_index_typo_counterexample :
    let lam : Fin 2 → ℝ := ![-1, -2]
    let xTilde : Fin 2 → ℝ := ![1, 0]
    let p : ℝ := 2; let r : ℝ := 1; let tf : ℝ := 2
    let c : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    let ψ : Fin 2 → ℝ → ℝ := fun i ↦ wedmdTestFunc p r (c i)
    let k : Fin 2 := 1; let n : Fin 2 := 0; let j : Fin 2 := 1
    (∀ i : Fin 2, r / 2 ≤ c i ∧ c i ≤ tf - r / 2) ∧
      0 < wedmdDiagDeriv tf ψ lam xTilde k n ∧
      xTilde j * ∫ t in (0 : ℝ)..tf, deriv (ψ k) t * Real.exp (lam n * t) ≠
        wedmdDiagDeriv tf ψ lam xTilde k n ∧
      xTilde n * Real.exp (lam j * c k) *
          ∫ τ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ * Real.exp (r * lam n * τ / 2) ≠
        wedmdDiagDeriv tf ψ lam xTilde k n := by
  intro lam xTilde p r tf c ψ k n j
  have hc_bnds : ∀ i : Fin 2, r / 2 ≤ c i ∧ c i ≤ tf - r / 2 := by
    intro i; fin_cases i <;> norm_num [c, r, tf]
  have hp1 : 1 < p := by norm_num [p]
  have hp0 : 0 < p := by norm_num [p]
  have hr0 : 0 < r := by norm_num [r]
  have hψ_cd : ∀ i : Fin 2, ContDiff ℝ 1 (ψ i) :=
    fun i ↦ contDiff_one_wedmdTestFunc hp1 r hr0 (c i)
  have hψ0 : ∀ i : Fin 2, ψ i 0 = 0 := fun i ↦ wedmdTestFunc_zero_of_mem_Icc hp0 hr0 (hc_bnds i).1
  have hψtf : ∀ i : Fin 2, ψ i tf = 0 :=
    fun i ↦ wedmdTestFunc_tf_of_mem_Icc hp0 hr0 (hc_bnds i).2
  have hG_pos : 0 < wedmdDiagGram tf ψ lam xTilde k n := by
    have hdiag0 : wedmdDiagGram tf ψ lam xTilde k n =
        ∫ t in (0 : ℝ)..tf, wedmdTestFunc p r (c k) t * Real.exp (-t) := by
      rw [wedmdDiagGram_apply]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [ψ, xTilde, n, lam, Real.exp_eq_exp_ℝ]
    rw [hdiag0]
    refine intervalIntegral.integral_pos (by norm_num [tf])
      ((continuous_wedmdTestFunc hp0 r hr0 (c k)).mul
        (Real.continuous_exp.comp continuous_neg)).continuousOn
      (fun t _ ↦ mul_nonneg (wedmdTestFunc_nonneg p r hp0.le hr0 (c k) t) (Real.exp_nonneg _))
      ⟨3 / 2, by norm_num [tf], ?_⟩
    have hck : c k = 3 / 2 := by simp [c, k]
    rw [hck, wedmdTestFunc_self p r hr0]
    positivity
  have hD_pos : 0 < wedmdDiagDeriv tf ψ lam xTilde k n := by
    rw [wedmdDiagDeriv_eq_neg_lam_mul_diagGram hψ_cd hψ0 hψtf lam xTilde k n]
    simpa [lam, n] using hG_pos
  have htypo1 : xTilde j * ∫ t in (0 : ℝ)..tf, deriv (ψ k) t * Real.exp (lam n * t) ≠
      wedmdDiagDeriv tf ψ lam xTilde k n := by
    have hxTilde_j : xTilde j = 0 := by simp [xTilde, j]
    rw [hxTilde_j, zero_mul]
    exact hD_pos.ne
  have htypo2 : xTilde n * Real.exp (lam j * c k) *
      ∫ τ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ * Real.exp (r * lam n * τ / 2) ≠
      wedmdDiagDeriv tf ψ lam xTilde k n := by
    have htrue := wedmdDiagDeriv_testFunc_eq (𝕜 := ℝ) hp1 hr0 c
      (fun i ↦ (hc_bnds i).1) (fun i ↦ (hc_bnds i).2) lam xTilde k n
    have hint_eq :
        ∫ τ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ * Real.exp (r * lam n * τ / 2) =
        ∫ τ in (-1 : ℝ)..1, (deriv (wedmdRefBump p) τ) •
          NormedSpace.exp (((r / 2 * τ : ℝ) : ℝ) * lam n) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [smul_eq_mul, Real.exp_eq_exp_ℝ]
      congr 2; ring
    have hI_pos : 0 < ∫ τ in (-1 : ℝ)..1,
        (deriv (wedmdRefBump p) τ) • NormedSpace.exp (((r / 2 * τ : ℝ) : ℝ) * lam n) := by
      have hfac_pos : 0 < xTilde n * NormedSpace.exp ((c k : ℝ) * lam n) := by
        have hxTilde_n : xTilde n = 1 := by simp [xTilde, n]
        rw [hxTilde_n, one_mul, ← Real.exp_eq_exp_ℝ]
        positivity
      rw [htrue] at hD_pos
      exact pos_of_mul_pos_right hD_pos hfac_pos.le
    rw [hint_eq, htrue]
    have hne :
        xTilde n * Real.exp (lam j * c k) ≠ xTilde n * NormedSpace.exp ((c k : ℝ) * lam n) := by
      have hxTilde_n : xTilde n = 1 := by simp [xTilde, n]
      rw [hxTilde_n, one_mul, one_mul, ← Real.exp_eq_exp_ℝ]
      exact (Real.exp_lt_exp.mpr (by dsimp only [lam, c, j, k, n]; norm_num)).ne
    intro heq
    exact hne (mul_right_cancel₀ hI_pos.ne' heq)
  exact ⟨hc_bnds, hD_pos, htypo1, htypo2⟩

end LinearWitnessAndErratum

end Papers.arxiv_2607_25950
