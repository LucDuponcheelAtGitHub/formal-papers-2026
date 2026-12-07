module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Wiratama, Kenneth Duru, Yunho Kim, "A
   space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations",
   arXiv:2603.17014, https://arxiv.org/abs/2603.17014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17014.FullyDiscreteForward

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fully Discrete DP-SBP Adjoint Wave Problem, Time Multiblock, and Discrete Gradient

Formalization of Section 3.2.2 (Lemmas 3 and 4, space-time Lagrangian, fully discrete adjoint
system, adjoint energy, and Theorem 11), Appendix A (time multiblock formulation, Eqs. (59)–(60)),
and Appendix C (discrete boundary misfit functional, initial displacement gradient Eq. (62), and
Algorithm 1 reparameterization) of Wiratama–Duru–Kim, *A space-time dual-pairing summation-by-parts
framework for forward and adjoint wave equations* (`arXiv:2603.17014v2`), proved under standard Lean
axioms, together with counterexamples for the semi-discrete and discrete errata.

## Main declarations

- Lemma 3 (`template.tex:797–810`): `timeAdjointOp`, `penalizedTimeOp_adjoint_left`,
  `penalizedTimeOp_adjoint_avg`, `penalizedTimeOp_comp_adjoint`.
- Lemma 4 (`template.tex:812–818`) & Erratum 4: `backwardIdentity`, `backwardIdentity_apply`,
  `backwardIdentity_apply_eq_ite_add`, `backwardIdentity_transpose`,
  `backwardIdentity_mul_self`, `backwardIdentity_mul_projLast_mul`, `timeRevOp_poly_exact`,
  `penalizedTauOp`, `penalizedTauOp_eq_neg_rev_adjoint_rev`,
  `penalizedTauOp_isTimeUpwindOperator_left`, `penalizedTauOp_isTimeUpwindOperator_avg`,
  `lemma4_time_reversal_direction_erratum_counterexample`.
- Lagrangian & Adjoint (`template.tex:820–860`, Theorem 11): `fullyDiscreteLagrangian`,
  `IsFullyDiscreteAdjointSol`, `fullyDiscrete_lagrangian_first_variation`,
  `fullyDiscreteAdjointEnergy`, `fullyDiscreteAdjointBT`,
  `fullyDiscrete_adjoint_energy_damped_bound`.
- Appendix A (`template.tex:1437–1460`, Eqs. (59)–(60)): `fullyDiscreteMultiSAT2`,
  `IsFullyDiscreteTwoBlockSol`, `twoBlock_second_block_iff_penalized`.
- Appendix C (`template.tex:1487–1514`, Eq. (62), Algorithm 1): `fullyDiscreteBoundaryMisfit`,
  `fullyDiscreteGradInitDisplacement`, `fullyDiscreteBoundaryMisfit_first_variation`,
  `fullyDiscrete_grad_init_displacement_eq`, `fullyDiscrete_objective_grad_init_displacement_eq`,
  `fullyDiscrete_reparam_grad_eq`.
- Errata counterexamples: `semiDiscrete_eq28_sign_erratum_counterexample`,
  `semiDiscrete_adjoint_damped_bound_erratum_counterexample`,
  `semiDiscrete_adjoint_sqrt_energy_bound_erratum_counterexample`,
  `fullyDiscrete_adjoint_damped_bound_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2603_17014

open NumericalAnalysis.SummationByParts
open scoped Matrix Kronecker

/-! ### Section 1: Adjoint of Penalized Time Operators (Lemma 3, `template.tex:797–810`) -/

section TimeAdjointOperators

/-- Adjoint temporal operator $\widehat{D}_t^{(k)} = D_{t,\mathrm{dual}}^{(k)} -
H_t^{-1} e_M e_M^\top$, where $D_{t,\mathrm{dual}}^{(k)} = D_t^+$ when $D_t^{(k)} = D_t^-$,
and $D_{t,\mathrm{dual}}^{(k)} = D_t$ when $D_t^{(k)} = D_t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def timeAdjointOp {M : ℕ} (ht : Fin M → ℝ) (Dt_dual : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Dt_dual - diagInv ht * projLast M
theorem timeAdjointOp_def {M : ℕ} (ht : Fin M → ℝ) (Dt_dual : Matrix (Fin M) (Fin M) ℝ) :
    timeAdjointOp ht Dt_dual = Dt_dual - diagInv ht * projLast M := rfl

/-- Adjoint identity for a left-biased penalized time operator: for $D_t^{(j)} = D_t^-$ and
$\widehat{D}_t^{(j)} = D_t^+ - H_t^{-1} e_M e_M^\top$, we have
$H_t \widetilde{D}_t^{(j)} = -(\widehat{D}_t^{(j)})^\top H_t$. -/
theorem penalizedTimeOp_adjoint_left {M : ℕ} (hM : 2 ≤ M) {F : Submodule ℝ (ℝ → ℝ)}
    {t ht : Fin M → ℝ} {Dpt Dmt : Matrix (Fin M) (Fin M) ℝ}
    (h : IsDPSBPOperator F t ht Dpt Dmt) :
    Matrix.diagonal ht * penalizedTimeOp ht Dmt =
      -(timeAdjointOp ht Dpt)ᵀ * Matrix.diagonal ht := by
  have hht : ∀ k, ht k ≠ 0 := fun k ↦ (h.weight_pos k).ne'
  have hHt_inv : Matrix.diagonal ht * diagInv ht = 1 := diagonal_mul_diagInv hht
  have hinv_Ht : diagInv ht * Matrix.diagonal ht = 1 := diagInv_mul_diagonal hht
  have hprojL : (projLast M)ᵀ = projLast M := by
    ext i j; simp [projLast_apply, mul_comm]
  have hsbp := h.sbp_eq_symm
  rw [stiffnessMatrix_def, stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    sbpBoundaryOp_eq_projLast_sub_projFirst hM] at hsbp
  rw [penalizedTimeOp_def, timeAdjointOp_def, Matrix.mul_add, ← Matrix.mul_assoc, hHt_inv,
    Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_mul, diagInv_def,
    Matrix.diagonal_transpose, hprojL, neg_sub, Matrix.sub_mul, Matrix.mul_assoc,
    ← diagInv_def, hinv_Ht, Matrix.mul_one]
  ext i j
  have e := congrFun (congrFun hsbp i) j
  simp only [Matrix.add_apply, Matrix.sub_apply] at e ⊢
  linarith

/-- Adjoint identity for the centered penalized time operator: for
$D_t = \frac{1}{2}(D_t^+ + D_t^-)$ and $\widehat{D}_t = D_t - H_t^{-1} e_M e_M^\top$, we have
$H_t \widetilde{D}_t = -\widehat{D}_t^\top H_t$. -/
theorem penalizedTimeOp_adjoint_avg {M : ℕ} (hM : 2 ≤ M) {F : Submodule ℝ (ℝ → ℝ)}
    {t ht : Fin M → ℝ} {Dpt Dmt : Matrix (Fin M) (Fin M) ℝ}
    (h : IsDPSBPOperator F t ht Dpt Dmt) :
    let Dt := dpAverage Dpt Dmt
    Matrix.diagonal ht * penalizedTimeOp ht Dt = -(timeAdjointOp ht Dt)ᵀ * Matrix.diagonal ht := by
  intro Dt
  have hht : ∀ k, ht k ≠ 0 := fun k ↦ (h.weight_pos k).ne'
  have hHt_inv : Matrix.diagonal ht * diagInv ht = 1 := diagonal_mul_diagInv hht
  have hinv_Ht : diagInv ht * Matrix.diagonal ht = 1 := diagInv_mul_diagonal hht
  have hprojL : (projLast M)ᵀ = projLast M := by
    ext i j; simp [projLast_apply, mul_comm]
  have h1 := h.sbp_eq
  have h2 := h.sbp_eq_symm
  rw [stiffnessMatrix_def, stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    sbpBoundaryOp_eq_projLast_sub_projFirst hM] at h1 h2
  rw [penalizedTimeOp_def, timeAdjointOp_def, Matrix.mul_add, ← Matrix.mul_assoc, hHt_inv,
    Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_mul, diagInv_def,
    Matrix.diagonal_transpose, hprojL, neg_sub, Matrix.sub_mul, Matrix.mul_assoc,
    ← diagInv_def, hinv_Ht, Matrix.mul_one]
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [Dt, dpAverage_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.mul_smul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.add_mul, smul_eq_mul] at e1 e2 ⊢
  linarith

/-- Second-order adjoint composition identity: whenever
$H_t \widetilde{D}_t^{(k)} = -(\widehat{D}_t^{(k)})^\top H_t$ for $k \in \{i, j\}$, we have
$H_t \widetilde{D}_t^{(i)} \widetilde{D}_t^{(j)} =
(\widehat{D}_t^{(j)} \widehat{D}_t^{(i)})^\top H_t$. -/
theorem penalizedTimeOp_comp_adjoint {M : ℕ} {ht : Fin M → ℝ}
    {Dti Dtj Dhati Dhatj : Matrix (Fin M) (Fin M) ℝ}
    (hi : Matrix.diagonal ht * penalizedTimeOp ht Dti = -Dhatiᵀ * Matrix.diagonal ht)
    (hj : Matrix.diagonal ht * penalizedTimeOp ht Dtj = -Dhatjᵀ * Matrix.diagonal ht) :
    Matrix.diagonal ht * (penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) =
      (Dhatj * Dhati)ᵀ * Matrix.diagonal ht := by
  rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, hj]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_mul, Matrix.mul_assoc]

end TimeAdjointOperators

/-! ### Section 2: Discrete Time Reversal Operator $R$ (Lemma 4, `template.tex:812–818`) -/

section DiscreteTimeReversal

/-- Backward identity (order-reversal) matrix $R \in \mathbb{R}^{M \times M}$ with
$R_{ij} = 1$ if $i = j.\mathrm{rev}$ and $0$ otherwise. -/
@[expose, nolint defsWithUnderscore]
def backwardIdentity (M : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j ↦ if i = j.rev then 1 else 0

@[simp]
theorem backwardIdentity_apply {M : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin M) :
    backwardIdentity M R i j = if i = j.rev then 1 else 0 := rfl

theorem backwardIdentity_apply_eq_ite_add {M : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin M) :
    backwardIdentity M R i j = if (i : ℕ) + (j : ℕ) + 1 = M then 1 else 0 := by
  simp only [backwardIdentity_apply]
  congr 1; apply propext
  simp only [Fin.ext_iff, Fin.val_rev]
  omega

theorem backwardIdentity_transpose (M : ℕ) :
    (backwardIdentity M ℝ)ᵀ = backwardIdentity M ℝ := by
  ext i j; simp only [Matrix.transpose_apply, backwardIdentity_apply_eq_ite_add, add_comm]

theorem backwardIdentity_mul_self (M : ℕ) :
    backwardIdentity M ℝ * backwardIdentity M ℝ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.rev
    (fun k _ hk ↦ by simp [backwardIdentity_apply, show i ≠ k.rev from fun h ↦
      hk (by rw [h, Fin.rev_rev])]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [backwardIdentity_apply, Fin.rev_inj]

private lemma backwardIdentity_mul_diag_mul {M : ℕ} {d : Fin M → ℝ}
    (hsymm : ∀ k : Fin M, d ⟨M - 1 - k.1, by omega⟩ = d k) :
    backwardIdentity M ℝ * Matrix.diagonal d * backwardIdentity M ℝ =
      Matrix.diagonal d := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hr : ∀ k : Fin M, (Matrix.diagonal d * backwardIdentity M ℝ) k j =
      d k * (if k = j.rev then 1 else 0) := fun k ↦ by
    rw [Matrix.diagonal_mul, backwardIdentity_apply]
  simp_rw [hr, backwardIdentity_apply]
  rw [Finset.sum_eq_single i.rev (fun k _ hk ↦ by
      simp [show i ≠ k.rev from fun h ↦ hk (by rw [h, Fin.rev_rev])])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [Fin.rev_rev, ↓reduceIte, one_mul, Fin.rev_inj, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simpa [show i.rev = ⟨M - 1 - i.1, by omega⟩ from Fin.ext (by simp [Fin.val_rev]; omega)]
      using hsymm i
  · simp [hij]

theorem backwardIdentity_mul_projLast_mul (M : ℕ) :
    backwardIdentity M ℝ * projLast M * backwardIdentity M ℝ = projFirst M := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, projFirst_apply]
  have hr : ∀ k : Fin M, (projLast M * backwardIdentity M ℝ) k j =
      (if k.1 = M - 1 then 1 else 0) * (if j.1 = 0 then 1 else 0) := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.rev
      (fun l _ hl ↦ by simp [backwardIdentity_apply, hl])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [backwardIdentity_apply, projLast_apply, ↓reduceIte, mul_one, Fin.val_rev]
    by_cases hj0 : j.1 = 0 <;> simp [hj0, show M - (j.1 + 1) = M - 1 ↔ j.1 = 0 by omega]
  simp_rw [hr, backwardIdentity_apply]
  rw [Finset.sum_eq_single i.rev (fun k _ hk ↦ by
      simp [show i ≠ k.rev from fun h ↦ hk (by rw [h, Fin.rev_rev])])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [Fin.rev_rev, ↓reduceIte, one_mul, Fin.val_rev]
  by_cases hi0 : i.1 = 0 <;> simp [hi0, show M - (i.1 + 1) = M - 1 ↔ i.1 = 0 by omega]

theorem backwardIdentity_mul_projFirst_mul (M : ℕ) :
    backwardIdentity M ℝ * projFirst M * backwardIdentity M ℝ = projLast M := by
  rw [← backwardIdentity_mul_projLast_mul M, Matrix.mul_assoc, Matrix.mul_assoc,
    backwardIdentity_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, backwardIdentity_mul_self,
    Matrix.one_mul]

/-- Polynomial consistency under time reversal: if $D_t$ is exact on polynomials of degree $\le p$
on the temporal grid $t$, then $D_\tau = -R D_t R$ is exact on polynomials of degree $\le p$ on
the reversed temporal grid $\tau_k = T - t_{M-1-k}$. -/
theorem timeRevOp_poly_exact {M p : ℕ} (T : ℝ) {t : Fin M → ℝ}
    {Dt : Matrix (Fin M) (Fin M) ℝ}
    (hexact : ∀ f ∈ polySubspace p, Dt *ᵥ nodalEval t f = nodalDeriv t f) :
    let R := backwardIdentity M ℝ
    let τ : Fin M → ℝ := fun k ↦ T - t ⟨M - 1 - k.1, by omega⟩
    ∀ g ∈ polySubspace p, (-(R * Dt * R)) *ᵥ nodalEval τ g = nodalDeriv τ g := by
  intro R τ g hg
  have hcomp_mem : ∀ h ∈ polySubspace p, (fun s ↦ h (T - s)) ∈ polySubspace p := by
    intro h hh
    rw [polySubspace_def] at hh ⊢
    refine Submodule.span_induction (p := fun u _ ↦ (fun s ↦ u (T - s)) ∈
        Submodule.span ℝ (Set.range fun k : Fin (p + 1) ↦ fun s : ℝ ↦ s ^ k.1)) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨k, rfl⟩
      have hbin : (fun s : ℝ ↦ (T - s) ^ k.1) =
          ∑ j ∈ Finset.range (k.1 + 1),
            ((Nat.choose k.1 j : ℝ) * T ^ (k.1 - j) * (-1 : ℝ) ^ j) • (fun s : ℝ ↦ s ^ j) := by
        ext s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_eq_neg_one_mul, mul_pow]; ring
      rw [hbin]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; exact Submodule.smul_mem _ a hx
  have hdiff : Differentiable ℝ g := by
    rw [polySubspace_def] at hg
    refine Submodule.span_induction (p := fun u _ ↦ Differentiable ℝ u) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩; exact differentiable_pow k.1
    · exact differentiable_const 0
    · intro _ _ _ _ hx hy; exact hx.add hy
    · intro a _ _ hx; exact hx.const_mul a
  have hR_mulVec : ∀ (v : Fin M → ℝ) (k : Fin M), (R *ᵥ v) k = v k.rev := fun v k ↦ by
    simp only [Matrix.mulVec, dotProduct, R, backwardIdentity_apply]
    rw [Finset.sum_eq_single k.rev (fun l _ hl ↦ by
        have hne : k ≠ l.rev := fun h ↦ hl (by rw [h, Fin.rev_rev])
        simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have hτ_rev : ∀ k : Fin M, τ k.rev = T - t k := fun k ↦ by
    dsimp only [τ]
    congr 2; ext; simp [Fin.val_rev]; omega
  have hR_eval : R *ᵥ nodalEval τ g = nodalEval t (fun s ↦ g (T - s)) := by
    ext k; rw [hR_mulVec, nodalEval_apply, nodalEval_apply, hτ_rev]
  have hchain : ∀ s : ℝ, deriv (fun r ↦ g (T - r)) s = -deriv g (T - s) := fun s ↦ by
    have hd : HasDerivAt (fun r ↦ g (T - r)) (deriv g (T - s) * (-1)) s :=
      (hdiff (T - s)).hasDerivAt.comp s ((hasDerivAt_const s T).sub (hasDerivAt_id s) |>.congr_deriv
        (by ring))
    rw [hd.deriv]; ring
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR_eval,
    hexact _ (hcomp_mem g hg)]
  ext k
  rw [Pi.neg_apply, hR_mulVec, nodalDeriv_apply, nodalDeriv_apply, hchain, neg_neg]
  congr 1; dsimp only [τ]; congr 2; exact Fin.ext (by simp [Fin.val_rev]; omega)

/-- Time-reversed penalized temporal operator
$\widetilde{D}_\tau^{(k)} = D_\tau^{(k)} + H_t^{-1} e_1 e_1^\top$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def penalizedTauOp {M : ℕ} (ht : Fin M → ℝ) (Dtau : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Dtau + diagInv ht * projFirst M
theorem penalizedTauOp_def {M : ℕ} (ht : Fin M → ℝ) (Dtau : Matrix (Fin M) (Fin M) ℝ) :
    penalizedTauOp ht Dtau = Dtau + diagInv ht * projFirst M := rfl

/-- Time-reversal identity for penalized adjoint operators: for symmetric temporal quadrature
weights ($R H_t R = H_t$), setting $D_\tau^{(k)} = -R D_{t,\mathrm{dual}}^{(k)} R$ yields
$\widetilde{D}_\tau^{(k)} = -R \widehat{D}_t^{(k)} R$. -/
theorem penalizedTauOp_eq_neg_rev_adjoint_rev {M : ℕ} {ht : Fin M → ℝ}
    (hsymm : ∀ k : Fin M, ht ⟨M - 1 - k.1, by omega⟩ = ht k)
    (Dt_dual : Matrix (Fin M) (Fin M) ℝ) :
    let R := backwardIdentity M ℝ
    penalizedTauOp ht (-(R * Dt_dual * R)) = -(R * timeAdjointOp ht Dt_dual * R) := by
  intro R
  have hR_diag : R * diagInv ht * R = diagInv ht := by
    rw [diagInv_def]
    exact backwardIdentity_mul_diag_mul (fun k ↦ by rw [hsymm k])
  have hterm : R * (diagInv ht * projLast M) * R = diagInv ht * projFirst M := by
    calc R * (diagInv ht * projLast M) * R
        = (R * diagInv ht) * (R * R) * (projLast M * R) := by
            rw [backwardIdentity_mul_self]; simp [Matrix.mul_assoc]
      _ = (R * diagInv ht * R) * (R * projLast M * R) := by simp [Matrix.mul_assoc]
      _ = diagInv ht * projFirst M := by rw [hR_diag, backwardIdentity_mul_projLast_mul]
  rw [penalizedTauOp_def, timeAdjointOp_def, Matrix.mul_sub, Matrix.sub_mul, neg_sub, hterm]; abel

private lemma timeSOp_conj_neg_rev {M : ℕ} (hM : 2 ≤ M) {ht : Fin M → ℝ}
    (hsymm : ∀ k : Fin M, ht ⟨M - 1 - k.1, by omega⟩ = ht k) (D : Matrix (Fin M) (Fin M) ℝ) :
    let R := backwardIdentity M ℝ
    timeSOp ht (-(R * D * R)) =
      -(R * (Matrix.diagonal ht * D + Dᵀ * Matrix.diagonal ht - sbpBoundaryOp M) * R) := by
  intro R
  have hRT : Rᵀ = R := backwardIdentity_transpose M
  have hRR : R * R = 1 := backwardIdentity_mul_self M
  have hR_Ht : R * Matrix.diagonal ht * R = Matrix.diagonal ht :=
    backwardIdentity_mul_diag_mul hsymm
  have hR_sbp : R * sbpBoundaryOp M * R = -sbpBoundaryOp M := by
    rw [sbpBoundaryOp_eq_projLast_sub_projFirst hM, sub_eq_add_neg, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, backwardIdentity_mul_projLast_mul,
      backwardIdentity_mul_projFirst_mul]; abel
  have hHt_conj : Matrix.diagonal ht * (-(R * D * R)) = -(R * (Matrix.diagonal ht * D) * R) := by
    calc Matrix.diagonal ht * (-(R * D * R))
        = -(R * Matrix.diagonal ht * (R * R) * D * R) := by
            conv_lhs => rw [← hR_Ht]
            simp [Matrix.mul_assoc]
      _ = -(R * (Matrix.diagonal ht * D) * R) := by rw [hRR]; simp [Matrix.mul_assoc]
  rw [timeSOp_def, shiftedStiffness_def, stiffnessMatrix_def, Matrix.transpose_sub,
    Matrix.transpose_smul, sbpBoundaryOp_transpose M, hHt_conj, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_mul, hRT, Matrix.transpose_mul,
    Matrix.diagonal_transpose, ← Matrix.mul_assoc R (Dᵀ * Matrix.diagonal ht) R,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hR_sbp]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Time-reversed upwind property for $D_\tau^{(-)} = -R D_t^+ R$: if $(D_t^+, D_t^-, H_t)$ is a
DP-SBP operator with symmetric quadrature weights, then $D_\tau^{(-)}$ satisfies the time upwind
condition. -/
theorem penalizedTauOp_isTimeUpwindOperator_left {M : ℕ} (hM : 2 ≤ M)
    {F : Submodule ℝ (ℝ → ℝ)} {t ht : Fin M → ℝ}
    (hsymm : ∀ k : Fin M, ht ⟨M - 1 - k.1, by omega⟩ = ht k)
    {Dpt Dmt : Matrix (Fin M) (Fin M) ℝ} (h : IsDPSBPOperator F t ht Dpt Dmt) :
    let R := backwardIdentity M ℝ
    IsTimeUpwindOperator ht (-(R * Dpt * R)) := by
  intro R f
  have h1 := h.sbp_eq_symm
  rw [stiffnessMatrix_def, stiffnessMatrix_def, Matrix.transpose_mul,
    Matrix.diagonal_transpose] at h1
  have h2 : Matrix.diagonal ht * Dpt + Dptᵀ * Matrix.diagonal ht - sbpBoundaryOp M =
      Matrix.diagonal ht * (Dpt - Dmt) := by
    ext i j; have e := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_sub] at e ⊢; linarith
  have hS : timeSOp ht (-(R * Dpt * R)) = R * (Matrix.diagonal ht * (Dmt - Dpt)) * R := by
    rw [timeSOp_conj_neg_rev hM hsymm Dpt, h2, ← Matrix.neg_mul, ← Matrix.mul_neg,
      ← Matrix.mul_neg, neg_sub]
  rw [hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, backwardIdentity_transpose M, ← Matrix.mulVec_mulVec,
    ← weightedInner_eq_dotProduct, ← neg_nonpos, ← weightedInner_neg_right, ← Matrix.neg_mulVec,
    neg_sub]
  exact h.dissipative (R *ᵥ f)

/-- Time-reversed upwind property for the centered SBP operator
$D_\tau^{(0)} = -R \cdot \frac{1}{2}(D_t^+ + D_t^-) \cdot R$: $S_\tau^{(0)} = 0$ and the time
upwind condition holds with equality for symmetric quadrature weights. -/
theorem penalizedTauOp_isTimeUpwindOperator_avg {M : ℕ} (hM : 2 ≤ M)
    {F : Submodule ℝ (ℝ → ℝ)} {t ht : Fin M → ℝ}
    (hsymm : ∀ k : Fin M, ht ⟨M - 1 - k.1, by omega⟩ = ht k)
    {Dpt Dmt : Matrix (Fin M) (Fin M) ℝ} (h : IsDPSBPOperator F t ht Dpt Dmt) :
    let R := backwardIdentity M ℝ
    let Dt := dpAverage Dpt Dmt
    timeSOp ht (-(R * Dt * R)) = 0 ∧ IsTimeUpwindOperator ht (-(R * Dt * R)) := by
  intro R Dt
  have hmid : Matrix.diagonal ht * Dt + Dtᵀ * Matrix.diagonal ht - sbpBoundaryOp M = 0 := by
    have h1 := h.sbp_eq; have h2 := h.sbp_eq_symm
    rw [stiffnessMatrix_def, stiffnessMatrix_def, Matrix.transpose_mul,
      Matrix.diagonal_transpose] at h1 h2
    ext i j; have e1 := congrFun (congrFun h1 i) j; have e2 := congrFun (congrFun h2 i) j
    simp only [Dt, dpAverage_def, Matrix.mul_smul, Matrix.mul_add, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.smul_mul, Matrix.add_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e1 e2 ⊢; linarith
  have hS0 : timeSOp ht (-(R * Dt * R)) = 0 := by
    rw [timeSOp_conj_neg_rev hM hsymm Dt, hmid, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  exact ⟨hS0, fun f ↦ by rw [hS0]; simp⟩

/-- Counterexample showing that for a non-centered degree-1 DP-SBP operator
($D_t^- \neq D_t^+$ on the 3-node upwind grid with symmetric quadrature weights), the
time-reversed operator corresponding to $\widehat{D}_t^{(-)} = D_t^+ - H_t^{-1} e_M e_M^\top$
is $-R \widehat{D}_t^{(-)} R = (-R D_t^+ R) + H_t^{-1} e_1 e_1^\top$, which differs from
$(-R D_t^- R) + H_t^{-1} e_1 e_1^\top$. -/
theorem lemma4_time_reversal_direction_erratum_counterexample :
    let R := backwardIdentity 3 ℝ
    IsDPSBPOperator (polySubspace 1) upwind3Grid upwind3Weights upwind3Dplus upwind3Dminus ∧
    (∀ k : Fin 3, upwind3Weights ⟨3 - 1 - k.1, by omega⟩ = upwind3Weights k) ∧
    penalizedTauOp upwind3Weights (-(R * upwind3Dplus * R)) =
      -(R * timeAdjointOp upwind3Weights upwind3Dplus * R) ∧
    -(R * timeAdjointOp upwind3Weights upwind3Dplus * R) ≠
      penalizedTauOp upwind3Weights (-(R * upwind3Dminus * R)) := by
  intro R
  have hdp : IsDPSBPOperator (polySubspace 1) upwind3Grid upwind3Weights upwind3Dplus
      upwind3Dminus := by
    rw [polySubspace_one_eq_span]; exact isDPSBPOperator_upwind3
  have hsymm : ∀ k : Fin 3, upwind3Weights ⟨3 - 1 - k.1, by omega⟩ = upwind3Weights k := by
    intro k; fin_cases k <;> simp [upwind3Weights_def]
  have heq := penalizedTauOp_eq_neg_rev_adjoint_rev hsymm upwind3Dplus
  refine ⟨hdp, hsymm, heq, ?_⟩
  rw [← heq]
  intro hne
  have h00 := congrFun (congrFun hne 0) 0
  simp only [R, penalizedTauOp_def, upwind3Dplus_def, upwind3Dminus_def, upwind3CentralDiff_def,
    upwind3DissStiffness_def, upwind3Weights_def, diagInv_apply, projFirst_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, backwardIdentity_apply, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, smul_eq_mul] at h00
  norm_num at h00

end DiscreteTimeReversal

/-! ### Section 3: Fully Discrete Lagrangian, Adjoint System, and Theorem 11 -/

section FullyDiscreteAdjoint

private lemma genWeightedInner_spaceTimeWeights_eq_dotProduct {M N : ℕ} (h : Fin M → ℝ) (Δt : ℝ)
    (wx : Fin N → ℝ) (X Y : Fin M × Fin N → ℝ) :
    genWeightedInner (spaceTimeWeights h Δt wx) X Y =
      X ⬝ᵥ ((Matrix.diagonal (fun k ↦ h k * Δt) ⊗ₖ Matrix.diagonal wx) *ᵥ Y) := by
  rw [genWeightedInner_def, dotProduct]
  refine Finset.sum_congr rfl fun ⟨k, i⟩ _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.diagonal_apply, spaceTimeWeights_apply]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm])
        (fun hm ↦ absurd (Finset.mem_univ k) hm),
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp; ring

private lemma diag_mul_diagInvSq_mul_σB_transpose {N : ℕ} (wx c σ : Fin N → ℝ)
    (αL βL αR βR : ℝ) :
    (Matrix.diagonal wx * (diagInvSq c * (diagSq σ + semiDiscreteB wx c αL βL αR βR)))ᵀ =
      Matrix.diagonal wx * (diagInvSq c * (diagSq σ + semiDiscreteB wx c αL βL αR βR)) := by
  have hdiag : (Matrix.diagonal wx * (diagInvSq c * diagSq σ))ᵀ =
      Matrix.diagonal wx * (diagInvSq c * diagSq σ) := by
    simp [diagInvSq_def, diagSq_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  have hB_symm : (Matrix.diagonal wx * (diagInvSq c * semiDiscreteB wx c αL βL αR βR))ᵀ =
      Matrix.diagonal wx * (diagInvSq c * semiDiscreteB wx c αL βL αR βR) := by
    have hD : Matrix.diagonal wx * diagInvSq c * (diagInv wx * diagSq c) =
        Matrix.diagonal (fun i ↦ wx i * (c i ^ 2)⁻¹ * ((wx i)⁻¹ * c i ^ 2)) := by
      simp [diagInvSq_def, diagInv_def, diagSq_def, Matrix.diagonal_mul_diagonal]
    have hL : ∀ a b : Fin N, a ≠ b → projLast N a b = 0 := fun a b hab ↦ by
      rw [projLast_apply]; split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hab
      all_goals simp
    have hF : ∀ a b : Fin N, a ≠ b → projFirst N a b = 0 := fun a b hab ↦ by
      rw [projFirst_apply]; split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hab
      all_goals simp
    rw [semiDiscreteB_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [hL i j hij, hL j i (Ne.symm hij), hF i j hij, hF j i (Ne.symm hij)]; simp
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.transpose_add, hdiag, hB_symm]

private lemma hasDerivAt_genWeightedInner_mulVec {ι : Type*} [Fintype ι] (w Lam : ι → ℝ)
    (A : Matrix ι ι ℝ) {U : ℝ → ι → ℝ} {δU : ι → ℝ} (hU : HasDerivAt U δU 0) :
    HasDerivAt (fun ε : ℝ ↦ genWeightedInner w Lam (A *ᵥ U ε))
      (genWeightedInner w Lam (A *ᵥ δU)) 0 := by
  simp_rw [genWeightedInner_def, Matrix.mulVec, dotProduct]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hinner : HasDerivAt (fun ε : ℝ ↦ ∑ j : ι, A i j * U ε j)
      (∑ j : ι, A i j * δU j) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hU j).const_mul (A i j)
  simpa [mul_assoc] using (hinner.const_mul (Lam i)).const_mul (w i)

/-- Space-time Lagrangian $\mathbf{L}(\mathbf{U}, \boldsymbol{\Lambda})$, where
$H_t = \mathrm{diag}(h_1 \Delta t, \dots, h_M \Delta t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteLagrangian {M N : ℕ} (h : Fin M → ℝ) (Δt : ℝ)
    (wx c σ : Fin N → ℝ) (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (f g : Fin N → ℝ) (Sbar : Fin M × Fin N → ℝ)
    (Jtilde : (Fin M × Fin N → ℝ) → ℝ) (U Lam : Fin M × Fin N → ℝ) : ℝ :=
  let ht : Fin M → ℝ := fun k ↦ h k * Δt
  Jtilde U + genWeightedInner (spaceTimeWeights h Δt wx) Lam
    ((((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ diagInvSq c) *ᵥ U) +
     ((penalizedTimeOp ht Dtj ⊗ₖ
       (diagInvSq c * (diagSq σ + semiDiscreteB wx c αL βL αR βR))) *ᵥ U) -
     (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ semiDiscreteDxx wx Dmx) *ᵥ U) -
     (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
       (fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g + Sbar)))

/-- Fully discrete adjoint wave equation for
$\bar{\boldsymbol{\Lambda}} = (R \otimes I_x)\boldsymbol{\Lambda}$. -/
@[expose, nolint defsWithUnderscore]
def IsFullyDiscreteAdjointSol {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dtaui Dtauj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (gradJtilde : Fin M × Fin N → ℝ) (LamBar : Fin M × Fin N → ℝ) : Prop :=
  (((penalizedTauOp ht Dtauj * penalizedTauOp ht Dtaui) ⊗ₖ
      (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ LamBar) +
  ((penalizedTauOp ht Dtauj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ LamBar) =
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ LamBar) -
    (((backwardIdentity M ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde)

theorem isFullyDiscreteAdjointSol_def {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dtaui Dtauj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (gradJtilde : Fin M × Fin N → ℝ) (LamBar : Fin M × Fin N → ℝ) :
    IsFullyDiscreteAdjointSol ht wx c σ Dtaui Dtauj Dmx αL βL αR βR gradJtilde LamBar =
      ((((penalizedTauOp ht Dtauj * penalizedTauOp ht Dtaui) ⊗ₖ
          (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ LamBar) +
        ((penalizedTauOp ht Dtauj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ LamBar) =
          (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ LamBar) -
          (((backwardIdentity M ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde)) := rfl

private lemma fullyDiscrete_lagrangian_first_variation_alg {M N : ℕ} {Δt : ℝ}
    {wx c σ : Fin N → ℝ} {h : Fin M → ℝ}
    (hwx : ∀ i, wx i ≠ 0) (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ}
    {Dti Dtj Dhati Dhatj Dtaui Dtauj : Matrix (Fin M) (Fin M) ℝ}
    {Dmx : Matrix (Fin N) (Fin N) ℝ}
    (hi : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dti =
      -Dhatiᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    (hj : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dtj =
      -Dhatjᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    (htaui : penalizedTauOp (fun k ↦ h k * Δt) Dtaui =
      -(backwardIdentity M ℝ * Dhati * backwardIdentity M ℝ))
    (htauj : penalizedTauOp (fun k ↦ h k * Δt) Dtauj =
      -(backwardIdentity M ℝ * Dhatj * backwardIdentity M ℝ))
    (gradJtilde Lam δU : Fin M × Fin N → ℝ)
    (hadj : IsFullyDiscreteAdjointSol (fun k ↦ h k * Δt) wx c σ Dtaui Dtauj Dmx αL βL αR βR
      gradJtilde (((backwardIdentity M ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ Lam)) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
    genWeightedInner (spaceTimeWeights h Δt wx) δU gradJtilde +
      genWeightedInner (spaceTimeWeights h Δt wx) Lam
        ((((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ diagInvSq c) *ᵥ δU) +
         ((penalizedTimeOp ht Dtj ⊗ₖ (diagInvSq c * σB)) *ᵥ δU) -
         (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ semiDiscreteDxx wx Dmx) *ᵥ δU)) = 0 := by
  intro ht σB
  let Ht := Matrix.diagonal ht
  let Hx := Matrix.diagonal wx
  let R := backwardIdentity M ℝ
  let Idx : Matrix (Fin N) (Fin N) ℝ := 1
  let Idt : Matrix (Fin M) (Fin M) ℝ := 1
  have hRR : R * R = Idt := backwardIdentity_mul_self M
  have hHx_inv : Hx * diagInv wx = Idx := diagonal_mul_diagInv hwx
  have hcomp := penalizedTimeOp_comp_adjoint hi hj
  have hB_symm_all : (Ht ⊗ₖ (Hx * diagInvSq c))ᵀ = Ht ⊗ₖ (Hx * diagInvSq c) := by
    rw [Matrix.transpose_kronecker, show Htᵀ = Ht by simp [Ht],
      show (Hx * diagInvSq c)ᵀ = Hx * diagInvSq c by
        simp [Hx, diagInvSq_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]]
  have h1 : Lam ⬝ᵥ ((Ht ⊗ₖ Hx) *ᵥ (((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ
      diagInvSq c) *ᵥ δU)) =
      δU ⬝ᵥ ((Ht ⊗ₖ (Hx * diagInvSq c)) *ᵥ (((Dhatj * Dhati) ⊗ₖ Idx) *ᵥ Lam)) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hcomp]
    have htr : ((Dhatj * Dhati)ᵀ * Ht) ⊗ₖ (Hx * diagInvSq c) =
        (((Dhatj * Dhati) ⊗ₖ Idx)ᵀ * (Ht ⊗ₖ (Hx * diagInvSq c))) := by
      rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
    rw [htr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hB_symm_all]
  have hHx_σB_symm := diag_mul_diagInvSq_mul_σB_transpose wx c σ αL βL αR βR
  have h2 : Lam ⬝ᵥ ((Ht ⊗ₖ Hx) *ᵥ ((penalizedTimeOp ht Dtj ⊗ₖ (diagInvSq c * σB)) *ᵥ δU)) =
      -(δU ⬝ᵥ ((Ht ⊗ₖ (Hx * diagInvSq c)) *ᵥ ((Dhatj ⊗ₖ σB) *ᵥ Lam))) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hj]
    have htr : (-Dhatjᵀ * Ht) ⊗ₖ (Hx * (diagInvSq c * σB)) =
        -((Dhatj ⊗ₖ σB)ᵀ * (Ht ⊗ₖ (Hx * diagInvSq c))) := by
      rw [Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul, ← kronecker_neg_left,
        Matrix.neg_mul]; congr 1
      calc Hx * (diagInvSq c * σB)
          = (Hx * (diagInvSq c * σB))ᵀ := hHx_σB_symm.symm
        _ = σBᵀ * (Hx * diagInvSq c) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul,
                show (diagInvSq c)ᵀ = diagInvSq c by
                  simp [diagInvSq_def, Matrix.diagonal_transpose],
                show Hxᵀ = Hx by simp [Hx],
                Matrix.mul_assoc,
                show diagInvSq c * Hx = Hx * diagInvSq c by
                  simp [Hx, diagInvSq_def, Matrix.diagonal_mul_diagonal, mul_comm]]
    rw [htr, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm, ← Matrix.vecMul_transpose,
      ← Matrix.dotProduct_mulVec, hB_symm_all]
  have hc_cancel : diagInvSq c * diagSq c = Idx := by
    ext i j; simp only [diagInvSq_def, diagSq_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Idx, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, hc]
  have h3 : Lam ⬝ᵥ ((Ht ⊗ₖ Hx) *ᵥ (((Idt ⊗ₖ semiDiscreteDxx wx Dmx) *ᵥ δU))) =
      δU ⬝ᵥ ((Ht ⊗ₖ (Hx * diagInvSq c)) *ᵥ
        ((Idt ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ Lam)) := by
    have hHx_Dxx : Hx * semiDiscreteDxx wx Dmx = -(Dmxᵀ * Hx * Dmx) := by
      rw [semiDiscreteDxx_def, Matrix.mul_neg]
      congr 1
      calc Hx * (diagInv wx * Dmxᵀ * Matrix.diagonal wx * Dmx)
          = (Hx * diagInv wx) * (Dmxᵀ * Hx * Dmx) := by simp [Hx, Matrix.mul_assoc]
        _ = Dmxᵀ * Hx * Dmx := by rw [hHx_inv, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show Hx * diagInvSq c * (diagSq c * semiDiscreteDxx wx Dmx) =
          Hx * semiDiscreteDxx wx Dmx by
        calc Hx * diagInvSq c * (diagSq c * semiDiscreteDxx wx Dmx)
            = Hx * (diagInvSq c * diagSq c) * semiDiscreteDxx wx Dmx := by
                simp only [Matrix.mul_assoc]
          _ = Hx * semiDiscreteDxx wx Dmx := by rw [hc_cancel, Matrix.mul_one]]
    have hM_symm : (Ht ⊗ₖ (Hx * semiDiscreteDxx wx Dmx))ᵀ =
        Ht ⊗ₖ (Hx * semiDiscreteDxx wx Dmx) := by
      rw [Matrix.transpose_kronecker, show Htᵀ = Ht by simp [Ht], hHx_Dxx]
      simp [Hx, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, dotProduct_comm]
  have h4 : δU ⬝ᵥ ((Ht ⊗ₖ Hx) *ᵥ gradJtilde) =
      δU ⬝ᵥ ((Ht ⊗ₖ (Hx * diagInvSq c)) *ᵥ
        ((R ⊗ₖ Idx) *ᵥ (((R ⊗ₖ diagSq c) *ᵥ gradJtilde)))) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_assoc Ht, hRR, Matrix.mul_one,
      Matrix.mul_one, Matrix.mul_assoc Hx, hc_cancel, Matrix.mul_one]
  have htau_prod : (penalizedTauOp ht Dtauj * penalizedTauOp ht Dtaui) * R =
      R * (Dhatj * Dhati) := by
    rw [htauj, htaui]
    calc (-(R * Dhatj * R) * -(R * Dhati * R)) * R
        = R * Dhatj * (R * R) * Dhati * (R * R) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = R * (Dhatj * Dhati) := by
            rw [hRR, Matrix.mul_one, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have htau_single : penalizedTauOp ht Dtauj * R = -(R * Dhatj) := by
    rw [htauj, Matrix.neg_mul, Matrix.mul_assoc (R * Dhatj), hRR, Matrix.mul_one]
  have hadj_R : ((R ⊗ₖ Idx) *ᵥ
      ((((penalizedTauOp ht Dtauj * penalizedTauOp ht Dtaui) ⊗ₖ Idx) *ᵥ ((R ⊗ₖ Idx) *ᵥ Lam)) +
       ((penalizedTauOp ht Dtauj ⊗ₖ σB) *ᵥ ((R ⊗ₖ Idx) *ᵥ Lam)) -
       (((Idt ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ ((R ⊗ₖ Idx) *ᵥ Lam)) -
        ((R ⊗ₖ diagSq c) *ᵥ gradJtilde)))) = 0 := by
    rw [hadj, sub_self, Matrix.mulVec_zero]
  have hterm1 : (R ⊗ₖ Idx) *ᵥ (((penalizedTauOp ht Dtauj * penalizedTauOp ht Dtaui) ⊗ₖ Idx) *ᵥ
      ((R ⊗ₖ Idx) *ᵥ Lam)) = ((Dhatj * Dhati) ⊗ₖ Idx) *ᵥ Lam := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_assoc R, htau_prod, ← Matrix.mul_assoc, hRR,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have hterm2 : (R ⊗ₖ Idx) *ᵥ ((penalizedTauOp ht Dtauj ⊗ₖ σB) *ᵥ ((R ⊗ₖ Idx) *ᵥ Lam)) =
      -((Dhatj ⊗ₖ σB) *ᵥ Lam) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_assoc R, htau_single, Matrix.mul_neg,
      ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      kronecker_neg_left, Matrix.neg_mulVec]
  have hterm3 : (R ⊗ₖ Idx) *ᵥ ((Idt ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ
      ((R ⊗ₖ Idx) *ᵥ Lam)) = (Idt ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ Lam := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hRR, Matrix.mul_one]
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub, hterm1, hterm2, hterm3] at hadj_R
  have h_proj := congrArg (fun Z ↦ δU ⬝ᵥ ((Ht ⊗ₖ (Hx * diagInvSq c)) *ᵥ Z)) hadj_R
  rw [Matrix.mulVec_zero, dotProduct_zero] at h_proj
  rw [genWeightedInner_spaceTimeWeights_eq_dotProduct,
    genWeightedInner_spaceTimeWeights_eq_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_add,
    dotProduct_sub, dotProduct_add, h1, h2, h3, h4]
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg,
    dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_neg] at h_proj
  linarith

/-- Exact first variation of $\mathbf{L}(\mathbf{U}, \boldsymbol{\Lambda})$ with respect to
$\mathbf{U}$: when $D\widetilde{\mathbf{J}}(\mathbf{U})[\delta\mathbf{U}] =
(\delta\mathbf{U}, \nabla\widetilde{\mathbf{J}}(\mathbf{U}))_{H_t \otimes H_x}$ and
$\bar{\boldsymbol{\Lambda}} = (R \otimes I_x)\boldsymbol{\Lambda}$ solves the fully discrete
adjoint wave equation, the directional derivative of $\mathbf{L}(\mathbf{U}, \boldsymbol{\Lambda})$
at $\mathbf{U}$ in direction $\delta\mathbf{U}$ vanishes. -/
theorem fullyDiscrete_lagrangian_first_variation {M N : ℕ} {Δt : ℝ}
    {wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (_hht : ∀ k, h k * Δt ≠ 0)
    (hwx : ∀ i, wx i ≠ 0) (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ}
    (_hαL : αL ≠ 0) (_hαR : αR ≠ 0)
    {Dti Dtj Dhati Dhatj Dtaui Dtauj : Matrix (Fin M) (Fin M) ℝ}
    {Dmx : Matrix (Fin N) (Fin N) ℝ}
    (hi : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dti =
      -Dhatiᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    (hj : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dtj =
      -Dhatjᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    (htaui : penalizedTauOp (fun k ↦ h k * Δt) Dtaui =
      -(backwardIdentity M ℝ * Dhati * backwardIdentity M ℝ))
    (htauj : penalizedTauOp (fun k ↦ h k * Δt) Dtauj =
      -(backwardIdentity M ℝ * Dhatj * backwardIdentity M ℝ))
    {f g : Fin N → ℝ} {Sbar : Fin M × Fin N → ℝ}
    {Jtilde : (Fin M × Fin N → ℝ) → ℝ} {U gradJtilde Lam δU : Fin M × Fin N → ℝ}
    (hJ : HasDerivAt (fun ε : ℝ ↦ Jtilde (U + ε • δU))
      (genWeightedInner (spaceTimeWeights h Δt wx) δU gradJtilde) 0)
    (hadj : IsFullyDiscreteAdjointSol (fun k ↦ h k * Δt) wx c σ Dtaui Dtauj Dmx αL βL αR βR
      gradJtilde (((backwardIdentity M ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ Lam)) :
    HasDerivAt (fun ε : ℝ ↦ fullyDiscreteLagrangian h Δt wx c σ Dti Dtj Dmx αL βL αR βR f g Sbar
      Jtilde (U + ε • δU) Lam) 0 0 := by
  let ht : Fin M → ℝ := fun k ↦ h k * Δt
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  let Lop : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
    ((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ diagInvSq c) +
    (penalizedTimeOp ht Dtj ⊗ₖ (diagInvSq c * σB)) -
    ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ semiDiscreteDxx wx Dmx)
  let rhs : Fin M × Fin N → ℝ :=
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
      (fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g + Sbar))
  have hL_eq : (fun ε : ℝ ↦ fullyDiscreteLagrangian h Δt wx c σ Dti Dtj Dmx αL βL αR βR f g Sbar
      Jtilde (U + ε • δU) Lam) =
      fun ε : ℝ ↦ Jtilde (U + ε • δU) +
        (genWeightedInner (spaceTimeWeights h Δt wx) Lam (Lop *ᵥ (U + ε • δU)) -
          genWeightedInner (spaceTimeWeights h Δt wx) Lam rhs) := by
    ext ε
    simp only [fullyDiscreteLagrangian, ht, σB, Lop, rhs, Matrix.sub_mulVec, Matrix.add_mulVec,
      genWeightedInner_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  rw [hL_eq]
  have hU_deriv : HasDerivAt (fun ε : ℝ ↦ U + ε • δU) δU 0 := by
    rw [hasDerivAt_pi]; intro ki
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δU ki)).const_add (U ki)
  have hlin := hasDerivAt_genWeightedInner_mulVec (spaceTimeWeights h Δt wx) Lam Lop hU_deriv
  have halg := fullyDiscrete_lagrangian_first_variation_alg hwx hc hi hj htaui htauj
    gradJtilde Lam δU hadj
  have htot := hJ.fun_add (hlin.fun_sub (hasDerivAt_const (0 : ℝ)
    (genWeightedInner (spaceTimeWeights h Δt wx) Lam rhs)))
  refine htot.congr_deriv ?_
  simp only [Lop, Matrix.sub_mulVec, Matrix.add_mulVec, sub_zero]
  exact halg

/-- Fully discrete adjoint energy $\widetilde{\mathcal{E}}_k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteAdjointEnergy {M N : ℕ} (ht : Fin M → ℝ) (wx c : Fin N → ℝ)
    (Dtauj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (LamBar : Fin M × Fin N → ℝ) (k : ℕ) : ℝ :=
  fullyDiscreteEnergy wx c Dmx 0 0 LamBar
    ((penalizedTauOp ht Dtauj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ LamBar) k

/-- Adjoint boundary dissipation term $\widetilde{\mathrm{BT}}_{hk}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteAdjointBT {M N : ℕ} (ht : Fin M → ℝ) (αL βL αR βR : ℝ)
    (Dtauj : Matrix (Fin M) (Fin M) ℝ) (LamBar : Fin M × Fin N → ℝ) (k : Fin M) : ℝ :=
  fullyDiscreteBT αL βL αR βR
    (timeSlice ((penalizedTauOp ht Dtauj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ LamBar) k)

/-- Damped energy stability estimate for the fully discrete adjoint approximation when
$\widetilde{D}_\tau^{(i)} = \widetilde{D}_\tau^{(j)}$, including the $\mathbf{c}^{-1}$ scaling
factor inside the adjoint source norm. -/
theorem fullyDiscrete_adjoint_energy_damped_bound {M N px : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {Δt : ℝ} (hΔt : 0 < Δt) {xx wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hh : ∀ k, 0 < h k)
    {Dpx Dmx : Matrix (Fin N) (Fin N) ℝ} {Dtau : Matrix (Fin M) (Fin M) ℝ}
    (hx : IsDPSBPOperator (polySubspace px) xx wx Dpx Dmx)
    (hup : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dtau)
    (hc : ∀ i, c i ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    {gradJtilde : Fin M × Fin N → ℝ} {LamBar : Fin M × Fin N → ℝ}
    (hadj : IsFullyDiscreteAdjointSol (fun k ↦ h k * Δt) wx c σ Dtau Dtau Dmx αL βL αR βR
      gradJtilde LamBar) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let δ := 2 * sInf (Set.range fun i ↦ σ i ^ 2)
    0 < δ ∧
    fullyDiscreteAdjointEnergy ht wx c Dtau Dmx LamBar M +
      ∑ k : Fin M, fullyDiscreteAdjointBT ht αL βL αR βR Dtau LamBar k * h k * Δt ≤
      (1 / (2 * δ)) * ∑ k : Fin M, h k * weightedNormSq wx
        (diagInv c *ᵥ timeSlice (-(((backwardIdentity M ℝ) ⊗ₖ diagSq c) *ᵥ
          gradJtilde)) k) * Δt := by
  intro ht δ
  have hpen : IsFullyDiscretePenalizedSol ht wx c σ Dtau Dtau Dmx αL βL αR βR 0 0
      (-(((backwardIdentity M ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde)) LamBar := by
    rw [isFullyDiscretePenalizedSol_def, fullyDiscreteTildeSAT_def, padInit_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero, zero_add]
    rw [isFullyDiscreteAdjointSol_def] at hadj
    have hpeq : penalizedTimeOp ht Dtau = penalizedTauOp ht Dtau := by
      rw [penalizedTimeOp_def, penalizedTauOp_def]
    exact sub_eq_iff_eq_add.mpr (by rw [hpeq, hadj]; abel)
  have hht_ne : ∀ k, ht k ≠ 0 := fun k ↦ (mul_pos (hh k) hΔt).ne'
  have hfwd := (fullyDiscreteForward_iff_penalized ht hht_ne wx c σ Dtau Dtau Dmx αL βL αR βR
    hαL hαR 0 0 (-(((backwardIdentity M ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde)) LamBar).mpr hpen
  obtain ⟨_, hδ, hbound⟩ := fullyDiscrete_energy_damped_bound hM hN hΔt hh hx hup hup hc hσ
    hαL hαR hL hR (by norm_num) (by norm_num) rfl (by norm_num) hfwd
  have haux_eq : auxVelocity ht Dtau (-1) 0 LamBar =
      (penalizedTauOp ht Dtau ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ LamBar := by
    rw [auxVelocity_def, penalizedTauOp_def, padInit_zero, sub_zero, neg_one_smul,
      sub_neg_eq_add, Matrix.add_kronecker, Matrix.add_mulVec]
  have hE0 : fullyDiscreteEnergy wx c Dmx 0 0 LamBar (auxVelocity ht Dtau (-1) 0 LamBar) 0 = 0 := by
    simp [fullyDiscreteEnergy_zero, weightedNormSq_def, weightedInner_def]
  rw [haux_eq] at hE0 hbound
  rw [hE0, mul_zero, zero_add] at hbound
  exact ⟨hδ, hbound⟩

end FullyDiscreteAdjoint

/-! ### Section 4: Time Multiblock Formulation (`template.tex`, Appendix A, Eqs. (59)–(60)) -/

section TimeMultiblock

/-- Second-block initial-data transfer operator $\widetilde{\mathrm{SAT}}^{(2)}$ coupling
$\mathbf{U}^{(1)}$ on $[0, T/2]$ to $\mathbf{U}^{(2)}$ on $[T/2, T]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteMultiSAT2 {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR : ℝ)
    (U1 : Fin M × Fin N → ℝ) : Fin M × Fin N → ℝ :=
  let e1eM := Matrix.vecMulVec (stdBasisFirst M) (stdBasisLast M)
  (((penalizedTimeOp ht Dti * (diagInv ht * e1eM)) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1) +
  (((diagInv ht * e1eM) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U1) +
  (((diagInv ht * e1eM * penalizedTimeOp ht Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1)

/-- Two-block fully discrete forward system on $[0, T/2] \cup [T/2, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsFullyDiscreteTwoBlockSol {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (f g : Fin N → ℝ)
    (Sbar1 Sbar2 U1 U2 : Fin M × Fin N → ℝ) : Prop :=
  IsFullyDiscretePenalizedSol ht wx c σ Dti Dtj Dmx αL βL αR βR f g Sbar1 U1 ∧
  (((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U2) +
  ((penalizedTimeOp ht Dtj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U2) -
  (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U2) =
    fullyDiscreteMultiSAT2 ht wx c σ Dti Dtj αL βL αR βR U1 + Sbar2

/-- Time-multiblock coupling identity: for $M \ge 2$, the second-block equation is equivalent to
the single-block penalized equation with interface initial displacement
$\mathbf{f}^{(2)} = \mathbf{U}^{(1)}_M$ and interface initial velocity
$\mathbf{g}^{(2)} = ((D_t^{(j)} \otimes I_x)\mathbf{U}^{(1)})_M$. -/
theorem twoBlock_second_block_iff_penalized {M N : ℕ} (hM : 2 ≤ M) (ht : Fin M → ℝ)
    (_hht : ∀ k, ht k ≠ 0) (wx c σ : Fin N → ℝ) (Dti Dtj : Matrix (Fin M) (Fin M) ℝ)
    (Dmx : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR : ℝ) (_hαL : αL ≠ 0) (_hαR : αR ≠ 0)
    (Sbar2 U1 U2 : Fin M × Fin N → ℝ) :
    ((((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U2) +
      ((penalizedTimeOp ht Dtj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U2) -
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U2) =
        fullyDiscreteMultiSAT2 ht wx c σ Dti Dtj αL βL αR βR U1 + Sbar2) ↔
    IsFullyDiscretePenalizedSol ht wx c σ Dti Dtj Dmx αL βL αR βR
      (timeSlice U1 ⟨M - 1, by omega⟩)
      (timeSlice ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1) ⟨M - 1, by omega⟩)
      Sbar2 U2 := by
  let e1eM := Matrix.vecMulVec (stdBasisFirst M) (stdBasisLast M)
  have he1eM_pen : e1eM * penalizedTimeOp ht Dtj = e1eM * Dtj := by
    rw [penalizedTimeOp_def, Matrix.mul_add]
    have hzero : e1eM * (diagInv ht * projFirst M) = 0 := by
      ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [diagInv_def, Matrix.diagonal_mul]
      simp only [e1eM, Matrix.vecMulVec_apply, stdBasisLast_apply, projFirst_apply]
      by_cases hk0 : (k : ℕ) = 0
      · simp [hk0, show (0 : ℕ) ≠ M - 1 by omega]
      · simp [hk0]
    rw [hzero, add_zero]
  have he1eM : ∀ W : Fin M × Fin N → ℝ,
      ((e1eM ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ W) =
        padInit (timeSlice W ⟨M - 1, by omega⟩) := fun W ↦ by
    ext ⟨k, i⟩
    have h1 := congrFun (timeSlice_kronecker_mulVec e1eM (1 : Matrix (Fin N) (Fin N) ℝ) W k) i
    rw [timeSlice_apply] at h1; rw [h1, padInit_apply]
    simp only [e1eM, Matrix.one_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, stdBasisFirst_apply, stdBasisLast_apply, timeSlice_apply]
    rw [Finset.sum_eq_single ⟨M - 1, by omega⟩ (fun l _ hl ↦ by
        have hne : (l : ℕ) ≠ M - 1 := fun h ↦ hl (Fin.ext h)
        simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [mul_comm]
  have hproj_pad : ∀ (A : Matrix (Fin M) (Fin M) ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
      (v : Fin N → ℝ), ((A * projFirst M) ⊗ₖ B) *ᵥ padInit v = (A ⊗ₖ B) *ᵥ padInit v := by
    intro A B v
    have hp : (projFirst M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit v = padInit v := by
      rw [projFirst_kron_one_mulVec (by omega : 0 < M)]; ext ⟨k, i⟩
      simp [timeSlice_apply, padInit_apply, stdBasisFirst_apply]
    conv_lhs => rw [← Matrix.mul_one B, Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, hp]
  have hsat : fullyDiscreteMultiSAT2 ht wx c σ Dti Dtj αL βL αR βR U1 =
      fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR
        (timeSlice U1 ⟨M - 1, by omega⟩)
        (timeSlice ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1) ⟨M - 1, by omega⟩) := by
    unfold fullyDiscreteMultiSAT2; rw [fullyDiscreteTildeSAT_def]; dsimp only
    have ht1 : ((penalizedTimeOp ht Dti * (diagInv ht * e1eM)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1 =
        ((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
          (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit (timeSlice U1 ⟨M - 1, by omega⟩) := by
      conv_lhs =>
        rw [← Matrix.mul_assoc, ← Matrix.mul_one (1 : Matrix (Fin N) (Fin N) ℝ),
          Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, he1eM]
      rw [← Matrix.mul_assoc, hproj_pad]
    have ht2 : ((diagInv ht * e1eM) ⊗ₖ
        (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U1 =
        ((diagInv ht * projFirst M) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ
          padInit (timeSlice U1 ⟨M - 1, by omega⟩) := by
      conv_lhs =>
        rw [← Matrix.mul_one (diagSq σ + semiDiscreteB wx c αL βL αR βR),
          Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, he1eM]
      rw [hproj_pad]
    have ht3 : ((diagInv ht * e1eM * penalizedTimeOp ht Dtj) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1 =
        ((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
          padInit (timeSlice ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1)
            ⟨M - 1, by omega⟩) := by
      rw [Matrix.mul_assoc (diagInv ht) e1eM (penalizedTimeOp ht Dtj), he1eM_pen,
        ← Matrix.mul_assoc]
      calc ((diagInv ht * e1eM * Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1
          = (diagInv ht ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
              ((e1eM ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
                ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
        _ = ((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
              padInit (timeSlice ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U1)
                ⟨M - 1, by omega⟩) := by rw [he1eM, hproj_pad]
    rw [ht1, ht2, ht3]
  rw [isFullyDiscretePenalizedSol_def, hsat]

end TimeMultiblock

/-! ### Section 5: Discrete Objective, Initial-Displacement Gradient, and Algorithm 1 -/

section DiscreteInverseGradient

/-- Fully discrete boundary data misfit functional
$\widetilde{\mathbf{J}}(\mathbf{U}) = \frac{1}{2}(\mathbf{U} - \mathbf{U}^{\mathrm{obs}})^\top
(H_t \otimes (e_N e_N^\top + e_1 e_1^\top))(\mathbf{U} - \mathbf{U}^{\mathrm{obs}})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteBoundaryMisfit {M N : ℕ} (ht : Fin M → ℝ)
    (Uobs U : Fin M × Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((U - Uobs) ⬝ᵥ
    ((Matrix.diagonal ht ⊗ₖ (projLast N + projFirst N)) *ᵥ (U - Uobs)))

/-- Discrete gradient $\nabla_{\mathbf{f}}\mathbf{L}(\mathbf{U}, \boldsymbol{\Lambda}) =
\left((e_1^\top \widehat{D}_t^{(i)} \otimes \mathbf{c}^{-2}) -
(e_1^\top \otimes \mathbf{c}^{-2}(\boldsymbol{\sigma}^2 + B))\right)\boldsymbol{\Lambda}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteGradInitDisplacement {M N : ℕ} (hM : 0 < M) (wx c σ : Fin N → ℝ)
    (Dhati : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR : ℝ)
    (Lam : Fin M × Fin N → ℝ) : Fin N → ℝ :=
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  ∑ l : Fin M, (Dhati ⟨0, hM⟩ l) • (diagInvSq c *ᵥ timeSlice Lam l) -
    (diagInvSq c *ᵥ (σB *ᵥ timeSlice Lam ⟨0, hM⟩))

/-- Exact quadratic expansion of the discrete boundary misfit functional $\widetilde{\mathbf{J}}$
in direction $\delta\mathbf{U}$. -/
theorem fullyDiscreteBoundaryMisfit_first_variation {M N : ℕ} (ht : Fin M → ℝ)
    (Uobs U δU : Fin M × Fin N → ℝ) :
    (1 / 2 : ℝ) * ((U + δU - Uobs) ⬝ᵥ
        ((Matrix.diagonal ht ⊗ₖ (projLast N + projFirst N)) *ᵥ (U + δU - Uobs))) -
      fullyDiscreteBoundaryMisfit ht Uobs U =
    δU ⬝ᵥ ((Matrix.diagonal ht ⊗ₖ (projLast N + projFirst N)) *ᵥ (U - Uobs)) +
      (1 / 2 : ℝ) * (δU ⬝ᵥ ((Matrix.diagonal ht ⊗ₖ (projLast N + projFirst N)) *ᵥ δU)) := by
  let A := Matrix.diagonal ht ⊗ₖ (projLast N + projFirst N)
  have hAsymm : Aᵀ = A := by
    have hpL : (projLast N)ᵀ = projLast N := by ext i j; simp [projLast_apply, mul_comm]
    have hpF : (projFirst N)ᵀ = projFirst N := by ext i j; simp [projFirst_apply, mul_comm]
    simp [A, Matrix.transpose_kronecker, Matrix.diagonal_transpose, Matrix.transpose_add, hpL, hpF]
  have hsymm_dot : ∀ X Y : Fin M × Fin N → ℝ, X ⬝ᵥ (A *ᵥ Y) = Y ⬝ᵥ (A *ᵥ X) := fun X Y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm, dotProduct_comm]
  have hsplit : U + δU - Uobs = (U - Uobs) + δU := by ext ki; simp; ring
  unfold fullyDiscreteBoundaryMisfit
  change (1 / 2 : ℝ) * ((U + δU - Uobs) ⬝ᵥ (A *ᵥ (U + δU - Uobs))) -
    (1 / 2 : ℝ) * ((U - Uobs) ⬝ᵥ (A *ᵥ (U - Uobs))) =
    δU ⬝ᵥ (A *ᵥ (U - Uobs)) + (1 / 2 : ℝ) * (δU ⬝ᵥ (A *ᵥ δU))
  rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hsymm_dot (U - Uobs) δU]; ring

private lemma padInit_add_smul {M N : ℕ} (f δf : Fin N → ℝ) (ε : ℝ) :
    padInit (M := M) (f + ε • δf) = padInit f + ε • padInit δf := by
  ext ⟨k, i⟩; simp only [padInit_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma fullyDiscreteTildeSAT_add_smul {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR : ℝ) (f δf g : Fin N → ℝ) (ε : ℝ) :
    let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
    fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR (f + ε • δf) g =
      fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g +
        ε • ((((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
                (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf) +
             (((diagInv ht * projFirst M) ⊗ₖ σB) *ᵥ padInit δf)) := by
  intro σB
  rw [fullyDiscreteTildeSAT_def, fullyDiscreteTildeSAT_def, padInit_add_smul,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add]; abel

private lemma fullyDiscrete_grad_init_displacement_alg {M N : ℕ} (hM : 0 < M) {Δt : ℝ}
    {wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hht : ∀ k, h k * Δt ≠ 0)
    {Dti Dhati : Matrix (Fin M) (Fin M) ℝ}
    (hi : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dti =
      -Dhatiᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    {αL βL αR βR : ℝ} (δf : Fin N → ℝ) (LamST : Fin M × Fin N → ℝ) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR;
    -genWeightedInner (spaceTimeWeights h Δt wx) LamST
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
        ((((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
            (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf) +
         (((diagInv ht * projFirst M) ⊗ₖ σB) *ᵥ padInit δf))) =
      weightedInner wx δf
        (fullyDiscreteGradInitDisplacement hM wx c σ Dhati αL βL αR βR LamST) := by
  intro ht σB
  let Ht := Matrix.diagonal ht
  let Hx := Matrix.diagonal wx
  have hHt_diagInv_proj : Ht * (diagInv ht * projFirst M) = projFirst M := by
    rw [← Matrix.mul_assoc, diagonal_mul_diagInv hht, Matrix.one_mul]
  have hproj_pad : (projFirst M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf = padInit δf := by
    rw [projFirst_kron_one_mulVec hM]; ext ⟨k, i⟩
    simp [timeSlice_apply, padInit_apply, stdBasisFirst_apply]
  have hterm1 : LamST ⬝ᵥ ((Ht ⊗ₖ Hx) *ᵥ (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
      (((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf))) =
      -(weightedInner wx δf
        (∑ l : Fin M, (Dhati ⟨0, hM⟩ l) • (diagInvSq c *ᵥ timeSlice LamST l))) := by
    have hassoc : ((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf =
        ((penalizedTimeOp ht Dti * diagInv ht) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
          padInit δf := by
      conv_lhs =>
        rw [← Matrix.mul_assoc, ← Matrix.mul_one (1 : Matrix (Fin N) (Fin N) ℝ),
          Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, hproj_pad]
    rw [hassoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      ← Matrix.mul_assoc Ht, hi, Matrix.mul_assoc (-Dhatiᵀ),
      diagonal_mul_diagInv hht, Matrix.mul_one, kronecker_neg_left, Matrix.neg_mulVec,
      dotProduct_neg]
    congr 1
    rw [dotProduct_kronecker_mulVec, weightedInner_symm, weightedInner_eq_dotProduct]
    have hsum : ∑ l : Fin M, (diagInvSq c *ᵥ timeSlice LamST l) ⬝ᵥ
        (Hx *ᵥ (Dhati ⟨0, hM⟩ l • δf)) =
        (∑ l : Fin M, (Dhati ⟨0, hM⟩ l) • (diagInvSq c *ᵥ timeSlice LamST l)) ⬝ᵥ (Hx *ᵥ δf) := by
      simp only [dotProduct, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
    rw [← hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single ⟨0, hM⟩ (fun m _ hm ↦ by
        simp [timeSlice_padInit, show (m : ℕ) ≠ 0 from fun h ↦ hm (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [timeSlice_padInit, stdBasisFirst_apply, ↓reduceIte, one_smul, Matrix.transpose_apply]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      show Hx * diagInvSq c = diagInvSq c * Hx by
        simp [Hx, diagInvSq_def, Matrix.diagonal_mul_diagonal, mul_comm],
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show (diagInvSq c)ᵀ = diagInvSq c by simp [diagInvSq_def, Matrix.diagonal_transpose]]
  have hterm2 : LamST ⬝ᵥ ((Ht ⊗ₖ Hx) *ᵥ (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
      (((diagInv ht * projFirst M) ⊗ₖ σB) *ᵥ padInit δf))) =
      weightedInner wx δf (diagInvSq c *ᵥ (σB *ᵥ timeSlice LamST ⟨0, hM⟩)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc Hx, hHt_diagInv_proj,
      dotProduct_kronecker_mulVec]
    rw [Finset.sum_eq_single ⟨0, hM⟩ (fun k _ hk ↦ by
        simp [projFirst_apply, show (k : ℕ) ≠ 0 from fun h ↦ hk (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single ⟨0, hM⟩ (fun l _ hl ↦ by
        simp [projFirst_apply, show (l : ℕ) ≠ 0 from fun h ↦ hl (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [projFirst_apply, ↓reduceIte, mul_one, one_mul, timeSlice_padInit,
      stdBasisFirst_apply, one_smul]
    rw [weightedInner_symm, weightedInner_eq_dotProduct, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, diag_mul_diagInvSq_mul_σB_transpose wx c σ αL βL αR βR,
      dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, show Hxᵀ = Hx by simp [Hx], dotProduct_comm]
  rw [genWeightedInner_spaceTimeWeights_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_add,
    dotProduct_add, hterm1, hterm2, fullyDiscreteGradInitDisplacement, weightedInner_sub_right]
  ring

/-- Exact directional derivative of the space-time Lagrangian
$\mathbf{L}(\mathbf{U}, \boldsymbol{\Lambda})$ with respect to the initial displacement
$\mathbf{f}$ in direction $\delta\mathbf{f}$ equals
$(\delta\mathbf{f}, \nabla_{\mathbf{f}}\mathbf{L}(\mathbf{U}, \boldsymbol{\Lambda}))_{H_x}$
whenever $M > 0$, $h_k \Delta t \neq 0$, and
$H_t \widetilde{D}_t^{(i)} = -(\widehat{D}_t^{(i)})^\top H_t$. -/
theorem fullyDiscrete_grad_init_displacement_eq {M N : ℕ} (hM : 0 < M) {Δt : ℝ}
    {wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hht : ∀ k, h k * Δt ≠ 0)
    (_hwx : ∀ i, wx i ≠ 0) (_hc : ∀ i, c i ≠ 0)
    {Dti Dtj Dhati : Matrix (Fin M) (Fin M) ℝ} {Dmx : Matrix (Fin N) (Fin N) ℝ}
    (hi : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dti =
      -Dhatiᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    {αL βL αR βR : ℝ} (_hαL : αL ≠ 0) (_hαR : αR ≠ 0)
    {f g : Fin N → ℝ} {Sbar : Fin M × Fin N → ℝ}
    {Jtilde : (Fin M × Fin N → ℝ) → ℝ} {U Lam : Fin M × Fin N → ℝ} (δf : Fin N → ℝ) :
    HasDerivAt (fun ε : ℝ ↦
        fullyDiscreteLagrangian h Δt wx c σ Dti Dtj Dmx αL βL αR βR (f + ε • δf) g Sbar
          Jtilde U Lam)
      (weightedInner wx δf
        (fullyDiscreteGradInitDisplacement hM wx c σ Dhati αL βL αR βR Lam)) 0 := by
  let ht : Fin M → ℝ := fun k ↦ h k * Δt
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  let satLin : Fin M × Fin N → ℝ :=
    (((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf) +
    (((diagInv ht * projFirst M) ⊗ₖ σB) *ᵥ padInit δf)
  let c0 : ℝ := fullyDiscreteLagrangian h Δt wx c σ Dti Dtj Dmx αL βL αR βR f g Sbar Jtilde U Lam
  let d0 : ℝ := -genWeightedInner (spaceTimeWeights h Δt wx) Lam
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ satLin)
  have haff : (fun ε : ℝ ↦
      fullyDiscreteLagrangian h Δt wx c σ Dti Dtj Dmx αL βL αR βR (f + ε • δf) g Sbar
        Jtilde U Lam) = fun ε : ℝ ↦ c0 + ε * d0 := by
    ext ε
    simp only [fullyDiscreteLagrangian, c0, d0, ht, σB, satLin, fullyDiscreteTildeSAT_add_smul,
      add_right_comm _ (ε • _), Matrix.mulVec_add, Matrix.mulVec_smul, genWeightedInner_def,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
  rw [haff]
  have hd : HasDerivAt (fun ε : ℝ ↦ c0 + ε * d0) d0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d0).const_add c0
  exact hd.congr_deriv (fullyDiscrete_grad_init_displacement_alg hM hht hi δf Lam)

/-- Reduced-objective gradient formula with respect to the initial displacement $\mathbf{f}$:
when $\mathbf{U}(\varepsilon)$ solves the penalized forward system for initial displacement
$\mathbf{f} + \varepsilon\,\delta\mathbf{f}$ and $\bar{\boldsymbol{\Lambda}}$ solves the adjoint
system, the total directional derivative of $\widetilde{\mathbf{J}}(\mathbf{U}(\varepsilon))$ at
$\varepsilon = 0$ equals
$(\delta\mathbf{f}, \nabla_{\mathbf{f}}\mathbf{L}(\mathbf{U}(0), \boldsymbol{\Lambda}))_{H_x}$. -/
theorem fullyDiscrete_objective_grad_init_displacement_eq {M N : ℕ} (hM : 0 < M) {Δt : ℝ}
    {wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hht : ∀ k, h k * Δt ≠ 0)
    (hwx : ∀ i, wx i ≠ 0) (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ}
    (_hαL : αL ≠ 0) (_hαR : αR ≠ 0)
    {Dti Dtj Dhati Dhatj Dtaui Dtauj : Matrix (Fin M) (Fin M) ℝ}
    {Dmx : Matrix (Fin N) (Fin N) ℝ}
    (hi : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dti =
      -Dhatiᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    (hj : Matrix.diagonal (fun k ↦ h k * Δt) * penalizedTimeOp (fun k ↦ h k * Δt) Dtj =
      -Dhatjᵀ * Matrix.diagonal (fun k ↦ h k * Δt))
    (htaui : penalizedTauOp (fun k ↦ h k * Δt) Dtaui =
      -(backwardIdentity M ℝ * Dhati * backwardIdentity M ℝ))
    (htauj : penalizedTauOp (fun k ↦ h k * Δt) Dtauj =
      -(backwardIdentity M ℝ * Dhatj * backwardIdentity M ℝ))
    {f g : Fin N → ℝ} {Sbar : Fin M × Fin N → ℝ}
    {Jtilde : (Fin M × Fin N → ℝ) → ℝ} {U : ℝ → Fin M × Fin N → ℝ}
    {δU gradJtilde Lam : Fin M × Fin N → ℝ} (δf : Fin N → ℝ)
    (hU : HasDerivAt U δU 0)
    (hsol : ∀ ε : ℝ, IsFullyDiscretePenalizedSol (fun k ↦ h k * Δt) wx c σ Dti Dtj Dmx
      αL βL αR βR (f + ε • δf) g Sbar (U ε))
    (hJ : HasDerivAt (fun ε : ℝ ↦ Jtilde (U ε))
      (genWeightedInner (spaceTimeWeights h Δt wx) δU gradJtilde) 0)
    (hadj : IsFullyDiscreteAdjointSol (fun k ↦ h k * Δt) wx c σ Dtaui Dtauj Dmx αL βL αR βR
      gradJtilde (((backwardIdentity M ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ Lam)) :
    HasDerivAt (fun ε : ℝ ↦ Jtilde (U ε))
      (weightedInner wx δf
        (fullyDiscreteGradInitDisplacement hM wx c σ Dhati αL βL αR βR Lam)) 0 := by
  let ht : Fin M → ℝ := fun k ↦ h k * Δt
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  let Lop : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
    ((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ diagInvSq c) +
    (penalizedTimeOp ht Dtj ⊗ₖ (diagInvSq c * σB)) -
    ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ semiDiscreteDxx wx Dmx)
  let rhs0 : Fin M × Fin N → ℝ :=
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
      (fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g + Sbar))
  let satLin : Fin M × Fin N → ℝ :=
    (((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit δf) +
    (((diagInv ht * projFirst M) ⊗ₖ σB) *ᵥ padInit δf)
  have hc_cancel : diagInvSq c * diagSq c = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; simp only [diagInvSq_def, diagSq_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, hc]
  have hres_zero : ∀ ε : ℝ,
      Lop *ᵥ U ε - (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
        (fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR (f + ε • δf) g + Sbar)) = 0 := by
    intro ε
    have hmul := congrArg (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ ·) (hsol ε)
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc (diagInvSq c),
      hc_cancel] at hmul
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, hmul, sub_self]
  have hJ_eq : (fun ε : ℝ ↦ Jtilde (U ε)) = fun ε : ℝ ↦
      (Jtilde (U ε) + genWeightedInner (spaceTimeWeights h Δt wx) Lam (Lop *ᵥ U ε)) -
      (genWeightedInner (spaceTimeWeights h Δt wx) Lam rhs0 +
        ε * genWeightedInner (spaceTimeWeights h Δt wx) Lam
          (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ satLin)) := by
    ext ε
    have h0 := congrArg (genWeightedInner (spaceTimeWeights h Δt wx) Lam) (hres_zero ε)
    rw [show genWeightedInner (spaceTimeWeights h Δt wx) Lam 0 = 0 by
      simp [genWeightedInner_def]] at h0
    have hexp : genWeightedInner (spaceTimeWeights h Δt wx) Lam
        (Lop *ᵥ U ε - (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ
          (fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR (f + ε • δf) g + Sbar))) =
        genWeightedInner (spaceTimeWeights h Δt wx) Lam (Lop *ᵥ U ε) -
        (genWeightedInner (spaceTimeWeights h Δt wx) Lam rhs0 +
          ε * genWeightedInner (spaceTimeWeights h Δt wx) Lam
            (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ satLin)) := by
      simp only [fullyDiscreteTildeSAT_add_smul, add_right_comm _ (ε • _), Matrix.mulVec_add,
        Matrix.mulVec_smul, rhs0, satLin, genWeightedInner_def, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hJ_eq]
  have hlin := hasDerivAt_genWeightedInner_mulVec (spaceTimeWeights h Δt wx) Lam Lop hU
  have haff : HasDerivAt (fun ε : ℝ ↦
      genWeightedInner (spaceTimeWeights h Δt wx) Lam rhs0 +
        ε * genWeightedInner (spaceTimeWeights h Δt wx) Lam
          (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ satLin))
      (genWeightedInner (spaceTimeWeights h Δt wx) Lam
        (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ diagInvSq c) *ᵥ satLin)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
      (genWeightedInner (spaceTimeWeights h Δt wx) Lam rhs0)
  refine ((hJ.fun_add hlin).fun_sub haff).congr_deriv ?_
  have halgU := fullyDiscrete_lagrangian_first_variation_alg hwx hc hi hj htaui htauj
    gradJtilde Lam δU hadj
  have halgf := fullyDiscrete_grad_init_displacement_alg (wx := wx) (c := c) (σ := σ)
    (αL := αL) (βL := βL) (αR := αR) (βR := βR) hM hht hi δf Lam
  simp only [Lop, satLin, Matrix.sub_mulVec, Matrix.add_mulVec] at halgU halgf ⊢; linarith

/-- Reparameterization identity: under $\boldsymbol{\eta} = H_x^{1/2}\mathbf{f}$
($\mathbf{f} = H_x^{-1/2}\boldsymbol{\eta}$), the $H_x$-inner product
$(\delta\mathbf{f}, \nabla_{\mathbf{f}}\mathbf{L})_{H_x}$ equals the Euclidean pairing
$\delta\boldsymbol{\eta}^\top (H_x^{1/2}\nabla_{\mathbf{f}}\mathbf{L})$. -/
theorem fullyDiscrete_reparam_grad_eq {N : ℕ} {wx : Fin N → ℝ} (hwx : ∀ i, 0 < wx i)
    (δη grad_f : Fin N → ℝ) :
    let HxSqrt : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (wx i)
    let HxInvSqrt : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (wx i))⁻¹
    weightedInner wx (HxInvSqrt *ᵥ δη) grad_f = δη ⬝ᵥ (HxSqrt *ᵥ grad_f) := by
  intro HxSqrt HxInvSqrt
  rw [weightedInner_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [HxInvSqrt, HxSqrt, Matrix.mulVec_diagonal]
  have hne : Real.sqrt (wx i) ≠ 0 := (Real.sqrt_pos.mpr (hwx i)).ne'
  conv_lhs => arg 1; rw [← Real.mul_self_sqrt (hwx i).le]
  field_simp [hne]

end DiscreteInverseGradient

/-! ### Section 6: Counterexamples for Semi-Discrete and Fully Discrete Errata -/

section DiscreteErrataCounterexamples

/-- Counterexample showing that reversing the sign on the boundary forcing in the compact
semi-discrete system is incompatible with solutions of the semi-discrete forward system on the
two-node trapezoidal DP-SBP grid. -/
theorem semiDiscrete_eq28_sign_erratum_counterexample :
    let w := trapezoidalWeights
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let σ : Fin 2 → ℝ := fun _ ↦ 0
    let bL : ℝ → ℝ := fun _ ↦ 1
    let bR : ℝ → ℝ := fun _ ↦ -1
    let u : ℝ → Fin 2 → ℝ := fun t _ ↦ -(t ^ 2)
    let literalTildeS : ℝ → Fin 2 → ℝ := fun t ↦
      diagInv w *ᵥ (diagSq c *ᵥ
        (((1 : ℝ)⁻¹ * bL t) • stdBasisFirst 2 - ((1 : ℝ)⁻¹ * bR t) • stdBasisLast 2))
    IsDPSBPOperator (polySubspace 1) trapezoidalGrid w trapezoidalDiff trapezoidalDiff ∧
    IsSemiDiscreteForwardSol 1 w c σ trapezoidalDiff trapezoidalDiff 1 0 1 0 1 (-1)
      (fun _ _ ↦ 0) bL bR 0 0 u ∧
    ¬ IsSemiDiscreteCompactSol 1 w c σ trapezoidalDiff 1 0 1 0 literalTildeS 0 0 u := by
  intro w c σ bL bR u literalTildeS
  have hdp : IsDPSBPOperator (polySubspace 1) trapezoidalGrid w trapezoidalDiff trapezoidalDiff :=
    polySubspace_one_eq_span ▸ isDPSBPOperator_trapezoidal
  have hdm : ∀ t : ℝ, trapezoidalDiff *ᵥ u t = 0 := fun t ↦ by
    ext i; rw [trapezoidalDiff_def]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
  have hd1 : ∀ t : ℝ, HasDerivAt u (fun _ ↦ -(2 * t)) t := fun t ↦
    hasDerivAt_pi.2 fun _ ↦ by simpa [u] using (hasDerivAt_pow 2 t).fun_neg
  have hderiv1 : ∀ t : ℝ, deriv u t = fun _ ↦ -(2 * t) := fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv u) (fun _ ↦ -2) t := fun t ↦ by
    rw [show deriv u = fun s _ ↦ -(2 * s) from funext hderiv1]
    exact hasDerivAt_pi.2 fun _ ↦ by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg
  have hσB : diagSq σ + semiDiscreteB w c 1 0 1 0 = 0 := by
    ext i j; simp only [Matrix.add_apply, diagSq_apply, semiDiscreteB_apply, σ, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hcomp : IsSemiDiscreteCompactSol 1 w c σ trapezoidalDiff 1 0 1 0
      (semiDiscreteTildeS w c 1 1 (fun _ _ ↦ 0) bL bR) 0 0 u := by
    refine ⟨fun t _ ↦ ⟨(hd1 t).differentiableAt, (hd2 t).differentiableAt⟩,
      fun t _ ↦ ?_, by ext i; simp [u], by rw [hderiv1 0]; ext i; simp⟩
    rw [(hd2 t).deriv, hσB, Matrix.zero_mulVec, add_zero, semiDiscreteDxx_mulVec, hdm t]
    simp only [Matrix.mulVec_zero, neg_zero, zero_add]
    ext i
    simp only [semiDiscreteTildeS_apply, diagInv_mulVec, diagSq_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, stdBasisFirst_apply, stdBasisLast_apply, w, c, bL, bR,
      trapezoidalWeights_def]
    fin_cases i <;> norm_num
  refine ⟨hdp, (semiDiscreteForward_iff_compact (by omega) hdp one_ne_zero one_ne_zero).mpr hcomp,
    fun hlit ↦ ?_⟩
  have h0 := congrFun (hlit.2.1 0 ⟨le_refl 0, zero_le_one⟩) ⟨0, by omega⟩
  rw [(hd2 0).deriv, hσB, Matrix.zero_mulVec, add_zero, semiDiscreteDxx_mulVec, hdm 0] at h0
  simp only [Matrix.mulVec_zero, neg_zero, zero_add, literalTildeS, diagInv_mulVec, diagSq_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisFirst_apply, stdBasisLast_apply, w, c,
    bL, bR, trapezoidalWeights_def] at h0
  norm_num at h0

private lemma semiDiscrete_adjoint_erratum_witness :
    IsDPSBPOperator (polySubspace 1) trapezoidalGrid trapezoidalWeights trapezoidalDiff
      trapezoidalDiff ∧
    IsSemiDiscreteAdjointSol 1 trapezoidalWeights (fun _ ↦ 10) (fun _ ↦ 1) trapezoidalDiff
      1 0 1 0 (fun t _ ↦ -(2 + 2 * (1 - t)) / 100) (fun tau _ ↦ tau ^ 2) ∧
    semiDiscreteAdjointEnergy trapezoidalWeights (fun _ ↦ 10) trapezoidalDiff
      (fun tau _ ↦ tau ^ 2) 1 = 1 / 50 ∧
    semiDiscreteAdjointEnergy trapezoidalWeights (fun _ ↦ 10) trapezoidalDiff
      (fun tau _ ↦ tau ^ 2) 0 = 0 ∧
    (∫ s in (0 : ℝ)..1, semiDiscreteAdjointBT 2 1 0 1 0 (fun tau _ ↦ tau ^ 2) s) = 0 ∧
    (∀ s : ℝ, weightedNormSq trapezoidalWeights (fun _ ↦ -(2 + 2 * (1 - (1 - s))) / 100) =
      ((2 + 2 * s) / 100) ^ 2) := by
  have hdp : IsDPSBPOperator (polySubspace 1) trapezoidalGrid trapezoidalWeights trapezoidalDiff
      trapezoidalDiff := polySubspace_one_eq_span ▸ isDPSBPOperator_trapezoidal
  have hdm : ∀ tau : ℝ, trapezoidalDiff *ᵥ (fun _ : Fin 2 ↦ tau ^ 2) = 0 := fun tau ↦ by
    ext i; rw [trapezoidalDiff_def]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd1 : ∀ tau : ℝ, HasDerivAt (fun (s : ℝ) (_ : Fin 2) ↦ s ^ 2) (fun _ ↦ 2 * tau) tau :=
    fun tau ↦ hasDerivAt_pi.2 fun _ ↦ by simpa using (hasDerivAt_pow 2 tau)
  have hderiv1 : ∀ tau : ℝ, deriv (fun (s : ℝ) (_ : Fin 2) ↦ s ^ 2) tau = fun _ ↦ 2 * tau :=
    fun tau ↦ (hd1 tau).deriv
  have hd2 : ∀ tau : ℝ, HasDerivAt (deriv fun (s : ℝ) (_ : Fin 2) ↦ s ^ 2) (fun _ ↦ 2) tau :=
    fun tau ↦ by
      rw [show deriv (fun (s : ℝ) (_ : Fin 2) ↦ s ^ 2) = fun s _ ↦ 2 * s from funext hderiv1]
      exact hasDerivAt_pi.2 fun _ ↦ by simpa using (hasDerivAt_id tau).const_mul (2 : ℝ)
  have hσB : diagSq (fun _ : Fin 2 ↦ (1 : ℝ)) +
      semiDiscreteB trapezoidalWeights (fun _ ↦ 10) 1 0 1 0 = 1 := by
    ext i j; simp only [Matrix.add_apply, diagSq_apply, semiDiscreteB_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hadj : IsSemiDiscreteAdjointSol 1 trapezoidalWeights (fun _ ↦ 10) (fun _ ↦ 1)
      trapezoidalDiff 1 0 1 0 (fun t _ ↦ -(2 + 2 * (1 - t)) / 100) (fun tau _ ↦ tau ^ 2) := by
    refine ⟨fun tau _ ↦ ⟨(hd1 tau).differentiableAt, (hd2 tau).differentiableAt⟩,
      fun tau _ ↦ ?_, by ext i; simp, by rw [hderiv1 0]; ext i; simp⟩
    rw [(hd2 tau).deriv, hderiv1 tau, hσB, Matrix.one_mulVec, semiDiscreteDxx_mulVec, hdm tau]
    simp only [Matrix.mulVec_zero, neg_zero, zero_sub, diagSq_mulVec]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, sub_sub_cancel]; ring
  have hE1 : semiDiscreteAdjointEnergy trapezoidalWeights (fun _ ↦ 10) trapezoidalDiff
      (fun tau _ ↦ tau ^ 2) 1 = 1 / 50 := by
    rw [semiDiscreteAdjointEnergy_def, semiDiscreteEnergy_def, hderiv1 1, hdm 1]
    simp only [weightedNormSq_def, weightedInner_def, diagInv_mulVec, trapezoidalWeights_def,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  have hE0 : semiDiscreteAdjointEnergy trapezoidalWeights (fun _ ↦ 10) trapezoidalDiff
      (fun tau _ ↦ tau ^ 2) 0 = 0 := by
    rw [semiDiscreteAdjointEnergy_def, semiDiscreteEnergy_def, hderiv1 0, hdm 0]
    simp only [weightedNormSq_def, weightedInner_def, diagInv_mulVec, trapezoidalWeights_def,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  have hnorm : ∀ s : ℝ, weightedNormSq trapezoidalWeights
      (fun _ ↦ -(2 + 2 * (1 - (1 - s))) / 100) = ((2 + 2 * s) / 100) ^ 2 := fun s ↦ by
    rw [weightedNormSq_def, weightedInner_def]
    simp only [trapezoidalWeights_def, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_sub_cancel]; ring
  exact ⟨hdp, hadj, hE1, hE0, by simp, hnorm⟩

/-- Counterexample showing that the semi-discrete damped adjoint energy bound fails without the
wave-speed factor $\mathbf{c}$ inside $\|\mathbf{c}\nabla\mathbf{J}\|_{H_x}$: on the two-node
trapezoidal DP-SBP grid with $c = 10\,\mathbf{1}$, $\sigma = \mathbf{1}$, homogeneous Neumann
boundary conditions, and $\bar{\boldsymbol{\lambda}}(\tau) = \tau^2 \mathbf{1}$ on $[0, 1]$, the
unscaled bound is violated. -/
theorem semiDiscrete_adjoint_damped_bound_erratum_counterexample :
    let w := trapezoidalWeights
    let c : Fin 2 → ℝ := fun _ ↦ 10
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let gradJ : ℝ → Fin 2 → ℝ := fun t _ ↦ -(2 + 2 * (1 - t)) / 100
    let lamBar : ℝ → Fin 2 → ℝ := fun tau _ ↦ tau ^ 2
    let δ := 2 * sInf (Set.range fun i : Fin 2 ↦ σ i ^ 2)
    IsDPSBPOperator (polySubspace 1) trapezoidalGrid w trapezoidalDiff trapezoidalDiff ∧
    IsSemiDiscreteAdjointSol 1 w c σ trapezoidalDiff 1 0 1 0 gradJ lamBar ∧
    0 < δ ∧
    ¬ (semiDiscreteAdjointEnergy w c trapezoidalDiff lamBar 1 +
        ∫ s in (0 : ℝ)..1, semiDiscreteAdjointBT 2 1 0 1 0 lamBar s ≤
      semiDiscreteAdjointEnergy w c trapezoidalDiff lamBar 0 +
        δ⁻¹ * ∫ s in (0 : ℝ)..1, weightedNormSq w (gradJ (1 - s))) := by
  intro w c σ gradJ lamBar δ
  obtain ⟨hdp, hadj, hE1, hE0, hbt, hnorm_eq⟩ := semiDiscrete_adjoint_erratum_witness
  have hδ : δ = 2 := by
    dsimp only [δ]; rw [show (Set.range fun i : Fin 2 ↦ σ i ^ 2) = {1} by ext y; simp [σ],
      csInf_singleton]; norm_num
  have hgrad_le : ∫ s in (0 : ℝ)..1, weightedNormSq w (gradJ (1 - s)) ≤ (16 : ℝ) / 10000 := by
    have hfn : (fun s : ℝ ↦ weightedNormSq w (gradJ (1 - s))) = fun s ↦ ((2 + 2 * s) / 100) ^ 2 :=
      funext hnorm_eq
    rw [hfn]
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1)
      zero_le_one (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const
      fun s hs ↦ by nlinarith [hs.1, hs.2]
  refine ⟨hdp, hadj, by linarith, fun hle ↦ ?_⟩
  rw [hE1, hE0, hbt, hδ] at hle; linarith

/-- Counterexample showing that the semi-discrete square-root adjoint energy bound also fails
without the wave-speed factor $\mathbf{c}$ inside $\|\mathbf{c}\nabla\mathbf{J}\|_{H_x}$ for every
nonnegative decay rate $\gamma_h \ge 0$, using the same two-node trapezoidal adjoint solution. -/
theorem semiDiscrete_adjoint_sqrt_energy_bound_erratum_counterexample :
    let w := trapezoidalWeights
    let c : Fin 2 → ℝ := fun _ ↦ 10
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let gradJ : ℝ → Fin 2 → ℝ := fun t _ ↦ -(2 + 2 * (1 - t)) / 100
    let lamBar : ℝ → Fin 2 → ℝ := fun tau _ ↦ tau ^ 2
    IsDPSBPOperator (polySubspace 1) trapezoidalGrid w trapezoidalDiff trapezoidalDiff ∧
    IsSemiDiscreteAdjointSol 1 w c σ trapezoidalDiff 1 0 1 0 gradJ lamBar ∧
    ∀ γh : ℝ, 0 ≤ γh →
      ¬ (Real.sqrt (semiDiscreteAdjointEnergy w c trapezoidalDiff lamBar 1) ≤
        Real.exp (-γh * 1) *
          (Real.sqrt (semiDiscreteAdjointEnergy w c trapezoidalDiff lamBar 0) +
            ∫ s in (0 : ℝ)..1, Real.exp (γh * s) * weightedNorm w (gradJ (1 - s)))) := by
  intro w c σ gradJ lamBar
  obtain ⟨hdp, hadj, hE1, hE0, _, hnorm_eq⟩ := semiDiscrete_adjoint_erratum_witness
  refine ⟨hdp, hadj, fun γh hγh hle ↦ ?_⟩
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (γh * s) * weightedNorm w (gradJ (1 - s)) ≤ Real.exp γh * (4 / 100) := by
    intro s hs
    rw [weightedNorm_def, show weightedNormSq w (gradJ (1 - s)) = ((2 + 2 * s) / 100) ^ 2 from
      hnorm_eq s, Real.sqrt_sq (by linarith [hs.1])]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (by linarith [hs.2])
      (by linarith [hs.1]) (Real.exp_pos _).le
  have hint : ∫ s in (0 : ℝ)..1, Real.exp (γh * s) * weightedNorm w (gradJ (1 - s)) ≤
      Real.exp γh * (4 / 100) := by
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (γh * s) * weightedNorm w (gradJ (1 - s))) := by
      have hfn : (fun s : ℝ ↦ Real.exp (γh * s) * weightedNorm w (gradJ (1 - s))) =
          fun s ↦ Real.exp (γh * s) * Real.sqrt (((2 + 2 * s) / 100) ^ 2) :=
        funext fun s ↦ by rw [weightedNorm_def]; exact congrArg (_ * Real.sqrt ·) (hnorm_eq s)
      rw [hfn]; fun_prop
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1)
      zero_le_one (hcont.intervalIntegrable 0 1) intervalIntegrable_const hpt
  rw [hE1, hE0, Real.sqrt_zero, zero_add] at hle
  have hmul := mul_le_mul_of_nonneg_left hint (Real.exp_pos (-γh * 1)).le
  have hcancel : Real.exp (-γh * 1) * (Real.exp γh * (4 / 100)) = 4 / 100 := by
    rw [← mul_assoc, ← Real.exp_add, show -γh * 1 + γh = 0 by ring, Real.exp_zero, one_mul]
  have hsqrt_le : Real.sqrt (1 / 50 : ℝ) ≤ 4 / 100 := by linarith
  have hsq : (Real.sqrt (1 / 50 : ℝ)) ^ 2 ≤ (4 / 100 : ℝ) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (1 / 50)]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 50)] at hsq; norm_num at hsq

/-- Counterexample showing that the fully discrete damped adjoint energy bound fails without the
$\mathbf{c}^{-1}$ scaling factor inside the adjoint source norm: on the two-node trapezoidal
space-time grid with $c = 1/10$, $\sigma = 1$, homogeneous Neumann boundary conditions, and
spatially constant $\bar{\boldsymbol{\Lambda}}_{k,i} = [0, 1]_k$, the adjoint energy is $50$
while the unscaled source bound evaluates to $5/4$. -/
theorem fullyDiscrete_adjoint_damped_bound_erratum_counterexample :
    let w := trapezoidalWeights
    let c : Fin 2 → ℝ := fun _ ↦ 1 / 10
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let LamBar : Fin 2 × Fin 2 → ℝ := fun ki ↦ if ki.1.1 = 0 then 0 else 1
    let gradJtilde : Fin 2 × Fin 2 → ℝ := fun ki ↦ if ki.1.1 = 0 then -100 else -300
    let δ := 2 * sInf (Set.range fun i : Fin 2 ↦ σ i ^ 2)
    IsFullyDiscreteAdjointSol w w c σ trapezoidalDiff trapezoidalDiff trapezoidalDiff
      1 0 1 0 gradJtilde LamBar ∧
    0 < δ ∧
    ¬ (fullyDiscreteAdjointEnergy w w c trapezoidalDiff trapezoidalDiff LamBar 2 +
        ∑ k : Fin 2, fullyDiscreteAdjointBT w 1 0 1 0 trapezoidalDiff LamBar k * w k * 1 ≤
      (1 / (2 * δ)) * ∑ k : Fin 2, w k * weightedNormSq w
        (timeSlice (((backwardIdentity 2 ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde) k) * 1) := by
  intro w c σ LamBar gradJtilde δ
  have hpen_eval : ∀ (V : Fin 2 × Fin 2 → ℝ) (k i : Fin 2),
      ((penalizedTauOp w trapezoidalDiff ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ V) (k, i) =
        ∑ l : Fin 2, penalizedTauOp w trapezoidalDiff k l * V (l, i) := fun V k i ↦ by
    have h1 := congrFun (timeSlice_kronecker_mulVec (penalizedTauOp w trapezoidalDiff)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) V k) i
    simpa [timeSlice_apply, Matrix.one_mulVec, Finset.sum_apply] using h1
  have hpen1 : (penalizedTauOp w trapezoidalDiff ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ LamBar =
      fun _ ↦ 1 := by
    ext ⟨k, i⟩; rw [hpen_eval]
    simp only [penalizedTauOp_def, Matrix.add_apply, Fin.sum_univ_two, Fin.isValue, LamBar,
      diagInv_def, projFirst_def, Matrix.diagonal_mul, w, trapezoidalWeights_def,
      Matrix.vecMulVec_apply, stdBasisFirst_apply, trapezoidalDiff_def]
    fin_cases k <;> fin_cases i <;> simp
  have hpen2 : ((penalizedTauOp w trapezoidalDiff * penalizedTauOp w trapezoidalDiff) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ LamBar = fun ki ↦ if ki.1.1 = 0 then 2 else 0 := by
    conv_lhs =>
      rw [← Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.mul_kronecker_mul,
        ← Matrix.mulVec_mulVec, hpen1]
    ext ⟨k, i⟩; rw [hpen_eval]
    simp only [penalizedTauOp_def, Matrix.add_apply, Fin.sum_univ_two, Fin.isValue,
      diagInv_def, projFirst_def, Matrix.diagonal_mul, w, trapezoidalWeights_def,
      Matrix.vecMulVec_apply, stdBasisFirst_apply, trapezoidalDiff_def]
    fin_cases k <;> fin_cases i <;> simp
  have hσB : diagSq σ + semiDiscreteB w c 1 0 1 0 = 1 := by
    ext i j; simp only [Matrix.add_apply, diagSq_apply, semiDiscreteB_apply, σ, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hdt0 : ∀ l : Fin 2, trapezoidalDiff *ᵥ timeSlice LamBar l = 0 := fun l ↦ by
    ext j; rw [trapezoidalDiff_def]; fin_cases l <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, LamBar, timeSlice_apply]
  have hDxx : (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
      (diagSq c * semiDiscreteDxx w trapezoidalDiff)) *ᵥ LamBar) = 0 := by
    ext ⟨k, i⟩
    have h1 := congrFun (timeSlice_kronecker_mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (diagSq c * semiDiscreteDxx w trapezoidalDiff) LamBar k) i
    rw [timeSlice_apply] at h1; rw [h1]
    have h0 : ∀ l : Fin 2, (diagSq c * semiDiscreteDxx w trapezoidalDiff) *ᵥ
        timeSlice LamBar l = 0 := fun l ↦ by
      rw [← Matrix.mulVec_mulVec, semiDiscreteDxx_mulVec, hdt0 l]; simp
    simp [h0]
  have hsrc : ((backwardIdentity 2 ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde =
      fun ki ↦ if ki.1.1 = 0 then -3 else -1 := by
    ext ⟨k, i⟩
    have h1 := congrFun (timeSlice_kronecker_mulVec (backwardIdentity 2 ℝ) (diagSq c)
      gradJtilde k) i
    rw [timeSlice_apply] at h1; rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagSq_mulVec, Fin.sum_univ_two,
      Fin.isValue, backwardIdentity_apply, gradJtilde, timeSlice_apply, c]
    fin_cases k <;> fin_cases i <;> simp <;> norm_num
  have hadj : IsFullyDiscreteAdjointSol w w c σ trapezoidalDiff trapezoidalDiff trapezoidalDiff
      1 0 1 0 gradJtilde LamBar := by
    rw [isFullyDiscreteAdjointSol_def, hσB, hpen2, hpen1, hDxx, hsrc]
    ext ⟨k, i⟩; fin_cases k <;> fin_cases i <;> simp <;> norm_num
  have hδ : δ = 2 := by
    dsimp only [δ]; rw [show (Set.range fun i : Fin 2 ↦ σ i ^ 2) = {1} by ext y; simp [σ],
      csInf_singleton]; norm_num
  have hE2 : fullyDiscreteAdjointEnergy w w c trapezoidalDiff trapezoidalDiff LamBar 2 = 50 := by
    rw [fullyDiscreteAdjointEnergy, hpen1, fullyDiscreteEnergy_of_pos _ _ _ _ _ _ _ (by omega)
      (by omega), hdt0 ⟨2 - 1, by omega⟩]
    simp only [weightedNormSq_def, weightedInner_def, diagInv_mulVec, w, c, trapezoidalWeights_def,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      timeSlice_apply]; norm_num
  have hbt : ∑ k : Fin 2,
      fullyDiscreteAdjointBT w 1 0 1 0 trapezoidalDiff LamBar k * w k * 1 = 0 := by
    simp [fullyDiscreteAdjointBT, fullyDiscreteBT_def]
  have hrhs : ∑ k : Fin 2, w k * weightedNormSq w
      (timeSlice (((backwardIdentity 2 ℝ) ⊗ₖ diagSq c) *ᵥ gradJtilde) k) * 1 = 5 := by
    rw [hsrc]; simp only [weightedNormSq_def, weightedInner_def, w, trapezoidalWeights_def,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, timeSlice_apply]
    norm_num
  refine ⟨hadj, by linarith, fun hle ↦ ?_⟩
  rw [hE2, hbt, hrhs, hδ] at hle; norm_num at hle

end DiscreteErrataCounterexamples

end Papers.arxiv_2603_17014
