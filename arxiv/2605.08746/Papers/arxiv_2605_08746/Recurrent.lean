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

public import Papers.arxiv_2605_08746.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Discrete Recurrent Global-State Formulation and Multi-Fixed-Point RNN Weights

This module formalizes the discrete-time recurrent global-state carrier, backward time-shift
operator, global implicit recurrent constraint, sequential unrolling equivalence, and
multi-fixed-point recurrent weight construction of `arXiv:2605.08746v2` under standard Lean
axioms:

1. **Canonical Recurrent Global-State Space (`RecurrentSpace`) and Time-Shift Operator**:
   We represent stacked batch-by-time-by-feature tensors $\mathbb{R}^{n_x \times n_t \times d}$
   as the nested $\ell^2$ Hilbert product `RecurrentSpace n_x n_t d`, establish coordinatewise
   Fréchet differentiability via `hasFDerivAt_recurrentSpace`, define the subdiagonal shift
   matrix `subdiagShift` ($U_{t,s} = \delta_{t, s+1}$) and continuous linear backward time-shift
   operator `timeShiftDown` ($T_\downarrow$), and prove the Kronecker matrix identity
   $T_\downarrow = I_{n_x} \otimes U \otimes I_d$ under canonical coordinate flattening.
2. **Global Recurrent Constraint and Sequential Unrolling**:
   Given a one-step transition map $f_{\mathrm{step}}$, we lift it step-wise to
   `liftStepDynamics` and form `recurrentConstraint`
   ($\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = h - f(T_\downarrow h, x, \theta)$), proving exact
   equivalence between $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$ and sequential recurrence
   $h_j(0) = 0$, $h_j(t+1) = f_{\mathrm{step}}(h_j(t), x_j(t+1), \theta)$, together with global
   existence and uniqueness of the unrolled trajectory `unrollRecurrent`.
3. **Multi-Fixed-Point RNN Weight Construction**:
   For target hidden states $\bar{h}_1, \dots, \bar{h}_m$ whose images $\sigma(\bar{h}_i)$ are
   pairwise orthogonal nonzero vectors annihilated by $W_{\mathrm{rem}}$, we construct
   `multiFixedPointWeights`
   ($W = \sum_i \bar{h}_i \sigma(\bar{h}_i)^\top / \|\sigma(\bar{h}_i)\|^2 + W_{\mathrm{rem}}$)
   satisfying $W \sigma(\bar{h}_j) = \bar{h}_j$, and prove the coordinate-vector orthogonality
   corollary for componentwise zero-preserving activations.

## Main declarations

- `Papers.arxiv_2605_08746.RecurrentSpace`, `Papers.arxiv_2605_08746.subdiagShift`,
  `Papers.arxiv_2605_08746.timeShiftDown`,
  `Papers.arxiv_2605_08746.recurrentFlattenEquiv_timeShiftDown`,
  `Papers.arxiv_2605_08746.toMatrix_timeShiftDown_eq_kronecker`:
  stacked recurrent Hilbert carrier $\mathbb{R}^{n_x \times n_t \times d}$, backward time-shift
  operator $T_\downarrow$, and Kronecker representation $I_{n_x} \otimes U \otimes I_d$.
- `Papers.arxiv_2605_08746.hasFDerivAt_recurrentSpace`:
  slicewise Fréchet derivative criterion into `RecurrentSpace n_x n_t d`.
- `Papers.arxiv_2605_08746.liftStepDynamics`, `Papers.arxiv_2605_08746.recurrentConstraint`,
  `Papers.arxiv_2605_08746.unrollRecurrent`,
  `Papers.arxiv_2605_08746.recurrentConstraint_eq_zero_iff`,
  `Papers.arxiv_2605_08746.existsUnique_recurrentConstraint_eq_zero`:
  global recurrent constraint $\mathcal{F}_{\mathrm{rec}}$ and sequential unrolling equivalence.
- `Papers.arxiv_2605_08746.multiFixedPointWeights`,
  `Papers.arxiv_2605_08746.multiFixedPointWeights_mulVec`,
  `Papers.arxiv_2605_08746.toEuclideanLin_multiFixedPointWeights_apply`,
  `Papers.arxiv_2605_08746.coordwiseActivation_smul_single`,
  `Papers.arxiv_2605_08746.multiFixedPointWeights_coordwiseActivation_single`:
  multi-fixed-point recurrent weight matrix construction and scaled coordinate-vector corollary.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`),
Section 3.1.1 and Appendix A.2.1:
- `\label{subsec:recglobal}` and `\label{eqn:frec}` (`main_arxiv.tex:219-232`):
  `RecurrentSpace`, `subdiagShift`, `timeShiftDown`, `recurrentFlattenEquiv_timeShiftDown`,
  `toMatrix_timeShiftDown_eq_kronecker`, `liftStepDynamics`, `recurrentConstraint`,
  `recurrentConstraint_eq_zero_iff`, `unrollRecurrent`,
  `existsUnique_recurrentConstraint_eq_zero`.
- `\label{subsec:gruexap}` (`main_arxiv.tex:867-896`):
  `multiFixedPointWeights`, `multiFixedPointWeights_mulVec`,
  `toEuclideanLin_multiFixedPointWeights_apply`, `coordwiseActivation_smul_single`,
  `pairwise_inner_coordwiseActivation_single_eq_zero`,
  `multiFixedPointWeights_coordwiseActivation_single`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open InnerProductSpace Matrix WithLp
open scoped BigOperators Kronecker RealInnerProductSpace

/-! ### 1. Canonical Recurrent Global-State Carrier and Backward Time-Shift Operator -/

section RecurrentCarrier

/-- Stacked batch-by-time-by-feature Euclidean Hilbert space representing
$\mathbb{R}^{n_x \times n_t \times d}$, equipped with the $\ell^2$ inner product
$\langle h, q \rangle = \sum_{j=1}^{n_x} \sum_{t=1}^{n_t} \langle h_j(t), q_j(t) \rangle$. -/
abbrev RecurrentSpace (n_x n_t d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n_x ↦ PiLp 2 (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d)))

/-- Construct an element of `RecurrentSpace n_x n_t d` from a batch-time family of vectors in
`EuclideanSpace ℝ (Fin d)`. -/
def RecurrentSpace.ofFn {n_x n_t d : ℕ}
    (f : Fin n_x → Fin n_t → EuclideanSpace ℝ (Fin d)) : RecurrentSpace n_x n_t d :=
  toLp 2 fun j ↦ toLp 2 (f j)

theorem RecurrentSpace.ofFn_def {n_x n_t d : ℕ}
    (f : Fin n_x → Fin n_t → EuclideanSpace ℝ (Fin d)) :
    RecurrentSpace.ofFn f = toLp 2 fun j ↦ toLp 2 (f j) :=
  rfl

@[simp, grind =]
theorem RecurrentSpace.ofFn_apply {n_x n_t d : ℕ}
    (f : Fin n_x → Fin n_t → EuclideanSpace ℝ (Fin d)) (j : Fin n_x) (t : Fin n_t) :
    RecurrentSpace.ofFn f j t = f j t :=
  rfl

/-- Pointwise batch-and-time extensionality on `RecurrentSpace n_x n_t d`. -/
theorem RecurrentSpace.ext {n_x n_t d : ℕ} {h q : RecurrentSpace n_x n_t d}
    (H : ∀ (j : Fin n_x) (t : Fin n_t), h j t = q j t) : h = q := by
  ext j t k
  exact congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (H j t)

/-- The inner product on `RecurrentSpace n_x n_t d` expands as the double sum over batch index $j$
and time step $t$ of the slice Euclidean inner products. -/
theorem RecurrentSpace.inner_eq_sum {n_x n_t d : ℕ} (h q : RecurrentSpace n_x n_t d) :
    ⟪h, q⟫ = ∑ j : Fin n_x, ∑ t : Fin n_t, ⟪h j t, q j t⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]

/-- Continuous linear evaluation map extracting slice $(j, t)$ from `RecurrentSpace n_x n_t d`. -/
noncomputable def RecurrentSpace.evalCLM (n_x n_t d : ℕ) (j : Fin n_x) (t : Fin n_t) :
    RecurrentSpace n_x n_t d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.proj (p := 2) (β := fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d)) t).comp
    (PiLp.proj (p := 2)
      (β := fun _ : Fin n_x ↦ PiLp 2 (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d))) j)

@[simp, grind =]
theorem RecurrentSpace.evalCLM_apply (n_x n_t d : ℕ) (j : Fin n_x) (t : Fin n_t)
    (h : RecurrentSpace n_x n_t d) :
    RecurrentSpace.evalCLM n_x n_t d j t h = h j t :=
  rfl

/-- Bundle a batch-time family of continuous linear maps $H \to_L \mathbb{R}^d$ into a single
continuous linear map $H \to_L \mathrm{RecurrentSpace}\,n_x\,n_t\,d$. -/
noncomputable def RecurrentSpace.piCLM {n_x n_t d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : Fin n_x → Fin n_t → (H →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    H →L[ℝ] RecurrentSpace n_x n_t d :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n_x ↦ PiLp 2 (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d)))).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun t ↦ L j t))

@[simp, grind =]
theorem RecurrentSpace.piCLM_apply {n_x n_t d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : Fin n_x → Fin n_t → (H →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (v : H) (j : Fin n_x) (t : Fin n_t) :
    RecurrentSpace.piCLM L v j t = L j t v :=
  rfl

/-- Continuous linear inclusion placing a vector $v \in \mathbb{R}^d$ at batch-time slot $(j, t)$
and $0$ elsewhere. -/
noncomputable def RecurrentSpace.singleCLM (n_x n_t d : ℕ) (j : Fin n_x) (t : Fin n_t) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] RecurrentSpace n_x n_t d :=
  RecurrentSpace.piCLM fun j' t' ↦
    if j' = j ∧ t' = t then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) else 0

@[simp, grind =]
theorem RecurrentSpace.singleCLM_apply (n_x n_t d : ℕ) (j j' : Fin n_x) (t t' : Fin n_t)
    (v : EuclideanSpace ℝ (Fin d)) :
    RecurrentSpace.singleCLM n_x n_t d j t v j' t' = if j' = j ∧ t' = t then v else 0 := by
  rw [RecurrentSpace.singleCLM, RecurrentSpace.piCLM_apply]
  split_ifs <;> rfl

/-- The Hilbert adjoint of `RecurrentSpace.singleCLM` is `RecurrentSpace.evalCLM`. -/
theorem RecurrentSpace.adjoint_singleCLM (n_x n_t d : ℕ) (j : Fin n_x) (t : Fin n_t) :
    ContinuousLinearMap.adjoint (RecurrentSpace.singleCLM n_x n_t d j t) =
      RecurrentSpace.evalCLM n_x n_t d j t := by
  refine ContinuousLinearMap.ext fun h ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, RecurrentSpace.evalCLM_apply,
    RecurrentSpace.inner_eq_sum]
  have hsum : ∀ j' : Fin n_x,
      (∑ t' : Fin n_t, ⟪h j' t', RecurrentSpace.singleCLM n_x n_t d j t v j' t'⟫) =
        if j' = j then ⟪h j t, v⟫ else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      simp only [RecurrentSpace.singleCLM_apply, true_and]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'
        simp [ht']
      · intro ht
        exact False.elim (ht (Finset.mem_univ t))
    · simp [RecurrentSpace.singleCLM_apply, hj]
  simp_rw [hsum]
  simp

/-- Slicewise Fréchet derivative criterion for maps into `RecurrentSpace n_x n_t d`: if every
$(j, t)$-slice has Fréchet derivative `L j t` at `y₀`, then the bundled map has Fréchet
derivative `RecurrentSpace.piCLM L` at `y₀`. -/
theorem hasFDerivAt_recurrentSpace {n_x n_t d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : H → RecurrentSpace n_x n_t d}
    {L : Fin n_x → Fin n_t → (H →L[ℝ] EuclideanSpace ℝ (Fin d))} {y₀ : H}
    (hL : ∀ (j : Fin n_x) (t : Fin n_t), HasFDerivAt (fun y ↦ Φ y j t) (L j t) y₀) :
    HasFDerivAt Φ (RecurrentSpace.piCLM L) y₀ := by
  have hInner : ∀ j : Fin n_x,
      HasFDerivAt (fun y ↦ Φ y j)
        ((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun t ↦ L j t)) y₀ := by
    intro j
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d))).symm.hasFDerivAt.comp y₀
      (hasFDerivAt_pi.mpr fun t ↦ hL j t)
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n_x ↦ PiLp 2 (fun _ : Fin n_t ↦ EuclideanSpace ℝ (Fin d)))).symm
      |>.hasFDerivAt.comp y₀ (hasFDerivAt_pi.mpr hInner)

/-- The $n_t \times n_t$ lower-subdiagonal shift matrix $U$ with entries
$U_{t, s} = 1$ if $t = s + 1$ and $0$ otherwise. -/
def subdiagShift (n_t : ℕ) : Matrix (Fin n_t) (Fin n_t) ℝ :=
  Matrix.of fun t s ↦ if t.val = s.val + 1 then 1 else 0

theorem subdiagShift_def (n_t : ℕ) :
    subdiagShift n_t = Matrix.of fun t s ↦ if t.val = s.val + 1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem subdiagShift_apply (n_t : ℕ) (t s : Fin n_t) :
    subdiagShift n_t t s = if t.val = s.val + 1 then 1 else 0 :=
  rfl

/-- Strict lower-triangular nilpotency of `subdiagShift`: its $n_t$-th matrix power vanishes. -/
theorem subdiagShift_pow_eq_zero (n_t : ℕ) : subdiagShift n_t ^ n_t = 0 := by
  have hpow : ∀ (k : ℕ) (t s : Fin n_t),
      (subdiagShift n_t ^ k) t s = if t.val = s.val + k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro t s
      simp only [pow_zero, Matrix.one_apply, Fin.ext_iff, add_zero]
    | succ k ih =>
      intro t s
      rw [pow_succ, Matrix.mul_apply]
      split_ifs with hts
      · have hlt : s.val + 1 < n_t := by omega
        rw [Finset.sum_eq_single ⟨s.val + 1, hlt⟩]
        · rw [ih, subdiagShift_apply]
          dsimp only
          split_ifs <;> first | omega | norm_num
        · intro r _ hr
          rw [ih, subdiagShift_apply]
          have hne : r.val ≠ s.val + 1 := fun heq ↦ hr (Fin.ext heq)
          split_ifs <;> first | omega | norm_num
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [ih, subdiagShift_apply]
        split_ifs <;> first | omega | norm_num
  ext t s
  rw [hpow n_t t s, Matrix.zero_apply]
  split_ifs <;> first | rfl | omega

/-- The continuous linear backward time-shift operator $T_\downarrow$ on
`RecurrentSpace n_x n_t d`, mapping $(T_\downarrow h)_j(0) = 0$ and
$(T_\downarrow h)_j(t + 1) = h_j(t)$. -/
noncomputable def timeShiftDown (n_x n_t d : ℕ) :
    RecurrentSpace n_x n_t d →L[ℝ] RecurrentSpace n_x n_t d :=
  RecurrentSpace.piCLM fun j t ↦
    if ht : 0 < t.val then RecurrentSpace.evalCLM n_x n_t d j ⟨t.val - 1, by omega⟩ else 0

theorem timeShiftDown_def (n_x n_t d : ℕ) :
    timeShiftDown n_x n_t d =
      RecurrentSpace.piCLM fun j t ↦
        if ht : 0 < t.val then RecurrentSpace.evalCLM n_x n_t d j ⟨t.val - 1, by omega⟩ else 0 :=
  rfl

@[simp, grind =]
theorem timeShiftDown_apply (n_x n_t d : ℕ) (h : RecurrentSpace n_x n_t d)
    (j : Fin n_x) (t : Fin n_t) :
    timeShiftDown n_x n_t d h j t = if ht : 0 < t.val then h j ⟨t.val - 1, by omega⟩ else 0 := by
  rw [timeShiftDown_def, RecurrentSpace.piCLM_apply]
  split_ifs <;> rfl

@[grind =]
theorem timeShiftDown_apply_zero {n_x n_t d : ℕ} [NeZero n_t]
    (h : RecurrentSpace n_x n_t d) (j : Fin n_x) :
    timeShiftDown n_x n_t d h j 0 = 0 := by
  simp [timeShiftDown_apply]

theorem timeShiftDown_apply_mk_zero {n_x n_t d : ℕ} (ht₀ : 0 < n_t)
    (h : RecurrentSpace n_x n_t d) (j : Fin n_x) :
    timeShiftDown n_x n_t d h j ⟨0, ht₀⟩ = 0 := by
  simp [timeShiftDown_apply]

@[grind =]
theorem timeShiftDown_apply_succ {n_x n_t d : ℕ}
    (h : RecurrentSpace n_x n_t d) (j : Fin n_x) (t : ℕ) (ht : t + 1 < n_t) :
    timeShiftDown n_x n_t d h j ⟨t + 1, ht⟩ = h j ⟨t, Nat.lt_of_succ_lt ht⟩ := by
  simp [timeShiftDown_apply]

/-- Canonical linear flattening equivalence identifying `RecurrentSpace n_x n_t d` with coordinate
functions on `(Fin n_x × Fin n_t) × Fin d`. -/
def recurrentFlattenEquiv (n_x n_t d : ℕ) :
    RecurrentSpace n_x n_t d ≃ₗ[ℝ] ((Fin n_x × Fin n_t) × Fin d → ℝ) where
  toFun h p := h p.1.1 p.1.2 p.2
  invFun v := RecurrentSpace.ofFn fun j t ↦ toLp 2 fun k ↦ v ((j, t), k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv h := by
    ext j t k
    rfl
  right_inv v := by
    ext ⟨⟨j, t⟩, k⟩
    rfl

@[simp, grind =]
theorem recurrentFlattenEquiv_apply (n_x n_t d : ℕ) (h : RecurrentSpace n_x n_t d)
    (j : Fin n_x) (t : Fin n_t) (k : Fin d) :
    recurrentFlattenEquiv n_x n_t d h ((j, t), k) = h j t k :=
  rfl

@[simp, grind =]
theorem recurrentFlattenEquiv_symm_apply (n_x n_t d : ℕ)
    (v : (Fin n_x × Fin n_t) × Fin d → ℝ) (j : Fin n_x) (t : Fin n_t) (k : Fin d) :
    (recurrentFlattenEquiv n_x n_t d).symm v j t k = v ((j, t), k) :=
  rfl

/-- **Kronecker Representation of `timeShiftDown`**: Under canonical coordinate flattening on
`(Fin n_x × Fin n_t) × Fin d`, the backward time-shift operator $T_\downarrow$ acts by
matrix-vector multiplication with $I_{n_x} \otimes U \otimes I_d$. -/
theorem recurrentFlattenEquiv_timeShiftDown (n_x n_t d : ℕ) (h : RecurrentSpace n_x n_t d) :
    recurrentFlattenEquiv n_x n_t d (timeShiftDown n_x n_t d h) =
      ((1 : Matrix (Fin n_x) (Fin n_x) ℝ) ⊗ₖ subdiagShift n_t ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        recurrentFlattenEquiv n_x n_t d h := by
  let M : Matrix ((Fin n_x × Fin n_t) × Fin d) ((Fin n_x × Fin n_t) × Fin d) ℝ :=
    (1 : Matrix (Fin n_x) (Fin n_x) ℝ) ⊗ₖ subdiagShift n_t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  change recurrentFlattenEquiv n_x n_t d (timeShiftDown n_x n_t d h) =
    M *ᵥ recurrentFlattenEquiv n_x n_t d h
  ext ⟨⟨j, t⟩, k⟩
  rw [recurrentFlattenEquiv_apply, Matrix.mulVec_apply, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hM : ∀ (j' : Fin n_x) (s : Fin n_t) (k' : Fin d),
      M.row ((j, t), k) ((j', s), k') =
        (1 : Matrix (Fin n_x) (Fin n_x) ℝ) j j' * subdiagShift n_t t s *
          (1 : Matrix (Fin d) (Fin d) ℝ) k k' := fun _ _ _ ↦ rfl
  simp_rw [hM, recurrentFlattenEquiv_apply]
  have hCollapse :
      (∑ j' : Fin n_x, ∑ s : Fin n_t, ∑ k' : Fin d,
        ((1 : Matrix (Fin n_x) (Fin n_x) ℝ) j j' * subdiagShift n_t t s *
          (1 : Matrix (Fin d) (Fin d) ℝ) k k') * h j' s k') =
      ∑ s : Fin n_t, subdiagShift n_t t s * h j s k := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [Ne.symm hk']
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
      simp [Matrix.one_apply, Ne.symm hj']
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [hCollapse, timeShiftDown_apply]
  split_ifs with ht
  · rw [Finset.sum_eq_single ⟨t.val - 1, by omega⟩]
    · rw [subdiagShift_apply]
      dsimp only
      split_ifs <;> first | omega | ring
    · intro s _ hs
      have hne : t.val ≠ s.val + 1 := by
        intro heq
        apply hs
        ext
        dsimp only
        omega
      simp [subdiagShift_apply, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · simp only [WithLp.ofLp_zero, Pi.zero_apply]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : t.val ≠ s.val + 1 := by omega
    simp [subdiagShift_apply, hne]

/-- Operator-level matrix representation of `timeShiftDown` in the flattened coordinate basis:
$T_\downarrow$ has matrix $I_{n_x} \otimes U \otimes I_d$. -/
theorem toMatrix_timeShiftDown_eq_kronecker (n_x n_t d : ℕ) :
    let b :=
      (Pi.basisFun ℝ ((Fin n_x × Fin n_t) × Fin d)).map (recurrentFlattenEquiv n_x n_t d).symm
    LinearMap.toMatrix b b (timeShiftDown n_x n_t d).toLinearMap =
      (1 : Matrix (Fin n_x) (Fin n_x) ℝ) ⊗ₖ subdiagShift n_t ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro b
  apply Matrix.mulVec_injective
  funext v
  have hrepr : ∀ x : RecurrentSpace n_x n_t d, b.repr x = recurrentFlattenEquiv n_x n_t d x := by
    intro x
    ext p
    simp [b]
  have hv : v = b.repr ((recurrentFlattenEquiv n_x n_t d).symm v) := by
    rw [hrepr, LinearEquiv.apply_symm_apply]
  nth_rw 1 [hv]
  rw [LinearMap.toMatrix_mulVec_repr, hrepr, ContinuousLinearMap.coe_coe,
    recurrentFlattenEquiv_timeShiftDown, LinearEquiv.apply_symm_apply]

end RecurrentCarrier

/-! ### 2. Global Recurrent Constraint and Sequential Unrolling Equivalence -/

section RecurrentConstraint

variable {n_x n_t n_h n_in : ℕ} {P : Type*}

/-- Lift a one-step transition function
$f_{\mathrm{step}} : \mathbb{R}^{n_h} \to \mathbb{R}^{n_{\mathrm{in}}} \to P \to \mathbb{R}^{n_h}$
pointwise across all batch tasks $j$ and time steps $t$. -/
def liftStepDynamics
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (z : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    RecurrentSpace n_x n_t n_h :=
  RecurrentSpace.ofFn fun j t ↦ fStep (z j t) (x j t) θ

theorem liftStepDynamics_def
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (z : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    liftStepDynamics fStep z x θ = RecurrentSpace.ofFn fun j t ↦ fStep (z j t) (x j t) θ :=
  rfl

@[simp, grind =]
theorem liftStepDynamics_apply
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (z : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    liftStepDynamics fStep z x θ j t = fStep (z j t) (x j t) θ :=
  rfl

/-- Global implicit recurrent model constraint
$\mathcal{F}_{\mathrm{rec}}(h, x, \theta) := h - f(T_\downarrow h, x, \theta)$. -/
noncomputable def recurrentConstraint
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    RecurrentSpace n_x n_t n_h :=
  h - liftStepDynamics fStep (timeShiftDown n_x n_t n_h h) x θ

theorem recurrentConstraint_def
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentConstraint fStep h x θ =
      h - liftStepDynamics fStep (timeShiftDown n_x n_t n_h h) x θ :=
  rfl

@[simp, grind =]
theorem recurrentConstraint_apply
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) :
    recurrentConstraint fStep h x θ j t =
      h j t - fStep (timeShiftDown n_x n_t n_h h j t) (x j t) θ :=
  rfl

/-- Zero-initialized trajectory extension
$\tilde{h}_j : \mathrm{Fin}(n_t + 1) \to \mathbb{R}^{n_h}$ with $\tilde{h}_j(0) = 0$ and
$\tilde{h}_j(t + 1) = h_j(t)$. -/
def extendZeroInit (h : RecurrentSpace n_x n_t n_h) (j : Fin n_x) :
    Fin (n_t + 1) → EuclideanSpace ℝ (Fin n_h) :=
  Fin.cases 0 (fun t ↦ h j t)

@[simp, grind =]
theorem extendZeroInit_zero (h : RecurrentSpace n_x n_t n_h) (j : Fin n_x) :
    extendZeroInit h j 0 = 0 :=
  rfl

@[simp, grind =]
theorem extendZeroInit_succ (h : RecurrentSpace n_x n_t n_h) (j : Fin n_x) (t : Fin n_t) :
    extendZeroInit h j t.succ = h j t :=
  Fin.cases_succ t

/-- Equivalence between the global recurrent constraint
$\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$ and the zero-initialized sequential recurrence
$\tilde{h}_j(t + 1) = f_{\mathrm{step}}(\tilde{h}_j(t), x_j(t + 1), \theta)$ with
$\tilde{h}_j(0) = 0$. -/
theorem recurrentConstraint_eq_zero_iff_extendZeroInit
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentConstraint fStep h x θ = 0 ↔
      ∀ (j : Fin n_x) (t : Fin n_t),
        extendZeroInit h j t.succ = fStep (extendZeroInit h j t.castSucc) (x j t) θ := by
  have hShift : ∀ (j : Fin n_x) (t : Fin n_t),
      timeShiftDown n_x n_t n_h h j t = extendZeroInit h j t.castSucc := by
    intro j t
    rcases t with ⟨tVal, ht⟩
    cases tVal with
    | zero =>
      simp [timeShiftDown_apply, extendZeroInit]
    | succ s =>
      have hc : (⟨s + 1, ht⟩ : Fin n_t).castSucc =
          (⟨s, Nat.lt_of_succ_lt ht⟩ : Fin n_t).succ := by
        ext
        rfl
      rw [hc, extendZeroInit_succ, timeShiftDown_apply_succ]
  refine ⟨fun hZero j t ↦ ?_, fun hSeq ↦ RecurrentSpace.ext fun j t ↦ ?_⟩
  · have hjt := congr_arg (fun q : RecurrentSpace n_x n_t n_h ↦ q j t) hZero
    simp only [recurrentConstraint_apply, PiLp.zero_apply, hShift] at hjt
    rw [extendZeroInit_succ]
    exact sub_eq_zero.mp hjt
  · have hjt := hSeq j t
    rw [extendZeroInit_succ, ← hShift] at hjt
    rw [recurrentConstraint_apply, PiLp.zero_apply, PiLp.zero_apply, sub_eq_zero]
    exact hjt

/-- Equivalence between $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$ and the explicit initial
and one-step recurrence equations on `Fin n_t`. -/
theorem recurrentConstraint_eq_zero_iff
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentConstraint fStep h x θ = 0 ↔
      (∀ (j : Fin n_x) (ht₀ : 0 < n_t), h j ⟨0, ht₀⟩ = fStep 0 (x j ⟨0, ht₀⟩) θ) ∧
      (∀ (j : Fin n_x) (t : ℕ) (ht : t + 1 < n_t),
        h j ⟨t + 1, ht⟩ = fStep (h j ⟨t, Nat.lt_of_succ_lt ht⟩) (x j ⟨t + 1, ht⟩) θ) := by
  refine ⟨fun hZero ↦ ⟨fun j ht₀ ↦ ?_, fun j t ht ↦ ?_⟩, fun ⟨h0, hSucc⟩ ↦ ?_⟩
  · have hjt := congr_arg (fun q : RecurrentSpace n_x n_t n_h ↦ q j ⟨0, ht₀⟩) hZero
    simpa [recurrentConstraint_apply, timeShiftDown_apply, sub_eq_zero] using hjt
  · have hjt := congr_arg (fun q : RecurrentSpace n_x n_t n_h ↦ q j ⟨t + 1, ht⟩) hZero
    simpa [recurrentConstraint_apply, timeShiftDown_apply_succ, sub_eq_zero] using hjt
  · refine RecurrentSpace.ext fun j ⟨t, ht⟩ ↦ ?_
    cases t with
    | zero =>
      simp [recurrentConstraint_apply, timeShiftDown_apply, h0 j ht]
    | succ s =>
      simp [recurrentConstraint_apply, hSucc j s ht]

/-- Specialization of `recurrentConstraint_eq_zero_iff` when $n_t > 0$ (`[NeZero n_t]`). -/
theorem recurrentConstraint_eq_zero_iff_zero_and_succ [NeZero n_t]
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentConstraint fStep h x θ = 0 ↔
      (∀ j : Fin n_x, h j 0 = fStep 0 (x j 0) θ) ∧
      (∀ (j : Fin n_x) (t : ℕ) (ht : t + 1 < n_t),
        h j ⟨t + 1, ht⟩ = fStep (h j ⟨t, Nat.lt_of_succ_lt ht⟩) (x j ⟨t + 1, ht⟩) θ) := by
  rw [recurrentConstraint_eq_zero_iff]
  refine and_congr_left' ⟨fun h0 j ↦ h0 j (NeZero.pos n_t), fun h0 j _ ↦ h0 j⟩

/-- The unique unrolled recurrent state trajectory solving
$\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$ from zero initial state $h_j(0) = 0$. -/
def unrollRecurrent
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (x : RecurrentSpace n_x n_t n_in) (θ : P) : RecurrentSpace n_x n_t n_h :=
  RecurrentSpace.ofFn fun j t ↦
    Nat.rec
      (motive := fun k ↦ k < n_t → EuclideanSpace ℝ (Fin n_h))
      (fun hk ↦ fStep 0 (x j ⟨0, hk⟩) θ)
      (fun k rec hk ↦ fStep (rec (Nat.lt_of_succ_lt hk)) (x j ⟨k + 1, hk⟩) θ)
      t.val t.isLt

theorem unrollRecurrent_apply_mk_zero
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (x : RecurrentSpace n_x n_t n_in) (θ : P) (j : Fin n_x) (ht₀ : 0 < n_t) :
    unrollRecurrent fStep x θ j ⟨0, ht₀⟩ = fStep 0 (x j ⟨0, ht₀⟩) θ :=
  rfl

@[simp, grind =]
theorem unrollRecurrent_apply_zero [NeZero n_t]
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (x : RecurrentSpace n_x n_t n_in) (θ : P) (j : Fin n_x) :
    unrollRecurrent fStep x θ j 0 = fStep 0 (x j 0) θ := by
  have h0 : (0 : Fin n_t) = ⟨0, NeZero.pos n_t⟩ := Fin.ext (Fin.val_zero n_t)
  rw [h0, unrollRecurrent_apply_mk_zero]

@[simp, grind =]
theorem unrollRecurrent_apply_succ
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (x : RecurrentSpace n_x n_t n_in) (θ : P) (j : Fin n_x) (t : ℕ) (ht : t + 1 < n_t) :
    unrollRecurrent fStep x θ j ⟨t + 1, ht⟩ =
      fStep (unrollRecurrent fStep x θ j ⟨t, Nat.lt_of_succ_lt ht⟩) (x j ⟨t + 1, ht⟩) θ :=
  rfl

/-- The unrolled trajectory `unrollRecurrent fStep x θ` satisfies the global recurrent constraint
$\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$. -/
@[simp, grind =]
theorem recurrentConstraint_unrollRecurrent
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentConstraint fStep (unrollRecurrent fStep x θ) x θ = 0 := by
  rw [recurrentConstraint_eq_zero_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Any global state $h$ satisfying $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$ equals
`unrollRecurrent fStep x θ`. -/
theorem eq_unrollRecurrent_of_recurrentConstraint_eq_zero
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    {h : RecurrentSpace n_x n_t n_h} {x : RecurrentSpace n_x n_t n_in} {θ : P}
    (hZero : recurrentConstraint fStep h x θ = 0) :
    h = unrollRecurrent fStep x θ := by
  rcases (recurrentConstraint_eq_zero_iff fStep h x θ).mp hZero with ⟨h0, hSucc⟩
  refine RecurrentSpace.ext fun j ⟨t, ht⟩ ↦ ?_
  induction t with
  | zero =>
    exact (h0 j ht).trans (unrollRecurrent_apply_mk_zero fStep x θ j ht).symm
  | succ s ih =>
    rw [hSucc j s ht, ih (Nat.lt_of_succ_lt ht), unrollRecurrent_apply_succ]

/-- Global existence and uniqueness of the solution to
$\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = 0$. -/
theorem existsUnique_recurrentConstraint_eq_zero
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    ∃! h : RecurrentSpace n_x n_t n_h, recurrentConstraint fStep h x θ = 0 :=
  ⟨unrollRecurrent fStep x θ, recurrentConstraint_unrollRecurrent fStep x θ,
    fun _ hZero ↦ eq_unrollRecurrent_of_recurrentConstraint_eq_zero hZero⟩

end RecurrentConstraint

/-! ### 3. Multi-Fixed-Point RNN Weight Construction -/

section MultiFixedPointRNN

/-- Recurrent weight matrix
$W = \sum_{i=1}^m \frac{\bar{h}_i \sigma(\bar{h}_i)^\top}{\|\sigma(\bar{h}_i)\|^2} +
W_{\mathrm{rem}}$ planting $m$ simultaneous fixed points $\bar{h}_1, \dots, \bar{h}_m$ under
autonomous update $h_{t+1} = W \sigma(h_t)$. -/
noncomputable def multiFixedPointWeights {m n : ℕ}
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hBar : Fin m → EuclideanSpace ℝ (Fin n))
    (W_rem : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ i : Fin m, (‖σ (hBar i)‖ ^ 2)⁻¹ • Matrix.vecMulVec (hBar i).ofLp (σ (hBar i)).ofLp) + W_rem

theorem multiFixedPointWeights_def {m n : ℕ}
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hBar : Fin m → EuclideanSpace ℝ (Fin n))
    (W_rem : Matrix (Fin n) (Fin n) ℝ) :
    multiFixedPointWeights σ hBar W_rem =
      (∑ i : Fin m, (‖σ (hBar i)‖ ^ 2)⁻¹ • Matrix.vecMulVec (hBar i).ofLp (σ (hBar i)).ofLp) +
        W_rem :=
  rfl

private theorem dotProduct_ofLp_eq_inner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Multi-Fixed-Point Matrix Identity (`mulVec`)**:
If $\{\sigma(\bar{h}_i)\}_{i=1}^m$ are pairwise orthogonal nonzero vectors annihilated by
`W_rem`, then `multiFixedPointWeights σ hBar W_rem` maps every $\sigma(\bar{h}_j)$ to
$\bar{h}_j$. -/
theorem multiFixedPointWeights_mulVec {m n : ℕ}
    {σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hBar : Fin m → EuclideanSpace ℝ (Fin n)}
    {W_rem : Matrix (Fin n) (Fin n) ℝ}
    (hOrth : Pairwise fun i j ↦ ⟪σ (hBar i), σ (hBar j)⟫ = 0)
    (hNeZero : ∀ i : Fin m, σ (hBar i) ≠ 0)
    (hAnn : ∀ i : Fin m, W_rem *ᵥ (σ (hBar i)).ofLp = 0)
    (j : Fin m) :
    multiFixedPointWeights σ hBar W_rem *ᵥ (σ (hBar j)).ofLp = (hBar j).ofLp := by
  classical
  rw [multiFixedPointWeights_def, Matrix.add_mulVec, hAnn j, add_zero]
  have hSumMulVec : ∀ (s : Finset (Fin m)) (f : Fin m → Matrix (Fin n) (Fin n) ℝ)
      (v : Fin n → ℝ), (∑ i ∈ s, f i) *ᵥ v = ∑ i ∈ s, f i *ᵥ v := by
    intro s f v
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.add_mulVec, ih, Finset.sum_insert ha]
  have hVecMulVec : ∀ (u v w : Fin n → ℝ),
      Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
    intro u v w
    ext k
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hSumMulVec, Finset.sum_eq_single j]
  · rw [Matrix.smul_mulVec, hVecMulVec, dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq,
      smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hNeZero j))), one_smul]
  · intro i _ hij
    rw [Matrix.smul_mulVec, hVecMulVec, dotProduct_ofLp_eq_inner, hOrth hij, zero_smul, smul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- **Multi-Fixed-Point Euclidean Operator Identity**:
Acting on `EuclideanSpace ℝ (Fin n)` via `Matrix.toEuclideanLin`,
`multiFixedPointWeights σ hBar W_rem` fixes each $\bar{h}_j$ under $h \mapsto W \sigma(h)$. -/
theorem toEuclideanLin_multiFixedPointWeights_apply {m n : ℕ}
    {σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hBar : Fin m → EuclideanSpace ℝ (Fin n)}
    {W_rem : Matrix (Fin n) (Fin n) ℝ}
    (hOrth : Pairwise fun i j ↦ ⟪σ (hBar i), σ (hBar j)⟫ = 0)
    (hNeZero : ∀ i : Fin m, σ (hBar i) ≠ 0)
    (hAnn : ∀ i : Fin m, Matrix.toEuclideanLin W_rem (σ (hBar i)) = 0)
    (j : Fin m) :
    Matrix.toEuclideanLin (multiFixedPointWeights σ hBar W_rem) (σ (hBar j)) = hBar j := by
  have hAnnVec : ∀ i : Fin m, W_rem *ᵥ (σ (hBar i)).ofLp = 0 := fun i ↦
    congr_arg WithLp.ofLp (hAnn i)
  ext k
  exact congr_fun (multiFixedPointWeights_mulVec hOrth hNeZero hAnnVec j) k

/-- Coordinatewise lift of a scalar activation function $\sigma_0 : \mathbb{R} \to \mathbb{R}$ to
`EuclideanSpace ℝ (Fin n)`. -/
def coordwiseActivation {n : ℕ} (σ₀ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i ↦ σ₀ (v i)

@[simp, grind =]
theorem coordwiseActivation_apply {n : ℕ} (σ₀ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    coordwiseActivation σ₀ v i = σ₀ (v i) :=
  rfl

/-- **Coordinate-Vector Activation Identity**:
For any scalar activation $\sigma_0 : \mathbb{R} \to \mathbb{R}$ with $\sigma_0(0) = 0$ (such as
$\tanh$), applying `coordwiseActivation σ₀` to `k • EuclideanSpace.single j 1` yields
`σ₀ k • EuclideanSpace.single j 1`. -/
theorem coordwiseActivation_smul_single {n : ℕ} {σ₀ : ℝ → ℝ} (hσ₀ : σ₀ 0 = 0)
    (k : ℝ) (j : Fin n) :
    coordwiseActivation σ₀ (k • EuclideanSpace.single j (1 : ℝ)) =
      σ₀ k • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, hσ₀]

/-- Scaled distinct coordinate vectors remain pairwise orthogonal after any zero-preserving
coordinatewise activation $\sigma_0$. -/
theorem pairwise_inner_coordwiseActivation_single_eq_zero {m n : ℕ} {σ₀ : ℝ → ℝ}
    (hσ₀ : σ₀ 0 = 0) (idx : Fin m ↪ Fin n) (scale : Fin m → ℝ) :
    Pairwise fun i₁ i₂ : Fin m ↦
      ⟪coordwiseActivation σ₀ (scale i₁ • EuclideanSpace.single (idx i₁) (1 : ℝ)),
        coordwiseActivation σ₀ (scale i₂ • EuclideanSpace.single (idx i₂) (1 : ℝ))⟫ = 0 := by
  intro i₁ i₂ hne
  rw [coordwiseActivation_smul_single hσ₀, coordwiseActivation_smul_single hσ₀,
    inner_smul_left, inner_smul_right]
  have horth : ⟪EuclideanSpace.single (idx i₁) (1 : ℝ),
      EuclideanSpace.single (idx i₂) (1 : ℝ)⟫ = 0 :=
    EuclideanSpace.orthonormal_single.2 (idx.injective.ne hne)
  simp [horth]

/-- **Scaled Coordinate Multi-Fixed-Point Corollary**:
For distinct coordinate axes `idx : Fin m ↪ Fin n`, scales `scale : Fin m → ℝ` with
$\sigma_0(\mathrm{scale}_i) \ne 0$, and $\sigma_0(0) = 0$, the constructed matrix
`multiFixedPointWeights (coordwiseActivation σ₀) hBar W_rem` fixes every scaled coordinate vector
$\bar{h}_j = \mathrm{scale}_j e_{\mathrm{idx}(j)}$. -/
theorem multiFixedPointWeights_coordwiseActivation_single {m n : ℕ} {σ₀ : ℝ → ℝ}
    (hσ₀ : σ₀ 0 = 0) (idx : Fin m ↪ Fin n) (scale : Fin m → ℝ)
    (hScale : ∀ i : Fin m, σ₀ (scale i) ≠ 0)
    {W_rem : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i : Fin m,
      Matrix.toEuclideanLin W_rem
        (coordwiseActivation σ₀ (scale i • EuclideanSpace.single (idx i) (1 : ℝ))) = 0)
    (j : Fin m) :
    let hBar : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ scale i • EuclideanSpace.single (idx i) (1 : ℝ)
    Matrix.toEuclideanLin (multiFixedPointWeights (coordwiseActivation σ₀) hBar W_rem)
      (coordwiseActivation σ₀ (hBar j)) = hBar j := by
  dsimp only
  refine toEuclideanLin_multiFixedPointWeights_apply
    (pairwise_inner_coordwiseActivation_single_eq_zero hσ₀ idx scale) (fun i ↦ ?_) hAnn j
  rw [coordwiseActivation_smul_single hσ₀]
  refine smul_ne_zero (hScale i) ?_
  have h1 : ‖(EuclideanSpace.single (idx i) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 (idx i)
  exact norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)

end MultiFixedPointRNN

end Papers.arxiv_2605_08746
