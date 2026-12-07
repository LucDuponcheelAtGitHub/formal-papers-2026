module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Papers.arxiv_2603_19417.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Block-Diagonal Operator Norms, Nodal Contributions, Surrogates, and Smoothness Bounds

This module establishes the operator-norm, spectral, Frobenius-surrogate, and separable gradient
Lipschitz identities underlying the MILP bipartization objective of Kaizhao Sun, Baihao Wu,
Kun Yuan, and Wotao Yin, *Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19417».piLpBlockDiagCLM`,
  `Papers.«arxiv-2603.19417».opNorm_piLp_blockDiag_eq_fold_max`,
  `Papers.«arxiv-2603.19417».opNorm_piLp_blockDiag_eq_sup`: block-diagonal continuous linear
  operators on `PiLp 2` and the identity $\|\mathrm{diag}(T_u)_u\| = \max_u \|T_u\|$, together
  with block-reindexing and linear-isometry permutation invariance.
- `Papers.«arxiv-2603.19417».nodalGram`, `Papers.«arxiv-2603.19417».nodalContribution`,
  `Papers.«arxiv-2603.19417».nodalVerticalOp`,
  `Papers.«arxiv-2603.19417».nodalBlock_opNorm_eq_contribution`: the incident Gram matrix
  $\sum_{e \in E_i} (Q^e_i)^\top Q^e_i$, its largest-eigenvalue square root
  $\mathrm{contribution}(i)$, and equality with the operator norm of the incident vertical
  concatenation operator.
- `Papers.«arxiv-2603.19417».subdivVerticalOp`, `Papers.«arxiv-2603.19417».subdivNegVerticalOp`,
  `Papers.«arxiv-2603.19417».subdivBlock_opNorm_eq_sqrt_two`: the subdivision vertical block
  operators $w \mapsto (-w, w)$ and $w \mapsto (-w, -w)$ and their exact operator norm $\sqrt{2}$
  in positive dimension.
- `Papers.«arxiv-2603.19417».nodalContribution_le_sqrt_sum_opNorm_sq`,
  `Papers.«arxiv-2603.19417».sqrt_sum_opNorm_sq_le_sqrt_sum_frobenius_sq`: spectral and Frobenius
  surrogate upper bounds on `nodalContribution`.
- `Papers.«arxiv-2603.19417».piLpSeparableSum`,
  `Papers.«arxiv-2603.19417».lipschitzWith_gradient_piLpSeparableSum`: differentiability,
  blockwise gradient decomposition, and $\max_u L_u$ gradient Lipschitz bound for separable sums
  on `PiLp 2`.

## Source correspondence

- `main.tex` Section 2.3.2 (lines 746--750): `piLpBlockDiagCLM`,
  `opNorm_piLp_blockDiag_eq_fold_max`, `opNorm_piLp_blockDiag_eq_sup`,
  `opNorm_piLp_blockDiag_reindex`, `opNorm_comp_piLpBlockDiag_linearIsometryEquiv`.
- `main.tex` Eq. (15) (lines 752--756): `nodalGram`, `nodalGram_isHermitian`,
  `nodalGram_posSemidef`, `nodalContribution`, `nodalVerticalOp`,
  `nodalBlock_opNorm_eq_contribution`.
- `main.tex` Section 2.3.2 item 2 (line 757) and Eqs. (10)--(11) (lines 559--560, 590):
  `subdivVerticalOp`, `subdivNegVerticalOp`, `subdivBlock_opNorm_le_sqrt_two`,
  `subdivBlock_opNorm_eq_sqrt_two`, `subdivNegBlock_opNorm_le_sqrt_two`,
  `subdivNegBlock_opNorm_eq_sqrt_two`.
- `main.tex` Eq. (18) (lines 793--797): `nodalContribution_le_sqrt_sum_opNorm_sq`,
  `sqrt_sum_opNorm_sq_le_sqrt_sum_frobenius_sq`, `nodalContribution_le_sqrt_sum_frobenius_sq`.
- `main.tex` Remark 2, Objective Components (line 814): `piLpSeparableSum`,
  `differentiable_piLpSeparableSum`, `gradient_piLpSeparableSum`,
  `lipschitzWith_gradient_piLpSeparableSum`.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace Matrix NNReal

/-! ### Block-Diagonal Operator Norms on Finite `PiLp 2` Direct Sums -/

section BlockDiagOperatorNorm

private theorem bot_le_fold_max {ι α : Type*} [LinearOrder α] (b : α) (s : Finset ι) (f : ι → α) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    exact le_max_of_le_right ih

private theorem le_fold_max_of_mem {ι α : Type*} [LinearOrder α] (b : α) {s : Finset ι}
    (f : ι → α) {u : ι} (hu : u ∈ s) : f u ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hu (Finset.notMem_empty u)
  | insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hus)

private theorem fold_max_zero_eq_sup' {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ u ∈ s, 0 ≤ f u) :
    s.fold max 0 f = s.sup' hne f := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨?_, fun u hu ↦ Finset.le_sup' f hu⟩
    rcases hne with ⟨u₀, hu₀⟩
    exact (hf u₀ hu₀).trans (Finset.le_sup' f hu₀)
  · exact Finset.sup'_le hne f (fun u hu ↦ le_fold_max_of_mem 0 f hu)

section BlockDiagSeminormed

variable {ι : Type*} [Fintype ι] {E F : ι → Type*}
  [∀ u, SeminormedAddCommGroup (E u)] [∀ u, NormedSpace ℝ (E u)]
  [∀ u, SeminormedAddCommGroup (F u)] [∀ u, NormedSpace ℝ (F u)]

/-- Block-diagonal continuous linear operator on `PiLp 2` applying $T_u$ independently on each
coordinate block $u \in \iota$. -/
noncomputable def piLpBlockDiagCLM (T : ∀ u, E u →L[ℝ] F u) : PiLp 2 E →L[ℝ] PiLp 2 F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun u ↦ T u (x.ofLp u))
      map_add' := fun x y ↦ by ext u; exact map_add (T u) (x.ofLp u) (y.ofLp u)
      map_smul' := fun c x ↦ by ext u; exact map_smul (T u) c (x.ofLp u) }
    (Finset.univ.fold max 0 (fun u ↦ ‖T u‖))
    (fun x ↦ by
      set M : ℝ := Finset.univ.fold max 0 (fun u ↦ ‖T u‖)
      have hM : 0 ≤ M := bot_le_fold_max 0 Finset.univ (fun u ↦ ‖T u‖)
      let y : PiLp 2 F := WithLp.toLp 2 (fun u ↦ T u (x.ofLp u))
      have hsq : ‖y‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum (fun u _ ↦ ?_)
        have hTu : ‖T u‖ ≤ M := le_fold_max_of_mem 0 (fun u ↦ ‖T u‖) (Finset.mem_univ u)
        have h1 : ‖T u (x.ofLp u)‖ ≤ M * ‖x.ofLp u‖ :=
          (T u).le_opNorm (x.ofLp u) |>.trans (mul_le_mul_of_nonneg_right hTu (norm_nonneg _))
        have h2 : ‖T u (x.ofLp u)‖ ^ 2 ≤ (M * ‖x.ofLp u‖) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hM (norm_nonneg _))]
            exact h1)
        simpa [y, mul_pow] using h2
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM (norm_nonneg x)) (by simpa [sq] using hsq))

@[simp]
theorem piLpBlockDiagCLM_ofLp_apply (T : ∀ u, E u →L[ℝ] F u) (x : PiLp 2 E) (u : ι) :
    (piLpBlockDiagCLM T x).ofLp u = T u (x.ofLp u) := by
  rfl

end BlockDiagSeminormed

section BlockDiagNormed

variable {ι : Type*} [Fintype ι] {E F : ι → Type*}
  [∀ u, NormedAddCommGroup (E u)] [∀ u, NormedSpace ℝ (E u)]
  [∀ u, NormedAddCommGroup (F u)] [∀ u, NormedSpace ℝ (F u)]

/-- The operator norm of a finite block-diagonal operator on `PiLp 2` equals the maximum of the
block operator norms, with value `0` when the index type is empty. -/
theorem opNorm_piLp_blockDiag_eq_fold_max (T : ∀ u, E u →L[ℝ] F u) :
    ‖piLpBlockDiagCLM T‖ = Finset.univ.fold max 0 (fun u ↦ ‖T u‖) := by
  classical
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (bot_le_fold_max 0 Finset.univ (fun u ↦ ‖T u‖)) _
  · rw [Finset.fold_max_le]
    refine ⟨norm_nonneg _, fun u _ ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound (T u) (norm_nonneg _) (fun v ↦ ?_)
    let x : PiLp 2 E := WithLp.toLp 2 (Pi.single u v : ∀ u', E u')
    have hx_norm : ‖x‖ = ‖v‖ := by
      have hsq : ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsum : (∑ u' : ι, ‖x.ofLp u'‖ ^ 2) = ‖x.ofLp u‖ ^ 2 :=
          Finset.sum_eq_single u (fun u' _ hu' ↦ by simp [x, Pi.single_eq_of_ne hu'])
            (fun h ↦ absurd (Finset.mem_univ u) h)
        simpa [x] using hsum
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hy_le : ‖T u v‖ ≤ ‖piLpBlockDiagCLM T x‖ := by
      let y : PiLp 2 F := piLpBlockDiagCLM T x
      have hsq : ‖y.ofLp u‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun u' ↦ ‖y.ofLp u'‖ ^ 2)
          (fun u' _ ↦ sq_nonneg _) (Finset.mem_univ u)
      have hle := nonneg_le_nonneg_of_sq_le_sq (norm_nonneg y) (by simpa [sq] using hsq)
      simpa [y, x] using hle
    exact hy_le.trans (hx_norm ▸ (piLpBlockDiagCLM T).le_opNorm x)

/-- On a nonempty finite index type, the operator norm of `piLpBlockDiagCLM T` is the supremum
$\max_{u \in \iota} \|T_u\|$. -/
theorem opNorm_piLp_blockDiag_eq_sup (hne : (Finset.univ : Finset ι).Nonempty)
    (T : ∀ u, E u →L[ℝ] F u) :
    ‖piLpBlockDiagCLM T‖ = Finset.univ.sup' hne (fun u ↦ ‖T u‖) := by
  rw [opNorm_piLp_blockDiag_eq_fold_max, fold_max_zero_eq_sup' hne (fun u _ ↦ norm_nonneg (T u))]

/-- Reindexing blocks along an equivalence preserves the operator norm of `piLpBlockDiagCLM`. -/
theorem opNorm_piLp_blockDiag_reindex {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (T : ∀ u, E u →L[ℝ] F u) :
    ‖piLpBlockDiagCLM (fun u' ↦ T (e u'))‖ = ‖piLpBlockDiagCLM T‖ := by
  rw [opNorm_piLp_blockDiag_eq_fold_max, opNorm_piLp_blockDiag_eq_fold_max]
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨bot_le_fold_max 0 _ _, fun u' _ ↦
      le_fold_max_of_mem 0 (fun u ↦ ‖T u‖) (Finset.mem_univ (e u'))⟩
  · rw [Finset.fold_max_le]
    refine ⟨bot_le_fold_max 0 _ _, fun u _ ↦ ?_⟩
    have h := le_fold_max_of_mem 0 (fun u' ↦ ‖T (e u')‖) (Finset.mem_univ (e.symm u))
    rwa [e.apply_symm_apply] at h

/-- Pre- and post-composing `piLpBlockDiagCLM T` with linear isometry equivalences (such as row
and column permutations) preserves its operator norm. -/
theorem opNorm_comp_piLpBlockDiag_linearIsometryEquiv {X' Y' : Type*}
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (T : ∀ u, E u →L[ℝ] F u) (U₁ : X' ≃ₗᵢ[ℝ] PiLp 2 E) (U₂ : PiLp 2 F ≃ₗᵢ[ℝ] Y') :
    ‖U₂.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((piLpBlockDiagCLM T).comp U₁.toContinuousLinearEquiv.toContinuousLinearMap)‖ =
      ‖piLpBlockDiagCLM T‖ := by
  let A := piLpBlockDiagCLM T
  let B := U₂.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U₁.toContinuousLinearEquiv.toContinuousLinearMap)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound B (norm_nonneg A) (fun x' ↦ ?_)
    change ‖U₂ (A (U₁ x'))‖ ≤ ‖A‖ * ‖x'‖
    rw [U₂.norm_map]; exact (A.le_opNorm (U₁ x')).trans (by rw [U₁.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B) (fun x ↦ ?_)
    have hx : A x = U₂.symm (B (U₁.symm x)) := by simp [B]
    rw [hx, U₂.symm.norm_map]; exact (B.le_opNorm (U₁.symm x)).trans (by rw [U₁.symm.norm_map])

end BlockDiagNormed

end BlockDiagOperatorNorm

/-! ### Nodal Incident Gram Matrix, Contribution, and Subdivision Block Norms -/

section NodalAndSubdivisionContribution

section NodalFixedGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {d : V → ℕ} {mDim : G.edgeSet → ℕ}

/-- Incident Gram matrix $\sum_{e \in E_i} (Q^e_i)^\top Q^e_i$ at vertex $i \in V$, summed over
all coupling edges $e \in E$ incident to $i$. -/
def nodalGram (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    Matrix (Fin (d i)) (Fin (d i)) ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)), (Q e i)ᵀ * (Q e i)

theorem nodalGram_def (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (i : V) :
    nodalGram Q i =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)), (Q e i)ᵀ * (Q e i) := by
  rfl

/-- `nodalGram Q i` is positive semidefinite for every vertex $i \in V$. -/
theorem nodalGram_posSemidef (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (i : V) : (nodalGram Q i).PosSemidef := by
  open scoped ComplexOrder in
  classical
  rw [nodalGram_def]
  induction (Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)))
      using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin (d i)) (Fin (d i)) ℝ).PosSemidef)
  | insert e s hes ih =>
    rw [Finset.sum_insert hes, ← Matrix.conjTranspose_eq_transpose_of_trivial (Q e i)]
    exact (Matrix.posSemidef_conjTranspose_mul_self (Q e i)).add ih

/-- `nodalGram Q i` is symmetric (`Matrix.IsHermitian` over $\mathbb{R}$) for every $i \in V$. -/
theorem nodalGram_isHermitian (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (i : V) : (nodalGram Q i).IsHermitian :=
  (nodalGram_posSemidef Q i).isHermitian

/-- The nodal operator-norm contribution
$\sqrt{\lambda_{\max}(\sum_{e \in E_i} (Q^e_i)^\top Q^e_i)}$ of original vertex $i \in V$ (taking
value `0` when $d_i = 0$). -/
noncomputable def nodalContribution
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) : ℝ :=
  Real.sqrt (Finset.univ.fold max 0 (nodalGram_isHermitian Q i).eigenvalues)

theorem nodalContribution_def
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    nodalContribution Q i =
      Real.sqrt (Finset.univ.fold max 0 (nodalGram_isHermitian Q i).eigenvalues) := by
  rfl

@[simp]
theorem nodalContribution_nonneg
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    0 ≤ nodalContribution Q i :=
  Real.sqrt_nonneg _

/-- Vertical concatenation operator $x_i \mapsto (Q^e_i x_i)_{e \in E_i}$ mapping the variable
space of vertex $i$ into the `PiLp 2` product of its incident edge constraint spaces. -/
noncomputable def nodalVerticalOp
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    EuclideanSpace ℝ (Fin (d i)) →L[ℝ]
      PiLp 2 (fun e : { e : G.edgeSet // i ∈ (e : Sym2 V) } ↦
        EuclideanSpace ℝ (Fin (mDim e.1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun e ↦ (Q e.1 i).toEuclideanLin x)
      map_add' := fun x y ↦ by
        ext e r
        exact congr_fun (congr_arg WithLp.ofLp (map_add (Q e.1 i).toEuclideanLin x y)) r
      map_smul' := fun c x ↦ by
        ext e r
        exact congr_fun (congr_arg WithLp.ofLp (map_smul (Q e.1 i).toEuclideanLin c x)) r }

@[simp]
theorem nodalVerticalOp_ofLp_apply
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V)
    (x : EuclideanSpace ℝ (Fin (d i))) (e : { e : G.edgeSet // i ∈ (e : Sym2 V) }) :
    (nodalVerticalOp Q i x).ofLp e = (Q e.1 i).toEuclideanLin x := by
  rfl

/-- Quadratic-form identity $\|A_i x\|^2 = \langle x, (\sum_{e \in E_i} (Q^e_i)^\top Q^e_i) x
\rangle$ for `nodalVerticalOp Q i`. -/
theorem norm_nodalVerticalOp_sq_eq_inner_nodalGram
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V)
    (x : EuclideanSpace ℝ (Fin (d i))) :
    ‖nodalVerticalOp Q i x‖ ^ 2 = ⟪x, (nodalGram Q i).toEuclideanLin x⟫_ℝ := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ e : G.edgeSet,
      ‖(Q e i).toEuclideanLin x‖ ^ 2 = ⟪x, ((Q e i)ᵀ * (Q e i)).toEuclideanLin x⟫_ℝ := by
    intro e
    rw [← real_inner_self_eq_norm_sq]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (Q e i).inner_toEuclideanLin_toEuclideanLin
        (1 : Matrix (Fin (mDim e)) (Fin (mDim e)) ℝ) x
  have hsub :
      (∑ e : { e : G.edgeSet // i ∈ (e : Sym2 V) }, ‖(nodalVerticalOp Q i x).ofLp e‖ ^ 2) =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
          ‖(Q e i).toEuclideanLin x‖ ^ 2 := by
    simp only [nodalVerticalOp_ofLp_apply]
    exact (Finset.sum_subtype (Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)))
      (fun e ↦ by simp) (fun e ↦ ‖(Q e i).toEuclideanLin x‖ ^ 2)).symm
  rw [hsub, Finset.sum_congr rfl (fun e _ ↦ hterm e), nodalGram_def, map_sum, LinearMap.sum_apply,
    inner_sum]

/-- `nodalContribution Q i` equals the square root of the spectral (`L2Operator`) norm of
`nodalGram Q i`. -/
theorem nodalContribution_eq_sqrt_l2OpNorm
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    nodalContribution Q i =
      Real.sqrt (open scoped Matrix.Norms.L2Operator in ‖nodalGram Q i‖) := by
  open scoped Matrix.Norms.L2Operator in
  rw [nodalContribution_def, (nodalGram_isHermitian Q i).l2_opNorm_eq_norm_eigenvalues]
  congr 1
  set v := (nodalGram_isHermitian Q i).eigenvalues
  have hv_nn : ∀ k, 0 ≤ v k := (nodalGram_posSemidef Q i).eigenvalues_nonneg
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨norm_nonneg v, fun k _ ↦ (le_abs_self (v k)).trans (norm_le_pi_norm v k)⟩
  · refine (pi_norm_le_iff_of_nonneg (bot_le_fold_max 0 Finset.univ v)).mpr (fun k ↦ ?_)
    rw [Real.norm_of_nonneg (hv_nn k)]
    exact le_fold_max_of_mem 0 v (Finset.mem_univ k)

/-- The operator norm of the incident vertical block `nodalVerticalOp Q i` equals
`nodalContribution Q i = √λ_max(∑_{e ∈ E_i} (Q^e_i)ᵀ Q^e_i)`. -/
theorem nodalBlock_opNorm_eq_contribution
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    ‖nodalVerticalOp Q i‖ = nodalContribution Q i := by
  open scoped Matrix.Norms.L2Operator in
  rw [nodalContribution_eq_sqrt_l2OpNorm]
  set B := nodalGram Q i
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x ↦ ?_)
    have hsq : ‖nodalVerticalOp Q i x‖ ^ 2 ≤ (Real.sqrt ‖B‖ * ‖x‖) ^ 2 := by
      rw [norm_nodalVerticalOp_sq_eq_inner_nodalGram, mul_pow, Real.sq_sqrt (norm_nonneg B)]
      have h1 : ⟪x, B.toEuclideanLin x⟫_ℝ ≤ ‖x‖ * ‖B.toEuclideanLin x‖ := real_inner_le_norm _ _
      have h2 : ‖B.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (B.toEuclideanLin.toContinuousLinearMap).le_opNorm x
      nlinarith [norm_nonneg x]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
      (by simpa [sq] using hsq)
  · rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
    · have hEmpty : IsEmpty (Fin (d i)) := by rw [h0]; infer_instance
      have hB0 : ‖B‖ = 0 := by
        rw [Matrix.l2_opNorm_def]
        refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl (fun x ↦ ?_))
          (norm_nonneg _)
        simp [Subsingleton.elim x 0]
      rw [hB0, Real.sqrt_zero]
      exact norm_nonneg _
    · have hne : Nonempty (Fin (d i)) := ⟨⟨0, hpos⟩⟩
      let hPSD := nodalGram_posSemidef Q i
      let hH := hPSD.isHermitian
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (d i))))
      let j₀ : Fin (d i) := e ⟨0, Fintype.card_pos⟩
      have heig_val : hH.eigenvalues j₀ = ‖B‖ := by
        rw [hPSD.l2_opNorm_eq_eigenvalues₀_zero]
        simp [Matrix.IsHermitian.eigenvalues, e, j₀]
      let v : EuclideanSpace ℝ (Fin (d i)) := hH.eigenvectorBasis j₀
      have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one j₀
      have hv_eig : B.toEuclideanLin v = ‖B‖ • v := by
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, heig_val, v] using
          hH.mulVec_eigenvectorBasis j₀
      have hTv_sq : ‖nodalVerticalOp Q i v‖ ^ 2 = ‖B‖ := by
        rw [norm_nodalVerticalOp_sq_eq_inner_nodalGram, hv_eig, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      calc
        Real.sqrt ‖B‖ = ‖nodalVerticalOp Q i v‖ := by
          rw [← hTv_sq, Real.sqrt_sq (norm_nonneg _)]
        _ ≤ ‖nodalVerticalOp Q i‖ * ‖v‖ := (nodalVerticalOp Q i).le_opNorm v
        _ = ‖nodalVerticalOp Q i‖ := by rw [hv_norm, mul_one]

end NodalFixedGraph

/-- Subdivision vertical operator $w \mapsto (-w, w)$ corresponding to a split coupling edge with
opposite-sign auxiliary blocks $(-\mathrm{Id}, \mathrm{Id})$. -/
noncomputable def subdivVerticalOp (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![-w, w]
      map_add' := fun u v ↦ by ext k i; fin_cases k <;> simp [add_comm]
      map_smul' := fun c u ↦ by ext k i; fin_cases k <;> simp }

/-- Subdivision vertical operator $w \mapsto (-w, -w)$ corresponding to the two-edge auxiliary
column $(-\mathrm{Id}, -\mathrm{Id})$ of a subdivided edge. -/
noncomputable def subdivNegVerticalOp (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![-w, -w]
      map_add' := fun u v ↦ by ext k i; fin_cases k <;> simp [add_comm]
      map_smul' := fun c u ↦ by ext k i; fin_cases k <;> simp }

@[simp]
theorem norm_subdivVerticalOp_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖subdivVerticalOp n w‖ = Real.sqrt 2 * ‖w‖ := by
  have hsq : ‖subdivVerticalOp n w‖ ^ 2 = (Real.sqrt 2 * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by positivity)]
    change ‖-w‖ ^ 2 + ‖w‖ ^ 2 = 2 * ‖w‖ ^ 2
    rw [norm_neg]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w))).mp hsq

@[simp]
theorem norm_subdivNegVerticalOp_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖subdivNegVerticalOp n w‖ = Real.sqrt 2 * ‖w‖ := by
  have hsq : ‖subdivNegVerticalOp n w‖ ^ 2 = (Real.sqrt 2 * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by positivity)]
    change ‖-w‖ ^ 2 + ‖-w‖ ^ 2 = 2 * ‖w‖ ^ 2
    rw [norm_neg]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w))).mp hsq

/-- For every dimension $n \in \mathbb{N}$, `‖subdivVerticalOp n‖ ≤ √2`. -/
theorem subdivBlock_opNorm_le_sqrt_two (n : ℕ) :
    ‖subdivVerticalOp n‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2)
    (fun w ↦ (norm_subdivVerticalOp_apply n w).le)

/-- Whenever $0 < n$, the subdivision vertical operator `subdivVerticalOp n` has exact operator
norm $\sqrt{2}$. -/
theorem subdivBlock_opNorm_eq_sqrt_two {n : ℕ} (hn : 0 < n) :
    ‖subdivVerticalOp n‖ = Real.sqrt 2 := by
  apply le_antisymm (subdivBlock_opNorm_le_sqrt_two n)
  let w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hw : ‖w‖ = 1 := by simp [w]
  calc
    Real.sqrt 2 = ‖subdivVerticalOp n w‖ := by rw [norm_subdivVerticalOp_apply, hw, mul_one]
    _ ≤ ‖subdivVerticalOp n‖ * ‖w‖ := (subdivVerticalOp n).le_opNorm w
    _ = ‖subdivVerticalOp n‖ := by rw [hw, mul_one]

/-- For every dimension $n \in \mathbb{N}$, `‖subdivNegVerticalOp n‖ ≤ √2`. -/
theorem subdivNegBlock_opNorm_le_sqrt_two (n : ℕ) :
    ‖subdivNegVerticalOp n‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2)
    (fun w ↦ (norm_subdivNegVerticalOp_apply n w).le)

/-- Whenever $0 < n$, the subdivision vertical operator `subdivNegVerticalOp n` has exact operator
norm $\sqrt{2}$. -/
theorem subdivNegBlock_opNorm_eq_sqrt_two {n : ℕ} (hn : 0 < n) :
    ‖subdivNegVerticalOp n‖ = Real.sqrt 2 := by
  apply le_antisymm (subdivNegBlock_opNorm_le_sqrt_two n)
  let w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hw : ‖w‖ = 1 := by simp [w]
  calc
    Real.sqrt 2 = ‖subdivNegVerticalOp n w‖ := by rw [norm_subdivNegVerticalOp_apply, hw, mul_one]
    _ ≤ ‖subdivNegVerticalOp n‖ * ‖w‖ := (subdivNegVerticalOp n).le_opNorm w
    _ = ‖subdivNegVerticalOp n‖ := by rw [hw, mul_one]

end NodalAndSubdivisionContribution

/-! ### Spectral and Frobenius Norm Surrogates for Nodal Contribution -/

section SurrogateNormBounds

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 = ∑ r, ∑ c, (A r c) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def]
  have hsum_nn : 0 ≤ ∑ r : m, ∑ c : n, ‖A r c‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun r _ ↦ Finset.sum_nonneg (fun c _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hsum_nn]
  refine Finset.sum_congr rfl (fun r _ ↦ Finset.sum_congr rfl (fun c _ ↦ ?_))
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤
      (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  open scoped Matrix.Norms.Frobenius in
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun x ↦ ?_)
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_eq_sum_sq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_le_sum (fun r _ ↦ ?_)
    have hrow : (A.toEuclideanLin x).ofLp r = ∑ c : n, A r c * x.ofLp c := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hxsq : (∑ c : n, (x.ofLp c) ^ 2) = ∑ c : n, ‖x.ofLp c‖ ^ 2 :=
      Finset.sum_congr rfl (fun c _ ↦ by rw [Real.norm_eq_abs, sq_abs])
    rw [Real.norm_eq_abs, sq_abs, hrow, ← hxsq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c ↦ A r c) (fun c ↦ x.ofLp c)
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg A) (norm_nonneg x))
    (by simpa [sq] using hsq)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {d : V → ℕ} {mDim : G.edgeSet → ℕ}

/-- First surrogate inequality:
$\mathrm{contribution}(i) \le \sqrt{\sum_{e \in E_i} \|Q^e_i\|^2}$. -/
theorem nodalContribution_le_sqrt_sum_opNorm_sq
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    nodalContribution Q i ≤
      Real.sqrt (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
        ‖(Q e i).toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  rw [nodalContribution_eq_sqrt_l2OpNorm]
  refine Real.sqrt_le_sqrt ?_
  rw [nodalGram_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _ ↦ ?_))
  have htr : (Q e i)ᵀ = (Q e i)ᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial (Q e i)).symm
  rw [htr, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, Matrix.l2_opNorm_def]
  rfl

/-- Second surrogate inequality:
$\sqrt{\sum_{e \in E_i} \|Q^e_i\|^2} \le \sqrt{\sum_{e \in E_i} \|Q^e_i\|_F^2}$. -/
theorem sqrt_sum_opNorm_sq_le_sqrt_sum_frobenius_sq
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    Real.sqrt (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
        ‖(Q e i).toEuclideanLin.toContinuousLinearMap‖ ^ 2) ≤
      Real.sqrt (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
        (open scoped Matrix.Norms.Frobenius in ‖Q e i‖) ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun e _ ↦ ?_))
  have hle := l2OpNorm_le_frobeniusNorm (Q e i)
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (open scoped Matrix.Norms.Frobenius in norm_nonneg (Q e i))]
    exact hle)

/-- Combined Frobenius surrogate bound:
$\mathrm{contribution}(i) \le \sqrt{\sum_{e \in E_i} \|Q^e_i\|_F^2}$. -/
theorem nodalContribution_le_sqrt_sum_frobenius_sq
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (i : V) :
    nodalContribution Q i ≤
      Real.sqrt (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
        (open scoped Matrix.Norms.Frobenius in ‖Q e i‖) ^ 2) :=
  (nodalContribution_le_sqrt_sum_opNorm_sq Q i).trans
    (sqrt_sum_opNorm_sq_le_sqrt_sum_frobenius_sq Q i)

end SurrogateNormBounds

/-! ### Separable Smooth Sums and Gradient Lipschitz Bounds on `PiLp 2` -/

section SeparableSmoothLipschitz

/-- Separable block sum $x \mapsto \sum_{u \in \iota} g_u(x_u)$ on `PiLp 2 H`. -/
def piLpSeparableSum {ι : Type*} [Fintype ι] {H : ι → Type*}
    (g : ∀ u, H u → ℝ) (x : PiLp 2 H) : ℝ :=
  ∑ u, g u (x.ofLp u)

@[simp]
theorem piLpSeparableSum_apply {ι : Type*} [Fintype ι] {H : ι → Type*}
    (g : ∀ u, H u → ℝ) (x : PiLp 2 H) :
    piLpSeparableSum g x = ∑ u, g u (x.ofLp u) := by
  rfl

/-- Differentiability of `piLpSeparableSum g` when every component $g_u$ is differentiable. -/
theorem differentiable_piLpSeparableSum {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ u, NormedAddCommGroup (H u)] [∀ u, NormedSpace ℝ (H u)]
    {g : ∀ u, H u → ℝ} (hg : ∀ u, Differentiable ℝ (g u)) :
    Differentiable ℝ (piLpSeparableSum g) := by
  intro x
  change DifferentiableAt ℝ (fun y : PiLp 2 H ↦ ∑ u : ι, g u (PiLp.proj (𝕜 := ℝ) 2 H u y)) x
  exact DifferentiableAt.fun_sum (fun u _ ↦
    (hg u (x.ofLp u)).comp x ((PiLp.proj (𝕜 := ℝ) 2 H u).differentiableAt))

section HilbertBlocks

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℝ (H u)] [∀ u, CompleteSpace (H u)]

/-- Pointwise gradient formula $\nabla (\sum_u g_u)(x)_u = \nabla g_u(x_u)$ on `PiLp 2 H`. -/
theorem hasGradientAt_piLpSeparableSum {g : ∀ u, H u → ℝ} (hg : ∀ u, Differentiable ℝ (g u))
    (x : PiLp 2 H) :
    HasGradientAt (piLpSeparableSum g)
      (WithLp.toLp 2 (fun u ↦ gradient (g u) (x.ofLp u))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : ∀ u ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y : PiLp 2 H ↦ g u (y.ofLp u))
        ((InnerProductSpace.toDual ℝ (H u) (gradient (g u) (x.ofLp u))).comp
          (PiLp.proj (𝕜 := ℝ) 2 H u)) x := fun u _ ↦
    (hasGradientAt_iff_hasFDerivAt.mp (hg u (x.ofLp u)).hasGradientAt).comp x
      (PiLp.proj (𝕜 := ℝ) 2 H u).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum hcomp
  have hlin :
      (∑ u ∈ (Finset.univ : Finset ι),
          (InnerProductSpace.toDual ℝ (H u) (gradient (g u) (x.ofLp u))).comp
            (PiLp.proj (𝕜 := ℝ) 2 H u)) =
        InnerProductSpace.toDual ℝ (PiLp 2 H)
          (WithLp.toLp 2 (fun u ↦ gradient (g u) (x.ofLp u))) := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.proj_apply, PiLp.inner_apply]
  rwa [hlin] at hsum

/-- Coordinatewise identity for `gradient (piLpSeparableSum g)`. -/
theorem gradient_piLpSeparableSum {g : ∀ u, H u → ℝ} (hg : ∀ u, Differentiable ℝ (g u))
    (x : PiLp 2 H) :
    gradient (piLpSeparableSum g) x =
      WithLp.toLp 2 (fun u ↦ gradient (g u) (x.ofLp u)) :=
  (hasGradientAt_piLpSeparableSum hg x).gradient

/-- If each component $g_u$ is differentiable with $L_u$-Lipschitz gradient, then the gradient of
`piLpSeparableSum g` on `PiLp 2 H` is Lipschitz with constant $\max_{u \in \iota} L_u$. -/
theorem lipschitzWith_gradient_piLpSeparableSum {g : ∀ u, H u → ℝ}
    (hg : ∀ u, Differentiable ℝ (g u)) {L : ι → ℝ≥0}
    (hL : ∀ u, LipschitzWith (L u) (gradient (g u))) :
    LipschitzWith (Finset.univ.fold max 0 L) (gradient (piLpSeparableSum g)) := by
  set M : ℝ≥0 := Finset.univ.fold max 0 L
  refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)
  rw [gradient_piLpSeparableSum hg x, gradient_piLpSeparableSum hg y, dist_eq_norm, dist_eq_norm]
  let d : PiLp 2 H :=
    WithLp.toLp 2 (fun u ↦ gradient (g u) (x.ofLp u)) -
      WithLp.toLp 2 (fun u ↦ gradient (g u) (y.ofLp u))
  have hsq : ‖d‖ ^ 2 ≤ ((M : ℝ) * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ ↦ ?_)
    have hLu : L u ≤ M := le_fold_max_of_mem 0 L (Finset.mem_univ u)
    have h1 : ‖gradient (g u) (x.ofLp u) - gradient (g u) (y.ofLp u)‖ ≤
        (M : ℝ) * ‖x.ofLp u - y.ofLp u‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact ((hL u).dist_le_mul (x.ofLp u) (y.ofLp u)).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hLu) dist_nonneg)
    have h2 : ‖gradient (g u) (x.ofLp u) - gradient (g u) (y.ofLp u)‖ ^ 2 ≤
        ((M : ℝ) * ‖x.ofLp u - y.ofLp u‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg M.coe_nonneg (norm_nonneg _))]
        exact h1)
    simpa [d, mul_pow] using h2
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg M.coe_nonneg (norm_nonneg _))
    (by simpa [sq] using hsq)

end HilbertBlocks

end SeparableSmoothLipschitz

end Papers.arxiv_2603_19417
