module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Lexing Ying,
   "Variational inference and density estimation with non-negative tensor of hierarchical tucker
   format", arXiv:2606.23949 (v1), https://arxiv.org/abs/2606.23949v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Barrier
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_23949.BinaryTreeHT
public import Papers.arxiv_2606_23949.BinaryTreeHTWitnesses
public import Papers.arxiv_2606_23949.ProbabilityModels

/-!
# Stage-Two Non-Negative Hierarchical Tucker Barrier Fitting, Acceleration, and NLL Bridge

Formalization of the variational log-barrier fitting procedure, message-passing inner products,
exact gradient and Hessian calculus, damped Newton backtracking line search, sharp single-node
convexity dichotomy, matrix-free conjugate-gradient acceleration, adaptive barrier schedule,
floored Lee–Seung benchmark, and positive hierarchical Tucker partition function / NLL bridge
from Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational inference and density estimation with
non-negative tensor of hierarchical tucker format* (`arXiv:2606.23949v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* **Pre-processing, variational loss & barrier**:
  `exists_balanced_unit_norm_scaling_completeBinaryHT`, `ttnDataLoss`, `ttnDataLoss_eq_inner`,
  `ttnTotalLoss`, `nhtDataLoss`, `nhtDataLoss_eq_inner`, `nhtDataLoss_eq_ttnDataLoss`,
  `nhtTotalLoss`, `nhtTotalLoss_eq_ttnTotalLoss`, `middleNodeBarrier`, `leafNodeBarrier`,
  `rootNodeBarrier`, `logBarrier_core_middle`, `logBarrier_core_leaf`, `logBarrier_core_root`.
* **Messages, gradient, Hessian & Newton step**: `TTNNodeIdx`, `ttnNodeRHS`,
  `ttnTotalLoss_replaceCore_eq`, `leftCrossMsg`, `rightCrossMsg`, `parentCrossMsg`, `leftSelfMsg`,
  `rightSelfMsg`, `parentSelfMsg`, `contractThree`, `contractTwo`,
  `frobeniusInner_evalTensor_middle`, `frobeniusInner_evalTensor_self_middle`,
  `frobeniusInner_evalTensor_leaf`, `frobeniusInner_evalTensor_self_leaf`,
  `frobeniusInner_evalTensor_root`, `frobeniusInner_evalTensor_self_root`,
  `hasGradientAt_ttnComponentLoss`, `hasFDerivAt_ttnComponentGrad`, `posDef_ttnComponentHess`,
  `newtonDir`, `nodeHessMatrix_mulVec_eq_neg_grad_iff`, `frobeniusInner_grad_newtonDir_neg`,
  `exists_backtracking_step_ttnTotalLoss`, `exists_backtracking_step_nhtTotalLoss`.
* **Convexity dichotomy & counterexample**: `NHTNodeSpace`, `nhtComponentLoss`,
  `strictConvexOn_nhtComponentLoss`, `subsingleton_critical_nhtComponentLoss`,
  `strongConvexOn_nhtComponentLoss_box`, `strongConvexOn_nhtComponentLoss_of_posDef`,
  `rankOneLeafPosHT`, `rankOneLeafPosHT_core_and_eval_pos`,
  `not_strongConvexOn_nhtComponentLoss_unbounded`.
* **Acceleration, adaptive barrier, Lee–Seung & NLL bridge**: `nodeHessOp_slice`,
  `ext_newton_eq_iff_slices`, `matParent`, `matParent_middleHess_eq`,
  `matParent_mul_kronecker_transpose_row`, `rootHess_matrix_eq`, `nocedalRawCandidate`,
  `adaptiveMuCandidate`, `adaptiveMuUpdate`, `le_adaptiveMuUpdate_floor`, `adaptiveMuUpdate_le_cur`,
  `nocedalRawCandidate_le_adaptiveMuCandidate`, `nodeHessMatrix_diag_apply`,
  `nodeHessMatrix_diag_pos`, `leeSeungUpdate`, `leeSeungUpdate_denom_pos`, `leeSeungUpdate_pos`,
  `leeSeungUpdate_fixed_point`, `leeSeungSweepAccept`, `ttnDataLoss_leeSeungSweepAccept_le`,
  `leeSeungSweepAccept_core_pos`, `partitionSum_evalTensor_eq_bondContract`, `summedBondCore_leaf`,
  `summedBondCore_nonLeaf`, `partitionSum_evalTensor_pos`, `nhtInducedPMF`,
  `empiricalNLL_evalTensor_eq_expectedNLL`, `pmfShannonEntropyReal_le_expectedNLL_nhtInducedPMF`,
  `expectedNLL_nhtInducedPMF_eq_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* §1.2 (`\label{eqn: NHT fitting variational form}`, lines 118–124), §2.2 (`\label{eqn: NHT
  loss}`, lines 220–242), Appendix A
  (`\label{eqn: ttns loss}`, lines 553–558).
* §2.2 (`\label{eqn: component slice}`–`\label{eqn: hess}`, lines 243–298),
  Appendix A (`\label{eqn: ttns messages}`–`\label{eqn: ttns hess}`, lines 559–573).
* §2.3 (`\label{sec: NHT fitting extra}`, lines
  300–323, 573), §3 (`\label{alg: lee-seung}`, lines 399–414), §3.2 (`\label{eqn: nll}`, lines
  446–450).

## Formalization Notes

Lines 123 and 245 assert without domain qualification that $\ell(G_q) = \ell_0(G_q) + \mu_q
\phi_q(G_q)$ is strongly convex on $\{G_q > 0\}$. Because $\mu_q / G_q^2 \to 0$ as $G_q \to \infty$,
any singular incident self-message $M_e$ refutes global $m$-strong convexity on $\{G_q > 0\}$ for
all $m > 0$ (`not_strongConvexOn_nhtComponentLoss_unbounded`, witnessed on strictly positive
`rankOneLeafPosHT`). Unconditionally for $\mu_q > 0$, `nhtComponentLoss` is strictly convex with
unique positive critical points on $\{G_q > 0\}$, $(\mu_q / C^2)$-strongly convex on
$\{0 < G_q \le C\}$, and globally strongly convex when all incident self-messages are `PosDef`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_23949

open scoped BigOperators InnerProductSpace Kronecker Matrix

private def leafMultiIdxEquiv (L n : ℕ) : (Fin (2 ^ L) → Fin n) ≃ ((w : binaryLeaves L) → Fin n) :=
  ⟨fun i w ↦ i (binaryLeafEquiv L w), fun j k ↦ j ((binaryLeafEquiv L).symm k),
   fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩

/-! ### 1. Pre-Processing, Variational Loss, and Log-Barrier Decomposition -/

section LossAndBarrier
section GeneralTTNLoss
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}

/-- Squared Frobenius data residual `‖G.eval - P_tilde‖_F^2` of a tree tensor network `G`. -/
def ttnDataLoss (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) : ℝ := Matrix.frobeniusNorm (G.eval - P_tilde) ^ 2

/-- Definitional expansion of `ttnDataLoss`. -/
theorem ttnDataLoss_def (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) :
    ttnDataLoss G P_tilde = Matrix.frobeniusNorm (G.eval - P_tilde) ^ 2 := by rfl

/-- Inner-product expansion `⟨G.eval, G.eval⟩_F - 2⟨G.eval, P_tilde⟩_F + ⟨P_tilde, P_tilde⟩_F`. -/
theorem ttnDataLoss_eq_inner (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) :
    ttnDataLoss G P_tilde = Matrix.frobeniusInner G.eval G.eval -
      2 * Matrix.frobeniusInner G.eval P_tilde + Matrix.frobeniusInner P_tilde P_tilde := by
  rw [ttnDataLoss_def, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_sub_left,
    Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_sub_right,
    Matrix.frobeniusInner_comm P_tilde G.eval]; ring

/-- Total log-barrier regularized variational objective for a general tree tensor network `G`. -/
def ttnTotalLoss (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) (μ : V → ℝ) : ℝ :=
  ttnDataLoss G P_tilde + ∑ q : V,
    TreeTensorNetwork.logBarrier (μ q) (TreeTensorNetwork.nodeTensorOfSlices (G.core q))

/-- Definitional expansion of `ttnTotalLoss`. -/
theorem ttnTotalLoss_def (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) (μ : V → ℝ) :
    ttnTotalLoss G P_tilde μ = ttnDataLoss G P_tilde + ∑ q : V,
      TreeTensorNetwork.logBarrier (μ q) (TreeTensorNetwork.nodeTensorOfSlices (G.core q)) := by rfl
end GeneralTTNLoss

section NHTLoss
variable {L n : ℕ} {rank rankF : (completeBinaryTree L).edgeSet → ℕ}

/-- Frobenius inner product of `CompleteBinaryHT.evalTensor` agrees with `eval` on `binaryLeaves`.
-/
theorem frobeniusInner_evalTensor_eq (A : CompleteBinaryHT L n rank ℝ)
    (B : CompleteBinaryHT L n rankF ℝ) :
    Matrix.frobeniusInner A.evalTensor B.evalTensor = Matrix.frobeniusInner A.eval B.eval := by
  rw [Matrix.frobeniusInner_def, Matrix.frobeniusInner_def, ← (leafMultiIdxEquiv L n).sum_comp]; rfl

/-- Balanced unit-norm pre-processing for `CompleteBinaryHT`: any `F` with `F.evalTensor ≠ 0`
admits positive scalars `c` and `κ > 0` giving unit evaluated norm and equal core norms `κ`. -/
theorem exists_balanced_unit_norm_scaling_completeBinaryHT {F : CompleteBinaryHT L n rank ℝ}
    (hF : F.evalTensor ≠ 0) :
    ∃ c : BinaryTreeNode L → ℝ, (∀ q, 0 < c q) ∧
      (∃ κ > 0, ∀ q, Matrix.frobeniusNorm ((F.smulAll c).coreTensor q) = κ) ∧
      Matrix.frobeniusNorm (CompleteBinaryHT.evalTensor (F.smulAll c)) = 1 := by
  have hFe : F.eval ≠ 0 := fun h0 ↦
    hF (funext fun i ↦ by rw [CompleteBinaryHT.evalTensor_def, h0]; rfl)
  obtain ⟨c, hc, hκ, hn⟩ :=
    TreeTensorNetwork.TreeTensor.exists_balanced_unit_norm_scaling (isTree_completeBinaryTree L) hFe
  refine ⟨c, hc, hκ, ?_⟩
  rw [Matrix.frobeniusNorm_def, frobeniusInner_evalTensor_eq, ← Matrix.frobeniusNorm_def]; exact hn

/-- Squared Frobenius data residual `‖G.evalTensor - P_tilde‖_F^2` for `CompleteBinaryHT`. -/
def nhtDataLoss (G : CompleteBinaryHT L n rank ℝ) (P_tilde : (Fin (2 ^ L) → Fin n) → ℝ) : ℝ :=
  Matrix.frobeniusNorm (G.evalTensor - P_tilde) ^ 2

/-- Definitional expansion of `nhtDataLoss`. -/
theorem nhtDataLoss_def (G : CompleteBinaryHT L n rank ℝ) (P_tilde : (Fin (2 ^ L) → Fin n) → ℝ) :
    nhtDataLoss G P_tilde = Matrix.frobeniusNorm (G.evalTensor - P_tilde) ^ 2 := by rfl

/-- Inner-product expansion of `nhtDataLoss`. -/
theorem nhtDataLoss_eq_inner (G : CompleteBinaryHT L n rank ℝ)
    (P_tilde : (Fin (2 ^ L) → Fin n) → ℝ) :
    nhtDataLoss G P_tilde = Matrix.frobeniusInner G.evalTensor G.evalTensor -
      2 * Matrix.frobeniusInner G.evalTensor P_tilde + Matrix.frobeniusInner P_tilde P_tilde := by
  rw [nhtDataLoss_def, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_sub_left,
    Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_sub_right,
    Matrix.frobeniusInner_comm P_tilde G.evalTensor]; ring

/-- Consistency between `nhtDataLoss` and `ttnDataLoss` under `binaryLeafEquiv`. -/
theorem nhtDataLoss_eq_ttnDataLoss (G : CompleteBinaryHT L n rank ℝ)
    (P_tilde : (Fin (2 ^ L) → Fin n) → ℝ) :
    nhtDataLoss G P_tilde =
      ttnDataLoss G (fun j ↦ P_tilde fun k ↦ j ((binaryLeafEquiv L).symm k)) := by
  rw [nhtDataLoss_def, ttnDataLoss_def, Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm,
    Matrix.frobeniusInner_def, Matrix.frobeniusInner_def, ← (leafMultiIdxEquiv L n).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun k ↦ (leafMultiIdxEquiv L n i) ((binaryLeafEquiv L).symm k)) = i :=
    funext fun k ↦ congrArg i ((binaryLeafEquiv L).apply_symm_apply k)
  simp only [Pi.sub_apply, CompleteBinaryHT.evalTensor_apply, hi]; rfl

/-- Total log-barrier regularized variational objective for `CompleteBinaryHT`. -/
def nhtTotalLoss (G : CompleteBinaryHT L n rank ℝ) (P_tilde : (Fin (2 ^ L) → Fin n) → ℝ)
    (μ : BinaryTreeNode L → ℝ) : ℝ :=
  nhtDataLoss G P_tilde + ∑ q : BinaryTreeNode L,
    TreeTensorNetwork.logBarrier (μ q) (TreeTensorNetwork.nodeTensorOfSlices (G.core q))

/-- Definitional expansion of `nhtTotalLoss`. -/
theorem nhtTotalLoss_def (G : CompleteBinaryHT L n rank ℝ) (P_tilde : (Fin (2 ^ L) → Fin n) → ℝ)
    (μ : BinaryTreeNode L → ℝ) :
    nhtTotalLoss G P_tilde μ = nhtDataLoss G P_tilde + ∑ q : BinaryTreeNode L,
      TreeTensorNetwork.logBarrier (μ q) (TreeTensorNetwork.nodeTensorOfSlices (G.core q)) := by rfl

/-- Agreement `nhtTotalLoss G F.evalTensor μ = ttnTotalLoss G F.eval μ`. -/
theorem nhtTotalLoss_eq_ttnTotalLoss (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (μ : BinaryTreeNode L → ℝ) :
    nhtTotalLoss G F.evalTensor μ = ttnTotalLoss G F.eval μ := by
  rw [nhtTotalLoss_def, ttnTotalLoss_def, nhtDataLoss_eq_ttnDataLoss]
  congr 2; ext j; rw [CompleteBinaryHT.evalTensor_def]; congr 1; funext w
  exact congrArg j ((binaryLeafEquiv L).symm_apply_apply w)
end NHTLoss

/-- Unweighted logarithmic barrier `-∑_{α, β, γ} log G_q(α, β, γ)` on a 3-way middle-node core. -/
def middleNodeBarrier {d₁ d₂ d₃ : ℕ} (Gq : Fin d₁ → Fin d₂ → Fin d₃ → ℝ) : ℝ :=
  -∑ α : Fin d₁, ∑ β : Fin d₂, ∑ γ : Fin d₃, Real.log (Gq α β γ)

/-- Unweighted logarithmic barrier `-∑_{s, γ} log G_q(s, γ)` on a 2-way leaf-node core. -/
def leafNodeBarrier {n d₃ : ℕ} (Gq : Fin n → Fin d₃ → ℝ) : ℝ :=
  -∑ s : Fin n, ∑ γ : Fin d₃, Real.log (Gq s γ)

/-- Unweighted logarithmic barrier `-∑_{α, β} log G_r(α, β)` on a 2-way root-node core. -/
def rootNodeBarrier {d₁ d₂ : ℕ} (Gq : Fin d₁ → Fin d₂ → ℝ) : ℝ :=
  -∑ α : Fin d₁, ∑ β : Fin d₂, Real.log (Gq α β)

section NHTBarriers
variable {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}

/-- At any middle node `q`, `TreeTensorNetwork.logBarrier` equals `μ_q * middleNodeBarrier`. -/
theorem logBarrier_core_middle (G : CompleteBinaryHT L n rank ℝ) (μ_q : ℝ) (q : BinaryTreeNode L)
    (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    TreeTensorNetwork.logBarrier μ_q (TreeTensorNetwork.nodeTensorOfSlices (G.core q)) =
      μ_q * middleNodeBarrier (G.middleCore q h0 hL) := by
  have hnot : q ∉ binaryLeaves L := notMem_binaryLeaves_iff.mpr hL
  rw [TreeTensorNetwork.logBarrier_def, middleNodeBarrier,
    ← (TreeTensorNetwork.nodeModeEquivProd _ _).symm.sum_comp, Fintype.sum_prod_type,
    ← (TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm.sum_comp, Fintype.sum_unique,
    ← (CompleteBinaryHT.middleBondEquiv (rank := rank) q h0 hL).sum_comp]
  simp only [Fintype.sum_prod_type, PUnit.default_eq_unit, CompleteBinaryHT.middleBondEquiv_apply,
    TreeTensorNetwork.nodeTensorOfSlices_apply, TreeTensorNetwork.nodeModeEquivProd_symm_none,
    TreeTensorNetwork.nodeModeEquivProd_symm_some, CompleteBinaryHT.middleCore_def,
    TreeTensorNetwork.TreeTensor.intSlice_apply]; ring

/-- At any leaf node `q ∈ binaryLeaves L` (`1 ≤ L`), `TreeTensorNetwork.logBarrier` equals
`μ_q * leafNodeBarrier`. -/
theorem logBarrier_core_leaf (G : CompleteBinaryHT L n rank ℝ) (μ_q : ℝ) (q : BinaryTreeNode L)
    (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) :
    TreeTensorNetwork.logBarrier μ_q (TreeTensorNetwork.nodeTensorOfSlices (G.core q)) =
      μ_q * leafNodeBarrier (G.leafCore q hL hq) := by
  rw [TreeTensorNetwork.logBarrier_def, leafNodeBarrier,
    ← (TreeTensorNetwork.nodeModeEquivProd _ _).symm.sum_comp, Fintype.sum_prod_type,
    ← (TreeTensorNetwork.nodePhysEquivOfMem hq).symm.sum_comp]
  have hsum : (∑ s : Fin n, ∑ θ, Real.log (G.core q
        ((TreeTensorNetwork.nodePhysEquivOfMem hq).symm s) θ)) =
      ∑ s : Fin n, ∑ γ, Real.log (G.leafCore q hL hq s γ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← (CompleteBinaryHT.leafBondEquiv (rank := rank) q hL hq).sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [CompleteBinaryHT.leafCore_def, TreeTensorNetwork.TreeTensor.extSlice_apply]
    exact congrArg Real.log (congrArg (G.core q _)
      (funext fun e ↦ CompleteBinaryHT.leafBondEquiv_apply q hL hq γ e))
  simp only [TreeTensorNetwork.nodeTensorOfSlices_apply,
    TreeTensorNetwork.nodeModeEquivProd_symm_none, TreeTensorNetwork.nodeModeEquivProd_symm_some]
  rw [hsum]; ring

/-- At `binaryRoot L` (`1 ≤ L`), `TreeTensorNetwork.logBarrier` equals `μ_r * rootNodeBarrier`. -/
theorem logBarrier_core_root (G : CompleteBinaryHT L n rank ℝ) (μ_r : ℝ) (hL : 1 ≤ L) :
    TreeTensorNetwork.logBarrier μ_r
        (TreeTensorNetwork.nodeTensorOfSlices (G.core (binaryRoot L))) =
      μ_r * rootNodeBarrier (G.rootCore hL) := by
  have hnot : binaryRoot L ∉ binaryLeaves L := by rw [notMem_binaryLeaves_iff]; simp; omega
  rw [TreeTensorNetwork.logBarrier_def, rootNodeBarrier,
    ← (TreeTensorNetwork.nodeModeEquivProd _ _).symm.sum_comp, Fintype.sum_prod_type,
    ← (TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm.sum_comp, Fintype.sum_unique,
    ← (CompleteBinaryHT.rootBondEquiv (rank := rank) hL).sum_comp]
  simp only [Fintype.sum_prod_type, PUnit.default_eq_unit, CompleteBinaryHT.rootBondEquiv_apply,
    TreeTensorNetwork.nodeTensorOfSlices_apply, TreeTensorNetwork.nodeModeEquivProd_symm_none,
    TreeTensorNetwork.nodeModeEquivProd_symm_some, CompleteBinaryHT.rootCore_def,
    TreeTensorNetwork.TreeTensor.intSlice_apply]; ring
end NHTBarriers
end LossAndBarrier

/-! ### 2. Message-Passing Inner Products, Gradient, Hessian, and Damped Newton Step -/

section MessagesAndNewton

/-- Multi-mode index tuple at vertex `q` of a tree tensor network. -/
abbrev TTNNodeIdx {V : Type*} [DecidableEq V] (T : SimpleGraph V) (ext : Finset V)
    (phys : ext → ℕ) (rank : T.edgeSet → ℕ) (q : V) : Type _ :=
  (k : Option (T.incidenceSet q)) →
    TreeTensorNetwork.NodeMode (TreeTensorNetwork.NodePhys ext phys q)
      (fun e : T.incidenceSet q ↦ rank ⟨e.1, e.2.1⟩) k

section GeneralTTNNewton
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {ext : Finset V} {phys : ext → ℕ} {rank rankF : T.edgeSet → ℕ}

/-- Cross-message contracted reference tensor `(⨂_{e ∈ inc(q)} L_e) F_q` at vertex `q`. -/
def ttnNodeRHS (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (F : TreeTensorNetwork.TreeTensor T ext phys rankF ℝ) (q : V) :
    TTNNodeIdx T ext phys rank q → ℝ :=
  TreeTensorNetwork.nodeTensorOfSlices fun p ↦
    Matrix.multilinearContract (G.incidentCrossMsgs F q) (F.core q p)

/-- Single-component reduction of `ttnTotalLoss` around vertex `q` to `nodeBarrierLoss` plus the
frozen log-barriers at `v ≠ q`. -/
theorem ttnTotalLoss_replaceCore_eq (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (F : TreeTensorNetwork.TreeTensor T ext phys rankF ℝ) (hT : T.IsTree) (μ : V → ℝ) (q : V)
    (Gq : TreeTensorNetwork.NodePhys ext phys q →
      ((e : T.incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) → ℝ) :
    ttnTotalLoss (G.replaceCore q Gq) F.eval μ =
      TreeTensorNetwork.nodeBarrierLoss (G.incidentSelfMsgs q) (ttnNodeRHS G F q)
        (Matrix.frobeniusNorm F.eval ^ 2) (μ q) (TreeTensorNetwork.nodeTensorOfSlices Gq) +
      ∑ v ∈ Finset.univ.erase q,
        TreeTensorNetwork.logBarrier (μ v) (TreeTensorNetwork.nodeTensorOfSlices (G.core v)) := by
  rw [ttnTotalLoss_def, ttnDataLoss_def,
    TreeTensorNetwork.TreeTensor.frobeniusNorm_sq_sub_eq_nodeQuadratic G F hT q Gq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q),
    TreeTensorNetwork.TreeTensor.replaceCore_core_same, ← add_assoc,
    ← TreeTensorNetwork.nodeBarrierLoss_def, ttnNodeRHS]
  congr 1; exact Finset.sum_congr rfl fun v hv ↦ by
    rw [TreeTensorNetwork.TreeTensor.replaceCore_core_ne G (Finset.ne_of_mem_erase hv)]

/-- Exact Euclidean gradient of `y ↦ ttnTotalLoss (G.replaceCore q (nodeSlice y)) F.eval μ` on
`{x | ∀ idx, 0 < x idx}`. -/
theorem hasGradientAt_ttnComponentLoss (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (F : TreeTensorNetwork.TreeTensor T ext phys rankF ℝ) (hT : T.IsTree) (μ : V → ℝ) (q : V)
    {x : EuclideanSpace ℝ (TTNNodeIdx T ext phys rank q)} (hx : ∀ idx, 0 < x idx) :
    HasGradientAt (fun y ↦ ttnTotalLoss
        (G.replaceCore q (TreeTensorNetwork.nodeSlice (Matrix.tensorEuclideanEquiv.symm y)))
        F.eval μ)
      (Matrix.tensorEuclideanEquiv (TreeTensorNetwork.nodeBarrierGrad (G.incidentSelfMsgs q)
        (ttnNodeRHS G F q) (μ q) (Matrix.tensorEuclideanEquiv.symm x))) x := by
  have hfn : (fun y ↦ ttnTotalLoss
        (G.replaceCore q (TreeTensorNetwork.nodeSlice (Matrix.tensorEuclideanEquiv.symm y)))
        F.eval μ) =
      fun y ↦ TreeTensorNetwork.nodeBarrierLoss (G.incidentSelfMsgs q) (ttnNodeRHS G F q)
          (Matrix.frobeniusNorm F.eval ^ 2) (μ q) (Matrix.tensorEuclideanEquiv.symm y) +
        ∑ v ∈ Finset.univ.erase q,
          TreeTensorNetwork.logBarrier (μ v) (TreeTensorNetwork.nodeTensorOfSlices (G.core v)) := by
    ext y; rw [ttnTotalLoss_replaceCore_eq G F hT μ q,
      TreeTensorNetwork.nodeTensorOfSlices_nodeSlice]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_iff_hasFDerivAt.mp
    (TreeTensorNetwork.hasGradientAt_nodeBarrierLoss (G.incidentSelfMsgs_isSymm q)
      (ttnNodeRHS G F q) (Matrix.frobeniusNorm F.eval ^ 2) (μ q) hx)).add_const _

/-- Exact Fréchet Hessian of the single-component barrier gradient at vertex `q`. -/
theorem hasFDerivAt_ttnComponentGrad (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (F : TreeTensorNetwork.TreeTensor T ext phys rankF ℝ) (μ : V → ℝ) (q : V)
    {x : EuclideanSpace ℝ (TTNNodeIdx T ext phys rank q)} (hx : ∀ idx, 0 < x idx) :
    HasFDerivAt (fun y ↦ Matrix.tensorEuclideanEquiv (TreeTensorNetwork.nodeBarrierGrad
        (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q) (Matrix.tensorEuclideanEquiv.symm y)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (TreeTensorNetwork.nodeHessMatrix (G.incidentSelfMsgs q)
        (μ q) (Matrix.tensorEuclideanEquiv.symm x))) x :=
  TreeTensorNetwork.hasFDerivAt_nodeBarrierGrad (G.incidentSelfMsgs q) (ttnNodeRHS G F q)
    (μ q) hx

/-- Positive definiteness of `nodeHessMatrix` at `q` for `0 < μ q` and `X > 0`. -/
theorem posDef_ttnComponentHess (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ) {μ : V → ℝ}
    {q : V} (hμ : 0 < μ q) {X : TTNNodeIdx T ext phys rank q → ℝ} (hX : ∀ idx, 0 < X idx) :
    (TreeTensorNetwork.nodeHessMatrix (G.incidentSelfMsgs q) (μ q) X).PosDef :=
  TreeTensorNetwork.nodeHessMatrix_posDef (G.incidentSelfMsgs_posSemidef q) hμ hX
end GeneralTTNNewton

section NHTMessages
variable {L n : ℕ} {rank rankF : (completeBinaryTree L).edgeSet → ℕ}

/-- Left-child cross-message matrix `L_a` at node `q` (`q.1.1 < L`) of `CompleteBinaryHT`. -/
def leftCrossMsg (G : CompleteBinaryHT L n rank ℝ) (F : CompleteBinaryHT L n rankF ℝ)
    (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    Matrix (Fin (rank (leftChildEdge q hL))) (Fin (rankF (leftChildEdge q hL))) ℝ :=
  G.incidentCrossMsgs F q (CompleteBinaryHT.leftIncEdge q hL)

/-- Right-child cross-message matrix `L_b` at node `q` (`q.1.1 < L`) of `CompleteBinaryHT`. -/
def rightCrossMsg (G : CompleteBinaryHT L n rank ℝ) (F : CompleteBinaryHT L n rankF ℝ)
    (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    Matrix (Fin (rank (rightChildEdge q hL))) (Fin (rankF (rightChildEdge q hL))) ℝ :=
  G.incidentCrossMsgs F q (CompleteBinaryHT.rightIncEdge q hL)

/-- Parent cross-message matrix `L_f` at a non-root node `q` (`0 < q.1.1`) of `CompleteBinaryHT`. -/
def parentCrossMsg (G : CompleteBinaryHT L n rank ℝ) (F : CompleteBinaryHT L n rankF ℝ)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) :
    Matrix (Fin (rank (parentEdge q h0))) (Fin (rankF (parentEdge q h0))) ℝ :=
  G.incidentCrossMsgs F q (CompleteBinaryHT.parentIncEdge q h0)

/-- Left-child Gram self-message matrix `M_a` at node `q` (`q.1.1 < L`) of `CompleteBinaryHT`. -/
def leftSelfMsg (G : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    Matrix (Fin (rank (leftChildEdge q hL))) (Fin (rank (leftChildEdge q hL))) ℝ :=
  leftCrossMsg G G q hL

/-- Right-child Gram self-message matrix `M_b` at node `q` (`q.1.1 < L`) of `CompleteBinaryHT`. -/
def rightSelfMsg (G : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    Matrix (Fin (rank (rightChildEdge q hL))) (Fin (rank (rightChildEdge q hL))) ℝ :=
  rightCrossMsg G G q hL

/-- Parent Gram self-message matrix `M_f` at a non-root node `q` (`0 < q.1.1`). -/
def parentSelfMsg (G : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (h0 : 0 < q.1.1) :
    Matrix (Fin (rank (parentEdge q h0))) (Fin (rank (parentEdge q h0))) ℝ :=
  parentCrossMsg G G q h0
end NHTMessages

/-- Three-axis mode contraction `(M_a ⊗ M_b ⊗ M_f) T` on a 3-way middle-node core. -/
def contractThree {d₁ d₂ d₃ r₁ r₂ r₃ : ℕ} (Ma : Matrix (Fin d₁) (Fin r₁) ℝ)
    (Mb : Matrix (Fin d₂) (Fin r₂) ℝ) (Mf : Matrix (Fin d₃) (Fin r₃) ℝ)
    (T : Fin r₁ → Fin r₂ → Fin r₃ → ℝ) (α : Fin d₁) (β : Fin d₂) (γ : Fin d₃) : ℝ :=
  ∑ α' : Fin r₁, ∑ β' : Fin r₂, ∑ γ' : Fin r₃, Ma α α' * Mb β β' * Mf γ γ' * T α' β' γ'

/-- Two-axis mode contraction `(M_a ⊗ M_b) T` on a 2-way root-node core. -/
def contractTwo {d₁ d₂ r₁ r₂ : ℕ} (Ma : Matrix (Fin d₁) (Fin r₁) ℝ)
    (Mb : Matrix (Fin d₂) (Fin r₂) ℝ) (T : Fin r₁ → Fin r₂ → ℝ) (α : Fin d₁) (β : Fin d₂) : ℝ :=
  ∑ α' : Fin r₁, ∑ β' : Fin r₂, Ma α α' * Mb β β' * T α' β'

section NHTInnerProducts
variable {L n : ℕ} {rank rankF : (completeBinaryTree L).edgeSet → ℕ}

/-- Middle-node cross inner-product reduction `⟨P_G, P_F⟩ = ⟨G_q, (L_a ⊗ L_b ⊗ L_f) F_q⟩`. -/
theorem frobeniusInner_evalTensor_middle (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    Matrix.frobeniusInner G.evalTensor F.evalTensor =
      ∑ α, ∑ β, ∑ γ, G.middleCore q h0 hL α β γ *
        contractThree (leftCrossMsg G F q hL) (rightCrossMsg G F q hL) (parentCrossMsg G F q h0)
          (F.middleCore q h0 hL) α β γ := by
  classical
  have hnot : q ∉ binaryLeaves L := notMem_binaryLeaves_iff.mpr hL
  rw [frobeniusInner_evalTensor_eq,
    TreeTensorNetwork.TreeTensor.frobeniusInner_eval_eq G F (isTree_completeBinaryTree L) q,
    ← (TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm.sum_comp, Fintype.sum_unique,
    Matrix.frobeniusInner_def,
    ← (CompleteBinaryHT.middleBondEquiv (rank := rank) q h0 hL).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcG : G.core q ((TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm PUnit.unit)
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α, β, γ)) = G.middleCore q h0 hL α β γ := by
    rw [CompleteBinaryHT.middleBondEquiv_apply, CompleteBinaryHT.middleCore_def,
      TreeTensorNetwork.TreeTensor.intSlice_apply]
  rw [PUnit.default_eq_unit, hcG]; congr 1
  rw [Matrix.multilinearContract_apply,
    ← (CompleteBinaryHT.middleBondEquiv (rank := rankF) q h0 hL).sum_comp]
  simp_rw [Fintype.sum_prod_type]; rw [contractThree]
  refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [← (CompleteBinaryHT.middleIncEquiv q h0 hL).prod_comp, Fin.prod_univ_three]
  have hLa : G.incidentCrossMsgs F q (CompleteBinaryHT.middleIncEquiv q h0 hL 0)
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α, β, γ)
        (CompleteBinaryHT.middleIncEquiv q h0 hL 0))
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α', β', γ')
        (CompleteBinaryHT.middleIncEquiv q h0 hL 0)) =
      leftCrossMsg G F q hL α α' := by
    rw [CompleteBinaryHT.middleIncEquiv_zero, CompleteBinaryHT.middleBondEquiv_apply,
      CompleteBinaryHT.middleBondEquiv_apply,
      CompleteBinaryHT.middleBond_of_left h0 hL α β γ
        (CompleteBinaryHT.otherVertex_leftIncEdge q hL),
      CompleteBinaryHT.middleBond_of_left h0 hL α' β' γ'
        (CompleteBinaryHT.otherVertex_leftIncEdge q hL),
      leftCrossMsg]
    congr 1
  have hLb : G.incidentCrossMsgs F q (CompleteBinaryHT.middleIncEquiv q h0 hL 1)
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α, β, γ)
        (CompleteBinaryHT.middleIncEquiv q h0 hL 1))
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α', β', γ')
        (CompleteBinaryHT.middleIncEquiv q h0 hL 1)) =
      rightCrossMsg G F q hL β β' := by
    rw [CompleteBinaryHT.middleIncEquiv_one, CompleteBinaryHT.middleBondEquiv_apply,
      CompleteBinaryHT.middleBondEquiv_apply,
      CompleteBinaryHT.middleBond_of_right h0 hL α β γ
        (CompleteBinaryHT.otherVertex_rightIncEdge q hL),
      CompleteBinaryHT.middleBond_of_right h0 hL α' β' γ'
        (CompleteBinaryHT.otherVertex_rightIncEdge q hL),
      rightCrossMsg]
    congr 1
  have hLf : G.incidentCrossMsgs F q (CompleteBinaryHT.middleIncEquiv q h0 hL 2)
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α, β, γ)
        (CompleteBinaryHT.middleIncEquiv q h0 hL 2))
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α', β', γ')
        (CompleteBinaryHT.middleIncEquiv q h0 hL 2)) =
      parentCrossMsg G F q h0 γ γ' := by
    rw [CompleteBinaryHT.middleIncEquiv_two, CompleteBinaryHT.middleBondEquiv_apply,
      CompleteBinaryHT.middleBondEquiv_apply,
      CompleteBinaryHT.middleBond_of_parent h0 hL α β γ
        (CompleteBinaryHT.otherVertex_parentIncEdge q h0),
      CompleteBinaryHT.middleBond_of_parent h0 hL α' β' γ'
        (CompleteBinaryHT.otherVertex_parentIncEdge q h0),
      parentCrossMsg]
    congr 1
  have hcF : F.core q ((TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm PUnit.unit)
      (CompleteBinaryHT.middleBondEquiv q h0 hL (α', β', γ')) = F.middleCore q h0 hL α' β' γ' := by
    rw [CompleteBinaryHT.middleBondEquiv_apply, CompleteBinaryHT.middleCore_def,
      TreeTensorNetwork.TreeTensor.intSlice_apply]
  rw [hLa, hLb, hLf, hcF]

/-- Middle-node self inner-product reduction `⟨P_G, P_G⟩ = ⟨G_q, (M_a ⊗ M_b ⊗ M_f) G_q⟩`. -/
theorem frobeniusInner_evalTensor_self_middle (G : CompleteBinaryHT L n rank ℝ)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    Matrix.frobeniusInner G.evalTensor G.evalTensor =
      ∑ α, ∑ β, ∑ γ, G.middleCore q h0 hL α β γ *
        contractThree (leftSelfMsg G q hL) (rightSelfMsg G q hL) (parentSelfMsg G q h0)
          (G.middleCore q h0 hL) α β γ := frobeniusInner_evalTensor_middle G G q h0 hL

/-- Leaf-node cross inner-product reduction `⟨P_G, P_F⟩ = ∑_{s, γ} G_q(s, γ) (L_f F_q)(s, γ)`. -/
theorem frobeniusInner_evalTensor_leaf (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (q : BinaryTreeNode L) (hL : 1 ≤ L)
    (hq : q ∈ binaryLeaves L) :
    let h0 : 0 < q.1.1 := by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
    Matrix.frobeniusInner G.evalTensor F.evalTensor =
      ∑ s : Fin n, ∑ γ : Fin (rank (parentEdge q h0)), G.leafCore q hL hq s γ *
        (∑ γ' : Fin (rankF (parentEdge q h0)),
          parentCrossMsg G F q h0 γ γ' * F.leafCore q hL hq s γ') := by
  classical
  intro h0
  rw [frobeniusInner_evalTensor_eq,
    TreeTensorNetwork.TreeTensor.frobeniusInner_eval_eq G F (isTree_completeBinaryTree L) q,
    ← (TreeTensorNetwork.nodePhysEquivOfMem hq).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.frobeniusInner_def, ← (CompleteBinaryHT.leafBondEquiv (rank := rank) q hL hq).sum_comp]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcG : G.core q ((TreeTensorNetwork.nodePhysEquivOfMem hq).symm s)
      (CompleteBinaryHT.leafBondEquiv q hL hq γ) = G.leafCore q hL hq s γ := by
    rw [CompleteBinaryHT.leafCore_def, TreeTensorNetwork.TreeTensor.extSlice_apply]
    exact congrArg (G.core q _) (funext fun e ↦ CompleteBinaryHT.leafBondEquiv_apply q hL hq γ e)
  rw [hcG]; congr 1
  rw [Matrix.multilinearContract_apply,
    ← (CompleteBinaryHT.leafBondEquiv (rank := rankF) q hL hq).sum_comp]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [← (CompleteBinaryHT.leafIncEquiv q hL hq).prod_comp, Fintype.prod_unique,
    PUnit.default_eq_unit, CompleteBinaryHT.leafIncEquiv_apply,
    CompleteBinaryHT.leafBondEquiv_apply, CompleteBinaryHT.leafBondEquiv_apply]
  have hcF : F.core q ((TreeTensorNetwork.nodePhysEquivOfMem hq).symm s)
      (CompleteBinaryHT.leafBondEquiv q hL hq γ') = F.leafCore q hL hq s γ' := by
    rw [CompleteBinaryHT.leafCore_def, TreeTensorNetwork.TreeTensor.extSlice_apply]
    exact congrArg (F.core q _) (funext fun e ↦ CompleteBinaryHT.leafBondEquiv_apply q hL hq γ' e)
  rw [hcF, parentCrossMsg]
  refine congrArg (· * F.leafCore q hL hq s γ') ?_
  congr 1

/-- Leaf-node self inner-product reduction `⟨P_G, P_G⟩ = ∑_{s, γ} G_q(s, γ) (M_f G_q)(s, γ)`. -/
theorem frobeniusInner_evalTensor_self_leaf (G : CompleteBinaryHT L n rank ℝ)
    (q : BinaryTreeNode L) (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) :
    let h0 : 0 < q.1.1 := by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
    Matrix.frobeniusInner G.evalTensor G.evalTensor =
      ∑ s : Fin n, ∑ γ : Fin (rank (parentEdge q h0)), G.leafCore q hL hq s γ *
        (∑ γ' : Fin (rank (parentEdge q h0)),
          parentSelfMsg G q h0 γ γ' * G.leafCore q hL hq s γ') :=
  frobeniusInner_evalTensor_leaf G G q hL hq

/-- Root-node cross inner-product reduction `⟨P_G, P_F⟩ = ⟨G_r, (L_a ⊗ L_b) F_r⟩`. -/
theorem frobeniusInner_evalTensor_root (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (hL : 1 ≤ L) :
    Matrix.frobeniusInner G.evalTensor F.evalTensor =
      ∑ α, ∑ β, G.rootCore hL α β *
        contractTwo (leftCrossMsg G F (binaryRoot L) (by rw [binaryRoot_level]; exact hL))
          (rightCrossMsg G F (binaryRoot L) (by rw [binaryRoot_level]; exact hL))
          (F.rootCore hL) α β := by
  classical
  have hnot : binaryRoot L ∉ binaryLeaves L := by rw [notMem_binaryLeaves_iff]; simp; omega
  rw [frobeniusInner_evalTensor_eq,
    TreeTensorNetwork.TreeTensor.frobeniusInner_eval_eq G F (isTree_completeBinaryTree L)
      (binaryRoot L),
    ← (TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm.sum_comp, Fintype.sum_unique,
    Matrix.frobeniusInner_def, ← (CompleteBinaryHT.rootBondEquiv (rank := rank) hL).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hcG : G.core (binaryRoot L) ((TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm PUnit.unit)
      (CompleteBinaryHT.rootBondEquiv hL (α, β)) = G.rootCore hL α β := by
    rw [CompleteBinaryHT.rootBondEquiv_apply, CompleteBinaryHT.rootCore_def,
      TreeTensorNetwork.TreeTensor.intSlice_apply]
  rw [PUnit.default_eq_unit, hcG]; congr 1
  rw [Matrix.multilinearContract_apply,
    ← (CompleteBinaryHT.rootBondEquiv (rank := rankF) hL).sum_comp]
  simp_rw [Fintype.sum_prod_type]; rw [contractTwo]
  refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  rw [← (CompleteBinaryHT.rootIncEquiv hL).prod_comp, Fin.prod_univ_two]
  have hLa : G.incidentCrossMsgs F (binaryRoot L) (CompleteBinaryHT.rootIncEquiv hL 0)
      (CompleteBinaryHT.rootBondEquiv hL (α, β) (CompleteBinaryHT.rootIncEquiv hL 0))
      (CompleteBinaryHT.rootBondEquiv hL (α', β') (CompleteBinaryHT.rootIncEquiv hL 0)) =
      leftCrossMsg G F (binaryRoot L) (by rw [binaryRoot_level]; exact hL) α α' := by
    rw [CompleteBinaryHT.rootIncEquiv_zero, CompleteBinaryHT.rootBondEquiv_apply,
      CompleteBinaryHT.rootBondEquiv_apply,
      CompleteBinaryHT.rootBond_of_left hL α β (CompleteBinaryHT.otherVertex_leftIncEdge _ _),
      CompleteBinaryHT.rootBond_of_left hL α' β' (CompleteBinaryHT.otherVertex_leftIncEdge _ _),
      leftCrossMsg]
    congr 1
  have hLb : G.incidentCrossMsgs F (binaryRoot L) (CompleteBinaryHT.rootIncEquiv hL 1)
      (CompleteBinaryHT.rootBondEquiv hL (α, β) (CompleteBinaryHT.rootIncEquiv hL 1))
      (CompleteBinaryHT.rootBondEquiv hL (α', β') (CompleteBinaryHT.rootIncEquiv hL 1)) =
      rightCrossMsg G F (binaryRoot L) (by rw [binaryRoot_level]; exact hL) β β' := by
    rw [CompleteBinaryHT.rootIncEquiv_one, CompleteBinaryHT.rootBondEquiv_apply,
      CompleteBinaryHT.rootBondEquiv_apply,
      CompleteBinaryHT.rootBond_of_right hL α β (CompleteBinaryHT.otherVertex_rightIncEdge _ _),
      CompleteBinaryHT.rootBond_of_right hL α' β' (CompleteBinaryHT.otherVertex_rightIncEdge _ _),
      rightCrossMsg]
    congr 1
  have hcF : F.core (binaryRoot L) ((TreeTensorNetwork.nodePhysEquivOfNotMem hnot).symm PUnit.unit)
      (CompleteBinaryHT.rootBondEquiv hL (α', β')) = F.rootCore hL α' β' := by
    rw [CompleteBinaryHT.rootBondEquiv_apply, CompleteBinaryHT.rootCore_def,
      TreeTensorNetwork.TreeTensor.intSlice_apply]
  rw [hLa, hLb, hcF]

/-- Root-node self inner-product reduction `⟨P_G, P_G⟩ = ⟨G_r, (M_a ⊗ M_b) G_r⟩`. -/
theorem frobeniusInner_evalTensor_self_root (G : CompleteBinaryHT L n rank ℝ) (hL : 1 ≤ L) :
    Matrix.frobeniusInner G.evalTensor G.evalTensor =
      ∑ α, ∑ β, G.rootCore hL α β *
        contractTwo (leftSelfMsg G (binaryRoot L) (by rw [binaryRoot_level]; exact hL))
          (rightSelfMsg G (binaryRoot L) (by rw [binaryRoot_level]; exact hL))
          (G.rootCore hL) α β := frobeniusInner_evalTensor_root G G hL
end NHTInnerProducts

section LocalNewtonDir
variable {P : Type*} {ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]
  {d : ι → ℕ}

/-- Exact Newton search direction `-(nodeHessMatrix M μ X)⁻¹ *ᵥ nodeBarrierGrad M rhs μ X`. -/
def newtonDir (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ) (μ : ℝ)
    (X : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ) :
    ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ :=
  -((TreeTensorNetwork.nodeHessMatrix M μ X)⁻¹ *ᵥ TreeTensorNetwork.nodeBarrierGrad M rhs μ X)

/-- Unique solvability of the local Newton linear system `(nodeHessMatrix M μ X) *ᵥ H = -grad`. -/
theorem nodeHessMatrix_mulVec_eq_neg_grad_iff {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (rhs : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {X : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ}
    (hX : ∀ idx, 0 < X idx) (H : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ) :
    TreeTensorNetwork.nodeHessMatrix M μ X *ᵥ H = -TreeTensorNetwork.nodeBarrierGrad M rhs μ X ↔
      H = newtonDir M rhs μ X := by
  have hdet : IsUnit (TreeTensorNetwork.nodeHessMatrix M μ X).det :=
    isUnit_iff_ne_zero.mpr (TreeTensorNetwork.nodeHessMatrix_posDef hM hμ hX).det_pos.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((TreeTensorNetwork.nodeHessMatrix M μ X)⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_neg, ← newtonDir] at hmul
  · rw [h, newtonDir, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Strict directional descent `⟨grad, newtonDir⟩_F < 0` whenever `grad ≠ 0`. -/
theorem frobeniusInner_grad_newtonDir_neg {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (rhs : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {X : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ}
    (hX : ∀ idx, 0 < X idx) (hg : TreeTensorNetwork.nodeBarrierGrad M rhs μ X ≠ 0) :
    Matrix.frobeniusInner (TreeTensorNetwork.nodeBarrierGrad M rhs μ X)
      (newtonDir M rhs μ X) < 0 := by
  have hpos := (TreeTensorNetwork.nodeHessMatrix_posDef hM hμ hX).inv.dotProduct_mulVec_pos hg
  rw [star_trivial] at hpos
  rw [newtonDir, Matrix.frobeniusInner_neg_right, Matrix.frobeniusInner_eq_dotProduct]; linarith
end LocalNewtonDir

/-- Backtracking line search existence on `ttnTotalLoss`: at any positive core `X > 0` with
`0 < μ q` and nonzero barrier gradient, there exists `τ ∈ (0, 1]` keeping `X + τ • newtonDir > 0`
and strictly decreasing `ttnTotalLoss`. -/
theorem exists_backtracking_step_ttnTotalLoss {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {ext : Finset V} {phys : ext → ℕ}
    {rank rankF : T.edgeSet → ℕ} (G : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (F : TreeTensorNetwork.TreeTensor T ext phys rankF ℝ) (hT : T.IsTree) (μ : V → ℝ) (q : V)
    (hμ : 0 < μ q) {X : TTNNodeIdx T ext phys rank q → ℝ} (hX : ∀ idx, 0 < X idx)
    (hg : TreeTensorNetwork.nodeBarrierGrad (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q) X ≠
      0) :
    let d := newtonDir (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q) X
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1, (∀ idx, 0 < (X + τ • d) idx) ∧
      ttnTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice (X + τ • d))) F.eval μ <
        ttnTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice X)) F.eval μ := by
  intro d
  let g := TreeTensorNetwork.nodeBarrierGrad (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q) X
  let x := Matrix.tensorEuclideanEquiv X; let v := Matrix.tensorEuclideanEquiv d
  have hx : ∀ idx, 0 < x idx := fun idx ↦ by
    simpa [x, Matrix.ofLp_tensorEuclideanEquiv] using hX idx
  have hgrad := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_ttnComponentLoss G F hT μ q hx)
  have hgrad0 : HasFDerivAt (fun y ↦ ttnTotalLoss
      (G.replaceCore q (TreeTensorNetwork.nodeSlice (Matrix.tensorEuclideanEquiv.symm y))) F.eval μ)
      (InnerProductSpace.toDual ℝ _ (Matrix.tensorEuclideanEquiv g)) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero, x, Matrix.tensorEuclideanEquiv.symm_apply_apply] using hgrad
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  let φ : ℝ → ℝ := fun t ↦
    ttnTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice (X + t • d))) F.eval μ
  have hderiv : HasDerivAt φ (Matrix.frobeniusInner g d) 0 := by
    convert hgrad0.comp_hasDerivAt (0 : ℝ) hline using 1
    · ext t; simp [φ, x, v]
    · rw [show (InnerProductSpace.toDual ℝ _ (Matrix.tensorEuclideanEquiv g)) v =
          ⟪Matrix.tensorEuclideanEquiv g, Matrix.tensorEuclideanEquiv d⟫_ℝ from rfl,
        Matrix.inner_tensorEuclideanEquiv]
  have hslope_neg : Matrix.frobeniusInner g d < 0 :=
    frobeniusInner_grad_newtonDir_neg (G.incidentSelfMsgs_posSemidef q) (ttnNodeRHS G F q)
      hμ hX hg
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv)
      (show 0 < -Matrix.frobeniusInner g d / 2 by linarith))
  have hev_pos : ∀ᶠ t : ℝ in nhds 0, ∀ idx, 0 < X idx + t * d idx :=
    Filter.eventually_all.mpr fun idx ↦
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
        (Ioi_mem_nhds (show (0 : ℝ) < X idx + (0 : ℝ) * d idx by simp [hX idx]))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_pos
  let τ : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hτ_lt1 : dist τ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hτ_lt2 : dist τ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ₂_pos)
  refine ⟨τ, ⟨hτ_pos, min_le_left _ _⟩, fun idx ↦ by simpa using hδ₂ hτ_lt2 idx, ?_⟩
  have hbnd := hδ₁ hτ_lt1
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hτ_pos] at hbnd
  have hφ0 : φ 0 = ttnTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice X)) F.eval μ := by
    simp [φ]
  rw [← hφ0]; nlinarith [(abs_le.mp hbnd).2]

/-- Backtracking line search existence specialized to `CompleteBinaryHT` and `nhtTotalLoss`. -/
theorem exists_backtracking_step_nhtTotalLoss {L n : ℕ}
    {rank rankF : (completeBinaryTree L).edgeSet → ℕ}
    (G : CompleteBinaryHT L n rank ℝ) (F : CompleteBinaryHT L n rankF ℝ)
    (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L) (hμ : 0 < μ q)
    {X : TTNNodeIdx (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q → ℝ}
    (hX : ∀ idx, 0 < X idx)
    (hg : TreeTensorNetwork.nodeBarrierGrad (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q) X ≠
      0) :
    let d := newtonDir (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q) X
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1, (∀ idx, 0 < (X + τ • d) idx) ∧
      nhtTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice (X + τ • d))) F.evalTensor μ <
        nhtTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice X)) F.evalTensor μ := by
  simpa only [nhtTotalLoss_eq_ttnTotalLoss] using
    exists_backtracking_step_ttnTotalLoss G F (isTree_completeBinaryTree L) μ q hμ hX hg
end MessagesAndNewton

/-! ### 3. Sharp Single-Component Convexity Dichotomy and `CompleteBinaryHT` Counterexample -/

section ConvexityDichotomy

/-- Euclidean `L²` (Frobenius) space of local component tensors at node `q` of `CompleteBinaryHT`.
-/
abbrev NHTNodeSpace (L n : ℕ) (rank : (completeBinaryTree L).edgeSet → ℕ)
    (q : BinaryTreeNode L) : Type :=
  EuclideanSpace ℝ (TTNNodeIdx (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q)

private lemma strongConvexOn_add_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f : E → ℝ} (c : ℝ) :
    StrongConvexOn s m (fun x ↦ f x + c) ↔ StrongConvexOn s m f := by
  have hadd : ∀ {g : E → ℝ}, StrongConvexOn s m g → ∀ d : ℝ, StrongConvexOn s m (fun x ↦ g x + d) :=
    fun hg d ↦ ⟨hg.1, fun _ hx _ hy a b ha hb hab ↦ by
      have h := hg.2 hx hy ha hb hab
      have hd : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
      simp only [smul_eq_mul] at h ⊢; linarith⟩
  exact ⟨fun h ↦ by simpa using hadd h (-c), fun h ↦ hadd h c⟩

section NHTConvexity
variable {L n : ℕ} {rank rankF : (completeBinaryTree L).edgeSet → ℕ}

/-- Single-component `CompleteBinaryHT` log-barrier objective at node `q` on `NHTNodeSpace`. -/
def nhtComponentLoss (G : CompleteBinaryHT L n rank ℝ) (F : CompleteBinaryHT L n rankF ℝ)
    (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L) (X : NHTNodeSpace L n rank q) : ℝ :=
  nhtTotalLoss (G.replaceCore q (TreeTensorNetwork.nodeSlice (Matrix.tensorEuclideanEquiv.symm X)))
    F.evalTensor μ

private lemma nhtComponentLoss_eq_nodeBarrierLoss_add (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L) :
    nhtComponentLoss G F μ q = fun X : NHTNodeSpace L n rank q ↦
      TreeTensorNetwork.nodeBarrierLoss (G.incidentSelfMsgs q) (ttnNodeRHS G F q)
        (Matrix.frobeniusNorm F.eval ^ 2) (μ q) (Matrix.tensorEuclideanEquiv.symm X) +
      ∑ v ∈ Finset.univ.erase q,
        TreeTensorNetwork.logBarrier (μ v) (TreeTensorNetwork.nodeTensorOfSlices (G.core v)) := by
  ext X; rw [nhtComponentLoss, nhtTotalLoss_eq_ttnTotalLoss,
    ttnTotalLoss_replaceCore_eq G F (isTree_completeBinaryTree L) μ q,
    TreeTensorNetwork.nodeTensorOfSlices_nodeSlice]

/-- Unconditional strict convexity of `nhtComponentLoss` on `{X > 0}` for `0 < μ q`. -/
theorem strictConvexOn_nhtComponentLoss (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L)
    (hμ : 0 < μ q) :
    StrictConvexOn ℝ {X : NHTNodeSpace L n rank q | ∀ idx, 0 < X idx}
      (nhtComponentLoss G F μ q) := by
  rw [nhtComponentLoss_eq_nodeBarrierLoss_add]
  have hsc := TreeTensorNetwork.strictConvexOn_nodeBarrierLoss (G.incidentSelfMsgs_posSemidef q)
    (ttnNodeRHS G F q) (Matrix.frobeniusNorm F.eval ^ 2) hμ
  refine ⟨hsc.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have h := hsc.2 hx hy hne ha hb hab
  have hc : ∀ c : ℝ, a * c + b * c = c := fun c ↦ by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at h ⊢; linarith [hc (∑ v ∈ Finset.univ.erase q,
    TreeTensorNetwork.logBarrier (μ v) (TreeTensorNetwork.nodeTensorOfSlices (G.core v)))]

/-- Uniqueness of positive critical points of the single-component barrier gradient (`0 < μ q`). -/
theorem subsingleton_critical_nhtComponentLoss (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L)
    (hμ : 0 < μ q)
    {X₁ X₂ : TTNNodeIdx (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q → ℝ}
    (hX₁ : ∀ idx, 0 < X₁ idx) (hX₂ : ∀ idx, 0 < X₂ idx)
    (hg₁ : TreeTensorNetwork.nodeBarrierGrad (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q)
      X₁ = 0)
    (hg₂ : TreeTensorNetwork.nodeBarrierGrad (G.incidentSelfMsgs q) (ttnNodeRHS G F q) (μ q)
      X₂ = 0) : X₁ = X₂ :=
  TreeTensorNetwork.subsingleton_critical_nodeBarrierLoss (G.incidentSelfMsgs_posSemidef q)
    (ttnNodeRHS G F q) hμ hX₁ hX₂ hg₁ hg₂

/-- Quantitative `(μ q / C ^ 2)`-strong convexity of `nhtComponentLoss` on `{0 < X ≤ C}`. -/
theorem strongConvexOn_nhtComponentLoss_box (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L) {C : ℝ}
    (hμ : 0 < μ q) (hC : 0 < C) :
    StrongConvexOn {X : NHTNodeSpace L n rank q | ∀ idx, 0 < X idx ∧ X idx ≤ C} (μ q / C ^ 2)
      (nhtComponentLoss G F μ q) := by
  rw [nhtComponentLoss_eq_nodeBarrierLoss_add, strongConvexOn_add_const_iff]
  exact TreeTensorNetwork.strongConvexOn_nodeBarrierLoss_box (G.incidentSelfMsgs_posSemidef q)
    (ttnNodeRHS G F q) (Matrix.frobeniusNorm F.eval ^ 2) hμ hC

/-- Global strong convexity of `nhtComponentLoss` on `{X > 0}` when every incident self-message at
`q` is positive definite (`0 ≤ μ q`). -/
theorem strongConvexOn_nhtComponentLoss_of_posDef (G : CompleteBinaryHT L n rank ℝ)
    (F : CompleteBinaryHT L n rankF ℝ) (μ : BinaryTreeNode L → ℝ) (q : BinaryTreeNode L)
    (hμ : 0 ≤ μ q) (hM : ∀ e, (G.incidentSelfMsgs q e).PosDef) :
    ∃ m : ℝ, 0 < m ∧ StrongConvexOn {X : NHTNodeSpace L n rank q | ∀ idx, 0 < X idx} m
      (nhtComponentLoss G F μ q) := by
  obtain ⟨m, hm, hsc⟩ := TreeTensorNetwork.strongConvexOn_nodeBarrierLoss_of_posDef hM
    (ttnNodeRHS G F q) (Matrix.frobeniusNorm F.eval ^ 2) hμ
  exact ⟨m, hm, by rwa [nhtComponentLoss_eq_nodeBarrierLoss_add, strongConvexOn_add_const_iff]⟩
end NHTConvexity

/-- Explicitly positive depth-`1` `CompleteBinaryHT` (`d = 2, n = 2, ρ = 2`) whose left leaf core
is all-ones (`G_a(s, α) = 1 > 0`) and whose remaining cores match `posBinaryHTWitness 1`. -/
def rankOneLeafPosHT : CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ :=
  (posBinaryHTWitness 1).replaceCore (binaryLeftChild (binaryRoot 1) (by decide)) (fun _ _ ↦ 1)

/-- Every core entry and evaluated entry of `rankOneLeafPosHT` is strictly positive. -/
theorem rankOneLeafPosHT_core_and_eval_pos :
    (∀ q p β, 0 < rankOneLeafPosHT.core q p β) ∧
      ∀ i : Fin (2 ^ 1) → Fin 2, 0 < rankOneLeafPosHT.evalTensor i := by
  have hcore : ∀ q p β, 0 < rankOneLeafPosHT.core q p β := fun q p β ↦ by
    rw [rankOneLeafPosHT]
    by_cases hq : q = binaryLeftChild (binaryRoot 1) (by decide)
    · subst hq; simp
    · rw [TreeTensorNetwork.TreeTensor.replaceCore_core_ne _ hq]
      exact posBinaryHTWitness_core_pos 1 q p β
  exact ⟨hcore, CompleteBinaryHT.evalTensor_pos hcore (fun _ ↦ by norm_num)⟩

/-- Genuine `CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ` counterexample: for strictly positive `G =
rankOneLeafPosHT`, strictly positive `F = posBinaryHTWitness 1`, and `μ = 1 > 0`, global `m`-strong
convexity of `nhtComponentLoss` on `{X > 0}` fails for every `m > 0`. -/
theorem not_strongConvexOn_nhtComponentLoss_unbounded :
    ∀ m : ℝ, 0 < m → ¬ StrongConvexOn
      {X : NHTNodeSpace 1 2 (fun _ ↦ 2) (binaryRoot 1) | ∀ idx, 0 < X idx} m
      (nhtComponentLoss rankOneLeafPosHT (posBinaryHTWitness 1) (fun _ ↦ 1) (binaryRoot 1)) := by
  classical
  let r := binaryRoot 1; have hL : r.1.1 < 1 := by decide
  let a := binaryLeftChild r hL; let ea := CompleteBinaryHT.leftIncEdge r hL
  have ha_leaf : a ∈ binaryLeaves 1 := by rw [mem_binaryLeaves_iff]; rfl
  have hov : (TreeTensorNetwork.otherVertex r ea).1 = a :=
    CompleteBinaryHT.otherVertex_leftIncEdge r hL
  have hcore_ov : ∀ {v : BinaryTreeNode 1}, v = a → ∀ p θ, rankOneLeafPosHT.core v p θ = 1 := by
    rintro _ rfl p θ; rw [rankOneLeafPosHT, TreeTensorNetwork.TreeTensor.replaceCore_core_same]
  have hMa : ∀ ω α : Fin 2, rankOneLeafPosHT.incidentSelfMsgs r ea ω α = 2 := fun ω α ↦ by
    rw [TreeTensorNetwork.TreeTensor.incidentSelfMsgs_apply]
    have hdeg : (completeBinaryTree 1).degree (TreeTensorNetwork.otherVertex r ea).1 = 1 := by
      rw [hov]; exact degree_leaf (by omega) ha_leaf
    rw [TreeTensorNetwork.TreeTensor.selfMsg_of_degree_eq_one rankOneLeafPosHT
      (isTree_completeBinaryTree 1) (TreeTensorNetwork.otherVertex r ea).2 hdeg]
    simp_rw [hcore_ov hov, mul_one, Finset.sum_const, Finset.card_univ,
      TreeTensorNetwork.card_nodePhys, hov]
    simp only [ha_leaf]; norm_num
  let V : ((e : (completeBinaryTree 1).incidenceSet r) → Fin 2) → ℝ :=
    fun θ ↦ if θ ea = 0 then 1 else -1
  have hV_ne : V ≠ 0 := fun h0 ↦ by have h := congr_fun h0 (fun _ ↦ 0); simp [V] at h
  have hV_ker : Matrix.multilinearContract (rankOneLeafPosHT.incidentSelfMsgs r) V = 0 := by
    ext ω; rw [Pi.zero_apply, Matrix.multilinearContract_apply]
    let flip : Fin 2 ≃ Fin 2 := ⟨fun x ↦ if x = 0 then 1 else 0, fun x ↦ if x = 0 then 1 else 0,
      fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    let swapEa : ((e : (completeBinaryTree 1).incidenceSet r) → Fin 2) ≃
        ((e : (completeBinaryTree 1).incidenceSet r) → Fin 2) :=
      ⟨fun θ e ↦ if e = ea then flip (θ ea) else θ e,
       fun θ e ↦ if e = ea then flip (θ ea) else θ e,
       fun θ ↦ funext fun e ↦ by
         by_cases h : e = ea
         · subst h; simp only [↓reduceIte]; exact flip.symm_apply_apply (θ ea)
         · simp [h],
       fun θ ↦ funext fun e ↦ by
         by_cases h : e = ea
         · subst h; simp only [↓reduceIte]; exact flip.apply_symm_apply (θ ea)
         · simp [h]⟩
    have hneg : ∀ θ,
        (∏ e, rankOneLeafPosHT.incidentSelfMsgs r e (ω e) (swapEa θ e)) * V (swapEa θ) =
          -((∏ e, rankOneLeafPosHT.incidentSelfMsgs r e (ω e) (θ e)) * V θ) := fun θ ↦ by
      have hp : (∏ e, rankOneLeafPosHT.incidentSelfMsgs r e (ω e) (swapEa θ e)) =
          ∏ e, rankOneLeafPosHT.incidentSelfMsgs r e (ω e) (θ e) :=
        Finset.prod_congr rfl fun e _ ↦ by
          by_cases he : e = ea; · subst he; rw [hMa, hMa]
          · simp [swapEa, he]
      have hVs : V (swapEa θ) = -V θ := by
        by_cases h0 : θ ea = 0
        · simp [V, swapEa, flip, h0]
        · have h1 : θ ea = 1 := by omega
          simp [V, swapEa, flip, h1]
      rw [hp, hVs]; ring
    have hsum_eq := swapEa.sum_comp (fun θ ↦
      (∏ e, rankOneLeafPosHT.incidentSelfMsgs r e (ω e) (θ e)) * V θ)
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq; linarith
  have : Nonempty (TreeTensorNetwork.NodePhys (binaryLeaves 1) (fun _ ↦ 2) r) :=
    ⟨(TreeTensorNetwork.nodePhysEquivOfNotMem (notMem_binaryLeaves_iff.mpr hL)).symm PUnit.unit⟩
  intro m hm; rw [nhtComponentLoss_eq_nodeBarrierLoss_add, strongConvexOn_add_const_iff]
  exact TreeTensorNetwork.not_strongConvexOn_nodeBarrierLoss_of_ker
    (rankOneLeafPosHT.incidentSelfMsgs r) (ttnNodeRHS rankOneLeafPosHT (posBinaryHTWitness 1) r)
    (Matrix.frobeniusNorm (posBinaryHTWitness 1).eval ^ 2) 1 hV_ne hV_ker m hm
end ConvexityDichotomy

/-! ### 4. Newton-Step Acceleration, Adaptive Barrier Schedule, and Diagonal Preconditioner -/

section AccelerationAndSchedule

/-- Slice-wise action of `TreeTensorNetwork.nodeHessOp` on each physical index `p`. -/
theorem nodeHessOp_slice {P : Type*} {ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι]
    [DecidableEq ι] {d : ι → ℕ} (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X H : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ) (p : P)
    (β : (k : ι) → Fin (d k)) :
    TreeTensorNetwork.nodeSlice (TreeTensorNetwork.nodeHessOp M μ X H) p β =
      2 * Matrix.multilinearContract M (TreeTensorNetwork.nodeSlice H p) β +
        μ * (TreeTensorNetwork.nodeSlice H p β / (TreeTensorNetwork.nodeSlice X p β) ^ 2) := by
  rw [TreeTensorNetwork.nodeSlice_apply, TreeTensorNetwork.nodeHessOp_apply]
  have h := congr_fun (TreeTensorNetwork.nodeSlice_multilinearContract_nodeLiftMat M H p) β
  rw [TreeTensorNetwork.nodeSlice_apply] at h; rw [h]; rfl

/-- At an external vertex `q ∈ ext`, the Newton equation `nodeHessOp = -nodeBarrierGrad` decouples
into `phys ⟨q, hq⟩` independent bond-only equations, one for each slice `p : Fin (phys ⟨q, hq⟩)`.
-/
theorem ext_newton_eq_iff_slices {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ} {q : V} (hq : q ∈ ext)
    [Fintype (T.incidenceSet q)] [DecidableEq (T.incidenceSet q)]
    (M : (e : T.incidenceSet q) → Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) ℝ)
    (rhs X H : TTNNodeIdx T ext phys rank q → ℝ) (μ_q : ℝ) :
    TreeTensorNetwork.nodeHessOp M μ_q X H = -TreeTensorNetwork.nodeBarrierGrad M rhs μ_q X ↔
      ∀ p : Fin (phys ⟨q, hq⟩),
        let p' := (TreeTensorNetwork.nodePhysEquivOfMem hq).symm p
        (fun β ↦ 2 * Matrix.multilinearContract M (TreeTensorNetwork.nodeSlice H p') β +
            μ_q * (TreeTensorNetwork.nodeSlice H p' β / (TreeTensorNetwork.nodeSlice X p') β ^ 2)) =
          fun β ↦ -(2 * Matrix.multilinearContract M (TreeTensorNetwork.nodeSlice X p') β -
            2 * TreeTensorNetwork.nodeSlice rhs p' β -
            μ_q * (TreeTensorNetwork.nodeSlice X p' β)⁻¹) := by
  refine ⟨fun h p ↦ funext fun β ↦ ?_, fun h ↦ ?_⟩
  · let p' := (TreeTensorNetwork.nodePhysEquivOfMem hq).symm p
    have hp := congr_fun (congrArg (fun Z ↦ TreeTensorNetwork.nodeSlice Z p') h) β
    rwa [nodeHessOp_slice, show TreeTensorNetwork.nodeSlice (-TreeTensorNetwork.nodeBarrierGrad M
        rhs μ_q X) p' β = -TreeTensorNetwork.nodeSlice (TreeTensorNetwork.nodeBarrierGrad M rhs
          μ_q X) p' β from rfl, TreeTensorNetwork.nodeBarrierGrad_slice] at hp
  · rw [← TreeTensorNetwork.nodeTensorOfSlices_nodeSlice (TreeTensorNetwork.nodeHessOp M μ_q X H),
      ← TreeTensorNetwork.nodeTensorOfSlices_nodeSlice (-TreeTensorNetwork.nodeBarrierGrad M rhs
        μ_q X)]
    congr 1; ext p' β
    have hp := congr_fun (h (TreeTensorNetwork.nodePhysEquivOfMem hq p')) β
    simp only [Equiv.symm_apply_apply] at hp
    rwa [nodeHessOp_slice, show TreeTensorNetwork.nodeSlice (-TreeTensorNetwork.nodeBarrierGrad M
        rhs μ_q X) p' β = -TreeTensorNetwork.nodeSlice (TreeTensorNetwork.nodeBarrierGrad M rhs
          μ_q X) p' β from rfl, TreeTensorNetwork.nodeBarrierGrad_slice]

/-- Parent-bond matricization `X(γ, (α, β)) = H α β γ` of a 3-way middle-node core. -/
def matParent {ρ₁ ρ₂ ρ₃ : ℕ} (H : Fin ρ₁ → Fin ρ₂ → Fin ρ₃ → ℝ) :
    Matrix (Fin ρ₃) (Fin ρ₁ × Fin ρ₂) ℝ := Matrix.of fun γ p ↦ H p.1 p.2 γ

/-- Entry evaluation of `matParent`. -/
@[simp, grind =] theorem matParent_apply {ρ₁ ρ₂ ρ₃ : ℕ} (H : Fin ρ₁ → Fin ρ₂ → Fin ρ₃ → ℝ)
    (γ : Fin ρ₃) (p : Fin ρ₁ × Fin ρ₂) : matParent H γ p = H p.1 p.2 γ := by rfl

/-- Parent-bond matricized Hessian matrix-vector action `2 M_f X (M_a ⊗ₖ M_b)ᵀ + D ⊙ X`. -/
theorem matParent_middleHess_eq {ρ₁ ρ₂ ρ₃ : ℕ} (Ma : Matrix (Fin ρ₁) (Fin ρ₁) ℝ)
    (Mb : Matrix (Fin ρ₂) (Fin ρ₂) ℝ) (Mf : Matrix (Fin ρ₃) (Fin ρ₃) ℝ) (μ_q : ℝ)
    (Gq H : Fin ρ₁ → Fin ρ₂ → Fin ρ₃ → ℝ) :
    matParent (fun α β γ ↦
        2 * contractThree Ma Mb Mf H α β γ + μ_q * (H α β γ / (Gq α β γ) ^ 2)) =
      2 * Mf * matParent H * (Ma ⊗ₖ Mb)ᵀ +
        Matrix.of fun γ (p : Fin ρ₁ × Fin ρ₂) ↦
          (μ_q / (Gq p.1 p.2 γ) ^ 2) * matParent H γ p := by
  ext γ ⟨α, β⟩
  have htwo : (2 * Mf : Matrix (Fin ρ₃) (Fin ρ₃) ℝ) = (2 : ℝ) • Mf := by
    change Matrix.diagonal (fun _ ↦ (2 : ℝ)) * Mf = (2 : ℝ) • Mf
    ext i j; simp [Matrix.diagonal_mul]
  rw [htwo, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    matParent_apply, Matrix.of_apply, matParent_apply]
  congr 1
  · congr 1; rw [contractThree, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kronecker_apply, matParent_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Row-wise Kronecker product factorization `(X * (M_a ⊗ₖ M_b)ᵀ) γ (α, β) = (M_a * Y_γ * M_bᵀ)`. -/
theorem matParent_mul_kronecker_transpose_row {ρ₁ ρ₂ ρ₃ : ℕ} (Ma : Matrix (Fin ρ₁) (Fin ρ₁) ℝ)
    (Mb : Matrix (Fin ρ₂) (Fin ρ₂) ℝ) (H : Fin ρ₁ → Fin ρ₂ → Fin ρ₃ → ℝ)
    (γ : Fin ρ₃) (α : Fin ρ₁) (β : Fin ρ₂) :
    (matParent H * (Ma ⊗ₖ Mb)ᵀ) γ (α, β) =
      (Ma * Matrix.of (fun α' β' ↦ H α' β' γ) * Mbᵀ) α β := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, Matrix.kronecker_apply, matParent_apply, Matrix.mul_apply,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Root-node 2-way Hessian matrix-vector action `2 M_a X M_bᵀ + D ⊙ X`. -/
theorem rootHess_matrix_eq {ρ₁ ρ₂ : ℕ} (Ma : Matrix (Fin ρ₁) (Fin ρ₁) ℝ)
    (Mb : Matrix (Fin ρ₂) (Fin ρ₂) ℝ) (μ_r : ℝ) (Gr H : Fin ρ₁ → Fin ρ₂ → ℝ) :
    Matrix.of (fun α β ↦ 2 * contractTwo Ma Mb H α β + μ_r * (H α β / (Gr α β) ^ 2)) =
      2 * Ma * Matrix.of H * Mbᵀ + Matrix.of fun α β ↦ (μ_r / (Gr α β) ^ 2) * H α β := by
  ext α β
  have htwo : (2 * Ma : Matrix (Fin ρ₁) (Fin ρ₁) ℝ) = (2 : ℝ) • Ma := by
    change Matrix.diagonal (fun _ ↦ (2 : ℝ)) * Ma = (2 : ℝ) • Ma
    ext i j; simp [Matrix.diagonal_mul]
  rw [htwo, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.of_apply]
  congr 1
  · congr 1; rw [contractTwo, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

section AdaptiveSchedule
variable {κ : Type*} [Fintype κ]

/-- Unrectified complementarity candidate `(σ / |κ|) * ∑ idx, G_q(idx) * grad0(idx)`. -/
def nocedalRawCandidate (σ : ℝ) (Gq grad0 : κ → ℝ) : ℝ :=
  (σ / (Fintype.card κ : ℝ)) * ∑ idx : κ, Gq idx * grad0 idx

/-- Rectified adaptive barrier candidate `(σ / |κ|) * ∑ idx, G_q(idx) * |grad0(idx)|`. -/
def adaptiveMuCandidate (σ : ℝ) (Gq grad0 : κ → ℝ) : ℝ :=
  (σ / (Fintype.card κ : ℝ)) * ∑ idx : κ, Gq idx * |grad0 idx|

/-- Floored monotone adaptive barrier update `max μ_min (min μ_cur (adaptiveMuCandidate ...))`. -/
def adaptiveMuUpdate (μ_cur μ_min σ : ℝ) (Gq grad0 : κ → ℝ) : ℝ :=
  max μ_min (min μ_cur (adaptiveMuCandidate σ Gq grad0))

/-- `adaptiveMuUpdate` is bounded below by the floor `μ_min`. -/
theorem le_adaptiveMuUpdate_floor (μ_cur μ_min σ : ℝ) (Gq grad0 : κ → ℝ) :
    μ_min ≤ adaptiveMuUpdate μ_cur μ_min σ Gq grad0 := le_max_left _ _

/-- Whenever `μ_min ≤ μ_cur`, `adaptiveMuUpdate` is non-increasing (`≤ μ_cur`). -/
theorem adaptiveMuUpdate_le_cur {μ_cur μ_min : ℝ} (h : μ_min ≤ μ_cur) (σ : ℝ) (Gq grad0 : κ → ℝ) :
    adaptiveMuUpdate μ_cur μ_min σ Gq grad0 ≤ μ_cur := max_le h (min_le_left _ _)

/-- For `0 ≤ σ` and `0 ≤ G_q`, `nocedalRawCandidate ≤ adaptiveMuCandidate`. -/
theorem nocedalRawCandidate_le_adaptiveMuCandidate {σ : ℝ} (hσ : 0 ≤ σ) {Gq : κ → ℝ}
    (hGq : ∀ idx, 0 ≤ Gq idx) (grad0 : κ → ℝ) :
    nocedalRawCandidate σ Gq grad0 ≤ adaptiveMuCandidate σ Gq grad0 :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left (le_abs_self (grad0 idx)) (hGq idx))
    (div_nonneg hσ (Nat.cast_nonneg _))
end AdaptiveSchedule

/-- Exact diagonal entry `2 * (∏ k, M_k(idx_k, idx_k)) + μ / X(idx)^2` of `nodeHessMatrix`. -/
theorem nodeHessMatrix_diag_apply {P : Type*} {ι : Type*} [DecidableEq P] [Fintype ι]
    {d : ι → ℕ} (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ)
    (idx : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k)) :
    TreeTensorNetwork.nodeHessMatrix M μ X idx idx =
      2 * (∏ k : ι, M k (idx (some k)).down (idx (some k)).down) + μ / (X idx) ^ 2 := by
  have hnone : TreeTensorNetwork.nodeLiftMat P M none (idx none) (idx none) = 1 := by
    rw [TreeTensorNetwork.nodeLiftMat_none]; exact Matrix.one_apply_eq _
  rw [TreeTensorNetwork.nodeHessMatrix_apply]
  simp only [↓reduceIte, Fintype.prod_option, hnone, one_mul]
  refine congrArg (· + _) (congrArg (2 * ·) (Finset.prod_congr rfl fun k _ ↦ ?_))
  rw [TreeTensorNetwork.nodeLiftMat_some, Matrix.reindex_apply]; rfl

/-- Strict positivity of every diagonal preconditioner entry of `nodeHessMatrix` for positive
semidefinite `M k`, `0 < μ`, and `0 < X idx`. -/
theorem nodeHessMatrix_diag_pos {P : Type*} {ι : Type*} [DecidableEq P] [Fintype ι]
    {d : ι → ℕ} {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ} (hM : ∀ k, (M k).PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) {X : ((k : Option ι) → TreeTensorNetwork.NodeMode P d k) → ℝ}
    {idx : (k : Option ι) → TreeTensorNetwork.NodeMode P d k} (hX : 0 < X idx) :
    0 < TreeTensorNetwork.nodeHessMatrix M μ X idx idx := by
  rw [nodeHessMatrix_diag_apply]
  have hprod : 0 ≤ ∏ k : ι, M k (idx (some k)).down (idx (some k)).down :=
    Finset.prod_nonneg fun k _ ↦ (hM k).diag_nonneg
  linarith [div_pos hμ (sq_pos_of_pos hX)]
end AccelerationAndSchedule

/-! ### 5. Floored Multiplicative-Update Benchmark -/

section LeeSeungBenchmark
variable {κ : Type*}

/-- Floored Lee–Seung entrywise multiplicative update
`G_q(idx) * (max(crossGrad(idx), ε) / max(halfSelfGrad(idx), ε))`. -/
def leeSeungUpdate (ε : ℝ) (Gq crossGrad halfSelfGrad : κ → ℝ) (idx : κ) : ℝ :=
  Gq idx * (max (crossGrad idx) ε / max (halfSelfGrad idx) ε)

/-- Coordinate evaluation of `leeSeungUpdate`. -/
@[simp, grind =] theorem leeSeungUpdate_apply (ε : ℝ) (Gq crossGrad halfSelfGrad : κ → ℝ)
    (idx : κ) : leeSeungUpdate ε Gq crossGrad halfSelfGrad idx =
      Gq idx * (max (crossGrad idx) ε / max (halfSelfGrad idx) ε) := by rfl

/-- For `0 < ε`, the floored denominator `max (halfSelfGrad idx) ε` is at least `ε > 0`. -/
theorem leeSeungUpdate_denom_pos {ε : ℝ} (hε : 0 < ε) (halfSelfGrad : κ → ℝ) (idx : κ) :
    ε ≤ max (halfSelfGrad idx) ε ∧ 0 < max (halfSelfGrad idx) ε :=
  ⟨le_max_right _ _, lt_of_lt_of_le hε (le_max_right _ _)⟩

/-- Strict positivity preservation of `leeSeungUpdate` for `0 < ε` and `0 < Gq idx`. -/
theorem leeSeungUpdate_pos {ε : ℝ} (hε : 0 < ε) {Gq : κ → ℝ} (crossGrad halfSelfGrad : κ → ℝ)
    {idx : κ} (hG : 0 < Gq idx) : 0 < leeSeungUpdate ε Gq crossGrad halfSelfGrad idx :=
  mul_pos hG (div_pos (lt_of_lt_of_le hε (le_max_right _ _))
    (lt_of_lt_of_le hε (le_max_right _ _)))

/-- Fixed-point property of `leeSeungUpdate` when `crossGrad idx = halfSelfGrad idx` for
`0 < ε`. -/
theorem leeSeungUpdate_fixed_point {ε : ℝ} (hε : 0 < ε) (Gq crossGrad halfSelfGrad : κ → ℝ)
    {idx : κ} (heq : crossGrad idx = halfSelfGrad idx) :
    leeSeungUpdate ε Gq crossGrad halfSelfGrad idx = Gq idx := by
  rw [leeSeungUpdate_apply, heq, div_self (lt_of_lt_of_le hε (le_max_right _ _)).ne', mul_one]

section SweepAccept
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}

/-- Sweep-level acceptance filter rejecting any sweep that increases `ttnDataLoss`. -/
def leeSeungSweepAccept (G_prev G_cand : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) :
    TreeTensorNetwork.TreeTensor T ext phys rank ℝ := by
  classical
  exact if ttnDataLoss G_cand P_tilde ≤ ttnDataLoss G_prev P_tilde then G_cand else G_prev

/-- `leeSeungSweepAccept` guarantees non-increasing `ttnDataLoss`. -/
theorem ttnDataLoss_leeSeungSweepAccept_le
    (G_prev G_cand : TreeTensorNetwork.TreeTensor T ext phys rank ℝ)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) :
    ttnDataLoss (leeSeungSweepAccept G_prev G_cand P_tilde) P_tilde ≤
      ttnDataLoss G_prev P_tilde := by
  rw [leeSeungSweepAccept]; split_ifs with h <;> [exact h; exact le_rfl]

/-- `leeSeungSweepAccept` preserves strict positivity of all core entries. -/
theorem leeSeungSweepAccept_core_pos
    {G_prev G_cand : TreeTensorNetwork.TreeTensor T ext phys rank ℝ}
    (hprev : ∀ q p β, 0 < G_prev.core q p β) (hcand : ∀ q p β, 0 < G_cand.core q p β)
    (P_tilde : ((q : ext) → Fin (phys q)) → ℝ) :
    ∀ q p β, 0 < (leeSeungSweepAccept G_prev G_cand P_tilde).core q p β := fun q p β ↦ by
  rw [leeSeungSweepAccept]; split_ifs <;> [exact hcand q p β; exact hprev q p β]
end SweepAccept
end LeeSeungBenchmark

/-! ### 6. Positive NHT Partition Function, Induced `PMF`, and Empirical NLL / Gibbs Bridge -/

section PartitionAndNLL
variable {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}

/-- Exact tree-contraction `Z_G = partitionSum G.evalTensor = bondContract G.summedBondCore`
computing the normalizing constant by summing leaf physical axes and contracting internal bonds. -/
theorem partitionSum_evalTensor_eq_bondContract (G : CompleteBinaryHT L n rank ℝ) :
    partitionSum G.evalTensor = TreeTensorNetwork.bondContract G.summedBondCore := by
  rw [partitionSum_def]; simp_rw [CompleteBinaryHT.evalTensor_apply]
  exact ((leafMultiIdxEquiv L n).sum_comp G.eval).trans
    (TreeTensorNetwork.TreeTensor.sum_eval_eq_bondContract G)

/-- At a leaf node `q ∈ binaryLeaves L`, `G.summedBondCore` sums `G.extSlice` over `Fin n`. -/
theorem summedBondCore_leaf (G : CompleteBinaryHT L n rank ℝ) {q : BinaryTreeNode L}
    (hq : q ∈ binaryLeaves L)
    (β : (e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    G.summedBondCore q β = ∑ s : Fin n, G.extSlice q hq s β := by
  rw [TreeTensorNetwork.TreeTensor.summedBondCore_def,
    ← (TreeTensorNetwork.nodePhysEquivOfMem hq).symm.sum_comp]; rfl

/-- At a non-leaf node `q ∉ binaryLeaves L`, `G.summedBondCore` equals `G.intSlice`. -/
theorem summedBondCore_nonLeaf (G : CompleteBinaryHT L n rank ℝ) {q : BinaryTreeNode L}
    (hq : q ∉ binaryLeaves L)
    (β : (e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    G.summedBondCore q β = G.intSlice q hq β := by
  rw [TreeTensorNetwork.TreeTensor.summedBondCore_def,
    ← (TreeTensorNetwork.nodePhysEquivOfNotMem hq).symm.sum_comp, Fintype.sum_unique]; rfl

/-- Strict positivity of `partitionSum G.evalTensor` for any strictly positive `CompleteBinaryHT`
with `0 < n` and positive bond ranks. -/
theorem partitionSum_evalTensor_pos {G : CompleteBinaryHT L n rank ℝ} (hn : 0 < n)
    (hr : ∀ e, 0 < rank e) (hG : ∀ q p β, 0 < G.core q p β) :
    0 < partitionSum G.evalTensor := by
  have : Nonempty (Fin (2 ^ L) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  exact partitionSum_pos fun i ↦ CompleteBinaryHT.evalTensor_pos hG hr i

/-- Normalized probability mass function `P_G / Z_G` induced by a strictly positive
`CompleteBinaryHT`. -/
def nhtInducedPMF (G : CompleteBinaryHT L n rank ℝ) (hn : 0 < n) (hr : ∀ e, 0 < rank e)
    (hG : ∀ q p β, 0 < G.core q p β) : PMF (Fin (2 ^ L) → Fin n) :=
  normalizedPMF G.evalTensor (fun i ↦ (CompleteBinaryHT.evalTensor_pos hG hr i).le)
    (by simpa [partitionSum_def] using partitionSum_evalTensor_pos hn hr hG)

/-- Real probability mass `(nhtInducedPMF ... i).toReal = G.evalTensor i / bondContract ...`. -/
@[simp, grind =] theorem nhtInducedPMF_apply_toReal (G : CompleteBinaryHT L n rank ℝ)
    (hn : 0 < n) (hr : ∀ e, 0 < rank e) (hG : ∀ q p β, 0 < G.core q p β)
    (i : Fin (2 ^ L) → Fin n) :
    (nhtInducedPMF G hn hr hG i).toReal =
      G.evalTensor i / TreeTensorNetwork.bondContract G.summedBondCore := by
  rw [nhtInducedPMF, normalizedPMF_apply_toReal, ← partitionSum_def,
    partitionSum_evalTensor_eq_bondContract]

/-- Empirical negative log-likelihood of a positive `CompleteBinaryHT` on samples `y` equals the
expected negative log-likelihood of `empiricalPMF` relative to `nhtInducedPMF`. -/
theorem empiricalNLL_evalTensor_eq_expectedNLL {N : ℕ} (G : CompleteBinaryHT L n rank ℝ)
    (hn : 0 < n) (hr : ∀ e, 0 < rank e) (hG : ∀ q p β, 0 < G.core q p β) (hN : 0 < N)
    (y : Fin N → (Fin (2 ^ L) → Fin n)) :
    empiricalNLL G.evalTensor y = expectedNLL (empiricalPMF hN y) (nhtInducedPMF G hn hr hG) :=
  empiricalNLL_eq_expectedNLL hN y (fun i ↦ (CompleteBinaryHT.evalTensor_pos hG hr i).le)
    (partitionSum_evalTensor_pos hn hr hG)

/-- Gibbs' inequality for `nhtInducedPMF`: expected negative log-likelihood is bounded below by the
Shannon entropy of `P`. -/
theorem pmfShannonEntropyReal_le_expectedNLL_nhtInducedPMF (P : PMF (Fin (2 ^ L) → Fin n))
    (G : CompleteBinaryHT L n rank ℝ) (hn : 0 < n) (hr : ∀ e, 0 < rank e)
    (hG : ∀ q p β, 0 < G.core q p β) :
    InformationTheory.pmfShannonEntropyReal P ≤ expectedNLL P (nhtInducedPMF G hn hr hG) := by
  have : Nonempty (Fin (2 ^ L) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  exact pmfShannonEntropyReal_le_expectedNLL_normalizedPMF P
    (fun i ↦ CompleteBinaryHT.evalTensor_pos hG hr i)

/-- Equality characterization in Gibbs' inequality for `nhtInducedPMF`. -/
theorem expectedNLL_nhtInducedPMF_eq_iff (P : PMF (Fin (2 ^ L) → Fin n))
    (G : CompleteBinaryHT L n rank ℝ) (hn : 0 < n) (hr : ∀ e, 0 < rank e)
    (hG : ∀ q p β, 0 < G.core q p β) :
    expectedNLL P (nhtInducedPMF G hn hr hG) = InformationTheory.pmfShannonEntropyReal P ↔
      P = nhtInducedPMF G hn hr hG := by
  have : Nonempty (Fin (2 ^ L) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  exact expectedNLL_normalizedPMF_eq_iff P (fun i ↦ CompleteBinaryHT.evalTensor_pos hG hr i)
end PartitionAndNLL

end Papers.arxiv_2606_23949
end
