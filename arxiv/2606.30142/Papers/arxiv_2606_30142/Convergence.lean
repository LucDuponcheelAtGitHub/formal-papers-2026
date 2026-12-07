module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Duong Khanh Ly, "Minimizing
   cumulative infections in SIS epidemic models over networks via an edge deletion algorithm",
   arXiv:2606.30142 (v1), https://arxiv.org/abs/2606.30142. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2606_30142.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization, Irreducibility, and Asymptotic Stability of D-SIS Networks

Formalizes the linearization bounds of Section 2.1, the degree-bounded parameter check of
Section 4.1, and the convergence analysis (Section 2.2, **Theorem 1**) of
Hoang Phi Dung and Duong Khanh Ly, *"Minimizing cumulative infections in SIS epidemic models over
networks via an edge deletion algorithm"* (`arXiv:2606.30142v2`):

1. **Mean-field linearization and matrix form (Section 2.1)**:
   - Weierstrass product bound $1 - \prod_j (1 - a_j) \le \sum_j a_j$
     (`one_sub_prod_one_sub_le_sum`), mean-field domination (`meanFieldSISStep_le_dsisStep`), and
     the matrix form $\mathbf{x}(t+1) = (\mathbf{I} - h \mathbf{D})\mathbf{x}(t) +
     h(\mathbf{I} - \mathbf{X}(t))\mathbf{B}\mathbf{x}(t)$ (`dsisStep_eq_matrix`, Equation (5)).
2. **Degree-bounded parameter regime (Section 4.1)**:
   - Verification of `IsAdmissibleDSIS` under bounded maximum degree
     (`isAdmissibleDSIS_of_maxDegree_le`).
3. **Transition matrix properties and Theorem 1 (`\label{convergence}`, Section 2.2)**:
   - Entrywise nonnegativity and antitonicity of $\mathbf{M}$ and $\mathbf{M}_{-P}$
     (`transitionMatrix_nonneg`, `deletedTransitionMatrix_nonneg`, `deletedTransitionMatrix_anti`),
     preservation of Assumption 3 (`\label{assp3}`, `transitionMatrix_isIrreducible`), and
     linearization inequalities (7)–(8) (`\label{ineq1.5}`,
     `dsisStep_le_transitionMatrix_mulVec`, `dsisTrajectory_succ_le_transitionMatrix_mulVec`,
     `dsisTrajectory_le_pow_transitionMatrix_mulVec`,
     `deletedTrajectory_le_pow_deletedTransitionMatrix_mulVec`).
   - **Theorem 1**: under `IsAdmissibleDSIS` and $\rho(\mathbf{M}) < 1$
     (generalizing the paper by not requiring irreducibility of $\mathbf{B}$), the disease-free
     equilibrium $\hat{\mathbf{x}} = \mathbf{0}$ is globally exponentially stable and Lyapunov
     asymptotically stable on $[0, 1]^V$ (`exists_uniform_exponential_decay_dsisTrajectory`,
     `isAsymptoticallyStable_zero`, `dsisTrajectory_tendsto_zero`,
     `l1Norm_dsisTrajectory_tendsto_zero`).

## Main declarations

* `Papers.arxiv_2606_30142.one_sub_prod_one_sub_le_sum`,
  `Papers.arxiv_2606_30142.meanFieldSISStep_le_dsisStep`,
  `Papers.arxiv_2606_30142.dsisStep_eq_matrix`,
  `Papers.arxiv_2606_30142.isAdmissibleDSIS_of_maxDegree_le`
* `Papers.arxiv_2606_30142.transitionMatrix_nonneg`,
  `Papers.arxiv_2606_30142.deletedTransitionMatrix_nonneg`,
  `Papers.arxiv_2606_30142.deletedTransitionMatrix_anti`,
  `Papers.arxiv_2606_30142.transitionMatrix_isIrreducible`
* `Papers.arxiv_2606_30142.dsisStep_le_transitionMatrix_mulVec`,
  `Papers.arxiv_2606_30142.dsisTrajectory_succ_le_transitionMatrix_mulVec`,
  `Papers.arxiv_2606_30142.dsisTrajectory_le_pow_transitionMatrix_mulVec`,
  `Papers.arxiv_2606_30142.deletedTrajectory_le_pow_deletedTransitionMatrix_mulVec`
* `Papers.arxiv_2606_30142.exists_uniform_exponential_decay_dsisTrajectory`,
  `Papers.arxiv_2606_30142.isAsymptoticallyStable_zero`,
  `Papers.arxiv_2606_30142.dsisTrajectory_tendsto_zero`,
  `Papers.arxiv_2606_30142.l1Norm_dsisTrajectory_tendsto_zero`

## Source correspondence

* `ICMEET2026_Eng.tex`:
  - Section 2.1: line 120 (product approximation), Equation (5) (`\label{D-SIS}`, line 132).
  - Section 2.2: Assumption 3 (`\label{assp3}`, lines 158–160), Inequalities (7)–(8)
    (`\label{ineq1.5}`, lines 164–168), Theorem 1 (`\label{convergence}`,
    lines 171–173 and Appendix lines 302–304).
  - Section 4.1: Haslemere degree-bounded parameters (lines 252–255).
-/

public section

namespace Papers.arxiv_2606_30142

open Filter
open scoped Matrix BigOperators Topology

/-! ### 1. Mean-Field Linearization, Matrix Form, and Degree-Bounded Parameters -/

section LinearizationAndParameters

variable {V : Type*} [Fintype V]

/-- **Weierstrass product linearizing inequality** (Section 2.1, line 120): for any family
$a_j \in [0, 1]$,
$$1 - \prod_{j \in s} (1 - a_j) \le \sum_{j \in s} a_j.$$ -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1) :
    1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j ∧
      0 ≤ ∏ j ∈ s, (1 - a j) ∧ ∏ j ∈ s, (1 - a j) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hk ih =>
    have ha0' : ∀ j ∈ s', 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha1' : ∀ j ∈ s', a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
    obtain ⟨hle, hprod_nn, hprod_le⟩ := ih ha0' ha1'
    have hak0 : 0 ≤ a k := ha0 k (Finset.mem_insert_self k s')
    have hak1 : a k ≤ 1 := ha1 k (Finset.mem_insert_self k s')
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨?_, mul_nonneg (sub_nonneg.mpr hak1) hprod_nn,
      (mul_le_of_le_one_right (sub_nonneg.mpr hak1) hprod_le).trans (sub_le_self 1 hak0)⟩
    have h1 : (1 - a k) * ∏ j ∈ s', (1 - a j) =
        ∏ j ∈ s', (1 - a j) - a k * ∏ j ∈ s', (1 - a j) := by ring
    have h2 : a k * ∏ j ∈ s', (1 - a j) ≤ a k :=
      mul_le_of_le_one_right hak0 hprod_le
    linarith

/-- The mean-field SIS step is bounded above by the linearized D-SIS step whenever
$h \ge 0$, $x_i \in [0, 1]$, and $B_{ij} x_j \in [0, 1]$. -/
theorem meanFieldSISStep_le_dsisStep {h : ℝ} (hh : 0 ≤ h) (D : V → ℝ) (B : Matrix V V ℝ)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBx1 : ∀ i j, B i j * x j ≤ 1) (i : V) :
    meanFieldSISStep h D B x i ≤ dsisStep h D B x i := by
  rw [meanFieldSISStep_def, dsisStep_apply]
  have hprod := (one_sub_prod_one_sub_le_sum Finset.univ
    (fun j _ ↦ mul_nonneg (hB0 i j) (hx0 j)) (fun j _ ↦ hBx1 i j)).1
  have hcoeff : 0 ≤ h * (1 - x i) := mul_nonneg hh (sub_nonneg.mpr (hx1 i))
  linarith [mul_le_mul_of_nonneg_left hprod hcoeff]

/-- **Matrix form of the D-SIS model** (Equation (5), line 132):
$$\mathbf{x}(t+1) = (\mathbf{I} - h \mathbf{D})\mathbf{x}(t)
  + h(\mathbf{I} - \mathbf{X}(t))\mathbf{B}\mathbf{x}(t),$$
where $\mathbf{D} = \mathrm{diag}(D_i)$ and $\mathbf{X}(t) = \mathrm{diag}(x_i(t))$. -/
theorem dsisStep_eq_matrix [DecidableEq V] (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x : V → ℝ) :
    dsisStep h D B x =
      (1 - h • Matrix.diagonal D) *ᵥ x + h • (((1 - Matrix.diagonal x) * B) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec]
  ext i
  simp only [dsisStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct]
  ring

/-- **Degree-bounded sufficient condition for `IsAdmissibleDSIS`** (Section 4.1, lines 252–255):
if $G$ has maximum degree at most $d_{\max}$, $h \in (0, 1]$, $0 \le D_i \le D_{\max}$ with
$h D_{\max} < 1$, and $0 \le B_{ij} \le B_{\max}$ on edges of $G$ ($0$ off edges) with
$h d_{\max} B_{\max} < 1$, then `IsAdmissibleDSIS G h D B` holds. This covers the Haslemere
network regime ($h = 0.9$, $d_{\max} \le 15$, $D_i \in [0.3, 0.58]$, $B_{ij} \in [0.04, 0.049]$).
-/
theorem isAdmissibleDSIS_of_maxDegree_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {h Dmax Bmax : ℝ} {dmax : ℕ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hdeg : ∀ i, G.degree i ≤ dmax)
    (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBmax : ∀ i j, B i j ≤ Bmax)
    (hD0 : ∀ i, 0 ≤ D i) (hDmax : ∀ i, D i ≤ Dmax)
    (hhD : h * Dmax < 1) (hhB : h * (dmax : ℝ) * Bmax < 1) :
    IsAdmissibleDSIS G h D B := by
  refine ⟨hh0, hh1, hsupp, hB0, hD0,
    fun i ↦ (mul_le_mul_of_nonneg_left (hDmax i) hh0.le).trans_lt hhD, fun i ↦ ?_⟩
  have hBmax_nn : 0 ≤ Bmax := (hB0 i i).trans (hBmax i i)
  have hsum_adj : ∑ j ∈ Finset.univ.erase i, B i j = ∑ j ∈ G.neighborFinset i, B i j := by
    refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
    · rw [SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hj).symm, Finset.mem_univ j⟩
    · rw [SimpleGraph.mem_neighborFinset] at hnot
      exact hsupp i j hnot
  have hsum_le : ∑ j ∈ G.neighborFinset i, B i j ≤ (dmax : ℝ) * Bmax := by
    calc
      ∑ j ∈ G.neighborFinset i, B i j ≤ ∑ _j ∈ G.neighborFinset i, Bmax :=
        Finset.sum_le_sum fun j _ ↦ hBmax i j
      _ = (G.degree i : ℝ) * Bmax := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ (dmax : ℝ) * Bmax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i) hBmax_nn
  rw [hsum_adj]
  calc
    h * ∑ j ∈ G.neighborFinset i, B i j ≤ h * ((dmax : ℝ) * Bmax) :=
      mul_le_mul_of_nonneg_left hsum_le hh0.le
    _ = h * (dmax : ℝ) * Bmax := by ring
    _ < 1 := hhB

end LinearizationAndParameters

/-! ### 2. Transition Matrix Properties and Theorem 1 (Asymptotic Stability) -/

section ConvergenceAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `IsAdmissibleDSIS`, the transition matrix $\mathbf{M}$ is entrywise nonnegative. -/
theorem transitionMatrix_nonneg {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (i j : V) :
    0 ≤ transitionMatrix h D B i j := by
  rw [transitionMatrix_apply]
  refine add_nonneg ?_ (mul_nonneg hassp.h_pos.le (hassp.B_nonneg i j))
  split_ifs
  · exact sub_nonneg.mpr (hassp.hD_lt_one i).le
  · exact le_rfl

/-- Under `IsAdmissibleDSIS`, the edge-deleted transition matrix $\mathbf{M}_{-P}$ is entrywise
nonnegative. -/
theorem deletedTransitionMatrix_nonneg {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V)) (i j : V) :
    0 ≤ deletedTransitionMatrix h D B P i j := by
  rw [deletedTransitionMatrix_eq_transitionMatrix]
  exact transitionMatrix_nonneg (hassp.deleteEdges P).2 i j

/-- For $P_1 \subseteq P_2$, $\mathbf{M}_{-P_2} \le \mathbf{M}_{-P_1}$ entrywise. -/
theorem deletedTransitionMatrix_anti {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {P₁ P₂ : Finset (Sym2 V)}
    (hP : P₁ ⊆ P₂) (i j : V) :
    deletedTransitionMatrix h D B P₂ i j ≤ deletedTransitionMatrix h D B P₁ i j := by
  simp only [deletedTransitionMatrix_eq_transitionMatrix, transitionMatrix_apply]
  have hle := mul_le_mul_of_nonneg_left (deleteEdgesB_anti hassp.B_nonneg hP i j) hassp.h_pos.le
  linarith

/-- Under Assumption 3 (`B.IsIrreducible`) and `IsAdmissibleDSIS`, the state transition matrix
$\mathbf{M} = \mathbf{I} - h \mathbf{D} + h \mathbf{B}$ is also irreducible. -/
theorem transitionMatrix_isIrreducible {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (hirr : B.IsIrreducible) :
    (transitionMatrix h D B).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrix_nonneg hassp)]
  have hle : ∀ p q : V, (h • B) p q ≤ transitionMatrix h D B p q := fun p q ↦ by
    rw [transitionMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiag : 0 ≤ if p = q then 1 - h * D p else 0 := by
      split_ifs
      · exact sub_nonneg.mpr (hassp.hD_lt_one p).le
      · exact le_rfl
    linarith
  have hpow_le : ∀ (m : ℕ) (p q : V),
      ((h • B) ^ m) p q ≤ ((transitionMatrix h D B) ^ m) p q := by
    intro m
    induction m with
    | zero => intro p q; simp
    | succ m ih =>
      intro p q
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun r _ ↦ mul_le_mul (ih p r) (hle r q) ?_
        (Matrix.pow_apply_nonneg (transitionMatrix_nonneg hassp) m p r)
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hassp.h_pos.le (hassp.B_nonneg r q)
  intro i j
  obtain ⟨m, hm, hab⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hassp.B_nonneg).mp hirr i j
  refine ⟨m, hm, lt_of_lt_of_le ?_ (hpow_le m i j)⟩
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos hassp.h_pos m) hab

/-- **Inequalities (7) and (8) (`\label{ineq1.5}`, Section 2.2, lines 164–168)**:
for any vector $\mathbf{x} \in [0, 1]^V$,
$$\mathrm{dsisStep}(h, D, B, \mathbf{x}) \le (\mathbf{I} - h \mathbf{D} + h \mathbf{B})\mathbf{x}
  = \mathbf{M}\mathbf{x}.$$ -/
theorem dsisStep_le_transitionMatrix_mulVec {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {x : V → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    dsisStep h D B x i ≤ (transitionMatrix h D B *ᵥ x) i := by
  rw [dsisStep_apply, transitionMatrix_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  have hsum_nn : 0 ≤ ∑ j : V, B i j * x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hassp.B_nonneg i j) (hx j).1
  have hle : (1 - x i) * ∑ j : V, B i j * x j ≤ ∑ j : V, B i j * x j :=
    mul_le_of_le_one_left hsum_nn (sub_le_self 1 (hx i).1)
  have hmul : h * ((1 - x i) * ∑ j : V, B i j * x j) ≤ h * ∑ j : V, B i j * x j :=
    mul_le_mul_of_nonneg_left hle hassp.h_pos.le
  linarith

/-- **Trajectory step comparison (`\label{ineq1}`, line 168)**:
$\mathbf{x}(t+1) \le \mathbf{M}\mathbf{x}(t)$ entrywise for every $t \in \mathbb{N}$. -/
theorem dsisTrajectory_succ_le_transitionMatrix_mulVec {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    dsisTrajectory h D B x₀ (t + 1) i ≤
      (transitionMatrix h D B *ᵥ dsisTrajectory h D B x₀ t) i := by
  rw [dsisTrajectory_succ]
  exact dsisStep_le_transitionMatrix_mulVec hassp (dsisTrajectory_mem_Icc hassp hx₀ t) i

/-- **Iterated trajectory comparison (Appendix line 310)**:
$0 \le \mathbf{x}(t) \le \mathbf{M}^t \mathbf{x}(0)$ entrywise for every $t \in \mathbb{N}$. -/
theorem dsisTrajectory_le_pow_transitionMatrix_mulVec {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    dsisTrajectory h D B x₀ t i ≤ ((transitionMatrix h D B ^ t) *ᵥ x₀) i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have hstep := dsisTrajectory_succ_le_transitionMatrix_mulVec hassp hx₀ t i
    have hmono : (transitionMatrix h D B *ᵥ dsisTrajectory h D B x₀ t) i ≤
        (transitionMatrix h D B *ᵥ ((transitionMatrix h D B ^ t) *ᵥ x₀)) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (ih j) (transitionMatrix_nonneg hassp i j)
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hstep.trans hmono

/-- Edge-deleted trajectory comparison (Section 3, line 179 and Appendix lines 310–314):
$\mathbf{x}_P(t) \le (\mathbf{M}_{-P})^t \mathbf{x}(0)$ entrywise. -/
theorem deletedTrajectory_le_pow_deletedTransitionMatrix_mulVec {G : SimpleGraph V} {h : ℝ}
    {D : V → ℝ} {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (P : Finset (Sym2 V)) {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    deletedTrajectory h D B P x₀ t i ≤
      ((deletedTransitionMatrix h D B P ^ t) *ᵥ x₀) i := by
  rw [deletedTrajectory_def, deletedTransitionMatrix_eq_transitionMatrix]
  exact dsisTrajectory_le_pow_transitionMatrix_mulVec (hassp.deleteEdges P).2 hx₀ t i

/-- **Uniform global exponential decay (Theorem 1)**:
under `IsAdmissibleDSIS` and $\rho(\mathbf{M}) < 1$ (without needing irreducibility of
$\mathbf{B}$), there exist uniform constants $C > 0$ and $\rho \in (0, 1)$ independent of the
initial condition such that every trajectory starting in $[0, 1]^V$ satisfies
$$\|\mathbf{x}(t)\|_1 \le C \rho^t \|\mathbf{x}(0)\|_1 \qquad (\forall t \in \mathbb{N}).$$ -/
theorem exists_uniform_exponential_decay_dsisTrajectory {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ : V → ℝ),
      (∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) → ∀ t : ℕ,
        l1Norm (dsisTrajectory h D B x₀ t) ≤ C * ρ ^ t * l1Norm x₀ := by
  obtain ⟨C, hC, ρ, hρ_mem, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hcard_pos : (0 : ℝ) < Fintype.card V + 1 := by positivity
  refine ⟨(Fintype.card V + 1 : ℝ) * C, mul_pos hcard_pos hC, ρ, hρ_mem, fun x₀ hx₀ t ↦ ?_⟩
  rw [l1Norm_of_nonneg (fun i ↦ (dsisTrajectory_mem_Icc hassp hx₀ t i).1),
    l1Norm_of_nonneg (fun j ↦ (hx₀ j).1)]
  calc
    ∑ i : V, dsisTrajectory h D B x₀ t i
        ≤ ∑ i : V, ((transitionMatrix h D B ^ t) *ᵥ x₀) i :=
      Finset.sum_le_sum fun i _ ↦
        dsisTrajectory_le_pow_transitionMatrix_mulVec hassp hx₀ t i
    _ = ∑ i : V, ∑ j : V, (transitionMatrix h D B ^ t) i j * x₀ j := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : V, ∑ j : V, (C * ρ ^ t) * x₀ j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbound t i j)) (hx₀ j).1
    _ = (Fintype.card V : ℝ) * (C * ρ ^ t) * ∑ j : V, x₀ j := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ ((Fintype.card V + 1 : ℝ) * C) * ρ ^ t * ∑ j : V, x₀ j := by
      have hsum_nn : 0 ≤ ∑ j : V, x₀ j := Finset.sum_nonneg fun j _ ↦ (hx₀ j).1
      have hρt_nn : 0 ≤ C * ρ ^ t * ∑ j : V, x₀ j :=
        mul_nonneg (mul_nonneg hC.le (pow_nonneg hρ_mem.1.le t)) hsum_nn
      nlinarith

/-- **Pointwise convergence of Theorem 1**:
under `IsAdmissibleDSIS` and $\rho(\mathbf{M}) < 1$, $\hat{\mathbf{x}} = \mathbf{0}$ is a fixed
point and $\lim_{t \to \infty} \mathbf{x}(t) = \mathbf{0}$ for every $\mathbf{x}(0) \in [0, 1]^V$.
(Generalizes Theorem 1 of the source paper by not requiring Assumption 3 irreducibility.) -/
theorem dsisTrajectory_tendsto_zero {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    dsisStep h D B 0 = 0 ∧
      Tendsto (dsisTrajectory h D B x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, hρ_mem, hexp⟩ := exists_uniform_exponential_decay_dsisTrajectory hassp hρ
  refine ⟨dsisStep_zero h D B, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hpow_zero : Tendsto (fun t : ℕ ↦ (C * l1Norm x₀) * ρ ^ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul (C * l1Norm x₀)
  refine squeeze_zero (fun t ↦ (dsisTrajectory_mem_Icc hassp hx₀ t i).1) (fun t ↦ ?_) hpow_zero
  have hle_norm : dsisTrajectory h D B x₀ t i ≤ l1Norm (dsisTrajectory h D B x₀ t) := by
    rw [l1Norm_of_nonneg (fun j ↦ (dsisTrajectory_mem_Icc hassp hx₀ t j).1)]
    exact Finset.single_le_sum (fun j _ ↦ (dsisTrajectory_mem_Icc hassp hx₀ t j).1)
      (Finset.mem_univ i)
  linarith [hexp x₀ hx₀ t]

/-- **Theorem 1 (`\label{convergence}`, Section 2.2, lines 171–173 & Appendix lines 302–304)**:
Under `IsAdmissibleDSIS` (Assumptions 1–2) and $\rho(\mathbf{M}) < 1$ (holding whether or not
Assumption 3 irreducibility holds), the disease-free state $\hat{\mathbf{x}} = \mathbf{0}$ is
globally asymptotically stable on $[0, 1]^V$:
1. $\hat{\mathbf{x}} = \mathbf{0}$ is an equilibrium (`dsisStep h D B 0 = 0`),
2. Lyapunov stability: for every $\varepsilon > 0$ there exists $\delta > 0$ such that
   $\|\mathbf{x}(0)\|_1 < \delta \implies \forall t, \|\mathbf{x}(t)\|_1 < \varepsilon$,
3. Global attractivity on $[0, 1]^V$: $\lim_{t \to \infty} \mathbf{x}(t) = \mathbf{0}$. -/
theorem isAsymptoticallyStable_zero {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) :
    dsisStep h D B 0 = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ (x₀ : V → ℝ), (∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) →
        l1Norm x₀ < δ → ∀ t : ℕ, l1Norm (dsisTrajectory h D B x₀ t) < ε) ∧
      (∀ (x₀ : V → ℝ), (∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto (dsisTrajectory h D B x₀) atTop (𝓝 0)) := by
  obtain ⟨C, hC, ρ, hρ_mem, hexp⟩ := exists_uniform_exponential_decay_dsisTrajectory hassp hρ
  refine ⟨dsisStep_zero h D B, fun ε hε ↦ ⟨ε / C, div_pos hε hC, fun x₀ hx₀ hlt t ↦ ?_⟩,
    fun x₀ hx₀ ↦ (dsisTrajectory_tendsto_zero hassp hρ hx₀).2⟩
  have hρ_le : ρ ^ t ≤ 1 := pow_le_one₀ hρ_mem.1.le hρ_mem.2.le
  calc
    l1Norm (dsisTrajectory h D B x₀ t) ≤ C * ρ ^ t * l1Norm x₀ := hexp x₀ hx₀ t
    _ ≤ C * 1 * l1Norm x₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le hC.le) (l1Norm_nonneg x₀)
    _ = C * l1Norm x₀ := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Direct statement of $\lim_{t \to \infty} \|\mathbf{x}(t)\|_1 = 0$ from Theorem 1. -/
theorem l1Norm_dsisTrajectory_tendsto_zero {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ ↦ l1Norm (dsisTrajectory h D B x₀ t)) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, hρ_mem, hexp⟩ := exists_uniform_exponential_decay_dsisTrajectory hassp hρ
  have hpow_zero : Tendsto (fun t : ℕ ↦ (C * l1Norm x₀) * ρ ^ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul (C * l1Norm x₀)
  refine squeeze_zero (fun t ↦ l1Norm_nonneg _) (fun t ↦ ?_) hpow_zero
  linarith [hexp x₀ hx₀ t]

end ConvergenceAnalysis

end Papers.arxiv_2606_30142
