module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Aneesh Raghavan, Michael T.
   Schaub, Karl H. Johansson, "Approximate Simulation-Based Verification of Compatibility of the
   Friedkin-Johnsen Model with Binary Observations", arXiv:2604.05196 (v3),
   https://arxiv.org/abs/2604.05196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Preliminaries: The Friedkin–Johnsen Model, Transition Systems, and Approximate Simulation

This module formalizes the notation and preliminary definitions of Yu Xing, Aneesh Raghavan,
Michael T. Schaub, and Karl H. Johansson, *Approximate Simulation-Based Verification of
Compatibility of the Friedkin–Johnsen Model with Binary Observations* (arXiv:2604.05196v3), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_05196.UnitInterval`, `Papers.arxiv_2604_05196.UnitCube`,
  `Papers.arxiv_2604_05196.UnitCube2`: the unit interval $\mathcal{I} = [0, 1]$ and unit cubes
  $\mathcal{I}^n \subseteq \mathbb{R}^n$ and $\mathcal{I}^{2n} \subseteq \mathbb{R}^{2n}$.
* `Papers.arxiv_2604_05196.stackVec`, `Papers.arxiv_2604_05196.dupVec`,
  `Papers.arxiv_2604_05196.dupSet`, `Papers.arxiv_2604_05196.fstHalf`,
  `Papers.arxiv_2604_05196.sndHalf`: vertical vector stacking $[x^\top\ z^\top]^\top$, vector
  duplication $\mathrm{dup}(x) = [x^\top\ x^\top]^\top \in \mathbb{R}^{2n}$, set duplication
  $\mathrm{dup}(\mathcal{X})$, and first/second $n$-component projections $\check{x}_{1:n}$ and
  $\check{x}_{n+1:2n}$.
* `Papers.arxiv_2604_05196.StochasticMatrices`: the set $\mathcal{S}_n$ of $n \times n$
  row-stochastic matrices.
* `Papers.arxiv_2604_05196.fjStep`, `Papers.arxiv_2604_05196.fjTrajectory`: the
  Friedkin–Johnsen (FJ) opinion update $x(t+1) = (I - \Lambda) W x(t) + \Lambda x(0)$ and its
  opinion trajectory $t \mapsto x(t)$.
* `Papers.arxiv_2604_05196.fjBlockMatrix`, `Papers.arxiv_2604_05196.fjBlockStep`,
  `Papers.arxiv_2604_05196.fjStatePath`: the $2n$-dimensional lifted block matrix and state
  evolution $\check{x}(t+1) = \begin{bmatrix} (I - \Lambda) W & \Lambda \\ 0 & I \end{bmatrix}
  \check{x}(t)$.
* `Papers.arxiv_2604_05196.BinaryOutputs`, `Papers.arxiv_2604_05196.quantize`: the binary
  output space $\{0, 1\}^n$ and threshold quantization operator $\mathcal{Q}_\gamma$.
* `Papers.arxiv_2604_05196.StateTransition`, `Papers.arxiv_2604_05196.IsPath`,
  `Papers.arxiv_2604_05196.fjTransition`: transition systems
  $\mathcal{T} = (\mathcal{X}, X_0, \theta, \to, Y, H)$, execution paths, and the concrete FJ
  transition system $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$ together with its unique path
  theorem (`existsUnique_isPath_fjTransition`).
* `Papers.arxiv_2604_05196.normHammingDist`, `Papers.arxiv_2604_05196.IsApproxSimRel`,
  `Papers.arxiv_2604_05196.ApproxSimulates`: the normalized Hamming distance
  $\|x - y\|_{\mathrm{H}} = \frac{1}{n} \sum_{i=1}^n |x_i - y_i|$ and the $\delta$-approximate
  simulation relation $\mathcal{T}_a \preceq_\delta \mathcal{T}_b$.
* `Papers.arxiv_2604_05196.STLFormula`, `Papers.arxiv_2604_05196.stlSat`,
  `Papers.arxiv_2604_05196.obsFormula`, `Papers.arxiv_2604_05196.trajSatObs`,
  `Papers.arxiv_2604_05196.sysSatObs`: Signal Temporal Logic (STL) syntax (including bounded Until
  $\varphi_1 \mathbf{U}_{[a, b]} \varphi_2$) and semantics and the binary observation compatibility
  specification $\mathcal{T}(\check{x}, \theta) \models \Phi^\kappa$.

## Source correspondence

* Section I, Notation (`root.tex`, lines 135–152): `UnitInterval`, `UnitCube`, `UnitCube2`,
  `stackVec`, `dupVec`, `dupSet`, `fstHalf`, `sndHalf`, `StochasticMatrices`.
* Section II-A, The Friedkin–Johnsen Model (`root.tex`, lines 159–196, Equations (1)–(3)):
  `fjStep`, `fjTrajectory`, `fjBlockMatrix`, `fjBlockStep`, `fjStatePath`, `BinaryOutputs`,
  `quantize`.
* Section II-B, Transition Systems (`root.tex`, lines 197–228, Definition 1):
  `StateTransition`, `IsPath`, `FJParams`, `FJParamSet`, `fjOutputMap`, `fjRel`,
  `fjVisitedStates`, `fjTransition`, `isPath_fjTransition_iff`,
  `existsUnique_isPath_fjTransition`.
* Section II-C, Approximate Simulation (`root.tex`, lines 230–252, Definition 2 and Remark 1):
  `normHammingDist`, `IsApproxSimRel`, `ApproxSimulates`, `approxSimulates_fjTransition_bound`,
  `exists_same_quantize_norm_sub_eq`, `exists_close_states_normHammingDist_eq_one`.
* Section II-D, Specification and Problem Statement (`root.tex`, lines 254–291):
  `STLFormula`, `stlSat`, `obsPredFun`, `obsFormula`, `trajSatObs`, `fjOutputSeq`, `sysSatObs`.

## Formalization Notes

* In Section II-D (`root.tex`, lines 275–276), the displayed satisfaction clause for the bounded
  Until operator $\varphi_1 \mathbf{U}_{[a, b]} \varphi_2$ contains a typographical omission of
  the primed time arguments on the right-hand side (writing $(\mathbf{y}, t) \models \varphi_2$
  and $(\mathbf{y}, t) \models \varphi_1$ instead of $(\mathbf{y}, t') \models \varphi_2$ and
  $(\mathbf{y}, t'') \models \varphi_1$, contrasting with standard discrete-time STL semantics;
  Raman et al., 2015). `stlSat` formalizes the standard intended semantics with $t'$ and $t''$
  over discrete time intervals $[t + a, t + b]$ and $[t, t']$.
-/

public section

namespace Papers.arxiv_2604_05196

open Finset
open scoped Matrix

/-! ### Section I: Notation -/

/-- The unit interval $\mathcal{I} = [0, 1] \subseteq \mathbb{R}$. -/
@[expose] def UnitInterval : Set ℝ := Set.Icc (0 : ℝ) 1

theorem unitInterval_def : UnitInterval = Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_unitInterval_iff {r : ℝ} : r ∈ UnitInterval ↔ 0 ≤ r ∧ r ≤ 1 := Iff.rfl

/-- The $n$-dimensional unit cube $\mathcal{I}^n = [0, 1]^n \subseteq \mathbb{R}^n$, equipped with
the Euclidean $L^2$ norm. -/
@[expose] def UnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    UnitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ UnitCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The $2n$-dimensional unit cube $\mathcal{I}^{2n} = [0, 1]^{2n} \subseteq \mathbb{R}^{2n}$
indexed by $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n$. -/
@[expose] def UnitCube2 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  {xchk | ∀ i : Fin n ⊕ Fin n, xchk i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube2_def (n : ℕ) :
    UnitCube2 n =
      {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n) |
        ∀ i : Fin n ⊕ Fin n, xchk i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube2_iff {n : ℕ} {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    xchk ∈ UnitCube2 n ↔ ∀ i : Fin n ⊕ Fin n, 0 ≤ xchk i ∧ xchk i ≤ 1 := Iff.rfl

/-- Any vector $x \in \mathcal{I}^n$ has Euclidean norm bounded by $\sqrt{n}$. -/
theorem norm_le_sqrt_of_mem_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ UnitCube n) : ‖x‖ ≤ Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hx i
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hi.1, hi.2]
    _ = (n : ℝ) := by simp

/-- Vertical stacking $[x^\top\ z^\top]^\top \in \mathbb{R}^{2n}$ of two $n$-dimensional Euclidean
vectors $x, z \in \mathbb{R}^n$. -/
@[expose] def stackVec {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim x.ofLp z.ofLp)

@[simp]
theorem stackVec_inl {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stackVec x z (Sum.inl i) = x i := rfl

@[simp]
theorem stackVec_inr {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stackVec x z (Sum.inr i) = z i := rfl

/-- Vector duplication $\mathrm{dup}(x) = [x^\top\ x^\top]^\top \in \mathbb{R}^{2n}$ obtained by
vertically stacking $x \in \mathbb{R}^n$ twice. -/
@[expose] def dupVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  stackVec x x

theorem dupVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    dupVec x = stackVec x x := rfl

@[simp]
theorem dupVec_inl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dupVec x (Sum.inl i) = x i := rfl

@[simp]
theorem dupVec_inr {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dupVec x (Sum.inr i) = x i := rfl

/-- Set duplication $\mathrm{dup}(\mathcal{X}) = \{\mathrm{dup}(x) : x \in \mathcal{X}\} \subseteq
\mathbb{R}^{2n}$ of a set $\mathcal{X} \subseteq \mathbb{R}^n$. -/
@[expose] def dupSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  dupVec '' X

theorem dupSet_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    dupSet X = dupVec '' X := rfl

@[simp, grind =]
theorem mem_dupSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    xchk ∈ dupSet X ↔ ∃ x ∈ X, dupVec x = xchk := Iff.rfl

/-- Projection $\check{x}_{1:n} \in \mathbb{R}^n$ extracting the first $n$ entries of a
$2n$-dimensional vector $\check{x} \in \mathbb{R}^{2n}$. -/
@[expose] def fstHalf {n : ℕ} (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ xchk.ofLp (Sum.inl i))

/-- Projection $\check{x}_{n+1:2n} \in \mathbb{R}^n$ extracting the second $n$ entries of a
$2n$-dimensional vector $\check{x} \in \mathbb{R}^{2n}$. -/
@[expose] def sndHalf {n : ℕ} (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ xchk.ofLp (Sum.inr i))

@[simp]
theorem fstHalf_apply {n : ℕ} (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    fstHalf xchk i = xchk (Sum.inl i) := rfl

@[simp]
theorem sndHalf_apply {n : ℕ} (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    sndHalf xchk i = xchk (Sum.inr i) := rfl

@[simp]
theorem fstHalf_stackVec {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    fstHalf (stackVec x z) = x := by ext i; rfl

@[simp]
theorem sndHalf_stackVec {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    sndHalf (stackVec x z) = z := by ext i; rfl

@[simp]
theorem fstHalf_dupVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fstHalf (dupVec x) = x := by ext i; rfl

@[simp]
theorem sndHalf_dupVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sndHalf (dupVec x) = x := by ext i; rfl

@[simp]
theorem stackVec_fstHalf_sndHalf {n : ℕ} (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    stackVec (fstHalf xchk) (sndHalf xchk) = xchk := by ext (i | i) <;> rfl

theorem dupVec_injective {n : ℕ} :
    Function.Injective (dupVec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := by
  intro x y hxy
  simpa using congr_arg fstHalf hxy

theorem sndHalf_eq_fstHalf_of_mem_dupSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk ∈ dupSet X) :
    sndHalf xchk = fstHalf xchk := by rcases hxchk with ⟨x, _, rfl⟩; simp

theorem dupVec_fstHalf_of_mem_dupSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk ∈ dupSet X) :
    dupVec (fstHalf xchk) = xchk := by rcases hxchk with ⟨x, _, rfl⟩; simp

theorem fstHalf_mem_of_mem_dupSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk ∈ dupSet X) :
    fstHalf xchk ∈ X := by rcases hxchk with ⟨x, hx, rfl⟩; simpa using hx

theorem stackVec_mem_unitCube2_iff {n : ℕ} {x z : EuclideanSpace ℝ (Fin n)} :
    stackVec x z ∈ UnitCube2 n ↔ x ∈ UnitCube n ∧ z ∈ UnitCube n := by
  simp only [mem_unitCube2_iff, mem_unitCube_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr i)⟩, ?_⟩
  rintro ⟨hx, hz⟩ (i | i)
  · exact hx i
  · exact hz i

theorem dupVec_mem_unitCube2_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    dupVec x ∈ UnitCube2 n ↔ x ∈ UnitCube n := by
  rw [dupVec, stackVec_mem_unitCube2_iff, and_self]

/-- The set $\mathcal{S}_n$ of $n \times n$ real row-stochastic matrices. -/
@[expose] def StochasticMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (Matrix.rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))

theorem stochasticMatrices_def (n : ℕ) :
    StochasticMatrices n = (Matrix.rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := rfl

@[simp, grind =]
theorem mem_stochasticMatrices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ StochasticMatrices n ↔
      (∀ i j : Fin n, 0 ≤ A i j) ∧ (∀ i : Fin n, ∑ k : Fin n, A i k = 1) :=
  Matrix.mem_rowStochastic_iff_sum

/-! ### Section II-A: The Friedkin–Johnsen Model -/

/-- One-step opinion update of the $n$-agent Friedkin–Johnsen (FJ) model:
$x(t+1) = (I - \Lambda) W x(t) + \Lambda x(0)$, where $\Lambda = \mathrm{diag}(\lambda)$. -/
@[expose] noncomputable def fjStep {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (((1 - Matrix.diagonal lam) * W) *ᵥ x.ofLp) +
    WithLp.toLp 2 (Matrix.diagonal lam *ᵥ x0.ofLp)

theorem fjStep_def {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 x : EuclideanSpace ℝ (Fin n)) :
    fjStep lam W x0 x =
      WithLp.toLp 2 (((1 - Matrix.diagonal lam) * W) *ᵥ x.ofLp) +
        WithLp.toLp 2 (Matrix.diagonal lam *ᵥ x0.ofLp) := rfl

@[simp]
theorem fjStep_apply {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fjStep lam W x0 x i = (1 - lam i) * (W *ᵥ x.ofLp) i + lam i * x0 i := by
  change (((1 - Matrix.diagonal lam) * W) *ᵥ x.ofLp) i +
    (Matrix.diagonal lam *ᵥ x0.ofLp) i = _
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  ring

/-- The opinion trajectory $t \mapsto x(t) \in \mathbb{R}^n$ of the Friedkin–Johnsen model with
stubbornness vector $\lambda$, influence matrix $W$, and initial opinion vector $x(0) = x_0$. -/
@[expose] noncomputable def fjTrajectory {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | t + 1 => fjStep lam W x0 (fjTrajectory lam W x0 t)

@[simp]
theorem fjTrajectory_zero {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    fjTrajectory lam W x0 0 = x0 := rfl

@[simp]
theorem fjTrajectory_succ {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    fjTrajectory lam W x0 (t + 1) = fjStep lam W x0 (fjTrajectory lam W x0 t) := rfl

/-- Row-stochastic multiplication preserves $\mathcal{I}^n$ coordinatewise. -/
theorem mulVec_mem_Icc_of_mem_stochasticMatrices {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ StochasticMatrices n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ UnitCube n)
    (i : Fin n) : (W *ᵥ x.ofLp) i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mem_stochasticMatrices_iff.mp hW with ⟨hW_nonneg, hW_sum⟩
  simp only [Matrix.mulVec, dotProduct, Set.mem_Icc]
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nonneg i j) (hx j).1
  · calc ∑ j : Fin n, W i j * x j
        ≤ ∑ j : Fin n, W i j * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hx j).2 (hW_nonneg i j)
      _ = 1 := by simp [hW_sum i]

/-- The FJ update map leaves the unit cube $\mathcal{I}^n$ invariant when $\lambda \in
\mathcal{I}^n$ and $W \in \mathcal{S}_n$. -/
theorem fjStep_mem_unitCube {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {x0 x : EuclideanSpace ℝ (Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hx0 : x0 ∈ UnitCube n) (hx : x ∈ UnitCube n) :
    fjStep lam W x0 x ∈ UnitCube n := by
  intro i
  rw [fjStep_apply]
  have hWx := mulVec_mem_Icc_of_mem_stochasticMatrices hW hx i
  have hl := hlam i
  have hx0i := hx0 i
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) hWx.1) (mul_nonneg hl.1 hx0i.1)
  · calc (1 - lam i) * (W *ᵥ x.ofLp) i + lam i * x0 i
        ≤ (1 - lam i) * 1 + lam i * 1 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hWx.2 (sub_nonneg.mpr hl.2)
          · exact mul_le_mul_of_nonneg_left hx0i.2 hl.1
      _ = 1 := by ring

/-- The FJ trajectory remains in the unit cube $\mathcal{I}^n$ at all times $t \in \mathbb{N}$. -/
theorem fjTrajectory_mem_unitCube {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hx0 : x0 ∈ UnitCube n) (t : ℕ) :
    fjTrajectory lam W x0 t ∈ UnitCube n := by
  induction t with
  | zero => exact hx0
  | succ t ih => exact fjStep_mem_unitCube hlam hW hx0 ih

/-- At every time step $t \in \mathbb{N}$, the Euclidean norm of the FJ opinion vector is bounded
by $\sqrt{n}$. -/
theorem norm_fjTrajectory_le_sqrt {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hx0 : x0 ∈ UnitCube n) (t : ℕ) :
    ‖fjTrajectory lam W x0 t‖ ≤ Real.sqrt (n : ℝ) :=
  norm_le_sqrt_of_mem_unitCube (fjTrajectory_mem_unitCube hlam hW hx0 t)

/-- The $2n \times 2n$ block transition matrix
$\begin{bmatrix} (I - \Lambda) W & \Lambda \\ 0 & I \end{bmatrix}$ of the lifted FJ state space
representation. -/
@[expose] noncomputable def fjBlockMatrix {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((1 - Matrix.diagonal lam) * W) (Matrix.diagonal lam) 0 1

theorem fjBlockMatrix_def {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    fjBlockMatrix lam W =
      Matrix.fromBlocks ((1 - Matrix.diagonal lam) * W) (Matrix.diagonal lam) 0 1 := rfl

/-- One-step linear transition $\check{x}^+ = \begin{bmatrix} (I - \Lambda) W & \Lambda \\
0 & I \end{bmatrix} \check{x}$ on $\mathbb{R}^{2n}$. -/
@[expose] noncomputable def fjBlockStep {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (fjBlockMatrix lam W *ᵥ xchk.ofLp)

theorem fjBlockStep_def {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    fjBlockStep lam W xchk = WithLp.toLp 2 (fjBlockMatrix lam W *ᵥ xchk.ofLp) := rfl

/-- Applying the block update `fjBlockStep` to a stacked vector $[x^\top\ z^\top]^\top$ updates the
first $n$ entries via `fjStep lam W z x` while keeping the second $n$ entries fixed at $z$. -/
@[simp]
theorem fjBlockStep_stackVec {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    fjBlockStep lam W (stackVec x z) = stackVec (fjStep lam W z x) z := by
  ext (i | i)
  · change ((fjBlockMatrix lam W *ᵥ (stackVec x z).ofLp) (Sum.inl i)) = fjStep lam W z x i
    rw [fjBlockMatrix, Matrix.fromBlocks_mulVec]
    rfl
  · change ((fjBlockMatrix lam W *ᵥ (stackVec x z).ofLp) (Sum.inr i)) = z i
    rw [fjBlockMatrix, Matrix.fromBlocks_mulVec]
    simp

@[simp]
theorem fstHalf_fjBlockStep {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    fstHalf (fjBlockStep lam W xchk) = fjStep lam W (sndHalf xchk) (fstHalf xchk) := by
  conv_lhs => rw [← stackVec_fstHalf_sndHalf xchk]
  rw [fjBlockStep_stackVec, fstHalf_stackVec]

@[simp]
theorem sndHalf_fjBlockStep {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    sndHalf (fjBlockStep lam W xchk) = sndHalf xchk := by
  conv_lhs => rw [← stackVec_fstHalf_sndHalf xchk]
  rw [fjBlockStep_stackVec, sndHalf_stackVec]

/-- The $2n$-dimensional lifted state trajectory $t \mapsto \check{x}(t) \in \mathbb{R}^{2n}$ of
the FJ model starting from initial lifted state $\check{x}_{\mathrm{init}}$. -/
@[expose] noncomputable def fjStatePath {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin n)
  | 0 => xchk_init
  | t + 1 => fjBlockStep lam W (fjStatePath lam W xchk_init t)

@[simp]
theorem fjStatePath_zero {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    fjStatePath lam W xchk_init 0 = xchk_init := rfl

@[simp]
theorem fjStatePath_succ {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℕ) :
    fjStatePath lam W xchk_init (t + 1) = fjBlockStep lam W (fjStatePath lam W xchk_init t) := rfl

@[simp]
theorem sndHalf_fjStatePath {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℕ) :
    sndHalf (fjStatePath lam W xchk_init t) = sndHalf xchk_init := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

theorem fstHalf_fjStatePath_succ {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℕ) :
    fstHalf (fjStatePath lam W xchk_init (t + 1)) =
      fjStep lam W (sndHalf xchk_init) (fstHalf (fjStatePath lam W xchk_init t)) := by
  simp

/-- Equivalence between the $n$-dimensional FJ trajectory and the $2n$-dimensional lifted block
system trajectory initialized at $\mathrm{dup}(x_0)$. -/
theorem fjStatePath_dupVec {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    fjStatePath lam W (dupVec x0) t = stackVec (fjTrajectory lam W x0 t) x0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

@[simp]
theorem fstHalf_fjStatePath_dupVec {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    fstHalf (fjStatePath lam W (dupVec x0) t) = fjTrajectory lam W x0 t := by
  rw [fjStatePath_dupVec, fstHalf_stackVec]

theorem sndHalf_fjStatePath_dupVec {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    sndHalf (fjStatePath lam W (dupVec x0) t) = x0 := by
  rw [fjStatePath_dupVec, sndHalf_stackVec]

theorem fstHalf_fjStatePath_of_mem_dupSet {n : ℕ} (lam : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk_init ∈ dupSet X) (t : ℕ) :
    fstHalf (fjStatePath lam W xchk_init t) = fjTrajectory lam W (fstHalf xchk_init) t := by
  rcases hxchk with ⟨x0, _, rfl⟩
  simp

theorem fstHalf_mem_unitCube_of_mem_unitCube2 {n : ℕ}
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk ∈ UnitCube2 n) :
    fstHalf xchk ∈ UnitCube n :=
  fun i ↦ hxchk (Sum.inl i)

theorem sndHalf_mem_unitCube_of_mem_unitCube2 {n : ℕ}
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk ∈ UnitCube2 n) :
    sndHalf xchk ∈ UnitCube n :=
  fun i ↦ hxchk (Sum.inr i)

theorem fjStatePath_mem_unitCube2 {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hxchk : xchk_init ∈ UnitCube2 n) (t : ℕ) :
    fjStatePath lam W xchk_init t ∈ UnitCube2 n := by
  induction t with
  | zero => exact hxchk
  | succ t ih =>
    rw [← stackVec_fstHalf_sndHalf (fjStatePath lam W xchk_init (t + 1)),
      stackVec_mem_unitCube2_iff, fstHalf_fjStatePath_succ, sndHalf_fjStatePath]
    exact ⟨fjStep_mem_unitCube hlam hW (sndHalf_mem_unitCube_of_mem_unitCube2 hxchk)
      (fstHalf_mem_unitCube_of_mem_unitCube2 ih),
      sndHalf_mem_unitCube_of_mem_unitCube2 hxchk⟩

theorem fstHalf_fjStatePath_mem_unitCube {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hxchk : xchk_init ∈ UnitCube2 n) (t : ℕ) :
    fstHalf (fjStatePath lam W xchk_init t) ∈ UnitCube n :=
  fstHalf_mem_unitCube_of_mem_unitCube2 (fjStatePath_mem_unitCube2 hlam hW hxchk t)

theorem norm_fstHalf_fjStatePath_le_sqrt {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hxchk : xchk_init ∈ UnitCube2 n) (t : ℕ) :
    ‖fstHalf (fjStatePath lam W xchk_init t)‖ ≤ Real.sqrt (n : ℝ) :=
  norm_le_sqrt_of_mem_unitCube (fstHalf_fjStatePath_mem_unitCube hlam hW hxchk t)

/-- The set $Y = \{0, 1\}^n \subseteq \mathbb{R}^n$ of $n$-agent binary observation vectors. -/
@[expose] def BinaryOutputs (n : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, y i = 0 ∨ y i = 1}

theorem binaryOutputs_def (n : ℕ) :
    BinaryOutputs n = {y : Fin n → ℝ | ∀ i : Fin n, y i = 0 ∨ y i = 1} := rfl

@[simp, grind =]
theorem mem_binaryOutputs_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ BinaryOutputs n ↔ ∀ i : Fin n, y i = 0 ∨ y i = 1 := Iff.rfl

/-- The threshold quantization function $\mathcal{Q}_\gamma \colon \mathbb{R}^n \to \{0, 1\}^n$
mapping agent $i$'s opinion $x_i$ to $1$ if $x_i \ge \gamma$ and $0$ otherwise. -/
@[expose] noncomputable def quantize {n : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ if γ ≤ x i then 1 else 0

theorem quantize_def {n : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quantize γ x = fun i ↦ if γ ≤ x i then 1 else 0 := rfl

@[simp, grind =]
theorem quantize_apply {n : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    quantize γ x i = if γ ≤ x i then 1 else 0 := rfl

theorem quantize_mem_binaryOutputs {n : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quantize γ x ∈ BinaryOutputs n := by
  intro i
  rw [quantize_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ### Section II-B: Transition Systems -/

/-- A discrete-time autonomous state transition model $\mathcal{T} = (\mathcal{X}, X_0, \theta,
\to, Y, H)$ with state set `states`, initial state set `initStates`, parameter `params`, transition
relation `rel`, output set `outputs`, and output map `outputMap`. -/
structure StateTransition (S P Out : Type*) where
  /-- The set $\mathcal{X}$ of system states. -/
  states : Set S
  /-- The set $X_0 \subseteq \mathcal{X}$ of initial states. -/
  initStates : Set S
  /-- The system parameter configuration $\theta \in \Theta$. -/
  params : P
  /-- The state transition relation $\to \subseteq \mathcal{X} \times \mathcal{X}$. -/
  rel : Set (S × S)
  /-- The set $Y$ of system outputs. -/
  outputs : Set Out
  /-- The output map $H \colon \mathcal{X} \to Y$. -/
  outputMap : S → Out

/-- An infinite state sequence $\sigma = (\sigma(0), \sigma(1), \dots)$ is an execution path of a
transition model $\mathcal{T}$ if $\sigma(0) \in X_0$, $\sigma(t) \in \mathcal{X}$ for all
$t \in \mathbb{N}$, and $(\sigma(t), \sigma(t+1)) \in {\to}$ for every $t \in \mathbb{N}$. -/
@[expose] def IsPath {S P Out : Type*} (T : StateTransition S P Out) (σ : ℕ → S) : Prop :=
  σ 0 ∈ T.initStates ∧ (∀ t : ℕ, σ t ∈ T.states) ∧ ∀ t : ℕ, (σ t, σ (t + 1)) ∈ T.rel

theorem isPath_def {S P Out : Type*} (T : StateTransition S P Out) (σ : ℕ → S) :
    IsPath T σ ↔
      σ 0 ∈ T.initStates ∧ (∀ t : ℕ, σ t ∈ T.states) ∧
        ∀ t : ℕ, (σ t, σ (t + 1)) ∈ T.rel := Iff.rfl

/-- Parameter pair $\theta = (\lambda, W)$ of an $n$-agent Friedkin–Johnsen model, consisting of a
stubbornness vector $\lambda \in \mathbb{R}^n$ and an influence matrix $W \in
\mathbb{R}^{n \times n}$. -/
abbrev FJParams (n : ℕ) : Type := (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

/-- The admissible FJ parameter space $\Theta = \mathcal{I}^n \times \mathcal{S}_n$. -/
@[expose] def FJParamSet (n : ℕ) : Set (FJParams n) :=
  {θ | (∀ i : Fin n, θ.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ θ.2 ∈ StochasticMatrices n}

theorem fjParamSet_def (n : ℕ) :
    FJParamSet n =
      {θ : FJParams n | (∀ i : Fin n, θ.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ θ.2 ∈ StochasticMatrices n} :=
  rfl

@[simp, grind =]
theorem mem_fjParamSet_iff {n : ℕ} {θ : FJParams n} :
    θ ∈ FJParamSet n ↔
      (∀ i : Fin n, θ.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ θ.2 ∈ StochasticMatrices n := Iff.rfl

/-- The output map $H_\gamma(\check{x}) = \mathcal{Q}_\gamma(\check{x}_{1:n})$ of the lifted FJ
transition model. -/
@[expose] noncomputable def fjOutputMap {n : ℕ} (γ : ℝ) (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Fin n → ℝ :=
  quantize γ (fstHalf xchk)

@[simp]
theorem fjOutputMap_apply {n : ℕ} (γ : ℝ) (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    fjOutputMap γ xchk i = if γ ≤ fstHalf xchk i then 1 else 0 := rfl

theorem fjOutputMap_mem_binaryOutputs {n : ℕ} (γ : ℝ)
    (xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    fjOutputMap γ xchk ∈ BinaryOutputs n :=
  quantize_mem_binaryOutputs γ (fstHalf xchk)

/-- Deterministic state transition relation $\check{x} \to_\theta \check{x}^+$ of the lifted FJ
model with parameters $\theta = (\lambda, W)$. -/
@[expose] def fjRel {n : ℕ} (θ : FJParams n) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  {p | p.2 = fjBlockStep θ.1 θ.2 p.1}

@[simp, grind =]
theorem fjRel_iff {n : ℕ} (θ : FJParams n)
    (xchk xchk_next : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (xchk, xchk_next) ∈ fjRel θ ↔ xchk_next = fjBlockStep θ.1 θ.2 xchk := Iff.rfl

/-- The reachable state set $\mathcal{X}_{\mathrm{res}}(\check{x}_{\mathrm{init}}, \theta) =
\{\check{x}(t) : t \in \mathbb{N}\}$ visited along the unique trajectory of the FJ transition
model starting from $\check{x}_{\mathrm{init}}$. -/
@[expose] noncomputable def fjVisitedStates {n : ℕ} (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  Set.range (fjStatePath θ.1 θ.2 xchk_init)

theorem fjVisitedStates_def {n : ℕ} (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) :
    fjVisitedStates xchk_init θ = Set.range (fjStatePath θ.1 θ.2 xchk_init) := rfl

@[simp, grind =]
theorem mem_fjVisitedStates_iff {n : ℕ} {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ : FJParams n} {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    xchk ∈ fjVisitedStates xchk_init θ ↔ ∃ t : ℕ, fjStatePath θ.1 θ.2 xchk_init t = xchk := Iff.rfl

/-- The transition model $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$ associated with the
Friedkin–Johnsen model with singleton initial state $X_0 = \{\check{x}_{\mathrm{init}}\}$,
parameters $\theta = (\lambda, W)$, restricted state set $\mathcal{X}_{\mathrm{res}}$, binary
output set $Y = \{0, 1\}^n$, and quantized output map $H(\check{x}) =
\mathcal{Q}_\gamma(\check{x}_{1:n})$. -/
@[expose] noncomputable def fjTransition {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) :
    StateTransition (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (FJParams n) (Fin n → ℝ) where
  states := fjVisitedStates xchk_init θ
  initStates := {xchk_init}
  params := θ
  rel := fjRel θ
  outputs := BinaryOutputs n
  outputMap := fjOutputMap γ

@[simp] theorem fjTransition_states {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) : (fjTransition γ xchk_init θ).states = fjVisitedStates xchk_init θ := rfl

@[simp] theorem fjTransition_initStates {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) :
    (fjTransition γ xchk_init θ).initStates = {xchk_init} := rfl

@[simp] theorem fjTransition_params {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) : (fjTransition γ xchk_init θ).params = θ := rfl

@[simp] theorem fjTransition_rel {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) : (fjTransition γ xchk_init θ).rel = fjRel θ := rfl

@[simp] theorem fjTransition_outputs {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) : (fjTransition γ xchk_init θ).outputs = BinaryOutputs n := rfl

@[simp] theorem fjTransition_outputMap {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) :
    (fjTransition γ xchk_init θ).outputMap = fjOutputMap γ := rfl

/-- The initial state set of `fjTransition` is contained in its visited state set. -/
theorem fjTransition_initStates_subset_states {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) :
    (fjTransition γ xchk_init θ).initStates ⊆ (fjTransition γ xchk_init θ).states := by
  intro x hx
  rw [fjTransition_initStates, Set.mem_singleton_iff] at hx
  exact ⟨0, hx.symm⟩

/-- For admissible initial state $\check{x}_{\mathrm{init}} \in \mathcal{I}^{2n}$ and parameters
$\theta \in \Theta$, all visited states of `fjTransition` remain in $\mathcal{I}^{2n}$. -/
theorem fjTransition_states_subset_unitCube2 {n : ℕ} (γ : ℝ)
    {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ : FJParams n}
    (hxchk : xchk_init ∈ UnitCube2 n) (hθ : θ ∈ FJParamSet n) :
    (fjTransition γ xchk_init θ).states ⊆ UnitCube2 n := by
  rintro _ ⟨t, rfl⟩
  exact fjStatePath_mem_unitCube2 hθ.1 hθ.2 hxchk t

/-- A state sequence $\sigma$ is a path of $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$ if and
only if it coincides with `fjStatePath θ.1 θ.2 xchk_init`. -/
theorem isPath_fjTransition_iff {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (σ : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsPath (fjTransition γ xchk_init θ) σ ↔ σ = fjStatePath θ.1 θ.2 xchk_init := by
  constructor
  · rintro ⟨h0, _, hstep⟩
    rw [fjTransition_initStates, Set.mem_singleton_iff] at h0
    ext t : 1
    induction t with
    | zero => exact h0
    | succ t ih =>
      have ht := hstep t
      rw [fjTransition_rel, fjRel_iff, ih, ← fjStatePath_succ] at ht
      exact ht
  · rintro rfl
    exact ⟨rfl, fun t ↦ ⟨t, rfl⟩, fun _ ↦ rfl⟩

/-- The transition model $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$ with a singleton initial
state possesses a unique execution path. -/
theorem existsUnique_isPath_fjTransition {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) :
    ∃! σ : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin n), IsPath (fjTransition γ xchk_init θ) σ := by
  refine ⟨fjStatePath θ.1 θ.2 xchk_init, ⟨rfl, fun t ↦ ⟨t, rfl⟩, fun _ ↦ rfl⟩, ?_⟩
  intro σ hσ
  rwa [isPath_fjTransition_iff] at hσ

/-! ### Section II-C: Approximate Simulation -/

/-- The normalized Hamming distance $\|x - y\|_{\mathrm{H}} = \frac{1}{n} \sum_{i=1}^n |x_i - y_i|$
between two $n$-dimensional signals $x, y \in \mathbb{R}^n$. -/
@[expose] noncomputable def normHammingDist {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, |x i - y i|

theorem normHammingDist_def {n : ℕ} (x y : Fin n → ℝ) :
    normHammingDist x y = (1 / (n : ℝ)) * ∑ i : Fin n, |x i - y i| := rfl

@[simp]
theorem normHammingDist_self {n : ℕ} (x : Fin n → ℝ) :
    normHammingDist x x = 0 := by
  simp [normHammingDist]

theorem normHammingDist_comm {n : ℕ} (x y : Fin n → ℝ) :
    normHammingDist x y = normHammingDist y x := by
  simp only [normHammingDist]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact abs_sub_comm (x i) (y i)

theorem normHammingDist_nonneg {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ normHammingDist x y := by
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i - y i)

theorem normHammingDist_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    normHammingDist x z ≤ normHammingDist x y + normHammingDist y z := by
  simp only [normHammingDist, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact abs_sub_le (x i) (y i) (z i)

/-- For binary vectors $x, y \in \{0, 1\}^n$, each coordinate difference $|x_i - y_i|$ is $1$ when
$x_i \ne y_i$ and $0$ when $x_i = y_i$. -/
theorem abs_sub_eq_one_of_mem_binaryOutputs_of_ne {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ BinaryOutputs n) (hy : y ∈ BinaryOutputs n) {i : Fin n} (hne : x i ≠ y i) :
    |x i - y i| = 1 := by
  rcases hx i with hxi | hxi <;> rcases hy i with hyi | hyi
  · exact False.elim (hne (hxi.trans hyi.symm))
  · rw [hxi, hyi]; norm_num
  · rw [hxi, hyi]; norm_num
  · exact False.elim (hne (hxi.trans hyi.symm))

/-- For binary vectors $x, y \in \{0, 1\}^n$, the unnormalized $\ell_1$ sum $\sum_{i=1}^n
|x_i - y_i|$ coincides with the standard combinatorial Hamming distance `hammingDist x y`. -/
theorem sum_abs_sub_eq_hammingDist {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ BinaryOutputs n) (hy : y ∈ BinaryOutputs n) [DecidableEq ℝ] :
    ∑ i : Fin n, |x i - y i| = (hammingDist x y : ℝ) := by
  have hterm : ∀ i : Fin n, |x i - y i| = if x i ≠ y i then (1 : ℝ) else 0 := by
    intro i
    split_ifs with hne
    · exact abs_sub_eq_one_of_mem_binaryOutputs_of_ne hx hy hne
    · push Not at hne
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  rfl

/-- On binary output vectors $x, y \in \{0, 1\}^n$, `normHammingDist x y` is the combinatorial
Hamming distance divided by $n$. -/
theorem normHammingDist_eq_hammingDist_div {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ BinaryOutputs n) (hy : y ∈ BinaryOutputs n) [DecidableEq ℝ] :
    normHammingDist x y = (hammingDist x y : ℝ) / (n : ℝ) := by
  rw [normHammingDist, sum_abs_sub_eq_hammingDist hx hy, one_div_mul_eq_div]

/-- A binary relation $R \subseteq \mathcal{X}_a \times \mathcal{X}_b$ is a $\delta$-approximate
simulation relation from $\mathcal{T}_a$ to $\mathcal{T}_b$ (for $\delta \ge 0$) if:
1. $0 \le \delta$ and $R \subseteq \mathcal{X}_a \times \mathcal{X}_b$,
2. every initial state $\check{x}^{a0} \in X_{a0}$ is related to some $\check{x}^{b0} \in X_{b0}$,
3. every related pair $(\check{x}^a, \check{x}^b) \in R$ satisfies
   $\|\check{x}^a_{1:n} - \check{x}^b_{1:n}\| \le \delta \sqrt{n}$ and
   $\|H_a(\check{x}^a) - H_b(\check{x}^b)\|_{\mathrm{H}} \le \delta$, and
4. every transition $\check{x}^a \to_a (\check{x}^a)'$ is matched by some transition
   $\check{x}^b \to_b (\check{x}^b)'$ with $((\check{x}^a)', (\check{x}^b)') \in R$. -/
@[expose] def IsApproxSimRel {n : ℕ}
    (Ta Tb : StateTransition (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (FJParams n) (Fin n → ℝ))
    (δ : ℝ)
    (R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n))) : Prop :=
  0 ≤ δ ∧
  R ⊆ Ta.states ×ˢ Tb.states ∧
  (∀ xchka0 ∈ Ta.initStates, ∃ xchkb0 ∈ Tb.initStates, (xchka0, xchkb0) ∈ R) ∧
  (∀ p ∈ R, ‖fstHalf p.1 - fstHalf p.2‖ ≤ δ * Real.sqrt (n : ℝ) ∧
    normHammingDist (Ta.outputMap p.1) (Tb.outputMap p.2) ≤ δ) ∧
  (∀ p ∈ R, ∀ xchka', (p.1, xchka') ∈ Ta.rel →
    ∃ xchkb', (p.2, xchkb') ∈ Tb.rel ∧ (xchka', xchkb') ∈ R)

theorem isApproxSimRel_def {n : ℕ}
    (Ta Tb : StateTransition (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (FJParams n) (Fin n → ℝ))
    (δ : ℝ)
    (R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    IsApproxSimRel Ta Tb δ R ↔
      0 ≤ δ ∧
      R ⊆ Ta.states ×ˢ Tb.states ∧
      (∀ xchka0 ∈ Ta.initStates, ∃ xchkb0 ∈ Tb.initStates, (xchka0, xchkb0) ∈ R) ∧
      (∀ p ∈ R, ‖fstHalf p.1 - fstHalf p.2‖ ≤ δ * Real.sqrt (n : ℝ) ∧
        normHammingDist (Ta.outputMap p.1) (Tb.outputMap p.2) ≤ δ) ∧
      (∀ p ∈ R, ∀ xchka', (p.1, xchka') ∈ Ta.rel →
        ∃ xchkb', (p.2, xchkb') ∈ Tb.rel ∧ (xchka', xchkb') ∈ R) := Iff.rfl

/-- Transition model $\mathcal{T}_a$ is $\delta$-approximately simulated by $\mathcal{T}_b$,
denoted $\mathcal{T}_a \preceq_\delta \mathcal{T}_b$, if there exists a $\delta$-approximate
simulation relation $R$ from $\mathcal{T}_a$ to $\mathcal{T}_b$. -/
@[expose] def ApproxSimulates {n : ℕ}
    (Ta Tb : StateTransition (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (FJParams n) (Fin n → ℝ))
    (δ : ℝ) : Prop :=
  ∃ R, IsApproxSimRel Ta Tb δ R

theorem approxSimulates_def {n : ℕ}
    (Ta Tb : StateTransition (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (FJParams n) (Fin n → ℝ))
    (δ : ℝ) :
    ApproxSimulates Ta Tb δ ↔ ∃ R, IsApproxSimRel Ta Tb δ R := Iff.rfl

/-- Any $\delta$-approximate simulation relation has nonnegative precision $\delta \ge 0$. -/
theorem approxSimulates_nonneg {n : ℕ}
    {Ta Tb : StateTransition (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (FJParams n) (Fin n → ℝ)}
    {δ : ℝ} (hsim : ApproxSimulates Ta Tb δ) : 0 ≤ δ :=
  let ⟨_, hR⟩ := hsim
  hR.1

/-- If $R$ is a $\delta$-approximate simulation relation from
$\mathcal{T}(\check{x}^a_{\mathrm{init}}, \theta_a)$ to
$\mathcal{T}(\check{x}^b_{\mathrm{init}}, \theta_b)$, then the unique trajectories of both systems
remain related by $R$ at every time step $t \in \mathbb{N}$. -/
theorem fjStatePath_mem_of_isApproxSimRel {n : ℕ} (γ : ℝ)
    (xchka_init xchkb_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θa θb : FJParams n) (δ : ℝ)
    {R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hR : IsApproxSimRel (fjTransition γ xchka_init θa) (fjTransition γ xchkb_init θb) δ R)
    (t : ℕ) :
    (fjStatePath θa.1 θa.2 xchka_init t, fjStatePath θb.1 θb.2 xchkb_init t) ∈ R := by
  rcases hR with ⟨_, _, hinit, _, hstep⟩
  simp only [fjTransition_initStates, fjTransition_rel, Set.mem_singleton_iff,
    fjRel_iff] at hinit hstep
  induction t with
  | zero =>
    obtain ⟨xchkb0, hb0, h0⟩ := hinit xchka_init rfl
    rw [hb0] at h0
    exact h0
  | succ t ih =>
    have hstep' := hstep (fjStatePath θa.1 θa.2 xchka_init t,
      fjStatePath θb.1 θb.2 xchkb_init t) ih
    dsimp only at hstep'
    obtain ⟨xchkb', hb', hmem⟩ :=
      hstep' (fjStatePath θa.1 θa.2 xchka_init (t + 1))
        (fjStatePath_succ θa.1 θa.2 xchka_init t)
    rw [hb', ← fjStatePath_succ] at hmem
    exact hmem

/-- If $\mathcal{T}(\check{x}^a_{\mathrm{init}}, \theta_a) \preceq_\delta
\mathcal{T}(\check{x}^b_{\mathrm{init}}, \theta_b)$, then at every time step $t \in \mathbb{N}$
their opinions differ by at most $\delta \sqrt{n}$ in Euclidean norm and their quantized binary
outputs differ by at most $\delta$ in normalized Hamming distance. -/
theorem approxSimulates_fjTransition_bound {n : ℕ} (γ : ℝ)
    (xchka_init xchkb_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θa θb : FJParams n) (δ : ℝ)
    (hsim : ApproxSimulates (fjTransition γ xchka_init θa) (fjTransition γ xchkb_init θb) δ)
    (t : ℕ) :
    ‖fstHalf (fjStatePath θa.1 θa.2 xchka_init t) -
        fstHalf (fjStatePath θb.1 θb.2 xchkb_init t)‖ ≤ δ * Real.sqrt (n : ℝ) ∧
      normHammingDist (fjOutputMap γ (fjStatePath θa.1 θa.2 xchka_init t))
        (fjOutputMap γ (fjStatePath θb.1 θb.2 xchkb_init t)) ≤ δ := by
  rcases hsim with ⟨R, hR⟩
  have hmem := fjStatePath_mem_of_isApproxSimRel γ xchka_init xchkb_init θa θb δ hR t
  have hbound := hR.2.2.2.1 (fjStatePath θa.1 θa.2 xchka_init t,
    fjStatePath θb.1 θb.2 xchkb_init t) hmem
  dsimp only [fjTransition_outputMap] at hbound
  exact hbound

/-- Coinciding binary observations do not guarantee state proximity: for any threshold $\gamma \in
[0, 1]$, there exist opinion vectors $x^a, x^b \in \mathcal{I}^n$ with identical quantized binary
outputs $\mathcal{Q}_\gamma(x^a) = \mathcal{Q}_\gamma(x^b)$ (so
$\|\mathcal{Q}_\gamma(x^a) - \mathcal{Q}_\gamma(x^b)\|_{\mathrm{H}} = 0$) whose Euclidean state
distance is $\|x^a - x^b\| = (1 - \gamma)\sqrt{n}$. -/
theorem exists_same_quantize_norm_sub_eq (n : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ xa ∈ UnitCube n, ∃ xb ∈ UnitCube n,
      quantize γ xa = quantize γ xb ∧
      normHammingDist (quantize γ xa) (quantize γ xb) = 0 ∧
      ‖xa - xb‖ = (1 - γ) * Real.sqrt (n : ℝ) := by
  let xa : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let xb : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ γ)
  have hxa : xa ∈ UnitCube n := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hxb : xb ∈ UnitCube n := fun _ ↦ hγ
  have hq : quantize γ xa = quantize γ xb := by
    ext i
    simp [xa, xb, hγ.2]
  refine ⟨xa, hxa, xb, hxb, hq, by simp [hq], ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsub : ∀ i : Fin n, ‖(xa - xb) i‖ ^ 2 = (1 - γ) ^ 2 := by
    intro i
    change ‖(1 : ℝ) - γ‖ ^ 2 = (1 - γ) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hsub]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  calc Real.sqrt (∑ _i : Fin n, (1 - γ) ^ 2)
      = Real.sqrt ((n : ℝ) * (1 - γ) ^ 2) := by simp
    _ = Real.sqrt (n : ℝ) * Real.sqrt ((1 - γ) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) ((1 - γ) ^ 2)
    _ = (1 - γ) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_sq h1γ, mul_comm]

/-- Arbitrarily close opinion vectors can produce maximally different binary observations due to
the discontinuity of $\mathcal{Q}_\gamma$: for $n > 0$, $\gamma \in (0, 1)$, and any $0 <
\varepsilon \le \gamma$, there exist $x^a, x^b \in \mathcal{I}^n$ at Euclidean distance
$\|x^a - x^b\| = \varepsilon \sqrt{n}$ whose quantized binary outputs are at maximum normalized
Hamming distance $\|\mathcal{Q}_\gamma(x^a) - \mathcal{Q}_\gamma(x^b)\|_{\mathrm{H}} = 1$. -/
theorem exists_close_states_normHammingDist_eq_one {n : ℕ} (hn : 0 < n) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 < ε) (hεγ : ε ≤ γ) :
    ∃ xa ∈ UnitCube n, ∃ xb ∈ UnitCube n,
      ‖xa - xb‖ = ε * Real.sqrt (n : ℝ) ∧
      normHammingDist (quantize γ xa) (quantize γ xb) = 1 := by
  let xa : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ γ)
  let xb : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ γ - ε)
  have hxa : xa ∈ UnitCube n := fun _ ↦ ⟨le_of_lt hγ.1, le_of_lt hγ.2⟩
  have hxb : xb ∈ UnitCube n := fun _ ↦ ⟨sub_nonneg.mpr hεγ, by linarith [hγ.2]⟩
  refine ⟨xa, hxa, xb, hxb, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    have hsub : ∀ i : Fin n, ‖(xa - xb) i‖ ^ 2 = ε ^ 2 := by
      intro i
      change ‖γ - (γ - ε)‖ ^ 2 = ε ^ 2
      rw [sub_sub_cancel, Real.norm_eq_abs, sq_abs]
    simp_rw [hsub]
    calc Real.sqrt (∑ _i : Fin n, ε ^ 2)
        = Real.sqrt ((n : ℝ) * ε ^ 2) := by simp
      _ = Real.sqrt (n : ℝ) * Real.sqrt (ε ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg n) (ε ^ 2)
      _ = ε * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_sq (le_of_lt hε0), mul_comm]
  · simp only [normHammingDist]
    have hq : ∀ i : Fin n, |quantize γ xa i - quantize γ xb i| = 1 := by
      intro i
      have hnot : ¬(γ ≤ γ - ε) := by linarith
      simp [xa, xb, hnot]
    simp_rw [hq]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [hn_ne]

/-! ### Section II-D: Specification and Problem Statement -/

/-- Syntax of Signal Temporal Logic (STL) over an output alphabet `Out`:
$\varphi ::= \mathrm{true} \mid \mu \mid \neg \varphi \mid \varphi_1 \wedge \varphi_2 \mid
\varphi_1 \mathbf{U}_{[a, b]} \varphi_2$. -/
inductive STLFormula (Out : Type*) : Type _
  /-- The constant truth formula $\mathrm{true}$. -/
  | true : STLFormula Out
  /-- Atomic real-valued predicate $\mu$ specified by a predicate function $g_\mu \colon Y \to
  \mathbb{R}$, satisfied when $g_\mu(y) \ge 0$. -/
  | pred (g : Out → ℝ) : STLFormula Out
  /-- Logical negation $\neg \varphi$. -/
  | not (φ : STLFormula Out) : STLFormula Out
  /-- Logical conjunction $\varphi_1 \wedge \varphi_2$. -/
  | and (φ₁ φ₂ : STLFormula Out) : STLFormula Out
  /-- Bounded temporal until $\varphi_1 \mathbf{U}_{[a, b]} \varphi_2$. -/
  | until (a b : ℕ) (φ₁ φ₂ : STLFormula Out) : STLFormula Out

/-- Derived disjunction operator $\varphi_1 \vee \varphi_2 = \neg(\neg \varphi_1 \wedge \neg
\varphi_2)$ in Signal Temporal Logic. -/
@[expose] def STLFormula.or {Out : Type*} (φ₁ φ₂ : STLFormula Out) : STLFormula Out :=
  .not (.and (.not φ₁) (.not φ₂))

/-- Satisfaction semantics $(\mathbf{y}, t) \models \varphi$ of an STL formula $\varphi$ by an
output trajectory $\mathbf{y} = (y(0), y(1), \dots)$ at time step $t \in \mathbb{N}$. -/
@[expose] def stlSat {Out : Type*} (y : ℕ → Out) (t : ℕ) : STLFormula Out → Prop
  | .true => True
  | .pred g => 0 ≤ g (y t)
  | .not φ => ¬ stlSat y t φ
  | .and φ₁ φ₂ => stlSat y t φ₁ ∧ stlSat y t φ₂
  | .until a b φ₁ φ₂ =>
    ∃ t' : ℕ, t + a ≤ t' ∧ t' ≤ t + b ∧
      stlSat y t' φ₂ ∧ ∀ t'' : ℕ, t ≤ t'' → t'' ≤ t' → stlSat y t'' φ₁

@[simp, grind =]
theorem stlSat_true {Out : Type*} (y : ℕ → Out) (t : ℕ) :
    stlSat y t .true ↔ True := Iff.rfl

@[simp, grind =]
theorem stlSat_pred {Out : Type*} (y : ℕ → Out) (t : ℕ) (g : Out → ℝ) :
    stlSat y t (.pred g) ↔ 0 ≤ g (y t) := Iff.rfl

@[simp, grind =]
theorem stlSat_not {Out : Type*} (y : ℕ → Out) (t : ℕ) (φ : STLFormula Out) :
    stlSat y t (.not φ) ↔ ¬ stlSat y t φ := Iff.rfl

@[simp, grind =]
theorem stlSat_and {Out : Type*} (y : ℕ → Out) (t : ℕ) (φ₁ φ₂ : STLFormula Out) :
    stlSat y t (.and φ₁ φ₂) ↔ stlSat y t φ₁ ∧ stlSat y t φ₂ := Iff.rfl

@[simp, grind =]
theorem stlSat_until {Out : Type*} (y : ℕ → Out) (t a b : ℕ) (φ₁ φ₂ : STLFormula Out) :
    stlSat y t (.until a b φ₁ φ₂) ↔
      ∃ t' : ℕ, t + a ≤ t' ∧ t' ≤ t + b ∧
        stlSat y t' φ₂ ∧ ∀ t'' : ℕ, t ≤ t'' → t'' ≤ t' → stlSat y t'' φ₁ := Iff.rfl

@[simp, grind =]
theorem stlSat_or {Out : Type*} (y : ℕ → Out) (t : ℕ) (φ₁ φ₂ : STLFormula Out) :
    stlSat y t (.or φ₁ φ₂) ↔ stlSat y t φ₁ ∨ stlSat y t φ₂ := by
  simp only [STLFormula.or, stlSat]
  tauto

/-- Predicate function $g_{\varphi^\kappa(t)}(y) = \kappa - \|y - \tilde{y}(t)\|_{\mathrm{H}}$
encoding compatibility of output $y \in \{0, 1\}^n$ with the observed binary output $\tilde{y}(t)$
at time $t$ up to tolerance $\kappa$. -/
@[expose] noncomputable def obsPredFun {n : ℕ} (y_obs : ℕ → Fin n → ℝ) (κ : ℝ) (t : ℕ)
    (y : Fin n → ℝ) : ℝ :=
  κ - normHammingDist y (y_obs t)

@[simp]
theorem obsPredFun_apply {n : ℕ} (y_obs : ℕ → Fin n → ℝ) (κ : ℝ) (t : ℕ) (y : Fin n → ℝ) :
    obsPredFun y_obs κ t y = κ - normHammingDist y (y_obs t) := rfl

/-- Atomic STL predicate formula $\varphi^\kappa(t)$ encoding $\|y(t) - \tilde{y}(t)\|_{\mathrm{H}}
\le \kappa$ at time $t$. -/
@[expose] noncomputable def obsFormula {n : ℕ} (y_obs : ℕ → Fin n → ℝ) (κ : ℝ) (t : ℕ) :
    STLFormula (Fin n → ℝ) :=
  .pred (obsPredFun y_obs κ t)

@[simp, grind =]
theorem stlSat_obsFormula_iff {n : ℕ} (y y_obs : ℕ → Fin n → ℝ) (κ : ℝ) (t : ℕ) :
    stlSat y t (obsFormula y_obs κ t) ↔ normHammingDist (y t) (y_obs t) ≤ κ := by
  simp [obsFormula, obsPredFun, sub_nonneg]

/-- Satisfaction $\mathbf{y} \models \Phi^\kappa$ of the finite-horizon observation specification
$\Phi^\kappa = \{\varphi^\kappa(t) : 0 \le t \le T\}$ by an output sequence $\mathbf{y}$:
$(\mathbf{y}, t) \models \varphi^\kappa(t)$ for all $0 \le t \le T$. -/
@[expose] def trajSatObs {n : ℕ} (y y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) : Prop :=
  ∀ t ≤ T, stlSat y t (obsFormula y_obs κ t)

@[simp, grind =]
theorem trajSatObs_iff {n : ℕ} (y y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) :
    trajSatObs y y_obs T κ ↔ ∀ t ≤ T, normHammingDist (y t) (y_obs t) ≤ κ := by
  simp [trajSatObs]

/-- The unique binary output sequence $t \mapsto y(t) = H_\gamma(\check{x}(t)) =
\mathcal{Q}_\gamma(x(t))$ generated by the FJ transition model
$\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$. -/
@[expose] noncomputable def fjOutputSeq {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) (t : ℕ) : Fin n → ℝ :=
  fjOutputMap γ (fjStatePath θ.1 θ.2 xchk_init t)

@[simp]
theorem fjOutputSeq_apply {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (t : ℕ) :
    fjOutputSeq γ xchk_init θ t = fjOutputMap γ (fjStatePath θ.1 θ.2 xchk_init t) := rfl

theorem fjOutputSeq_mem_binaryOutputs {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) (t : ℕ) :
    fjOutputSeq γ xchk_init θ t ∈ BinaryOutputs n :=
  fjOutputMap_mem_binaryOutputs γ (fjStatePath θ.1 θ.2 xchk_init t)

/-- System-level observation compatibility $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \models
\Phi^\kappa$: the unique output sequence of $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$
satisfies $\Phi^\kappa$ over horizon $0 \le t \le T$. -/
@[expose] def sysSatObs {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) : Prop :=
  trajSatObs (fjOutputSeq γ xchk_init θ) y_obs T κ

theorem sysSatObs_def {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) :
    sysSatObs γ xchk_init θ y_obs T κ = trajSatObs (fjOutputSeq γ xchk_init θ) y_obs T κ := rfl

@[simp, grind =]
theorem sysSatObs_iff {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) :
    sysSatObs γ xchk_init θ y_obs T κ ↔
      ∀ t ≤ T, normHammingDist (fjOutputSeq γ xchk_init θ t) (y_obs t) ≤ κ := by
  simp [sysSatObs]

/-- Monotonicity of observation satisfaction $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)
\models \Phi^\kappa$ with respect to the error tolerance $\kappa$. -/
theorem sysSatObs_mono {n : ℕ} {γ : ℝ} {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ : FJParams n} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂)
    (h : sysSatObs γ xchk_init θ y_obs T κ₁) :
    sysSatObs γ xchk_init θ y_obs T κ₂ := by
  rw [sysSatObs_iff] at h ⊢
  exact fun t ht ↦ (h t ht).trans hκ

end Papers.arxiv_2604_05196
