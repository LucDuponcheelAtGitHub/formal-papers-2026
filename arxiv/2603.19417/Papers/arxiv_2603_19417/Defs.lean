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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Core Problem Formulations and Edge-Subdivision Graph Carriers

This module formalizes the foundational optimization and graph-theoretic carriers of
Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin, *Automating Reformulation for Parallel ADMM*
(`arXiv:2603.19417v1`).

## Main declarations

- `Papers.«arxiv-2603.19417».proxObjective`: the proximal minimization objective
  $g(x) + \frac{1}{2\gamma}\|x - z\|^2$, linked to `VariationalAnalysis.proximalOp` via
  `Papers.«arxiv-2603.19417».isMinOn_proxObjective_proximalOp` and specialized to
  `VariationalAnalysis.charIndicator`.
- `Papers.«arxiv-2603.19417».affineSumSet`, `Papers.«arxiv-2603.19417».affineSumProj`: the
  star-expansion affine sum constraint set $Y = \{y \mid \sum_i y_i = b\}$ and its closed-form
  orthogonal projection $y_i \mapsto y_i + \frac{1}{|\iota|}(b - \sum_j y_j)$.
- `Papers.«arxiv-2603.19417».TwoBlockProblem`: canonical two-block linearly constrained optimization
  problem, augmented Lagrangian $L_\rho$, and standard ADMM update relation.
- `Papers.«arxiv-2603.19417».MultiblockProblem`: multiblock optimization problem (MBP) with smooth
  and nonsmooth composite block objectives, sparse linear block constraints with $|S_k| \ge 2$, and
  associated `Hypergraph` of block couplings.
- `Papers.«arxiv-2603.19417».GraphProblem`: pairwise edge-coupled optimization problem on a
  `SimpleGraph` paired with `SimpleGraph.IsFullBipartition`.
- `Papers.«arxiv-2603.19417».SubdivVertex`, `Papers.«arxiv-2603.19417».bipartiteConstructedGraph`,
  `Papers.«arxiv-2603.19417».leftPart`, `Papers.«arxiv-2603.19417».rightPart`,
  `Papers.«arxiv-2603.19417».IsEdgeBipartization`: edge-subdivided graph and left/right partition
  carriers for selective edge subdivision.

## Source correspondence

- `main.tex` Eq. (2), Eq. (4) (lines 245--267):
  `TwoBlockProblem`, `TwoBlockProblem.augLagrangian`, `TwoBlockProblem.IsADMMStep`.
- `main.tex` Section 1.4 (line 305) and Eq. (6) (lines 326--328):
  `VariationalAnalysis.charIndicator`, `proxObjective`, `isMinOn_proxObjective_proximalOp`.
- `main.tex` Eq. (5), Eq. (5b) (lines 315--332):
  `MultiblockProblem`, `MultiblockProblem.couplingHypergraph`.
- `main.tex` Eq. (8) (lines 480--483): `affineSumSet`, `affineSumProj`,
  `norm_sub_affineSumProj_le`, `eq_affineSumProj_of_norm_le`.
- `main.tex` Eq. (9) (lines 487--493):
  `GraphProblem`, `SimpleGraph.IsFullBipartition`.
- `main.tex` Algorithm 3 (lines 666--694, together with lines 522, 721):
  `SubdivVertex`, `bipartiteConstructedGraph`, `leftPart`, `rightPart`, `IsEdgeBipartization`.

## Formalization Notes

- In `main.tex` Algorithm 3 (lines 679--690), when $\sigma(e)_1 = 1$,
  the pseudocode appends the subdivision vertex $w$ to $\mathrm{L}$ or $\mathrm{R}$ without
  explicitly writing the insertion of the two subdivided edges $\{u, w\}$ and $\{v, w\}$ into
  $\widehat{E}$; `bipartiteConstructedGraph` includes both subdivided edges in accordance with
  `main.tex` lines 522, 542--543, and 721 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace NNReal

/-! ### Proximal Operator Interface on Extended-Real Indicators -/

section IndicatorAndProx

/-- The proximal objective $x \mapsto g(x) + \frac{1}{2\gamma}\|x - z\|^2$ for $\gamma > 0$,
corresponding to Eq. (6) in `main.tex`. -/
noncomputable def proxObjective {H : Type*} [SeminormedAddCommGroup H]
    (g : H → EReal) (γ : ℝ) (z x : H) : EReal :=
  g x + (((1 / (2 * γ)) * ‖x - z‖ ^ 2 : ℝ) : EReal)

theorem proxObjective_def {H : Type*} [SeminormedAddCommGroup H]
    (g : H → EReal) (γ : ℝ) (z x : H) :
    proxObjective g γ z x = g x + (((1 / (2 * γ)) * ‖x - z‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp]
theorem proxObjective_charIndicator_of_mem {H : Type*} [SeminormedAddCommGroup H]
    {X : Set H} (γ : ℝ) (z : H) {x : H} (hx : x ∈ X) :
    proxObjective (VariationalAnalysis.charIndicator X) γ z x =
      (((1 / (2 * γ)) * ‖x - z‖ ^ 2 : ℝ) : EReal) := by
  simp [proxObjective, hx]

@[simp]
theorem proxObjective_charIndicator_of_notMem {H : Type*} [SeminormedAddCommGroup H]
    {X : Set H} (γ : ℝ) (z : H) {x : H} (hx : x ∉ X) :
    proxObjective (VariationalAnalysis.charIndicator X) γ z x = ⊤ := by
  rw [proxObjective, VariationalAnalysis.charIndicator_of_notMem hx, EReal.top_add_coe]

/-- On an indicator $g = \delta_X$ with $\gamma > 0$, minimizing `proxObjective` of
`VariationalAnalysis.charIndicator X` over `Set.univ` is equivalent to metric projection onto
$X$. -/
theorem isMinOn_proxObjective_charIndicator_iff {H : Type*} [SeminormedAddCommGroup H]
    {X : Set H} {γ : ℝ} (hγ : 0 < γ) (z p : H) (hp : p ∈ X) :
    IsMinOn (proxObjective (VariationalAnalysis.charIndicator X) γ z) Set.univ p ↔
      ∀ x ∈ X, ‖p - z‖ ≤ ‖x - z‖ := by
  have h2γ : 0 < 1 / (2 * γ) := by positivity
  constructor
  · intro hmin x hx
    have hle : proxObjective (VariationalAnalysis.charIndicator X) γ z p ≤
        proxObjective (VariationalAnalysis.charIndicator X) γ z x := hmin (Set.mem_univ x)
    rw [proxObjective_charIndicator_of_mem γ z hp,
      proxObjective_charIndicator_of_mem γ z hx, EReal.coe_le_coe_iff] at hle
    have hsq : ‖p - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := le_of_mul_le_mul_left hle h2γ
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith)
  · intro hproj x _
    change proxObjective (VariationalAnalysis.charIndicator X) γ z p ≤
      proxObjective (VariationalAnalysis.charIndicator X) γ z x
    by_cases hx : x ∈ X
    · rw [proxObjective_charIndicator_of_mem γ z hp,
        proxObjective_charIndicator_of_mem γ z hx, EReal.coe_le_coe_iff]
      have hle := hproj x hx
      have hsq : ‖p - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          exact hle)
      exact mul_le_mul_of_nonneg_left hsq h2γ.le
    · rw [proxObjective_charIndicator_of_notMem γ z hx]
      exact le_top

/-- Compatibility with `VariationalAnalysis.proximalOp`: whenever the Moreau--Yosida resolvent set
of $g$ at $(z, \gamma)$ is nonempty for $\gamma > 0$,
`VariationalAnalysis.proximalOp g ⟨γ, hγ.le⟩ z` minimizes `proxObjective g γ z`. -/
theorem isMinOn_proxObjective_proximalOp {H : Type*} [SeminormedAddCommGroup H]
    (g : H → EReal) {γ : ℝ} (hγ : 0 < γ) (z : H)
    (hne : (TauCeti.moreauYosidaResolvent g (⟨γ, hγ.le⟩ : ℝ≥0) z).Nonempty) :
    IsMinOn (proxObjective g γ z) Set.univ
      (VariationalAnalysis.proximalOp g (⟨γ, hγ.le⟩ : ℝ≥0) z) := by
  set τ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hmem : VariationalAnalysis.proximalOp g τ z ∈
      TauCeti.moreauYosidaResolvent g τ z := by
    rw [VariationalAnalysis.proximalOp_def]
    simp only [hne, ↓reduceDIte]
    exact hne.some_mem
  rw [TauCeti.mem_moreauYosidaResolvent_iff] at hmem
  intro x _
  change proxObjective g γ z (VariationalAnalysis.proximalOp g τ z) ≤
    proxObjective g γ z x
  have hconv : ∀ y : H,
      g y + ((edist z y ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) =
        proxObjective g γ z y := by
    intro y
    rw [proxObjective_def]
    congr 1
    rw [edist_comm, edist_dist, dist_eq_norm]
    have hnn : 0 ≤ ‖y - z‖ := norm_nonneg _
    have hpos : 0 < 2 * γ := mul_pos zero_lt_two hγ
    have hval_nn : 0 ≤ ‖y - z‖ ^ 2 / (2 * γ) := div_nonneg (sq_nonneg _) hpos.le
    have hdiv : ENNReal.ofReal ‖y - z‖ ^ 2 / (2 * (τ : ENNReal)) =
        ENNReal.ofReal (‖y - z‖ ^ 2 / (2 * γ)) := by
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_pow hnn,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_eq_coe_nnreal hγ.le]
      rfl
    rw [hdiv, EReal.coe_ennreal_ofReal, max_eq_left hval_nn]
    congr 1
    ring
  rw [← hconv, ← hconv]
  exact hmem.2 x (edist_ne_top z x)

end IndicatorAndProx

/-! ### Closed-Form Projection onto the Star-Expansion Affine Sum Subspace -/

section AffineSumProjection

/-- The affine sum constraint set $Y = \{y : \iota \to E \mid \sum_{i} y_i = b\}$ introduced for
higher-order constraint star expansion in Eq. (8) (`main.tex` line 480). -/
def affineSumSet (ι : Type*) [Fintype ι] {E : Type*} [AddCommMonoid E] (b : E) :
    Set (PiLp 2 (fun _ : ι ↦ E)) :=
  { y | ∑ i, y.ofLp i = b }

@[simp]
theorem mem_affineSumSet_iff {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E]
    {b : E} {y : PiLp 2 (fun _ : ι ↦ E)} :
    y ∈ affineSumSet ι b ↔ ∑ i, y.ofLp i = b := by
  rfl

/-- Closed-form Euclidean projection onto `affineSumSet ι b`, sending $y$ to
$i \mapsto y_i + |\iota|^{-1}(b - \sum_j y_j)$ (`main.tex` line 483). -/
noncomputable def affineSumProj {ι : Type*} [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : E)
    (y : PiLp 2 (fun _ : ι ↦ E)) : PiLp 2 (fun _ : ι ↦ E) :=
  WithLp.toLp 2 (fun i ↦ y.ofLp i + (Fintype.card ι : ℝ)⁻¹ • (b - ∑ j, y.ofLp j))

theorem affineSumProj_def {ι : Type*} [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : E) (y : PiLp 2 (fun _ : ι ↦ E)) :
    affineSumProj b y =
      WithLp.toLp 2 (fun i ↦ y.ofLp i + (Fintype.card ι : ℝ)⁻¹ • (b - ∑ j, y.ofLp j)) := by
  rfl

@[simp]
theorem affineSumProj_ofLp_apply {ι : Type*} [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : E) (y : PiLp 2 (fun _ : ι ↦ E)) (i : ι) :
    (affineSumProj b y).ofLp i =
      y.ofLp i + (Fintype.card ι : ℝ)⁻¹ • (b - ∑ j, y.ofLp j) := by
  rfl

/-- When $\iota$ is nonempty, `affineSumProj b y` lies in `affineSumSet ι b`. -/
theorem affineSumProj_mem {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : E) (y : PiLp 2 (fun _ : ι ↦ E)) :
    affineSumProj b y ∈ affineSumSet ι b := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_affineSumSet_iff]
  simp only [affineSumProj_ofLp_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, mul_inv_cancel₀ hcard, one_smul, add_sub_cancel]

/-- Closed-form Pythagorean identity for `affineSumProj b y`: for every $y' \in Y$,
$\|y' - y\|^2 = \|\mathrm{proj}_Y(y) - y\|^2 + \|y' - \mathrm{proj}_Y(y)\|^2$. -/
theorem norm_sub_sq_eq_affineSumProj {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E)
    (y y' : PiLp 2 (fun _ : ι ↦ E)) (hy' : y' ∈ affineSumSet ι b) :
    ‖y' - y‖ ^ 2 = ‖affineSumProj b y - y‖ ^ 2 + ‖y' - affineSumProj b y‖ ^ 2 := by
  set p := affineSumProj b y
  have hp : ∑ i, p.ofLp i = b := affineSumProj_mem b y
  have hsum_zero : ∑ i, (y'.ofLp i - p.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, mem_affineSumSet_iff.mp hy', hp, sub_self]
  have horth : ⟪y' - p, p - y⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hconst : ∀ i, p.ofLp i - y.ofLp i =
        (Fintype.card ι : ℝ)⁻¹ • (b - ∑ j, y.ofLp j) := fun i ↦ by
      simp [p, affineSumProj_ofLp_apply]
    simp_rw [PiLp.sub_apply, hconst]
    rw [← sum_inner, hsum_zero, inner_zero_left]
  have hsplit : y' - y = (y' - p) + (p - y) := by abel
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- `affineSumProj b y` minimizes Euclidean distance to $y$ over `affineSumSet ι b`. -/
theorem norm_sub_affineSumProj_le {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E)
    (y y' : PiLp 2 (fun _ : ι ↦ E)) (hy' : y' ∈ affineSumSet ι b) :
    ‖affineSumProj b y - y‖ ≤ ‖y' - y‖ := by
  have h := norm_sub_sq_eq_affineSumProj b y y' hy'
  have hnn : 0 ≤ ‖y' - affineSumProj b y‖ ^ 2 := sq_nonneg _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith)

/-- Uniqueness of the closed-form projection onto `affineSumSet ι b`. -/
theorem eq_affineSumProj_of_norm_le {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E)
    (y y' : PiLp 2 (fun _ : ι ↦ E)) (hy' : y' ∈ affineSumSet ι b)
    (hle : ‖y' - y‖ ≤ ‖affineSumProj b y - y‖) :
    y' = affineSumProj b y := by
  have hpyth := norm_sub_sq_eq_affineSumProj b y y' hy'
  have hsq : ‖y' - y‖ ^ 2 ≤ ‖affineSumProj b y - y‖ ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact hle)
  have hzero : ‖y' - affineSumProj b y‖ ^ 2 ≤ 0 := by linarith
  have heq0 : ‖y' - affineSumProj b y‖ = 0 := by
    nlinarith [sq_nonneg ‖y' - affineSumProj b y‖, norm_nonneg (y' - affineSumProj b y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp heq0)

theorem isMinOn_proxObjective_affineSumProj {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E) {γ : ℝ} (hγ : 0 < γ)
    (y : PiLp 2 (fun _ : ι ↦ E)) :
    IsMinOn (proxObjective (VariationalAnalysis.charIndicator (affineSumSet ι b)) γ y) Set.univ
      (affineSumProj b y) :=
  (isMinOn_proxObjective_charIndicator_iff hγ y (affineSumProj b y)
    (affineSumProj_mem b y)).mpr (fun x hx ↦ norm_sub_affineSumProj_le b y x hx)

end AffineSumProjection

/-! ### Canonical Two-Block Problem and Standard ADMM Iteration -/

section TwoBlock

/-- Canonical two-block linearly constrained optimization problem
$\min_{(x, z)} \{ f(x) + h(z) \mid A x + B z = b,\; x \in X,\; z \in Z \}$
from Eq. (2) (`main.tex` lines 245--248). -/
structure TwoBlockProblem (XType ZType YType : Type*)
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType] where
  /-- Objective component on the first primal block $x$. -/
  f : XType → ℝ
  /-- Objective component on the second primal block $z$. -/
  h : ZType → ℝ
  /-- Constraint domain of the first primal block $x$. -/
  X : Set XType
  /-- Constraint domain of the second primal block $z$. -/
  Z : Set ZType
  /-- Linear coupling operator on $x$. -/
  A : XType →ₗ[ℝ] YType
  /-- Linear coupling operator on $z$. -/
  B : ZType →ₗ[ℝ] YType
  /-- Right-hand side vector of the linear coupling constraint. -/
  b : YType

/-- Primal feasibility $A x + B z = b \land x \in X \land z \in Z$ in `TwoBlockProblem`. -/
def TwoBlockProblem.IsFeasible {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (x : XType) (z : ZType) : Prop :=
  p.A x + p.B z = p.b ∧ x ∈ p.X ∧ z ∈ p.Z

theorem TwoBlockProblem.isFeasible_iff {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (x : XType) (z : ZType) :
    p.IsFeasible x z ↔ p.A x + p.B z = p.b ∧ x ∈ p.X ∧ z ∈ p.Z := by rfl

/-- Total objective $f(x) + h(z)$ of `TwoBlockProblem`. -/
def TwoBlockProblem.objective {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (x : XType) (z : ZType) : ℝ :=
  p.f x + p.h z

@[simp]
theorem TwoBlockProblem.objective_apply {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (x : XType) (z : ZType) :
    p.objective x z = p.f x + p.h z := by rfl

/-- Global optimality of $(x, z)$ for `TwoBlockProblem`. -/
def TwoBlockProblem.IsOptimal {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (x : XType) (z : ZType) : Prop :=
  p.IsFeasible x z ∧ ∀ x' z', p.IsFeasible x' z' → p.objective x z ≤ p.objective x' z'

theorem TwoBlockProblem.isOptimal_iff {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [AddCommGroup YType] [Module ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (x : XType) (z : ZType) :
    p.IsOptimal x z ↔
      p.IsFeasible x z ∧ ∀ x' z', p.IsFeasible x' z' → p.objective x z ≤ p.objective x' z' := by
  rfl

/-- The augmented Lagrangian
$L_\rho(x, z, \lambda) = f(x) + h(z) + \langle \lambda, A x + B z - b \rangle
  + \frac{\rho}{2}\|A x + B z - b\|^2$
associated with `TwoBlockProblem` (`main.tex` lines 250--255). -/
noncomputable def TwoBlockProblem.augLagrangian {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [NormedAddCommGroup YType] [InnerProductSpace ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (ρ : ℝ) (x : XType) (z : ZType) (lam : YType) : ℝ :=
  p.f x + p.h z + ⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2

theorem TwoBlockProblem.augLagrangian_def {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [NormedAddCommGroup YType] [InnerProductSpace ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (ρ : ℝ) (x : XType) (z : ZType) (lam : YType) :
    p.augLagrangian ρ x z lam =
      p.f x + p.h z + ⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 := by
  rfl

/-- One standard ADMM iteration Eq. (4) (`main.tex` lines 258--267), updating
$x^{k+1} \in \arg\min_{x \in X} L_\rho(x, z^k, \lambda^k)$,
$z^{k+1} \in \arg\min_{z \in Z} L_\rho(x^{k+1}, z, \lambda^k)$, and
$\lambda^{k+1} = \lambda^k + \rho(A x^{k+1} + B z^{k+1} - b)$. -/
def TwoBlockProblem.IsADMMStep {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [NormedAddCommGroup YType] [InnerProductSpace ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (ρ : ℝ) (cur next : XType × ZType × YType) : Prop :=
  next.1 ∈ p.X ∧
    IsMinOn (fun x ↦ p.augLagrangian ρ x cur.2.1 cur.2.2) p.X next.1 ∧
    next.2.1 ∈ p.Z ∧
    IsMinOn (fun z ↦ p.augLagrangian ρ next.1 z cur.2.2) p.Z next.2.1 ∧
    next.2.2 = cur.2.2 + ρ • (p.A next.1 + p.B next.2.1 - p.b)

theorem TwoBlockProblem.isADMMStep_iff {XType ZType YType : Type*}
    [AddCommGroup XType] [Module ℝ XType] [AddCommGroup ZType] [Module ℝ ZType]
    [NormedAddCommGroup YType] [InnerProductSpace ℝ YType]
    (p : TwoBlockProblem XType ZType YType) (ρ : ℝ) (cur next : XType × ZType × YType) :
    p.IsADMMStep ρ cur next ↔
      next.1 ∈ p.X ∧
        IsMinOn (fun x ↦ p.augLagrangian ρ x cur.2.1 cur.2.2) p.X next.1 ∧
        next.2.1 ∈ p.Z ∧
        IsMinOn (fun z ↦ p.augLagrangian ρ next.1 z cur.2.2) p.Z next.2.1 ∧
        next.2.2 = cur.2.2 + ρ • (p.A next.1 + p.B next.2.1 - p.b) := by rfl

end TwoBlock

/-! ### Multiblock Problem (MBP) and Coupling Hypergraph -/

section Multiblock

/-- The Multiblock Problem (MBP) formulation Eq. (5) (`main.tex` lines
315--332): $n$ block variables $(x_i)_{i \in \iota}$ with composite objectives $f_i(x_i) + g_i(x_i)$
coupled by $m$ sparse linear block constraints $\sum_{i \in S_k} A^k_i(x_i) = b^k$ with
$|S_k| \ge 2$. -/
structure MultiblockProblem (ι κ : Type*) (X : ι → Type*) (Y : κ → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)] where
  /-- Smooth objective component $f_i$ on block $i$. -/
  f : ∀ i, X i → ℝ
  /-- Nonsmooth / proximal-friendly extended-real component $g_i$ on block $i$. -/
  g : ∀ i, X i → EReal
  /-- Subset $S_k$ of variable blocks coupled by block constraint $k$. -/
  S : κ → Finset ι
  /-- Standing assumption $|S_k| \ge 2$ (`main.tex` line 331). -/
  card_S_ge_two : ∀ k, 2 ≤ (S k).card
  /-- Linear operator $A^k_i : X_i \to Y_k$ for constraint $k$ and block $i$. -/
  A : ∀ k i, X i →ₗ[ℝ] Y k
  /-- Right-hand side $b^k \in Y_k$ of block constraint $k$. -/
  b : ∀ k, Y k

/-- Satisfaction of all linear block constraints $\sum_{i \in S_k} A^k_i(x_i) = b^k$. -/
def MultiblockProblem.IsConstraintFeasible {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) : Prop :=
  ∀ k, ∑ i ∈ mbp.S k, mbp.A k i (x i) = mbp.b k

theorem MultiblockProblem.isConstraintFeasible_iff {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) :
    mbp.IsConstraintFeasible x ↔ ∀ k, ∑ i ∈ mbp.S k, mbp.A k i (x i) = mbp.b k := by
  rfl

/-- Extended-real composite objective $\sum_{i} (f_i(x_i) + g_i(x_i))$ of `MultiblockProblem`. -/
noncomputable def MultiblockProblem.objective {ι κ : Type*} [Fintype ι]
    {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) : EReal :=
  ∑ i, ((mbp.f i (x i) : EReal) + mbp.g i (x i))

theorem MultiblockProblem.objective_def {ι κ : Type*} [Fintype ι]
    {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) :
    mbp.objective x = ∑ i, ((mbp.f i (x i) : EReal) + mbp.g i (x i)) := by
  rfl

/-- Full primal feasibility (linear block constraints plus effective domain $g_i(x_i) \ne \top$). -/
def MultiblockProblem.IsFeasible {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) : Prop :=
  mbp.IsConstraintFeasible x ∧ ∀ i, mbp.g i (x i) ≠ ⊤

theorem MultiblockProblem.isFeasible_iff {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) :
    mbp.IsFeasible x ↔ mbp.IsConstraintFeasible x ∧ ∀ i, mbp.g i (x i) ≠ ⊤ := by
  rfl

/-- Global optimality of $x$ for `MultiblockProblem`. -/
def MultiblockProblem.IsOptimal {ι κ : Type*} [Fintype ι] {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) : Prop :=
  mbp.IsConstraintFeasible x ∧
    ∀ x', mbp.IsConstraintFeasible x' → mbp.objective x ≤ mbp.objective x'

theorem MultiblockProblem.isOptimal_iff {ι κ : Type*} [Fintype ι] {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (x : ∀ i, X i) :
    mbp.IsOptimal x ↔
      mbp.IsConstraintFeasible x ∧
        ∀ x', mbp.IsConstraintFeasible x' → mbp.objective x ≤ mbp.objective x' := by
  rfl

/-- The coupling hypergraph on block variables $\iota$ induced by the constraint supports $S_k$
(`main.tex` lines 194, 372, 390). -/
def MultiblockProblem.couplingHypergraph {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) : Hypergraph ι where
  vertexSet := Set.univ
  edgeSet := Set.range (fun k ↦ (mbp.S k : Set ι))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp] theorem MultiblockProblem.couplingHypergraph_vertexSet {ι κ : Type*}
    {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) :
    mbp.couplingHypergraph.vertexSet = Set.univ := by
  rfl

theorem MultiblockProblem.mem_couplingHypergraph_edgeSet_iff {ι κ : Type*}
    {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (s : Set ι) :
    s ∈ mbp.couplingHypergraph.edgeSet ↔ ∃ k, (mbp.S k : Set ι) = s := by
  rfl

end Multiblock

/-! ### Graph-Based Pairwise Coupled Formulation -/

section GraphFormulation

/-- Graph-based optimization formulation Eq. (9) (`main.tex` lines
487--493) on an undirected simple graph $G = (V, E)$, where vertices carry composite objectives
$f_v(x_v) + g_v(x_v)$ and edges $e = \{i, j\} \in E$ carry pairwise linear constraints
$Q^e_i(x_i) + Q^e_j(x_j) = b^e$. -/
structure GraphProblem (V : Type*) (G : SimpleGraph V)
    (X : V → Type*) (Ye : G.edgeSet → Type*)
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)] where
  /-- Smooth nodal objective $f_v$. -/
  f : ∀ v, X v → ℝ
  /-- Nonsmooth / indicator nodal objective $g_v$. -/
  g : ∀ v, X v → EReal
  /-- Endpoint linear operator $Q^e_v : X_v \to Y_e$ for edge $e$ and vertex $v$. -/
  Q : ∀ (e : G.edgeSet) (v : V), X v →ₗ[ℝ] Ye e
  /-- Right-hand side $b^e \in Y_e$ for edge $e$. -/
  b : ∀ e : G.edgeSet, Ye e

/-- Satisfaction of all pairwise edge constraints $Q^e_i(x_i) + Q^e_j(x_j) = b^e$ for
$e = \{i, j\} \in E$ (Eq. (9b)). -/
def GraphProblem.IsEdgeFeasible {V : Type*} {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) : Prop :=
  ∀ (e : G.edgeSet) (i j : V), (e : Sym2 V) = s(i, j) →
    gp.Q e i (x i) + gp.Q e j (x j) = gp.b e

theorem GraphProblem.isEdgeFeasible_def {V : Type*} {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) :
    gp.IsEdgeFeasible x =
      (∀ (e : G.edgeSet) (i j : V), (e : Sym2 V) = s(i, j) →
        gp.Q e i (x i) + gp.Q e j (x j) = gp.b e) := by
  rfl

/-- Because addition in `Ye e` is commutative, checking one endpoint ordering of each undirected
edge suffices for `GraphProblem.IsEdgeFeasible`. -/
theorem GraphProblem.isEdgeFeasible_of_adj {V : Type*} {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v)
    (h : ∀ ⦃i j : V⦄ (hadj : G.Adj i j),
      gp.Q ⟨s(i, j), hadj⟩ i (x i) + gp.Q ⟨s(i, j), hadj⟩ j (x j) = gp.b ⟨s(i, j), hadj⟩) :
    gp.IsEdgeFeasible x := by
  intro ⟨e, he⟩ i j hij
  subst hij
  exact h (G.mem_edgeSet.mp he)

/-- Extended-real nodal objective $\sum_{v \in V} (f_v(x_v) + g_v(x_v))$ of `GraphProblem`. -/
noncomputable def GraphProblem.objective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) : EReal :=
  ∑ v, ((gp.f v (x v) : EReal) + gp.g v (x v))

theorem GraphProblem.objective_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) :
    gp.objective x = ∑ v, ((gp.f v (x v) : EReal) + gp.g v (x v)) := by
  rfl

/-- Full primal feasibility (edge equations plus effective domain $g_v(x_v) \ne \top$). -/
def GraphProblem.IsFeasible {V : Type*} {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) : Prop :=
  gp.IsEdgeFeasible x ∧ ∀ v, gp.g v (x v) ≠ ⊤

theorem GraphProblem.isFeasible_iff {V : Type*} {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) :
    gp.IsFeasible x ↔ gp.IsEdgeFeasible x ∧ ∀ v, gp.g v (x v) ≠ ⊤ := by
  rfl

/-- Global optimality of $x$ for `GraphProblem`. -/
def GraphProblem.IsOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) : Prop :=
  gp.IsEdgeFeasible x ∧ ∀ x', gp.IsEdgeFeasible x' → gp.objective x ≤ gp.objective x'

theorem GraphProblem.isOptimal_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : V → Type*} {Ye : G.edgeSet → Type*}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (x : ∀ v, X v) :
    gp.IsOptimal x ↔
      gp.IsEdgeFeasible x ∧ ∀ x', gp.IsEdgeFeasible x' → gp.objective x ≤ gp.objective x' := by
  rfl

end GraphFormulation

/-! ### Selective Edge-Subdivision Graph and Partition Carriers -/

section EdgeSubdivisionCarriers

/-- Vertex type $\widehat{V} = V \oplus \{e \in E \mid \sigma(e)_1 = \mathrm{true}\}$ of the graph
obtained by subdividing the selected edges of $G$ (Algorithm 3,
`main.tex` lines 666--694). -/
abbrev SubdivVertex {V : Type*} (G : SimpleGraph V) (σ : G.edgeSet → Bool × Bool) : Type _ :=
  V ⊕ { e : G.edgeSet // (σ e).1 = true }

/-- Partition assignment (`false` for left $\mathrm{L}$, `true` for right $\mathrm{R}$) on
`SubdivVertex G σ` induced by vertex assignment $c : V \to \mathrm{Bool}$ and edge decision map
$\sigma : E \to \mathrm{Bool} \times \mathrm{Bool}$ (Algorithm 3). -/
def subdivSide {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) : SubdivVertex G σ → Bool
  | Sum.inl v => c v
  | Sum.inr e => (σ e.1).2

@[simp]
theorem subdivSide_inl {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) (v : V) :
    subdivSide c σ (Sum.inl v) = c v := by
  rfl

@[simp]
theorem subdivSide_inr {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) (e : { e : G.edgeSet // (σ e).1 = true }) :
    subdivSide c σ (Sum.inr e) = (σ e.1).2 := by
  rfl

/-- Left partition $\mathrm{L} \subseteq \widehat{V}$ (`subdivSide = false`) constructed in
Algorithm 3 (`main.tex` lines 672--686). -/
def leftPart {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) : Set (SubdivVertex G σ) :=
  { w | subdivSide c σ w = false }

/-- Right partition $\mathrm{R} \subseteq \widehat{V}$ (`subdivSide = true`) constructed in
Algorithm 3 (`main.tex` lines 672--686). -/
def rightPart {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) : Set (SubdivVertex G σ) :=
  { w | subdivSide c σ w = true }

@[simp]
theorem mem_leftPart_iff {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    {σ : G.edgeSet → Bool × Bool} {w : SubdivVertex G σ} :
    w ∈ leftPart c σ ↔ subdivSide c σ w = false := by
  rfl

@[simp]
theorem mem_rightPart_iff {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    {σ : G.edgeSet → Bool × Bool} {w : SubdivVertex G σ} :
    w ∈ rightPart c σ ↔ subdivSide c σ w = true := by
  rfl

theorem disjoint_leftPart_rightPart {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) :
    Disjoint (leftPart c σ) (rightPart c σ) := by
  rw [Set.disjoint_left]
  intro w hL hR
  rw [mem_leftPart_iff] at hL
  rw [mem_rightPart_iff] at hR
  exact Bool.false_ne_true (hL.symm.trans hR)

theorem union_leftPart_rightPart {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) :
    leftPart c σ ∪ rightPart c σ = Set.univ := by
  ext w
  simp only [Set.mem_union, mem_leftPart_iff, mem_rightPart_iff, Set.mem_univ, iff_true]
  cases subdivSide c σ w <;> simp

/-- The edge-subdivided graph $\widehat{G} = (\widehat{V}, \widehat{E})$ obtained from $G$ and
$\sigma$: unsubdivided edges ($\sigma(e)_1 = \mathrm{false}$) remain between their original
endpoints, while each subdivided edge $e = \{u, v\}$ ($\sigma(e)_1 = \mathrm{true}$) is replaced
by the two edges $\{u, w_e\}$ and $\{v, w_e\}$ (`main.tex` lines 522, 666--694, 721). -/
def bipartiteConstructedGraph {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) : SimpleGraph (SubdivVertex G σ) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => ∃ h : G.Adj u v, (σ ⟨s(u, v), G.mem_edgeSet.mpr h⟩).1 = false
    | Sum.inl u, Sum.inr e => u ∈ (e.1 : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e.1 : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b hab
    rcases a with u | e <;> rcases b with v | e'
    · rcases hab with ⟨h, hσ⟩
      refine ⟨h.symm, ?_⟩
      have hswap : (⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
          ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
      rwa [hswap]
    · exact hab
    · exact hab
    · exact hab⟩
  loopless := ⟨by
    intro a ha
    cases a with
    | inl u =>
      rcases ha with ⟨h, _⟩
      exact G.loopless.irrefl u h
    | inr e => exact ha⟩

theorem bipartiteConstructedGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (u v : V) :
    (bipartiteConstructedGraph G σ).Adj (Sum.inl u) (Sum.inl v) ↔
      ∃ h : G.Adj u v, (σ ⟨s(u, v), G.mem_edgeSet.mpr h⟩).1 = false := by
  rfl

@[simp]
theorem bipartiteConstructedGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (u : V) (e : { e : G.edgeSet // (σ e).1 = true }) :
    (bipartiteConstructedGraph G σ).Adj (Sum.inl u) (Sum.inr e) ↔ u ∈ (e.1 : Sym2 V) := by
  rfl

@[simp]
theorem bipartiteConstructedGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e : { e : G.edgeSet // (σ e).1 = true }) (v : V) :
    (bipartiteConstructedGraph G σ).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e.1 : Sym2 V) := by
  rfl

@[simp]
theorem bipartiteConstructedGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₁ e₂ : { e : G.edgeSet // (σ e).1 = true }) :
    ¬ (bipartiteConstructedGraph G σ).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  intro h
  exact h

/-- Combinatorial condition for $(c, \sigma)$ to induce a bipartition $(\mathrm{L}, \mathrm{R})$
of `bipartiteConstructedGraph G σ`: unsubdivided edges join opposite sides, and subdivided edges
join vertices on the same side with the new subdivision vertex placed on the opposite side. -/
def IsEdgeBipartization {V : Type*} (G : SimpleGraph V)
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) : Prop :=
  ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
    ((σ e).1 = false → c u ≠ c v) ∧
      ((σ e).1 = true → c u = c v ∧ (σ e).2 = !c u)

theorem isEdgeBipartization_def {V : Type*} (G : SimpleGraph V)
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) :
    IsEdgeBipartization G c σ =
      (∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
        ((σ e).1 = false → c u ≠ c v) ∧
          ((σ e).1 = true → c u = c v ∧ (σ e).2 = !c u)) := by
  rfl

end EdgeSubdivisionCarriers

end Papers.arxiv_2603_19417
