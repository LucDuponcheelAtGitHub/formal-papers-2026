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

public import Papers.arxiv_2604_05196.Defs

/-!
# Section III (Part 1): Discretized Abstraction and Approximate Simulation of the FJ Model

This module formalizes the first half of Section III (*Main Results*) of Yu Xing, Aneesh Raghavan,
Michael T. Schaub, and Karl H. Johansson, *Approximate Simulation-Based Verification of
Compatibility of the Friedkin–Johnsen Model with Binary Observations* (arXiv:2604.05196v3), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_05196.initGridCoord`, `Papers.arxiv_2604_05196.initGridVec`,
  `Papers.arxiv_2604_05196.absInitStates`: the uniform initial-opinion discretization grid
  $\{\frac{1}{2 d_x}, \frac{3}{2 d_x}, \dots, \frac{2 d_x - 1}{2 d_x}\}$ and the lifted abstract
  initial state set $\mathcal{X}^{\mathrm{ab}}_0(d_x)$.
* `Papers.arxiv_2604_05196.stubbornGridCoord`, `Papers.arxiv_2604_05196.absStubbornSet`,
  `Papers.arxiv_2604_05196.absParamSet`: the stubbornness discretization grid
  $\mathcal{L}(d_\lambda) = \{0, \frac{1}{d_\lambda}, \dots, 1\}$, abstract stubbornness space
  $\Theta^{\mathrm{ab}}_\lambda = \mathcal{L}(d_\lambda)^n$, and abstract parameter space
  $\Theta^{\mathrm{ab}} = \Theta^{\mathrm{ab}}_\lambda \times \{W^{\mathrm{ab}}\}$.
* `Papers.arxiv_2604_05196.exists_mem_absInitStates_norm_sub_le`,
  `Papers.arxiv_2604_05196.exists_mem_absStubbornSet_norm_diagonal_sub_le`: metric-net covering
  lemmas showing that every initial state in $\mathrm{dup}(\mathcal{I}^n)$ and stubbornness vector
  in $\mathcal{I}^n$ is within $\frac{\sqrt{n}}{2 d_x}$ (resp. $\frac{1}{2 d_\lambda}$ in $L^2$
  operator norm) of the discretized grids.
* `Papers.arxiv_2604_05196.finite_absInitStates`,
  `Papers.arxiv_2604_05196.finite_absStubbornSet`,
  `Papers.arxiv_2604_05196.finite_absParamSet`,
  `Papers.arxiv_2604_05196.AbsDiscretization`: finiteness of the discretized grids and the
  parameter/initial-state discretization conditions for the abstract transition model
  $\mathcal{T}^{\mathrm{ab}}$.
* `Papers.arxiv_2604_05196.epsX`, `Papers.arxiv_2604_05196.lem_apprx_one_step`,
  `Papers.arxiv_2604_05196.lem_apprx_all_time`, `Papers.arxiv_2604_05196.lem_apprx_sSup`,
  `Papers.arxiv_2604_05196.lem_apprx_sSup_of_absDiscretization`: the per-step approximation error
  $\varepsilon_x = \frac{\|W\| + 1}{2 d_\lambda} + \frac{1}{2 d_x} + \varepsilon_w$, the one-step
  recursive state error bound, and the uniform all-time supremum bound
  $\sup_{t \ge 0} \|x(t) - x^{\mathrm{ab}}(t)\| \le
  \frac{\varepsilon_x \sqrt{n}}{1 - \|(I - \Lambda) W\|}$.
* `Papers.arxiv_2604_05196.nearThresholdFinset`, `Papers.arxiv_2604_05196.ThresholdMargin`:
  the near-threshold agent index set $\mathcal{V}(x, \eta) = \{i \in \mathcal{V} :
  |x_i - \gamma| \le \eta\}$ and the reachable-trajectory threshold margin condition
  $|\mathcal{V}(\check{x}_{1:n}, \sqrt{2\delta})| \le \delta n / 2$.
* `Papers.arxiv_2604_05196.thm_apprx_simul`,
  `Papers.arxiv_2604_05196.thm_apprx_simul_of_absDiscretization`,
  `Papers.arxiv_2604_05196.approxSimulates_abs_to_concrete`,
  `Papers.arxiv_2604_05196.not_thm_apprx_simul_without_stochastic_W_ab`: the $\delta$-approximate
  simulation theorem $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \preceq_\delta
  \mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$, its
  symmetric counterpart when the abstract trajectory satisfies the threshold margin condition, and
  a counterexample showing necessity of $W^{\mathrm{ab}} \in \mathcal{S}_n$ (Assumption 1, item 3).

## Source correspondence

* Section III, Assumption 1 (`root.tex`, lines 297–335, Equation (4)): `initGridCoord`,
  `initGridVec`, `absInitStates`, `stubbornGridCoord`, `absStubbornSet`, `absParamSet`,
  `finite_absInitStates`, `finite_absParamSet`, `AbsDiscretization`.
* Section III, Lemma 1 and Remark 3 (`root.tex`, lines 339–388, Equations (5)–(8)): `epsX`,
  `norm_fjMatrix_sub_le`, `norm_fjTrajectory_succ_sub_le`, `lem_apprx_one_step`,
  `lem_apprx_all_time`, `lem_apprx_sSup`, `lem_apprx_one_step_of_absDiscretization`,
  `lem_apprx_sSup_of_absDiscretization`.
* Section III, Near-Threshold Index Set, Assumption 2, and Theorem 1 (`root.tex`, lines 390–435,
  Equations (9)–(11)): `nearThresholdFinset`, `ThresholdMargin`,
  `normHammingDist_quantize_le_of_norm_sub_le`, `norm_fstHalf_fjStatePath_sub_le_delta_sqrt`,
  `thm_apprx_simul`, `thm_apprx_simul_of_absDiscretization`, `approxSimulates_abs_to_concrete`,
  `not_thm_apprx_simul_without_stochastic_W_ab`.
-/

public section

namespace Papers.arxiv_2604_05196

open Finset
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Discretization Grids and Assumption 1 -/

/-- The scalar midpoint discretization grid
$\{\frac{1}{2 d_x}, \frac{3}{2 d_x}, \dots, \frac{2 d_x - 1}{2 d_x}\} \subseteq [0, 1]$ for initial
opinions with resolution parameter $d_x \in \mathbb{N}$. -/
@[expose] def initGridCoord (dx : ℕ) : Set ℝ :=
  {r : ℝ | ∃ k < dx, r = (2 * (k : ℝ) + 1) / (2 * (dx : ℝ))}

theorem initGridCoord_def (dx : ℕ) :
    initGridCoord dx = {r : ℝ | ∃ k < dx, r = (2 * (k : ℝ) + 1) / (2 * (dx : ℝ))} := rfl

@[simp, grind =]
theorem mem_initGridCoord_iff {dx : ℕ} {r : ℝ} :
    r ∈ initGridCoord dx ↔ ∃ k < dx, r = (2 * (k : ℝ) + 1) / (2 * (dx : ℝ)) := Iff.rfl

/-- The $n$-dimensional initial-opinion grid
$\{\frac{1}{2 d_x}, \frac{3}{2 d_x}, \dots, \frac{2 d_x - 1}{2 d_x}\}^n \subseteq \mathbb{R}^n$. -/
@[expose] def initGridVec (n dx : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ initGridCoord dx}

theorem initGridVec_def (n dx : ℕ) :
    initGridVec n dx = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ initGridCoord dx} := rfl

@[simp, grind =]
theorem mem_initGridVec_iff {n dx : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ initGridVec n dx ↔ ∀ i : Fin n, x i ∈ initGridCoord dx := Iff.rfl

/-- The abstract initial state grid
$\mathcal{X}^{\mathrm{ab}}_0(d_x) = \mathrm{dup}(\{\frac{1}{2 d_x}, \frac{3}{2 d_x}, \dots,
\frac{2 d_x - 1}{2 d_x}\}^n) \subseteq \mathbb{R}^{2n}$. -/
@[expose] def absInitStates (n dx : ℕ) : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  dupSet (initGridVec n dx)

theorem absInitStates_def (n dx : ℕ) :
    absInitStates n dx = dupSet (initGridVec n dx) := rfl

@[simp, grind =]
theorem mem_absInitStates_iff {n dx : ℕ} {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    xchk ∈ absInitStates n dx ↔ ∃ x ∈ initGridVec n dx, dupVec x = xchk := Iff.rfl

/-- The scalar stubbornness discretization grid
$\mathcal{L}(d_\lambda) = \{0, \frac{1}{d_\lambda}, \dots, \frac{d_\lambda - 1}{d_\lambda}, 1\}
\subseteq [0, 1]$ with resolution parameter $d_\lambda \in \mathbb{N}$. -/
@[expose] def stubbornGridCoord (dlambda : ℕ) : Set ℝ :=
  {r : ℝ | ∃ k ≤ dlambda, r = (k : ℝ) / (dlambda : ℝ)}

theorem stubbornGridCoord_def (dlambda : ℕ) :
    stubbornGridCoord dlambda = {r : ℝ | ∃ k ≤ dlambda, r = (k : ℝ) / (dlambda : ℝ)} := rfl

@[simp, grind =]
theorem mem_stubbornGridCoord_iff {dlambda : ℕ} {r : ℝ} :
    r ∈ stubbornGridCoord dlambda ↔ ∃ k ≤ dlambda, r = (k : ℝ) / (dlambda : ℝ) := Iff.rfl

/-- The $n$-agent discretized stubbornness parameter set
$\Theta^{\mathrm{ab}}_\lambda = \mathcal{L}(d_\lambda)^n$. -/
@[expose] def absStubbornSet (n dlambda : ℕ) : Set (Fin n → ℝ) :=
  {lam | ∀ i : Fin n, lam i ∈ stubbornGridCoord dlambda}

theorem absStubbornSet_def (n dlambda : ℕ) :
    absStubbornSet n dlambda =
      {lam : Fin n → ℝ | ∀ i : Fin n, lam i ∈ stubbornGridCoord dlambda} := rfl

@[simp, grind =]
theorem mem_absStubbornSet_iff {n dlambda : ℕ} {lam : Fin n → ℝ} :
    lam ∈ absStubbornSet n dlambda ↔ ∀ i : Fin n, lam i ∈ stubbornGridCoord dlambda := Iff.rfl

/-- The abstract parameter set
$\Theta^{\mathrm{ab}} = \Theta^{\mathrm{ab}}_\lambda \times \{W^{\mathrm{ab}}\}$ with stubbornness
resolution $d_\lambda$ and fixed abstract weight matrix $W^{\mathrm{ab}}$. -/
@[expose] def absParamSet (n dlambda : ℕ) (W_ab : Matrix (Fin n) (Fin n) ℝ) : Set (FJParams n) :=
  {θ | θ.1 ∈ absStubbornSet n dlambda ∧ θ.2 = W_ab}

theorem absParamSet_def (n dlambda : ℕ) (W_ab : Matrix (Fin n) (Fin n) ℝ) :
    absParamSet n dlambda W_ab =
      {θ : FJParams n | θ.1 ∈ absStubbornSet n dlambda ∧ θ.2 = W_ab} := rfl

@[simp, grind =]
theorem mem_absParamSet_iff {n dlambda : ℕ} {W_ab : Matrix (Fin n) (Fin n) ℝ} {θ : FJParams n} :
    θ ∈ absParamSet n dlambda W_ab ↔ θ.1 ∈ absStubbornSet n dlambda ∧ θ.2 = W_ab := Iff.rfl

/-- Every coordinate in the midpoint grid `initGridCoord dx` lies in $[0, 1]$. -/
theorem initGridCoord_subset_Icc {dx : ℕ} : initGridCoord dx ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro r ⟨k, hk, rfl⟩
  have hdx_pos : (0 : ℝ) < 2 * (dx : ℝ) := by
    have : 0 < dx := Nat.zero_lt_of_lt hk
    positivity
  have hk1 : (k : ℝ) + 1 ≤ (dx : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  constructor
  · positivity
  · rw [div_le_one hdx_pos]
    linarith

/-- Every vector in `initGridVec n dx` belongs to the unit cube $\mathcal{I}^n$. -/
theorem initGridVec_subset_unitCube {n dx : ℕ} : initGridVec n dx ⊆ UnitCube n :=
  fun _ hx i ↦ initGridCoord_subset_Icc (hx i)

/-- Every abstract initial state in $\mathcal{X}^{\mathrm{ab}}_0(d_x)$ belongs to
$\mathrm{dup}(\mathcal{I}^n)$. -/
theorem absInitStates_subset_dupSet_unitCube {n dx : ℕ} :
    absInitStates n dx ⊆ dupSet (UnitCube n) :=
  Set.image_mono initGridVec_subset_unitCube

/-- Every abstract initial state in $\mathcal{X}^{\mathrm{ab}}_0(d_x)$ belongs to the $2n$-cube
$\mathcal{I}^{2n}$. -/
theorem absInitStates_subset_unitCube2 {n dx : ℕ} : absInitStates n dx ⊆ UnitCube2 n := by
  rintro _ ⟨x, hx, rfl⟩
  exact dupVec_mem_unitCube2_iff.mpr (initGridVec_subset_unitCube hx)

/-- For $d_\lambda \ge 1$, every point of $\mathcal{L}(d_\lambda)$ lies in $[0, 1]$. -/
theorem stubbornGridCoord_subset_Icc {dlambda : ℕ} (hd : 1 ≤ dlambda) :
    stubbornGridCoord dlambda ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro r ⟨k, hk, rfl⟩
  have hd_pos : (0 : ℝ) < (dlambda : ℝ) := by positivity
  have hk' : (k : ℝ) ≤ (dlambda : ℝ) := by exact_mod_cast hk
  exact ⟨by positivity, (div_le_one hd_pos).mpr hk'⟩

/-- For $d_\lambda \ge 1$, every vector $\lambda^{\mathrm{ab}} \in \Theta^{\mathrm{ab}}_\lambda$
has entries in $[0, 1]$. -/
theorem absStubbornSet_subset_Icc {n dlambda : ℕ} (hd : 1 ≤ dlambda) {lam : Fin n → ℝ}
    (hlam : lam ∈ absStubbornSet n dlambda) (i : Fin n) :
    lam i ∈ Set.Icc (0 : ℝ) 1 :=
  stubbornGridCoord_subset_Icc hd (hlam i)

/-- If $d_\lambda \ge 1$ and $W^{\mathrm{ab}} \in \mathcal{S}_n$, then the abstract parameter set
$\Theta^{\mathrm{ab}}$ is contained in the admissible FJ parameter space
$\Theta = \mathcal{I}^n \times \mathcal{S}_n$. -/
theorem absParamSet_subset_fjParamSet {n dlambda : ℕ} (hd : 1 ≤ dlambda)
    {W_ab : Matrix (Fin n) (Fin n) ℝ} (hW : W_ab ∈ StochasticMatrices n) :
    absParamSet n dlambda W_ab ⊆ FJParamSet n := by
  rintro θ ⟨hlam, hW_eq⟩
  exact ⟨absStubbornSet_subset_Icc hd hlam, hW_eq.symm ▸ hW⟩

/-- For $d_x \ge 1$, the midpoint grid `initGridCoord dx` is a $\frac{1}{2 d_x}$-net of $[0, 1]$. -/
theorem exists_mem_initGridCoord_abs_sub_le {dx : ℕ} (hdx : 1 ≤ dx) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ initGridCoord dx, |u - v| ≤ 1 / (2 * (dx : ℝ)) := by
  let k : ℕ := min (dx - 1) ⌊u * (dx : ℝ)⌋₊
  have hk_lt : k < dx :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hdx) Nat.one_pos)
  refine ⟨(2 * (k : ℝ) + 1) / (2 * (dx : ℝ)), ⟨k, hk_lt, rfl⟩, ?_⟩
  have hdx_pos : (0 : ℝ) < (dx : ℝ) := by positivity
  have h2dx_pos : (0 : ℝ) < 2 * (dx : ℝ) := by positivity
  have hudx_nonneg : 0 ≤ u * (dx : ℝ) := mul_nonneg hu.1 (le_of_lt hdx_pos)
  have hk_bounds : (k : ℝ) ≤ u * (dx : ℝ) ∧ u * (dx : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases hle : ⌊u * (dx : ℝ)⌋₊ ≤ dx - 1
    · have hk_eq : k = ⌊u * (dx : ℝ)⌋₊ := Nat.min_eq_right hle
      rw [hk_eq]
      exact ⟨Nat.floor_le hudx_nonneg, le_of_lt (Nat.lt_floor_add_one (u * (dx : ℝ)))⟩
    · push Not at hle
      have hk_eq : k = dx - 1 := Nat.min_eq_left (le_of_lt hle)
      rw [hk_eq]
      have hcast : ((dx - 1 : ℕ) : ℝ) = (dx : ℝ) - 1 := by simp [Nat.cast_sub hdx]
      rw [hcast]
      constructor
      · have hdx_le_floor : dx ≤ ⌊u * (dx : ℝ)⌋₊ := Nat.le_of_pred_lt hle
        have hdx_le_udx : (dx : ℝ) ≤ u * (dx : ℝ) :=
          le_trans (by exact_mod_cast hdx_le_floor) (Nat.floor_le hudx_nonneg)
        linarith
      · nlinarith [hu.2]
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ h2dx_pos]
    have h1 : (2 * (k : ℝ) + 1) / (2 * (dx : ℝ)) * (2 * (dx : ℝ)) = 2 * (k : ℝ) + 1 :=
      div_mul_cancel₀ _ (ne_of_gt h2dx_pos)
    nlinarith [hk_bounds.1, hk_bounds.2, h1]
  · rw [le_div_iff₀ h2dx_pos]
    have h1 : (2 * (k : ℝ) + 1) / (2 * (dx : ℝ)) * (2 * (dx : ℝ)) = 2 * (k : ℝ) + 1 :=
      div_mul_cancel₀ _ (ne_of_gt h2dx_pos)
    nlinarith [hk_bounds.1, hk_bounds.2, h1]

/-- For $d_x \ge 1$, every vector $x \in \mathcal{I}^n$ can be approximated by a grid vector
$x^{\mathrm{ab}} \in \mathrm{initGridVec}\,n\,d_x$ within Euclidean distance
$\frac{\sqrt{n}}{2 d_x}$. -/
theorem exists_mem_initGridVec_norm_sub_le {n dx : ℕ} (hdx : 1 ≤ dx)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ UnitCube n) :
    ∃ x_ab ∈ initGridVec n dx, ‖x - x_ab‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := by
  choose f hf_mem hf_dist using fun i : Fin n ↦
    exists_mem_initGridCoord_abs_sub_le hdx (hx i)
  let x_ab : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  refine ⟨x_ab, fun i ↦ hf_mem i, ?_⟩
  have h2dx_pos : (0 : ℝ) ≤ 1 / (2 * (dx : ℝ)) := by positivity
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin n, ‖(x - x_ab) i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin n, (1 / (2 * (dx : ℝ))) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        change ‖x i - f i‖ ^ 2 ≤ (1 / (2 * (dx : ℝ))) ^ 2
        rw [Real.norm_eq_abs]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg h2dx_pos] using hf_dist i)
    _ = Real.sqrt ((n : ℝ) * (1 / (2 * (dx : ℝ))) ^ 2) := by simp
    _ = Real.sqrt (n : ℝ) * Real.sqrt ((1 / (2 * (dx : ℝ))) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := by
        rw [Real.sqrt_sq h2dx_pos, mul_one_div]

/-- For $d_x \ge 1$, every concrete initial state $\check{x} \in \mathrm{dup}(\mathcal{I}^n)$ can
be approximated by an abstract initial state $\check{x}^{\mathrm{ab}} \in
\mathcal{X}^{\mathrm{ab}}_0(d_x)$ with $\|\check{x}_{1:n} - \check{x}^{\mathrm{ab}}_{1:n}\| \le
\frac{\sqrt{n}}{2 d_x}$. -/
theorem exists_mem_absInitStates_norm_sub_le {n dx : ℕ} (hdx : 1 ≤ dx)
    {xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxchk : xchk ∈ dupSet (UnitCube n)) :
    ∃ xchk_ab ∈ absInitStates n dx,
      ‖fstHalf xchk - fstHalf xchk_ab‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := by
  obtain ⟨x_ab, hx_ab, hdist⟩ :=
    exists_mem_initGridVec_norm_sub_le hdx (fstHalf_mem_of_mem_dupSet hxchk)
  refine ⟨dupVec x_ab, ⟨x_ab, hx_ab, rfl⟩, ?_⟩
  simpa using hdist

/-- For $d_\lambda \ge 1$, the grid $\mathcal{L}(d_\lambda)$ is a $\frac{1}{2 d_\lambda}$-net of
$[0, 1]$. -/
theorem exists_mem_stubbornGridCoord_abs_sub_le {dlambda : ℕ} (hd : 1 ≤ dlambda) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ stubbornGridCoord dlambda, |u - v| ≤ 1 / (2 * (dlambda : ℝ)) := by
  let k : ℕ := min dlambda ⌊u * (dlambda : ℝ) + 1 / 2⌋₊
  have hk_le : k ≤ dlambda := Nat.min_le_left _ _
  refine ⟨(k : ℝ) / (dlambda : ℝ), ⟨k, hk_le, rfl⟩, ?_⟩
  have hd_pos : (0 : ℝ) < (dlambda : ℝ) := by positivity
  have h2d_pos : (0 : ℝ) < 2 * (dlambda : ℝ) := by positivity
  have harg_nonneg : 0 ≤ u * (dlambda : ℝ) + 1 / 2 := by
    have : 0 ≤ u * (dlambda : ℝ) := mul_nonneg hu.1 (le_of_lt hd_pos)
    linarith
  have hk_bounds :
      (k : ℝ) ≤ u * (dlambda : ℝ) + 1 / 2 ∧ u * (dlambda : ℝ) + 1 / 2 ≤ (k : ℝ) + 1 := by
    by_cases hle : ⌊u * (dlambda : ℝ) + 1 / 2⌋₊ ≤ dlambda
    · have hk_eq : k = ⌊u * (dlambda : ℝ) + 1 / 2⌋₊ := Nat.min_eq_right hle
      rw [hk_eq]
      exact ⟨Nat.floor_le harg_nonneg, le_of_lt (Nat.lt_floor_add_one _)⟩
    · push Not at hle
      have hk_eq : k = dlambda := Nat.min_eq_left (le_of_lt hle)
      rw [hk_eq]
      constructor
      · exact le_trans (by exact_mod_cast le_of_lt hle) (Nat.floor_le harg_nonneg)
      · nlinarith [hu.2]
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ h2d_pos]
    have h1 : (k : ℝ) / (dlambda : ℝ) * (2 * (dlambda : ℝ)) = 2 * (k : ℝ) := by
      calc (k : ℝ) / (dlambda : ℝ) * (2 * (dlambda : ℝ))
          = 2 * ((k : ℝ) / (dlambda : ℝ) * (dlambda : ℝ)) := by ring
        _ = 2 * (k : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)]
    nlinarith [hk_bounds.1, hk_bounds.2, h1]
  · rw [le_div_iff₀ h2d_pos]
    have h1 : (k : ℝ) / (dlambda : ℝ) * (2 * (dlambda : ℝ)) = 2 * (k : ℝ) := by
      calc (k : ℝ) / (dlambda : ℝ) * (2 * (dlambda : ℝ))
          = 2 * ((k : ℝ) / (dlambda : ℝ) * (dlambda : ℝ)) := by ring
        _ = 2 * (k : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)]
    nlinarith [hk_bounds.1, hk_bounds.2, h1]

/-- For $d_\lambda \ge 1$, every stubbornness vector $\lambda \in \mathcal{I}^n$ can be
approximated by $\lambda^{\mathrm{ab}} \in \Theta^{\mathrm{ab}}_\lambda$ such that
$\|\mathrm{diag}(\lambda) - \mathrm{diag}(\lambda^{\mathrm{ab}})\| \le \frac{1}{2 d_\lambda}$ in
the $L^2$ operator norm. -/
theorem exists_mem_absStubbornSet_norm_diagonal_sub_le {n dlambda : ℕ} (hd : 1 ≤ dlambda)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ lam_ab ∈ absStubbornSet n dlambda,
      ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ ≤
        1 / (2 * (dlambda : ℝ)) := by
  choose lam_ab hlam_ab_mem hlam_ab_dist using fun i : Fin n ↦
    exists_mem_stubbornGridCoord_abs_sub_le hd (hlam i)
  refine ⟨lam_ab, hlam_ab_mem, ?_⟩
  have h2d_nonneg : (0 : ℝ) ≤ 1 / (2 * (dlambda : ℝ)) := by positivity
  have hdiag : (Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab =
      Matrix.diagonal (lam - lam_ab) := Matrix.diagonal_sub lam lam_ab
  rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg h2d_nonneg]
  intro i
  simpa [Real.norm_eq_abs] using hlam_ab_dist i

/-- The scalar midpoint discretization grid `initGridCoord dx` is finite. -/
theorem finite_initGridCoord (dx : ℕ) : (initGridCoord dx).Finite := by
  have hsub : initGridCoord dx ⊆
      (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / (2 * (dx : ℝ))) '' Set.Iio dx := by
    rintro r ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  exact ((Set.finite_Iio dx).image _).subset hsub

/-- The $n$-dimensional initial-opinion grid `initGridVec n dx` is finite. -/
theorem finite_initGridVec (n dx : ℕ) : (initGridVec n dx).Finite := by
  have hfin : (Set.univ.pi (fun _ : Fin n ↦ initGridCoord dx)).Finite :=
    Set.Finite.pi (fun _ ↦ finite_initGridCoord dx)
  have hsub : initGridVec n dx ⊆
      WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin n ↦ initGridCoord dx) := by
    intro x hx
    refine ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩
  exact (hfin.image _).subset hsub

/-- The abstract initial state set $\mathcal{X}^{\mathrm{ab}}_0(d_x)$ is finite. -/
theorem finite_absInitStates (n dx : ℕ) : (absInitStates n dx).Finite :=
  (finite_initGridVec n dx).image dupVec

/-- The scalar stubbornness discretization grid $\mathcal{L}(d_\lambda)$ is finite. -/
theorem finite_stubbornGridCoord (dlambda : ℕ) : (stubbornGridCoord dlambda).Finite := by
  have hsub : stubbornGridCoord dlambda ⊆
      (fun k : ℕ ↦ (k : ℝ) / (dlambda : ℝ)) '' Set.Iic dlambda := by
    rintro r ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  exact ((Set.finite_Iic dlambda).image _).subset hsub

/-- The abstract stubbornness set $\Theta^{\mathrm{ab}}_\lambda = \mathcal{L}(d_\lambda)^n$ is
finite. -/
theorem finite_absStubbornSet (n dlambda : ℕ) : (absStubbornSet n dlambda).Finite := by
  have hfin : (Set.univ.pi (fun _ : Fin n ↦ stubbornGridCoord dlambda)).Finite :=
    Set.Finite.pi (fun _ ↦ finite_stubbornGridCoord dlambda)
  exact hfin.subset fun _ h i _ ↦ h i

/-- The abstract parameter set
$\Theta^{\mathrm{ab}} = \Theta^{\mathrm{ab}}_\lambda \times \{W^{\mathrm{ab}}\}$ is finite. -/
theorem finite_absParamSet (n dlambda : ℕ) (W_ab : Matrix (Fin n) (Fin n) ℝ) :
    (absParamSet n dlambda W_ab).Finite := by
  have hfin : (absStubbornSet n dlambda ×ˢ ({W_ab} : Set (Matrix (Fin n) (Fin n) ℝ))).Finite :=
    (finite_absStubbornSet n dlambda).prod (Set.finite_singleton W_ab)
  exact hfin.subset fun θ hθ ↦ ⟨hθ.1, hθ.2⟩

/-- Parameter and initial-state discretization conditions for the abstract FJ transition model
$\mathcal{T}^{\mathrm{ab}}$: positive resolution integers $d_x, d_\lambda \ge 1$, non-negative
matrix perturbation bound $\varepsilon_w \ge 0$, $X^{\mathrm{ab}}_0 \subseteq
\mathcal{X}^{\mathrm{ab}}_0(d_x)$, and $W^{\mathrm{ab}} \in \mathcal{S}_n$ satisfying
$\|W^{\mathrm{ab}} - W\| \le \varepsilon_w$. -/
@[expose] def AbsDiscretization {n : ℕ} (dx dlambda : ℕ) (eps_w : ℝ)
    (W W_ab : Matrix (Fin n) (Fin n) ℝ)
    (X0_ab : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) : Prop :=
  1 ≤ dx ∧ 1 ≤ dlambda ∧ 0 ≤ eps_w ∧
  X0_ab ⊆ absInitStates n dx ∧
  W_ab ∈ StochasticMatrices n ∧
  ‖W_ab - W‖ ≤ eps_w

theorem absDiscretization_def {n : ℕ} (dx dlambda : ℕ) (eps_w : ℝ)
    (W W_ab : Matrix (Fin n) (Fin n) ℝ)
    (X0_ab : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    AbsDiscretization dx dlambda eps_w W W_ab X0_ab ↔
      1 ≤ dx ∧ 1 ≤ dlambda ∧ 0 ≤ eps_w ∧
      X0_ab ⊆ absInitStates n dx ∧
      W_ab ∈ StochasticMatrices n ∧
      ‖W_ab - W‖ ≤ eps_w := Iff.rfl

@[simp, grind =]
theorem absDiscretization_iff {n : ℕ} {dx dlambda : ℕ} {eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ}
    {X0_ab : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} :
    AbsDiscretization dx dlambda eps_w W W_ab X0_ab ↔
      1 ≤ dx ∧ 1 ≤ dlambda ∧ 0 ≤ eps_w ∧
      X0_ab ⊆ absInitStates n dx ∧
      W_ab ∈ StochasticMatrices n ∧
      ‖W_ab - W‖ ≤ eps_w := Iff.rfl

/-! ### Per-Step Error $\varepsilon_x$ and Trajectory Approximation Bounds -/

/-- The per-step state approximation error quantity
$\varepsilon_x = \frac{\|W\| + 1}{2 d_\lambda} + \frac{1}{2 d_x} + \varepsilon_w$. -/
@[expose] noncomputable def epsX {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (dx dlambda : ℕ)
    (eps_w : ℝ) : ℝ :=
  (‖W‖ + 1) / (2 * (dlambda : ℝ)) + 1 / (2 * (dx : ℝ)) + eps_w

theorem epsX_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (dx dlambda : ℕ) (eps_w : ℝ) :
    epsX W dx dlambda eps_w =
      (‖W‖ + 1) / (2 * (dlambda : ℝ)) + 1 / (2 * (dx : ℝ)) + eps_w := rfl

theorem epsX_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (dx dlambda : ℕ) {eps_w : ℝ}
    (heps_w : 0 ≤ eps_w) : 0 ≤ epsX W dx dlambda eps_w := by
  unfold epsX
  have hW : 0 ≤ ‖W‖ := norm_nonneg W
  positivity

/-- A diagonal matrix with entries in $[0, 1]$ has $L^2$ operator norm at most $1$. -/
theorem norm_diagonal_le_one_of_mem_Icc {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) :
    ‖(Matrix.diagonal v : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hv i).1]
  exact (hv i).2

/-- If $v \in [0, 1]^n$, then $I - \mathrm{diag}(v)$ has $L^2$ operator norm at most $1$. -/
theorem norm_one_sub_diagonal_le_one_of_mem_Icc {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - Matrix.diagonal v : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  have hdiag : (1 - Matrix.diagonal v : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ 1 - v i) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  rw [hdiag]
  refine norm_diagonal_le_one_of_mem_Icc fun i ↦ ?_
  have hi := hv i
  exact ⟨sub_nonneg.mpr hi.2, sub_le_self 1 hi.1⟩

/-- Operator-norm bound on the effective FJ interaction matrix perturbation:
$\|(I - \Lambda) W - (I - \Lambda^{\mathrm{ab}}) W^{\mathrm{ab}}\| \le \varepsilon_w +
\frac{\|W\|}{2 d_\lambda}$. -/
theorem norm_fjMatrix_sub_le {n dlambda : ℕ} {lam lam_ab : Fin n → ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hlam_ab : ∀ i : Fin n, lam_ab i ∈ Set.Icc (0 : ℝ) 1)
    (hW_dist : ‖W_ab - W‖ ≤ eps_w)
    (hlam_dist :
      ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ ≤
        1 / (2 * (dlambda : ℝ))) :
    ‖(1 - Matrix.diagonal lam) * W - (1 - Matrix.diagonal lam_ab) * W_ab‖ ≤
      eps_w + ‖W‖ / (2 * (dlambda : ℝ)) := by
  have hdecomp :
      (1 - Matrix.diagonal lam) * W - (1 - Matrix.diagonal lam_ab) * W_ab =
        (1 - Matrix.diagonal lam_ab) * (W - W_ab) -
          (Matrix.diagonal lam - Matrix.diagonal lam_ab) * W := by
    noncomm_ring
  rw [hdecomp]
  have h1 : ‖(1 - Matrix.diagonal lam_ab) * (W - W_ab)‖ ≤ eps_w := by
    calc ‖(1 - Matrix.diagonal lam_ab) * (W - W_ab)‖
        ≤ ‖(1 - Matrix.diagonal lam_ab : Matrix (Fin n) (Fin n) ℝ)‖ * ‖W - W_ab‖ :=
          norm_mul_le _ _
      _ ≤ 1 * eps_w := by
          refine mul_le_mul (norm_one_sub_diagonal_le_one_of_mem_Icc hlam_ab) ?_
            (norm_nonneg _) zero_le_one
          rwa [norm_sub_rev]
      _ = eps_w := one_mul eps_w
  have h2 : ‖(Matrix.diagonal lam - Matrix.diagonal lam_ab) * W‖ ≤
      ‖W‖ / (2 * (dlambda : ℝ)) := by
    calc ‖(Matrix.diagonal lam - Matrix.diagonal lam_ab) * W‖
        ≤ ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ * ‖W‖ :=
          norm_mul_le _ _
      _ ≤ (1 / (2 * (dlambda : ℝ))) * ‖W‖ :=
          mul_le_mul_of_nonneg_right hlam_dist (norm_nonneg W)
      _ = ‖W‖ / (2 * (dlambda : ℝ)) := by ring
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private theorem norm_toLp_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

/-- One-step Euclidean norm bound between two FJ opinion updates `fjStep`. -/
theorem norm_fjStep_sub_le {n dx dlambda : ℕ} {lam lam_ab : Fin n → ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {x0 x0_ab x x_ab : EuclideanSpace ℝ (Fin n)}
    {eps_w : ℝ}
    (hx0 : x0 ∈ UnitCube n) (hx_ab : x_ab ∈ UnitCube n)
    (hlam_ab : ∀ i : Fin n, lam_ab i ∈ Set.Icc (0 : ℝ) 1)
    (hW_dist : ‖W_ab - W‖ ≤ eps_w)
    (hx0_dist : ‖x0 - x0_ab‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ ≤
        1 / (2 * (dlambda : ℝ))) :
    ‖fjStep lam W x0 x - fjStep lam_ab W_ab x0_ab x_ab‖ ≤
      ‖(1 - Matrix.diagonal lam) * W‖ * ‖x - x_ab‖ +
        Real.sqrt (n : ℝ) * epsX W dx dlambda eps_w := by
  let A : Matrix (Fin n) (Fin n) ℝ := (1 - Matrix.diagonal lam) * W
  let A_ab : Matrix (Fin n) (Fin n) ℝ := (1 - Matrix.diagonal lam_ab) * W_ab
  let Λ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  let Λ_ab : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam_ab
  let u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ (x - x_ab).ofLp)
  let u₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((A - A_ab) *ᵥ x_ab.ofLp)
  let u₃ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Λ - Λ_ab) *ᵥ x0.ofLp)
  let u₄ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Λ_ab *ᵥ (x0 - x0_ab).ofLp)
  have hsplit : fjStep lam W x0 x - fjStep lam_ab W_ab x0_ab x_ab = u₁ + u₂ + u₃ + u₄ := by
    ext i
    change ((A *ᵥ x.ofLp) i + (Λ *ᵥ x0.ofLp) i) -
      ((A_ab *ᵥ x_ab.ofLp) i + (Λ_ab *ᵥ x0_ab.ofLp) i) =
      (A *ᵥ (x.ofLp - x_ab.ofLp)) i + ((A - A_ab) *ᵥ x_ab.ofLp) i +
        ((Λ - Λ_ab) *ᵥ x0.ofLp) i + (Λ_ab *ᵥ (x0.ofLp - x0_ab.ofLp)) i
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  rw [hsplit]
  have hu₁ : ‖u₁‖ ≤ ‖A‖ * ‖x - x_ab‖ := norm_toLp_mulVec_le A (x - x_ab)
  have hu₂ : ‖u₂‖ ≤ (eps_w + ‖W‖ / (2 * (dlambda : ℝ))) * Real.sqrt (n : ℝ) := by
    calc ‖u₂‖ ≤ ‖A - A_ab‖ * ‖x_ab‖ := norm_toLp_mulVec_le (A - A_ab) x_ab
      _ ≤ (eps_w + ‖W‖ / (2 * (dlambda : ℝ))) * Real.sqrt (n : ℝ) :=
          mul_le_mul (norm_fjMatrix_sub_le hlam_ab hW_dist hlam_dist)
            (norm_le_sqrt_of_mem_unitCube hx_ab) (norm_nonneg _)
            (le_trans (norm_nonneg _) (norm_fjMatrix_sub_le hlam_ab hW_dist hlam_dist))
  have hu₃ : ‖u₃‖ ≤ (1 / (2 * (dlambda : ℝ))) * Real.sqrt (n : ℝ) := by
    calc ‖u₃‖ ≤ ‖Λ - Λ_ab‖ * ‖x0‖ := norm_toLp_mulVec_le (Λ - Λ_ab) x0
      _ ≤ (1 / (2 * (dlambda : ℝ))) * Real.sqrt (n : ℝ) :=
          mul_le_mul hlam_dist (norm_le_sqrt_of_mem_unitCube hx0)
            (norm_nonneg _) (by positivity)
  have hu₄ : ‖u₄‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := by
    calc ‖u₄‖ ≤ ‖Λ_ab‖ * ‖x0 - x0_ab‖ := norm_toLp_mulVec_le Λ_ab (x0 - x0_ab)
      _ ≤ 1 * (Real.sqrt (n : ℝ) / (2 * (dx : ℝ))) :=
          mul_le_mul (norm_diagonal_le_one_of_mem_Icc hlam_ab) hx0_dist
            (norm_nonneg _) zero_le_one
      _ = Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := one_mul _
  have htri : ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ := by
    linarith [norm_add_le (u₁ + u₂ + u₃) u₄, norm_add_le (u₁ + u₂) u₃, norm_add_le u₁ u₂]
  calc ‖u₁ + u₂ + u₃ + u₄‖
      ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ := htri
    _ ≤ ‖A‖ * ‖x - x_ab‖ + (eps_w + ‖W‖ / (2 * (dlambda : ℝ))) * Real.sqrt (n : ℝ) +
          (1 / (2 * (dlambda : ℝ))) * Real.sqrt (n : ℝ) +
          Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := by
        linarith
    _ = ‖A‖ * ‖x - x_ab‖ + Real.sqrt (n : ℝ) * epsX W dx dlambda eps_w := by
        unfold epsX
        ring

/-- One-step recursive error bound between the concrete FJ opinion trajectory `fjTrajectory` and
its discretized abstraction. -/
theorem norm_fjTrajectory_succ_sub_le {n dx dlambda : ℕ} {lam lam_ab : Fin n → ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {x0 x0_ab : EuclideanSpace ℝ (Fin n)} {eps_w : ℝ}
    (hx0 : x0 ∈ UnitCube n) (hx0_ab : x0_ab ∈ UnitCube n)
    (hlam_ab : ∀ i : Fin n, lam_ab i ∈ Set.Icc (0 : ℝ) 1)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - W‖ ≤ eps_w)
    (hx0_dist : ‖x0 - x0_ab‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (t : ℕ) :
    ‖fjTrajectory lam W x0 (t + 1) - fjTrajectory lam_ab W_ab x0_ab (t + 1)‖ ≤
      ‖(1 - Matrix.diagonal lam) * W‖ *
        ‖fjTrajectory lam W x0 t - fjTrajectory lam_ab W_ab x0_ab t‖ +
      Real.sqrt (n : ℝ) * epsX W dx dlambda eps_w :=
  norm_fjStep_sub_le hx0 (fjTrajectory_mem_unitCube hlam_ab hW_ab hx0_ab t)
    hlam_ab hW_dist hx0_dist hlam_dist

/-- One-step state approximation bound between the lifted concrete FJ trajectory
$\check{x}(t)$ and the abstract trajectory $\check{x}^{\mathrm{ab}}(t)$:
$\|x(t+1) - x^{\mathrm{ab}}(t+1)\| \le \|(I - \Lambda) W\| \, \|x(t) - x^{\mathrm{ab}}(t)\| +
\sqrt{n} \, \varepsilon_x$. -/
theorem lem_apprx_one_step {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (t : ℕ) :
    ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init (t + 1)) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1))‖ ≤
      ‖(1 - Matrix.diagonal θ.1) * θ.2‖ *
        ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
          fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ +
      Real.sqrt (n : ℝ) * epsX θ.2 dx dlambda eps_w := by
  have hxchk_ab_dup : xchk_ab_init ∈ dupSet (UnitCube n) :=
    absInitStates_subset_dupSet_unitCube hxchk_ab_init
  rw [fstHalf_fjStatePath_of_mem_dupSet θ.1 θ.2 hxchk_init (t + 1),
    fstHalf_fjStatePath_of_mem_dupSet θ_ab.1 θ_ab.2 hxchk_ab_dup (t + 1),
    fstHalf_fjStatePath_of_mem_dupSet θ.1 θ.2 hxchk_init t,
    fstHalf_fjStatePath_of_mem_dupSet θ_ab.1 θ_ab.2 hxchk_ab_dup t]
  have hθ_ab_fj : θ_ab ∈ FJParamSet n :=
    absParamSet_subset_fjParamSet hdlambda hW_ab hθ_ab
  have hW_ab_eq : θ_ab.2 = W_ab := hθ_ab.2
  rw [hW_ab_eq]
  exact norm_fjTrajectory_succ_sub_le
    (fstHalf_mem_of_mem_dupSet hxchk_init)
    (fstHalf_mem_of_mem_dupSet hxchk_ab_dup)
    hθ_ab_fj.1 hW_ab hW_dist hx0_dist hlam_dist t

/-- Pointwise all-time trajectory error bound under the contraction condition
$\|(I - \Lambda) W\| < 1$: for all $t \in \mathbb{N}$,
$\|x(t) - x^{\mathrm{ab}}(t)\| \le \frac{\varepsilon_x \sqrt{n}}{1 - \|(I - \Lambda) W\|}$. -/
theorem lem_apprx_all_time {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1)
    (t : ℕ) :
    ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ ≤
      epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) /
        (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) := by
  have heps_w : 0 ≤ eps_w := (norm_nonneg _).trans hW_dist
  let q : ℝ := ‖(1 - Matrix.diagonal θ.1) * θ.2‖
  have hq_nonneg : 0 ≤ q := norm_nonneg _
  have h1q_pos : 0 < 1 - q := sub_pos.mpr h_contr
  induction t with
  | zero =>
    simp only [fjStatePath_zero]
    have h1 : Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ≤
        epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) := by
      have hle : 1 / (2 * (dx : ℝ)) ≤ epsX θ.2 dx dlambda eps_w := by
        unfold epsX
        have hW_nonneg : 0 ≤ (‖θ.2‖ + 1) / (2 * (dlambda : ℝ)) := by
          have : 0 ≤ ‖θ.2‖ := norm_nonneg _
          positivity
        linarith
      calc Real.sqrt (n : ℝ) / (2 * (dx : ℝ))
          = (1 / (2 * (dx : ℝ))) * Real.sqrt (n : ℝ) := by ring
        _ ≤ epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have h2 : epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) ≤
        epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) / (1 - q) := by
      rw [le_div_iff₀ h1q_pos]
      have hnum_nonneg : 0 ≤ epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) :=
        mul_nonneg (epsX_nonneg θ.2 dx dlambda heps_w) (Real.sqrt_nonneg _)
      nlinarith
    exact hx0_dist.trans (h1.trans h2)
  | succ t ih =>
    have hstep := lem_apprx_one_step hxchk_init hdlambda hxchk_ab_init hθ_ab hW_ab
      hW_dist hx0_dist hlam_dist t
    calc ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init (t + 1)) -
            fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1))‖
        ≤ q * ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
            fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ +
          Real.sqrt (n : ℝ) * epsX θ.2 dx dlambda eps_w := hstep
      _ ≤ q * (epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) / (1 - q)) +
          Real.sqrt (n : ℝ) * epsX θ.2 dx dlambda eps_w := by
          gcongr
      _ = epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) / (1 - q) := by
          have h1q_ne : 1 - q ≠ 0 := ne_of_gt h1q_pos
          field_simp [h1q_ne]
          ring

/-- Under the contraction condition $\|(I - \Lambda) W\| < 1$, the set of trajectory differences
$\{\|x(t) - x^{\mathrm{ab}}(t)\| : t \in \mathbb{N}\}$ is bounded above. -/
theorem bddAbove_range_norm_fjStatePath_sub {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1) :
    BddAbove (Set.range fun t : ℕ ↦
      ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖) := by
  refine ⟨epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) /
    (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact lem_apprx_all_time hxchk_init hdlambda hxchk_ab_init hθ_ab hW_ab
    hW_dist hx0_dist hlam_dist h_contr t

/-- Supremum trajectory approximation bound over all time $t \ge 0$ when
$\|(I - \Lambda) W\| < 1$:
$\sup_{t \ge 0} \|x(t) - x^{\mathrm{ab}}(t)\| \le
\frac{\varepsilon_x \sqrt{n}}{1 - \|(I - \Lambda) W\|}$. -/
theorem lem_apprx_sSup {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1) :
    sSup (Set.range fun t : ℕ ↦
      ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖) ≤
      epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) /
        (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact lem_apprx_all_time hxchk_init hdlambda hxchk_ab_init hθ_ab hW_ab
    hW_dist hx0_dist hlam_dist h_contr t

/-- One-step trajectory approximation bound packaged directly in terms of `AbsDiscretization`. -/
theorem lem_apprx_one_step_of_absDiscretization {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {X0_ab : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hAbs : AbsDiscretization dx dlambda eps_w θ.2 W_ab X0_ab)
    (hxchk_ab_init : xchk_ab_init ∈ X0_ab)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (t : ℕ) :
    ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init (t + 1)) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1))‖ ≤
      ‖(1 - Matrix.diagonal θ.1) * θ.2‖ *
        ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
          fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ +
      Real.sqrt (n : ℝ) * epsX θ.2 dx dlambda eps_w := by
  rcases hAbs with ⟨_, hdlambda, _, hX0_sub, hW_ab, hW_dist⟩
  exact lem_apprx_one_step hxchk_init hdlambda (hX0_sub hxchk_ab_init) hθ_ab hW_ab
    hW_dist hx0_dist hlam_dist t

/-- Supremum trajectory approximation bound packaged directly in terms of `AbsDiscretization`. -/
theorem lem_apprx_sSup_of_absDiscretization {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {X0_ab : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hAbs : AbsDiscretization dx dlambda eps_w θ.2 W_ab X0_ab)
    (hxchk_ab_init : xchk_ab_init ∈ X0_ab)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1) :
    sSup (Set.range fun t : ℕ ↦
      ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖) ≤
      epsX θ.2 dx dlambda eps_w * Real.sqrt (n : ℝ) /
        (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) := by
  rcases hAbs with ⟨_, hdlambda, _, hX0_sub, hW_ab, hW_dist⟩
  exact lem_apprx_sSup hxchk_init hdlambda (hX0_sub hxchk_ab_init) hθ_ab hW_ab
    hW_dist hx0_dist hlam_dist h_contr

/-! ### Near-Threshold Agent Set $\mathcal{V}(x, \eta)$, Assumption 2, and Theorem 1 -/

/-- The finite set $\mathcal{V}(x, \eta) = \{i \in \mathcal{V} : |x_i - \gamma| \le \eta\}$ of
agents whose opinion entries in $x \in \mathbb{R}^n$ lie within $\eta$ of the quantization
threshold $\gamma$. -/
@[expose] noncomputable def nearThresholdFinset {n : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (η : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n ↦ |x i - γ| ≤ η)

@[simp, grind =]
theorem mem_nearThresholdFinset_iff {n : ℕ} {γ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {η : ℝ} {i : Fin n} :
    i ∈ nearThresholdFinset γ x η ↔ |x i - γ| ≤ η := by
  classical
  simp [nearThresholdFinset]

/-- Reachable-state threshold margin condition: $\delta > 0$ and at every reachable state
$\check{x} \in \mathcal{X}_{\mathrm{res}}(\check{x}_{\mathrm{init}}, \theta)$, at most
$\delta n / 2$ agents have opinions within $\sqrt{2\delta}$ of the quantization threshold $\gamma$,
i.e., $|\mathcal{V}(\check{x}_{1:n}, \sqrt{2\delta})| \le \delta n / 2$. -/
@[expose] def ThresholdMargin {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (δ : ℝ) : Prop :=
  0 < δ ∧
  ∀ xchk ∈ fjVisitedStates xchk_init θ,
    ((nearThresholdFinset γ (fstHalf xchk) (Real.sqrt (2 * δ))).card : ℝ) ≤ δ * (n : ℝ) / 2

theorem thresholdMargin_def {n : ℕ} (γ : ℝ) (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ : FJParams n) (δ : ℝ) :
    ThresholdMargin γ xchk_init θ δ ↔
      0 < δ ∧
      ∀ xchk ∈ fjVisitedStates xchk_init θ,
        ((nearThresholdFinset γ (fstHalf xchk) (Real.sqrt (2 * δ))).card : ℝ) ≤
          δ * (n : ℝ) / 2 := Iff.rfl

/-- Reformulation of `ThresholdMargin` directly in terms of all time steps $t \in \mathbb{N}$ along
the unique trajectory `fjStatePath θ.1 θ.2 xchk_init`. -/
theorem thresholdMargin_iff_forall_time {n : ℕ} (γ : ℝ)
    (xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ : FJParams n) (δ : ℝ) :
    ThresholdMargin γ xchk_init θ δ ↔
      0 < δ ∧
      ∀ t : ℕ,
        ((nearThresholdFinset γ (fstHalf (fjStatePath θ.1 θ.2 xchk_init t))
          (Real.sqrt (2 * δ))).card : ℝ) ≤ δ * (n : ℝ) / 2 := by
  simp only [ThresholdMargin, mem_fjVisitedStates_iff, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- If $x_i$ and $x^{\mathrm{ab}}_i$ have distinct quantized outputs under $\mathcal{Q}_\gamma$ and
$i \notin \mathcal{V}(x, \sqrt{2\delta})$, then $(x_i - x^{\mathrm{ab}}_i)^2 \ge 2\delta$. -/
private theorem two_mul_delta_le_sq_sub_of_quantize_ne {n : ℕ} {γ δ : ℝ} (hδ : 0 < δ)
    {x x_ab : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hfar : i ∉ nearThresholdFinset γ x (Real.sqrt (2 * δ)))
    (hne : quantize γ x i ≠ quantize γ x_ab i) :
    2 * δ ≤ ‖(x - x_ab) i‖ ^ 2 := by
  rw [mem_nearThresholdFinset_iff, not_le] at hfar
  simp only [quantize_apply] at hne
  have hdiff : Real.sqrt (2 * δ) ≤ |x i - x_ab i| := by
    by_cases hx : γ ≤ x i <;> by_cases hx_ab : γ ≤ x_ab i
    · simp [hx, hx_ab] at hne
    · push Not at hx_ab
      have h1 : x i - γ = |x i - γ| := (abs_of_nonneg (sub_nonneg.mpr hx)).symm
      have h2 : Real.sqrt (2 * δ) ≤ x i - x_ab i := by linarith
      have hpos : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
      rw [abs_of_nonneg (le_trans hpos h2)]
      exact h2
    · push Not at hx
      have h1 : γ - x i = |x i - γ| := by
        rw [← abs_neg, neg_sub]
        exact (abs_of_nonneg (sub_nonneg.mpr (le_of_lt hx))).symm
      have h2 : Real.sqrt (2 * δ) ≤ x_ab i - x i := by linarith
      have hpos : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
      rw [← abs_neg, neg_sub, abs_of_nonneg (le_trans hpos h2)]
      exact h2
    · simp [hx, hx_ab] at hne
  have h2δ_nonneg : 0 ≤ 2 * δ := by positivity
  calc 2 * δ
      = Real.sqrt (2 * δ) ^ 2 := (Real.sq_sqrt h2δ_nonneg).symm
    _ ≤ |x i - x_ab i| ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_abs])
    _ = ‖(x - x_ab) i‖ ^ 2 := by
        change |x i - x_ab i| ^ 2 = ‖x i - x_ab i‖ ^ 2
        rw [Real.norm_eq_abs]

/-- Chebyshev-type quantization Hamming bound: if at most $\delta n / 2$ entries of $x$ lie within
$\sqrt{2\delta}$ of $\gamma$ and $\|x - x^{\mathrm{ab}}\| \le \delta \sqrt{n}$, then
$\|\mathcal{Q}_\gamma(x) - \mathcal{Q}_\gamma(x^{\mathrm{ab}})\|_{\mathrm{H}} \le \delta$. -/
theorem normHammingDist_quantize_le_of_norm_sub_le {n : ℕ} {γ δ : ℝ}
    {x x_ab : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ)
    (hV : ((nearThresholdFinset γ x (Real.sqrt (2 * δ))).card : ℝ) ≤ δ * (n : ℝ) / 2)
    (hdist : ‖x - x_ab‖ ≤ δ * Real.sqrt (n : ℝ)) :
    normHammingDist (quantize γ x) (quantize γ x_ab) ≤ δ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normHammingDist_def, le_of_lt hδ]
  · let V : Finset (Fin n) := nearThresholdFinset γ x (Real.sqrt (2 * δ))
    let D : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n ↦ quantize γ x i ≠ quantize γ x_ab i)
    have hD_far : ((D \ V).card : ℝ) ≤ δ * (n : ℝ) / 2 := by
      have hsum : ((D \ V).card : ℝ) * (2 * δ) ≤ δ ^ 2 * (n : ℝ) := by
        calc ((D \ V).card : ℝ) * (2 * δ)
            = ∑ _i ∈ D \ V, (2 * δ) := by simp
          _ ≤ ∑ i ∈ D \ V, ‖(x - x_ab) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_sdiff, Finset.mem_filter] at hi
              exact two_mul_delta_le_sq_sub_of_quantize_ne hδ hi.2 hi.1.2
          _ ≤ ∑ i : Fin n, ‖(x - x_ab) i‖ ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
          _ = ‖x - x_ab‖ ^ 2 := (EuclideanSpace.norm_sq_eq (x - x_ab)).symm
          _ ≤ (δ * Real.sqrt (n : ℝ)) ^ 2 := by
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (mul_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _))]
                exact hdist)
          _ = δ ^ 2 * (n : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have h2δ_pos : 0 < 2 * δ := by positivity
      rw [le_div_iff₀ zero_lt_two]
      nlinarith
    have hD_card : (D.card : ℝ) ≤ δ * (n : ℝ) := by
      have hsub : D ⊆ (D \ V) ∪ V := by
        intro i hi
        by_cases hiV : i ∈ V
        · exact Finset.mem_union_right _ hiV
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hiV⟩)
      have hcard_nat : D.card ≤ (D \ V).card + V.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard_real : (D.card : ℝ) ≤ ((D \ V).card : ℝ) + (V.card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    have hsum_eq : ∑ i : Fin n, |quantize γ x i - quantize γ x_ab i| = (D.card : ℝ) := by
      have hterm : ∀ i : Fin n,
          |quantize γ x i - quantize γ x_ab i| =
            if quantize γ x i ≠ quantize γ x_ab i then (1 : ℝ) else 0 := by
        intro i
        split_ifs with hne
        · exact abs_sub_eq_one_of_mem_binaryOutputs_of_ne
            (quantize_mem_binaryOutputs γ x) (quantize_mem_binaryOutputs γ x_ab) hne
        · push Not at hne
          rw [hne, sub_self, abs_zero]
      simp_rw [hterm]
      rw [Finset.sum_boole]
    rw [normHammingDist_def, hsum_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (1 / (n : ℝ)) * (D.card : ℝ)
        ≤ (1 / (n : ℝ)) * (δ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_card (by positivity)
      _ = δ := by field_simp [ne_of_gt hn_pos]

/-- Under the discretization and contraction conditions $d_x \ge \frac{1}{2\delta}$,
$\|(I - \Lambda) W\| < 1$, and $\varepsilon_x \le (1 - \|(I - \Lambda) W\|)\delta$, the concrete
and abstract opinion trajectories remain within $\delta \sqrt{n}$ at all times $t \in \mathbb{N}$:
$\|x(t) - x^{\mathrm{ab}}(t)\| \le \delta \sqrt{n}$. -/
theorem norm_fstHalf_fjStatePath_sub_le_delta_sqrt {n dx dlambda : ℕ}
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w δ : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (hδ : 0 < δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1)
    (heps_δ : epsX θ.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ)
    (t : ℕ) :
    ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ ≤
      δ * Real.sqrt (n : ℝ) := by
  have h1q_pos : 0 < 1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖ := sub_pos.mpr h_contr
  have heps_div :
      epsX θ.2 dx dlambda eps_w / (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) ≤ δ :=
    (div_le_iff₀ h1q_pos).mpr (by linarith)
  induction t with
  | zero =>
    simp only [fjStatePath_zero]
    have h2δ_pos : 0 < 2 * δ := by positivity
    have hdx_pos : (0 : ℝ) < (dx : ℝ) := lt_of_lt_of_le (by positivity) hdx_δ
    have h2dx_pos : (0 : ℝ) < 2 * (dx : ℝ) := by positivity
    have hinv : 1 / (2 * (dx : ℝ)) ≤ δ := by
      rw [div_le_iff₀ h2dx_pos]
      have h1 : 1 ≤ (dx : ℝ) * (2 * δ) := (div_le_iff₀ h2δ_pos).mp hdx_δ
      linarith
    calc ‖fstHalf xchk_init - fstHalf xchk_ab_init‖
        ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := hx0_dist
      _ = (1 / (2 * (dx : ℝ))) * Real.sqrt (n : ℝ) := by ring
      _ ≤ δ * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
  | succ t ih =>
    have hstep := lem_apprx_one_step hxchk_init hdlambda hxchk_ab_init hθ_ab hW_ab
      hW_dist hx0_dist hlam_dist t
    have heps_restore :
        epsX θ.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ := by
      have := (div_le_iff₀ h1q_pos).mp heps_div
      linarith
    calc ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init (t + 1)) -
            fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1))‖
        ≤ ‖(1 - Matrix.diagonal θ.1) * θ.2‖ * (δ * Real.sqrt (n : ℝ)) +
            Real.sqrt (n : ℝ) * ((1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ) := by
          refine hstep.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left heps_restore (Real.sqrt_nonneg _)
      _ = δ * Real.sqrt (n : ℝ) := by ring

/-- Under the discretization assumptions, the threshold margin condition on
$\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$, and the resolution bounds
$d_x \ge \frac{1}{2\delta}$, $\|(I - \Lambda) W\| < 1$, and
$\varepsilon_x \le (1 - \|(I - \Lambda) W\|)\delta$, the original transition system is
$\delta$-approximately simulated by its abstraction:
$\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \preceq_\delta
\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
theorem thm_apprx_simul {n dx dlambda : ℕ} (γ : ℝ)
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w δ : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (hmargin : ThresholdMargin γ xchk_init θ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1)
    (heps_δ : epsX θ.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ) :
    ApproxSimulates (fjTransition γ xchk_init θ) (fjTransition γ xchk_ab_init θ_ab) δ := by
  rcases (thresholdMargin_iff_forall_time γ xchk_init θ δ).mp hmargin with ⟨hδ, hV⟩
  let R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    Set.range fun t : ℕ ↦
      (fjStatePath θ.1 θ.2 xchk_init t, fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)
  refine ⟨R, le_of_lt hδ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  · intro xchka0 ha0
    rw [fjTransition_initStates, Set.mem_singleton_iff] at ha0
    subst ha0
    exact ⟨xchk_ab_init, rfl, ⟨0, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    have hdist : ‖fstHalf (fjStatePath θ.1 θ.2 xchk_init t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ ≤ δ * Real.sqrt (n : ℝ) :=
      norm_fstHalf_fjStatePath_sub_le_delta_sqrt hxchk_init hdlambda hxchk_ab_init hθ_ab hW_ab
        hW_dist hx0_dist hlam_dist hδ hdx_δ h_contr heps_δ t
    exact ⟨hdist, normHammingDist_quantize_le_of_norm_sub_le hδ (hV t) hdist⟩
  · rintro _ ⟨t, rfl⟩ xchka' hrel
    rw [fjTransition_rel, fjRel_iff] at hrel
    subst hrel
    refine ⟨fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1), rfl, ⟨t + 1, rfl⟩⟩

/-- Approximate simulation theorem packaged directly in terms of `AbsDiscretization`. -/
theorem thm_apprx_simul_of_absDiscretization {n dx dlambda : ℕ} (γ : ℝ)
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {X0_ab : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w δ : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hAbs : AbsDiscretization dx dlambda eps_w θ.2 W_ab X0_ab)
    (hxchk_ab_init : xchk_ab_init ∈ X0_ab)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (hmargin : ThresholdMargin γ xchk_init θ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1)
    (heps_δ : epsX θ.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ) :
    ApproxSimulates (fjTransition γ xchk_init θ) (fjTransition γ xchk_ab_init θ_ab) δ := by
  rcases hAbs with ⟨_, hdlambda, _, hX0_sub, hW_ab, hW_dist⟩
  exact thm_apprx_simul γ hxchk_init hdlambda (hX0_sub hxchk_ab_init) hθ_ab hW_ab
    hW_dist hx0_dist hlam_dist hmargin hdx_δ h_contr heps_δ

/-- Symmetric $\delta$-approximate simulation in the reverse direction: when the abstract
trajectory satisfies the threshold margin condition `ThresholdMargin γ xchk_ab_init θ_ab δ` under
the same approximation and contraction bounds, the abstract transition model is
$\delta$-approximately simulated by the concrete system:
$\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
\preceq_\delta \mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$. -/
theorem approxSimulates_abs_to_concrete {n dx dlambda : ℕ} (γ : ℝ)
    {xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ θ_ab : FJParams n} {W_ab : Matrix (Fin n) (Fin n) ℝ} {eps_w δ : ℝ}
    (hxchk_init : xchk_init ∈ dupSet (UnitCube n))
    (hdlambda : 1 ≤ dlambda)
    (hxchk_ab_init : xchk_ab_init ∈ absInitStates n dx)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda W_ab)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hW_dist : ‖W_ab - θ.2‖ ≤ eps_w)
    (hx0_dist : ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)))
    (hmargin_ab : ThresholdMargin γ xchk_ab_init θ_ab δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (h_contr : ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1)
    (heps_δ : epsX θ.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ) :
    ApproxSimulates (fjTransition γ xchk_ab_init θ_ab) (fjTransition γ xchk_init θ) δ := by
  rcases (thresholdMargin_iff_forall_time γ xchk_ab_init θ_ab δ).mp hmargin_ab with ⟨hδ, hV_ab⟩
  let R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    Set.range fun t : ℕ ↦
      (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t, fjStatePath θ.1 θ.2 xchk_init t)
  refine ⟨R, le_of_lt hδ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  · intro xchka0 ha0
    rw [fjTransition_initStates, Set.mem_singleton_iff] at ha0
    subst ha0
    exact ⟨xchk_init, rfl, ⟨0, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    have hdist : ‖fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t) -
        fstHalf (fjStatePath θ.1 θ.2 xchk_init t)‖ ≤ δ * Real.sqrt (n : ℝ) := by
      rw [norm_sub_rev]
      exact norm_fstHalf_fjStatePath_sub_le_delta_sqrt hxchk_init hdlambda hxchk_ab_init hθ_ab
        hW_ab hW_dist hx0_dist hlam_dist hδ hdx_δ h_contr heps_δ t
    exact ⟨hdist, normHammingDist_quantize_le_of_norm_sub_le hδ (hV_ab t) hdist⟩
  · rintro _ ⟨t, rfl⟩ xchka' hrel
    rw [fjTransition_rel, fjRel_iff] at hrel
    subst hrel
    refine ⟨fjStatePath θ.1 θ.2 xchk_init (t + 1), rfl, ⟨t + 1, rfl⟩⟩

private theorem exists_pow_lt_of_lt_one {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε) :
    ∃ t : ℕ, a ^ t < ε := by
  have hr : 0 < (1 - a) / a := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt ((1 / ε) / ((1 - a) / a))
  refine ⟨t, ?_⟩
  have h1 : 1 / ε < (t : ℝ) * ((1 - a) / a) := (div_lt_iff₀ hr).mp ht
  have hbern : 1 + (t : ℝ) * ((1 - a) / a) ≤ (1 + (1 - a) / a) ^ t :=
    one_add_mul_le_pow (by linarith) t
  have hinv : 1 + (1 - a) / a = a⁻¹ := by field_simp [ne_of_gt ha0]; ring
  rw [hinv, inv_pow] at hbern
  have hlt : 1 / ε < (a ^ t)⁻¹ := by linarith
  have hpow_pos : 0 < a ^ t := pow_pos ha0 t
  rw [one_div, inv_lt_inv₀ hε hpow_pos] at hlt
  exact hlt

/-- Counterexample showing that $W^{\mathrm{ab}} \in \mathcal{S}_n$ (Assumption 1, item 3) is
mathematically necessary for Theorem 1 (`thm_apprx_simul`), even at the standard threshold
$\gamma = 1/2$ with $n = 2$, $W = I_2 \in \mathcal{S}_2$, and all remaining hypotheses of
Assumptions 1–2 and Equations (5)–(11) satisfied: without stochasticity of $W^{\mathrm{ab}}$, the
abstract trajectory leaves $\mathcal{I}^2$ and exceeds the state proximity bound
$\delta \sqrt{n}$. -/
theorem not_thm_apprx_simul_without_stochastic_W_ab :
    ∃ (n dx dlambda : ℕ) (γ δ eps_w : ℝ)
      (xchk_init xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
      (θ θ_ab : FJParams n) (W_ab : Matrix (Fin n) (Fin n) ℝ),
      0 < n ∧ γ = 1 / 2 ∧
      xchk_init ∈ dupSet (UnitCube n) ∧
      θ ∈ FJParamSet n ∧
      1 ≤ dx ∧ 1 ≤ dlambda ∧ 0 ≤ eps_w ∧
      xchk_ab_init ∈ absInitStates n dx ∧
      θ_ab ∈ absParamSet n dlambda W_ab ∧
      ‖W_ab - θ.2‖ ≤ eps_w ∧
      ‖fstHalf xchk_init - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal θ.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ)) ∧
      ThresholdMargin γ xchk_init θ δ ∧
      1 / (2 * δ) ≤ (dx : ℝ) ∧
      ‖(1 - Matrix.diagonal θ.1) * θ.2‖ < 1 ∧
      epsX θ.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal θ.1) * θ.2‖) * δ ∧
      ¬ ApproxSimulates (fjTransition γ xchk_init θ) (fjTransition γ xchk_ab_init θ_ab) δ := by
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let c0 : ℝ := 1 - 1 / (2 * (65536 : ℝ))
  let x0_ab : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c0, c0]
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / 64
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W_ab : Matrix (Fin 2) (Fin 2) ℝ := (1 + 31 / 32768 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨2, 65536, 65536, 1 / 2, 1 / 16, 31 / 32768, dupVec x0, dupVec x0_ab, (lam, W),
    (lam, W_ab), W_ab, by omega, rfl, ?_, ?_, by omega, by omega, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨x0, fun i ↦ ?_, rfl⟩
    fin_cases i <;> simp [x0]
  · refine ⟨fun _ ↦ by simp [lam]; norm_num, ?_⟩
    rw [mem_stochasticMatrices_iff]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W],
      fun i ↦ by fin_cases i <;> simp [W, Fin.sum_univ_two]⟩
  · refine ⟨x0_ab, fun i ↦ ?_, rfl⟩
    refine ⟨65535, by omega, ?_⟩
    fin_cases i <;> simp [x0_ab, c0] <;> norm_num
  · refine ⟨fun _ ↦ ⟨1024, by omega, by simp [lam]; norm_num⟩, rfl⟩
  · have hsub : W_ab - W = Matrix.diagonal (fun _ : Fin 2 ↦ (31 / 32768 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W_ab, W]
    rw [hsub, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro _; simp
  · rw [fstHalf_dupVec, fstHalf_dupVec]
    have hsq : ‖x0 - x0_ab‖ ^ 2 = (Real.sqrt (2 : ℝ) / (2 * (65536 : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
      simp only [PiLp.sub_apply, x0, x0_ab, c0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs]
      norm_num
    nlinarith [norm_nonneg (x0 - x0_ab),
      show (0 : ℝ) ≤ Real.sqrt (2 : ℝ) / (2 * (65536 : ℝ)) by positivity]
  · simp
  · rw [thresholdMargin_iff_forall_time]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    have hstat : fjTrajectory lam W x0 t = x0 := by
      induction t with
      | zero => rfl
      | succ k ih =>
        ext i; rw [fjTrajectory_succ, ih, fjStep_apply]; simp [W]; ring
    rw [fstHalf_fjStatePath_dupVec, hstat]
    have hempty : nearThresholdFinset (1 / 2) x0 (Real.sqrt (2 * (1 / 16 : ℝ))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [mem_nearThresholdFinset_iff] at hi
      have hsq : (Real.sqrt (2 * (1 / 16 : ℝ))) ^ 2 = 1 / 8 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hlt : Real.sqrt (2 * (1 / 16 : ℝ)) < 1 / 2 := by
        nlinarith [Real.sqrt_nonneg (2 * (1 / 16 : ℝ))]
      have hx : |x0 i - 1 / 2| = 1 / 2 := by fin_cases i <;> simp [x0] <;> norm_num
      linarith
    rw [hempty]; simp
  · have hM : (1 - Matrix.diagonal lam) * W = Matrix.diagonal (fun _ : Fin 2 ↦ (63 / 64 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lam, W] <;> norm_num
    rw [hM, Matrix.l2_opNorm_diagonal]
    have hle : ‖(fun _ : Fin 2 ↦ (63 / 64 : ℝ))‖ ≤ 63 / 64 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro _; simp
    linarith
  · have hW_norm : ‖W‖ ≤ 1 := by
      have hW_d : W = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W]
      rw [hW_d, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]; intro _; simp
    have hM_norm : ‖(1 - Matrix.diagonal lam) * W‖ ≤ 63 / 64 := by
      have hM : (1 - Matrix.diagonal lam) * W =
          Matrix.diagonal (fun _ : Fin 2 ↦ (63 / 64 : ℝ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lam, W] <;> norm_num
      rw [hM, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]; intro _; simp
    rw [epsX_def]
    nlinarith
  · intro hsim
    let a : ℝ := (63 / 64 : ℝ) * (1 + 31 / 32768)
    let b : ℝ := (1 / 64 : ℝ) * c0
    let xstar : ℝ := b / (1 - a)
    have ha0 : 0 < a := by norm_num [a]
    have ha1 : a < 1 := by norm_num [a]
    have hxstar_gt : 1 + 1 / 16 < xstar := by norm_num [xstar, a, b, c0]
    have hgap_pos : 0 < xstar - c0 := by norm_num [xstar, a, b, c0]
    have htraj_ab : ∀ (t : ℕ) (i : Fin 2),
        fjTrajectory lam W_ab x0_ab t i = xstar - a ^ t * (xstar - c0) := by
      intro t
      induction t with
      | zero =>
        intro i; fin_cases i <;> simp [x0_ab, c0]
      | succ k ih =>
        intro i
        rw [fjTrajectory_succ, fjStep_apply]
        have hmul : (W_ab *ᵥ (fjTrajectory lam W_ab x0_ab k).ofLp) i =
            (1 + 31 / 32768 : ℝ) * fjTrajectory lam W_ab x0_ab k i := by
          fin_cases i <;> simp [W_ab, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hx0_i : x0_ab i = c0 := by fin_cases i <;> rfl
        rw [hmul, ih i, hx0_i]
        have hfix : a * xstar + b = xstar := by
          dsimp only [xstar]; field_simp [ne_of_gt (sub_pos.mpr ha1)]; ring
        have hstep : (1 - lam i) * ((1 + 31 / 32768 : ℝ) * (xstar - a ^ k * (xstar - c0))) +
            lam i * c0 = a * (xstar - a ^ k * (xstar - c0)) + b := by
          simp only [lam, a, b]; ring
        rw [hstep]
        calc a * (xstar - a ^ k * (xstar - c0)) + b
            = (a * xstar + b) - (a * a ^ k) * (xstar - c0) := by ring
          _ = xstar - a ^ (k + 1) * (xstar - c0) := by rw [hfix, ← pow_succ']
    have htraj_c : ∀ t : ℕ, fjTrajectory lam W x0 t = x0 := by
      intro t; induction t with
      | zero => rfl
      | succ k ih => ext i; rw [fjTrajectory_succ, ih, fjStep_apply]; simp [W]; ring
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one ha0 ha1
      (show 0 < (xstar - (1 + 1 / 16)) / (xstar - c0) by positivity)
    have hpow_lt : a ^ t * (xstar - c0) < xstar - (1 + 1 / 16) :=
      (lt_div_iff₀ hgap_pos).mp ht
    have hgt : ∀ i : Fin 2, 1 + 1 / 16 < fjTrajectory lam W_ab x0_ab t i := fun i ↦ by
      rw [htraj_ab t i]; linarith
    have hbd := (approxSimulates_fjTransition_bound (1 / 2) (dupVec x0) (dupVec x0_ab)
      (lam, W) (lam, W_ab) (1 / 16) hsim t).1
    rw [fstHalf_fjStatePath_dupVec, fstHalf_fjStatePath_dupVec, htraj_c t] at hbd
    have hsq_le : ‖x0 - fjTrajectory lam W_ab x0_ab t‖ ^ 2 ≤ ((1 / 16 : ℝ) * Real.sqrt 2) ^ 2 := by
      nlinarith [norm_nonneg (x0 - fjTrajectory lam W_ab x0_ab t),
        show (0 : ℝ) ≤ (1 / 16 : ℝ) * Real.sqrt 2 by positivity]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)] at hsq_le
    have h0 : 1 / 16 < ‖(x0 - fjTrajectory lam W_ab x0_ab t) 0‖ := by
      rw [PiLp.sub_apply, Real.norm_eq_abs]; have := hgt 0
      rw [show x0 0 = 1 from rfl, abs_of_neg (by linarith)]; linarith
    have h1 : 1 / 16 < ‖(x0 - fjTrajectory lam W_ab x0_ab t) 1‖ := by
      rw [PiLp.sub_apply, Real.norm_eq_abs]; have := hgt 1
      rw [show x0 1 = 1 from rfl, abs_of_neg (by linarith)]; linarith
    nlinarith [sq_nonneg (‖(x0 - fjTrajectory lam W_ab x0_ab t) 0‖ - 1 / 16),
      sq_nonneg (‖(x0 - fjTrajectory lam W_ab x0_ab t) 1‖ - 1 / 16)]

end Papers.arxiv_2604_05196
