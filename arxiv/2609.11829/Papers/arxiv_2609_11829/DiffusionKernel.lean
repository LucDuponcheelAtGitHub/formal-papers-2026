module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Puech, Joseph Ye, Danique de Moor,
   Ana Trišović, and Dimitris Bertsimas, "WFDroneBench: A Benchmark for Sensor Placement and
   Drone Routing for Wildfire Detection", arXiv:2609.11829 (v3),
   https://arxiv.org/abs/2609.11829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs

import Mathlib.Tactic

/-!
# Discrete $3 \times 3$ Convolution Diffusion Kernels for Charging-Station Accessibility

This module formalizes the iterative $3 \times 3$ ($\ell_\infty$-radius-$1$) discrete convolution
operators on the two-dimensional integer lattice $\mathbb{Z}^2$ (`Fin 2 → ℤ`) and the associated
capped partial-coverage and aggregated charging-station accessibility kernels used in the
Gaussian-weighted maximum-coverage placement formulation of `arXiv:2609.11829v3`.

Starting from a unit point mass $\delta_i$ (`Finsupp.single i 1`) at a lattice cell
$i \in \mathbb{Z}^2$, each step applies either the unnormalized $3 \times 3$ ones kernel over
$B^\infty_1(\cdot)$ (`Papers.arxiv_2609_11829.conv3x3OnesStep`) or the normalized $1/9$ uniform
transition operator (`Papers.arxiv_2609_11829.conv3x3UniformStep`). We establish exact pointwise
convolution identities, $\mathbb{R}$-linearity, exact $9^{-m}$ scaling between normalized and
unnormalized iterates, nonnegativity, exact support equality with the closed $\ell_\infty$ ball
$B^\infty_m(i)$ (`Combinatorics.Grid.intLInfBall i m`), total mass conservation ($9^m$ and $1$),
translation and central-inversion invariance, kernel symmetry in $(i, k)$, cumulative expected walk
visits over $t \in \{1, \dots, m\}$, unit-interval bounds, $m = 1$ closed forms, and properties of
the capped multi-station accessibility functional $K_i(\bm{x}^c)$.

## Main declarations

- **Iterative $3 \times 3$ convolution operators**:
  - `Papers.arxiv_2609_11829.conv3x3OnesStep`, `Papers.arxiv_2609_11829.conv3x3OnesLinear`,
    `Papers.arxiv_2609_11829.conv3x3OnesStep_apply`: single-step discrete convolution with the
    $3 \times 3$ kernel of ones on `(Fin 2 → ℤ) →₀ ℝ` and its $\mathbb{R}$-linear map bundling.
  - `Papers.arxiv_2609_11829.iterConv3x3Ones`: $m$-fold $3 \times 3$ ones convolution starting from
    a unit mass at $i \in \mathbb{Z}^2$.
  - `Papers.arxiv_2609_11829.conv3x3UniformStep`, `Papers.arxiv_2609_11829.iterConv3x3Prob`,
    `Papers.arxiv_2609_11829.iterConv3x3Prob_apply_eq_div_pow`: normalized $(1/9)$ uniform
    $3 \times 3$ random-walk step, its $m$-step transition distribution, and exact $9^{-m}$ scaling.
- **Support, positivity, mass conservation, and symmetry**:
  - `Papers.arxiv_2609_11829.iterConv3x3Ones_nonneg`,
    `Papers.arxiv_2609_11829.iterConv3x3Prob_nonneg`: pointwise nonnegativity of all convolution
    iterates.
  - `Papers.arxiv_2609_11829.iterConv3x3Ones_eq_zero_of_gt`,
    `Papers.arxiv_2609_11829.support_iterConv3x3Ones_subset`,
    `Papers.arxiv_2609_11829.one_le_iterConv3x3Ones_of_mem_ball`,
    `Papers.arxiv_2609_11829.support_iterConv3x3Ones_eq`,
    `Papers.arxiv_2609_11829.support_iterConv3x3Prob_eq`: vanishing outside $B^\infty_m(i)$, lower
    bound $\ge 1$ throughout $B^\infty_m(i)$, and exact support identity $\mathrm{supp} =
    B^\infty_m(i)$.
  - `Papers.arxiv_2609_11829.sum_iterConv3x3Ones`, `Papers.arxiv_2609_11829.sum_iterConv3x3Prob`,
    `Papers.arxiv_2609_11829.iterConv3x3Prob_le_one`: exact total mass $9^m$ (unnormalized) and $1$
    (normalized), and upper bound $\le 1$ on transition probabilities.
  - `Papers.arxiv_2609_11829.iterConv3x3Ones_add_translate`,
    `Papers.arxiv_2609_11829.iterConv3x3Ones_neg`, `Papers.arxiv_2609_11829.iterConv3x3Ones_comm`,
    `Papers.arxiv_2609_11829.iterConv3x3Prob_comm`: translation invariance, central-inversion
    invariance, and symmetry in $(i, k)$.
- **Capped partial-coverage kernels and aggregated charger kernel**:
  - `Papers.arxiv_2609_11829.appendixConvCoeff`, `Papers.arxiv_2609_11829.appendixConvCoeff_one`:
    capped ones-convolution coefficient $\min(1, C^{(m)}_{ik} / m)$ (guarded to $\delta_{ik}$ at
    $m = 0$) and its $m = 1$ indicator closed form on $B^\infty_1(i)$.
  - `Papers.arxiv_2609_11829.expectedWalkVisits`,
    `Papers.arxiv_2609_11829.sum_ball_expectedWalkVisits`,
    `Papers.arxiv_2609_11829.uniformWalkKernel`, `Papers.arxiv_2609_11829.uniformWalkKernel_one`:
    cumulative expected visits $\sum_{t=1}^m P^{(t)}_{ik}$ of the uniform $3 \times 3$ walk, exact
    total expected visit count $m$ over $B^\infty_m(i)$, capped accessibility kernel, and $m = 1$
    closed form $(1/9)\,\mathbf{1}_{k \in B^\infty_1(i)}$.
  - `Papers.arxiv_2609_11829.aggregatedChargerKernel`,
    `Papers.arxiv_2609_11829.aggregatedChargerKernel_nonneg`,
    `Papers.arxiv_2609_11829.aggregatedChargerKernel_le_one`,
    `Papers.arxiv_2609_11829.aggregatedChargerKernel_mono`,
    `Papers.arxiv_2609_11829.aggregatedChargerKernel_add_le`: capped multi-charger accessibility
    $K_i(\bm{x}^c) = \min(1, \sum_{k \in \mathcal{I}_c} \gamma_{ik} x^c_k)$ and its unit-interval,
    monotonicity, vanishing, neighborhood-restriction, and subadditivity properties.

## Source correspondence

- `neurips_2026.tex` (`arXiv:2609.11829v3`):
  - Section 5.1 (`\label{gaussian-coverage}`, line 604): uniform $3 \times 3$ diffusion kernel
    estimation and capped multi-station accessibility $K_i(\bm{x}^c)$, formalized by
    `Papers.arxiv_2609_11829.conv3x3UniformStep`, `Papers.arxiv_2609_11829.iterConv3x3Prob`,
    `Papers.arxiv_2609_11829.expectedWalkVisits`, `Papers.arxiv_2609_11829.uniformWalkKernel`, and
    `Papers.arxiv_2609_11829.aggregatedChargerKernel`.
  - Appendix A (`\label{appendix:sets}`, lines 1243–1244) and Appendix E
    (`\label{appendix:math model formulations}`, line 1365): $\ell_\infty$ neighborhood
    $\mathcal{A}_d(i)$ on $\mathbb{Z}^2$, represented by `Combinatorics.Grid.intLInfBall`.
  - Appendix E.1 (`\label{appendix:max coverage ground}`, lines 1385–1406): partial-coverage
    extension and iterative $3 \times 3$ ones-kernel construction of $\gamma^c_{ik}$, formalized by
    `Papers.arxiv_2609_11829.conv3x3OnesStep`, `Papers.arxiv_2609_11829.iterConv3x3Ones`, and
    `Papers.arxiv_2609_11829.appendixConvCoeff`.

## Formalization notes

- In `neurips_2026.tex` (`arXiv:2609.11829v3`), Section 5.1
  (`\label{gaussian-coverage}`, line 604) specifies iterative $3 \times 3$ convolutions with a
  uniform kernel, whereas Appendix E.1 (`\label{appendix:max coverage ground}`, line 1404) describes
  iterating convolutions with a $3 \times 3$ kernel of ones $m$ times and dividing by $m$, stating
  that cell $k$ then gives the expected number of visits by a random walk starting at $i$. Because
  $m$-fold convolution with the $3 \times 3$ ones kernel has total mass $9^m$
  (`Papers.arxiv_2609_11829.sum_iterConv3x3Ones`) rather than $1$, dividing by $m$ gives total mass
  $9^m / m$ (for instance, at $m = 1$ every cell in $B^\infty_1(i)$ receives weight $1$ under
  `Papers.arxiv_2609_11829.appendixConvCoeff_one` rather than $1/9$ under
  `Papers.arxiv_2609_11829.uniformWalkKernel_one`, whereas the cumulative uniform-walk expectation
  `Papers.arxiv_2609_11829.expectedWalkVisits` has total mass $m$ by
  `Papers.arxiv_2609_11829.sum_ball_expectedWalkVisits`). Both kernel formulations are formalized
  side by side, with $m = 0$ guarded explicitly in `Papers.arxiv_2609_11829.appendixConvCoeff`.
- In the displayed constraint on line 1389 of Appendix E.1, the summation domains are written
  $k \in \mathcal{I}_g \cap \mathcal{A}_d(k)$ and $k \in \mathcal{I}_c \cap \mathcal{A}_{d'}(k)$
  with center $k$ rather than $i$; since $\gamma^c_{ik}$ vanishes outside $B^\infty_m(i)$
  (`Papers.arxiv_2609_11829.appendixConvCoeff_eq_zero_of_notMem_ball`,
  `Papers.arxiv_2609_11829.uniformWalkKernel_eq_zero_of_notMem_ball`), summing over
  $k \in \mathcal{I}_c$ and over $k \in \mathcal{I}_c \cap B^\infty_m(i)$ agree identically
  (`Papers.arxiv_2609_11829.aggregatedChargerKernel_filter_ball_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2609_11829

section ConvolutionOperators

private lemma card_intLInfBall_one (x : Fin 2 → ℤ) :
    (Combinatorics.Grid.intLInfBall x 1).card = 9 := by
  rw [Combinatorics.Grid.intLInfBall_def, Fintype.card_piFinset]
  simp only [Fin.prod_univ_two, Int.card_Icc, Nat.cast_one]
  have h0 : (x 0 + 1 + 1 - (x 0 - 1)).toNat = 3 := by omega
  have h1 : (x 1 + 1 + 1 - (x 1 - 1)).toNat = 3 := by omega
  rw [h0, h1]
  rfl

/-- Single-step discrete convolution on $\mathbb{Z}^2$ (`Fin 2 → ℤ`) with the $3 \times 3$ kernel of
ones, spreading each point mass $v \delta_j$ across all nine lattice points in the closed
$\ell_\infty$ unit ball $B^\infty_1(j)$. -/
noncomputable def conv3x3OnesStep (f : (Fin 2 → ℤ) →₀ ℝ) : (Fin 2 → ℤ) →₀ ℝ :=
  f.sum fun j v ↦ (Combinatorics.Grid.intLInfBall j 1).sum fun k ↦ Finsupp.single k v

/-- Definitional unfolding of `WildfireDetection.conv3x3OnesStep`. -/
lemma conv3x3OnesStep_def (f : (Fin 2 → ℤ) →₀ ℝ) :
    conv3x3OnesStep f =
      f.sum fun j v ↦ (Combinatorics.Grid.intLInfBall j 1).sum fun k ↦ Finsupp.single k v :=
  rfl

/-- Pointwise evaluation of `WildfireDetection.conv3x3OnesStep`: the value at $k \in \mathbb{Z}^2$
is the sum of $f(j)$ over the $3 \times 3$ closed $\ell_\infty$ neighborhood $B^\infty_1(k)$. -/
@[simp, grind =]
theorem conv3x3OnesStep_apply (f : (Fin 2 → ℤ) →₀ ℝ) (k : Fin 2 → ℤ) :
    conv3x3OnesStep f k = ∑ j ∈ Combinatorics.Grid.intLInfBall k 1, f j := by
  classical
  rw [conv3x3OnesStep_def, Finsupp.sum_apply]
  have hinner : ∀ j (v : ℝ),
      ((Combinatorics.Grid.intLInfBall j 1).sum fun k' ↦ Finsupp.single k' v) k =
        if j ∈ Combinatorics.Grid.intLInfBall k 1 then v else 0 := by
    intro j v
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Combinatorics.Grid.mem_intLInfBall]
    rw [Combinatorics.Grid.intLInfDist_comm]
  simp_rw [hinner]
  rw [Finsupp.sum, Finset.sum_ite_mem]
  refine Finset.sum_subset Finset.inter_subset_right fun j hj hnot ↦ ?_
  rw [Finset.mem_inter, not_and_or] at hnot
  rcases hnot with hns | hnb
  · exact Finsupp.notMem_support_iff.mp hns
  · exact absurd hj hnb

/-- Applying `WildfireDetection.conv3x3OnesStep` to $0$ yields $0$. -/
@[simp, grind =]
lemma conv3x3OnesStep_zero : conv3x3OnesStep 0 = 0 := by
  ext k
  simp

/-- Additivity of `WildfireDetection.conv3x3OnesStep`. -/
lemma conv3x3OnesStep_add (f g : (Fin 2 → ℤ) →₀ ℝ) :
    conv3x3OnesStep (f + g) = conv3x3OnesStep f + conv3x3OnesStep g := by
  ext k
  simp [Finset.sum_add_distrib]

/-- Scalar-multiplication equivariance of `WildfireDetection.conv3x3OnesStep`. -/
lemma conv3x3OnesStep_smul (c : ℝ) (f : (Fin 2 → ℤ) →₀ ℝ) :
    conv3x3OnesStep (c • f) = c • conv3x3OnesStep f := by
  ext k
  simp [Finset.mul_sum]

/-- Evaluating `WildfireDetection.conv3x3OnesStep` on a single point mass `Finsupp.single i v`
yields $v$ on $B^\infty_1(i)$ and $0$ outside. -/
lemma conv3x3OnesStep_single_apply (i : Fin 2 → ℤ) (v : ℝ) (k : Fin 2 → ℤ) :
    conv3x3OnesStep (Finsupp.single i v) k =
      if k ∈ Combinatorics.Grid.intLInfBall i 1 then v else 0 := by
  classical
  rw [conv3x3OnesStep_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq, Combinatorics.Grid.mem_intLInfBall]
  rw [Combinatorics.Grid.intLInfDist_comm]

/-- `WildfireDetection.conv3x3OnesStep` bundled as an $\mathbb{R}$-linear endomorphism of
`(Fin 2 → ℤ) →₀ ℝ`. -/
noncomputable def conv3x3OnesLinear : ((Fin 2 → ℤ) →₀ ℝ) →ₗ[ℝ] ((Fin 2 → ℤ) →₀ ℝ) where
  toFun := conv3x3OnesStep
  map_add' := conv3x3OnesStep_add
  map_smul' := conv3x3OnesStep_smul

/-- Definitional unfolding of `WildfireDetection.conv3x3OnesLinear`. -/
lemma conv3x3OnesLinear_def :
    conv3x3OnesLinear =
      { toFun := conv3x3OnesStep
        map_add' := conv3x3OnesStep_add
        map_smul' := conv3x3OnesStep_smul } :=
  rfl

/-- Function coercion of `WildfireDetection.conv3x3OnesLinear` agrees with
`WildfireDetection.conv3x3OnesStep`. -/
@[simp, grind =]
lemma conv3x3OnesLinear_apply (f : (Fin 2 → ℤ) →₀ ℝ) :
    conv3x3OnesLinear f = conv3x3OnesStep f :=
  rfl

/-- Iterated $m$-fold discrete convolution with the $3 \times 3$ kernel of ones on $\mathbb{Z}^2$,
initialized from a unit point mass at $i \in \mathbb{Z}^2$. -/
noncomputable def iterConv3x3Ones (i : Fin 2 → ℤ) (m : ℕ) : (Fin 2 → ℤ) →₀ ℝ :=
  conv3x3OnesStep^[m] (Finsupp.single i 1)

/-- Definitional unfolding of `WildfireDetection.iterConv3x3Ones`. -/
lemma iterConv3x3Ones_def (i : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Ones i m = conv3x3OnesStep^[m] (Finsupp.single i 1) :=
  rfl

/-- Zero-step evaluation of `WildfireDetection.iterConv3x3Ones`: unit mass at $i$. -/
@[simp, grind =]
lemma iterConv3x3Ones_zero (i : Fin 2 → ℤ) :
    iterConv3x3Ones i 0 = Finsupp.single i 1 :=
  rfl

/-- Step recurrence $(m + 1)$ for `WildfireDetection.iterConv3x3Ones`. -/
lemma iterConv3x3Ones_succ (i : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Ones i (m + 1) = conv3x3OnesStep (iterConv3x3Ones i m) :=
  Function.iterate_succ_apply' conv3x3OnesStep m (Finsupp.single i 1)

/-- Pointwise step recurrence for `WildfireDetection.iterConv3x3Ones`. -/
lemma iterConv3x3Ones_succ_apply (i : Fin 2 → ℤ) (m : ℕ) (k : Fin 2 → ℤ) :
    iterConv3x3Ones i (m + 1) k =
      ∑ j ∈ Combinatorics.Grid.intLInfBall k 1, iterConv3x3Ones i m j := by
  rw [iterConv3x3Ones_succ, conv3x3OnesStep_apply]

/-- Single-step evaluation ($m = 1$) of `WildfireDetection.iterConv3x3Ones`: indicator of
$B^\infty_1(i)$. -/
@[simp, grind =]
lemma iterConv3x3Ones_one_apply (i k : Fin 2 → ℤ) :
    iterConv3x3Ones i 1 k = if k ∈ Combinatorics.Grid.intLInfBall i 1 then 1 else 0 := by
  rw [iterConv3x3Ones_succ, iterConv3x3Ones_zero, conv3x3OnesStep_single_apply]

/-- Single-step transition operator of the uniform random walk on the $3 \times 3$ closed
$\ell_\infty$ neighborhood $B^\infty_1(\cdot) \subseteq \mathbb{Z}^2$, multiplying
`WildfireDetection.conv3x3OnesStep` by $1/9$. -/
noncomputable def conv3x3UniformStep (f : (Fin 2 → ℤ) →₀ ℝ) : (Fin 2 → ℤ) →₀ ℝ :=
  (1 / 9 : ℝ) • conv3x3OnesStep f

/-- Definitional unfolding of `WildfireDetection.conv3x3UniformStep`. -/
lemma conv3x3UniformStep_def (f : (Fin 2 → ℤ) →₀ ℝ) :
    conv3x3UniformStep f = (1 / 9 : ℝ) • conv3x3OnesStep f :=
  rfl

/-- Pointwise evaluation of `WildfireDetection.conv3x3UniformStep` as the average over
$B^\infty_1(k)$. -/
@[simp, grind =]
lemma conv3x3UniformStep_apply (f : (Fin 2 → ℤ) →₀ ℝ) (k : Fin 2 → ℤ) :
    conv3x3UniformStep f k = (1 / 9 : ℝ) * ∑ j ∈ Combinatorics.Grid.intLInfBall k 1, f j := by
  rw [conv3x3UniformStep_def, Finsupp.smul_apply, smul_eq_mul, conv3x3OnesStep_apply]

/-- Applying `WildfireDetection.conv3x3UniformStep` to $0$ yields $0$. -/
@[simp, grind =]
lemma conv3x3UniformStep_zero : conv3x3UniformStep 0 = 0 := by
  rw [conv3x3UniformStep_def, conv3x3OnesStep_zero, smul_zero]

/-- Scalar-multiplication equivariance of `WildfireDetection.conv3x3UniformStep`. -/
lemma conv3x3UniformStep_smul (c : ℝ) (f : (Fin 2 → ℤ) →₀ ℝ) :
    conv3x3UniformStep (c • f) = c • conv3x3UniformStep f := by
  rw [conv3x3UniformStep_def, conv3x3OnesStep_smul, conv3x3UniformStep_def, smul_comm]

/-- Distribution of the $m$-step uniform $3 \times 3$ random walk on $\mathbb{Z}^2$ starting at
$i \in \mathbb{Z}^2$, obtained by iterating `WildfireDetection.conv3x3UniformStep` $m$ times on
`Finsupp.single i 1`. -/
noncomputable def iterConv3x3Prob (i : Fin 2 → ℤ) (m : ℕ) : (Fin 2 → ℤ) →₀ ℝ :=
  conv3x3UniformStep^[m] (Finsupp.single i 1)

/-- Definitional unfolding of `WildfireDetection.iterConv3x3Prob`. -/
lemma iterConv3x3Prob_def (i : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Prob i m = conv3x3UniformStep^[m] (Finsupp.single i 1) :=
  rfl

/-- Zero-step evaluation of `WildfireDetection.iterConv3x3Prob`: point mass at $i$. -/
@[simp, grind =]
lemma iterConv3x3Prob_zero (i : Fin 2 → ℤ) :
    iterConv3x3Prob i 0 = Finsupp.single i 1 :=
  rfl

/-- Step recurrence $(m + 1)$ for `WildfireDetection.iterConv3x3Prob`. -/
lemma iterConv3x3Prob_succ (i : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Prob i (m + 1) = conv3x3UniformStep (iterConv3x3Prob i m) :=
  Function.iterate_succ_apply' conv3x3UniformStep m (Finsupp.single i 1)

/-- Exact scalar relation between the $m$-step uniform random-walk distribution and the $m$-fold
$3 \times 3$ ones convolution: $P^{(m)}_i = (1/9)^m C^{(m)}_i$. -/
theorem iterConv3x3Prob_eq_smul (i : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Prob i m = ((1 / 9 : ℝ) ^ m) • iterConv3x3Ones i m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterConv3x3Prob_succ, ih, conv3x3UniformStep_smul, conv3x3UniformStep_def,
      ← iterConv3x3Ones_succ, smul_smul, pow_succ]

/-- Pointwise scaling identity relating `WildfireDetection.iterConv3x3Prob` and
`WildfireDetection.iterConv3x3Ones`: $P^{(m)}_i(k) = C^{(m)}_i(k) / 9^m$. -/
theorem iterConv3x3Prob_apply_eq_div_pow (i : Fin 2 → ℤ) (m : ℕ) (k : Fin 2 → ℤ) :
    iterConv3x3Prob i m k = iterConv3x3Ones i m k / (9 : ℝ) ^ m := by
  rw [iterConv3x3Prob_eq_smul, Finsupp.smul_apply, smul_eq_mul, one_div_pow, one_div_mul_eq_div]

end ConvolutionOperators

section StructuralProperties

/-- Every entry of the $m$-fold $3 \times 3$ ones convolution `WildfireDetection.iterConv3x3Ones`
is nonnegative. -/
theorem iterConv3x3Ones_nonneg (i : Fin 2 → ℤ) (m : ℕ) (k : Fin 2 → ℤ) :
    0 ≤ iterConv3x3Ones i m k := by
  induction m generalizing k with
  | zero =>
    classical
    simp only [iterConv3x3Ones_zero, Finsupp.single_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [iterConv3x3Ones_succ_apply]
    exact Finset.sum_nonneg fun j _ ↦ ih j

/-- Every entry of the $m$-step uniform random-walk distribution `WildfireDetection.iterConv3x3Prob`
is nonnegative. -/
theorem iterConv3x3Prob_nonneg (i : Fin 2 → ℤ) (m : ℕ) (k : Fin 2 → ℤ) :
    0 ≤ iterConv3x3Prob i m k := by
  rw [iterConv3x3Prob_apply_eq_div_pow]
  exact div_nonneg (iterConv3x3Ones_nonneg i m k) (by positivity)

/-- `WildfireDetection.iterConv3x3Ones` vanishes whenever the $\ell_\infty$ distance
$\|i - k\|_\infty$ strictly exceeds the number of convolution steps $m$. -/
theorem iterConv3x3Ones_eq_zero_of_gt {i k : Fin 2 → ℤ} {m : ℕ}
    (h : m < Combinatorics.Grid.intLInfDist i k) :
    iterConv3x3Ones i m k = 0 := by
  induction m generalizing k with
  | zero =>
    have hne : i ≠ k := by
      rintro rfl
      simp at h
    rw [iterConv3x3Ones_zero, Finsupp.single_eq_of_ne' hne]
  | succ m ih =>
    rw [iterConv3x3Ones_succ_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ih ?_
    have hjk : Combinatorics.Grid.intLInfDist j k ≤ 1 := by
      rw [Combinatorics.Grid.intLInfDist_comm]
      exact Combinatorics.Grid.mem_intLInfBall.mp hj
    have htri := Combinatorics.Grid.intLInfDist_triangle i j k
    omega

/-- The support of `WildfireDetection.iterConv3x3Ones` $i\;m$ is contained in the closed
$\ell_\infty$ ball $B^\infty_m(i)$. -/
theorem support_iterConv3x3Ones_subset (i : Fin 2 → ℤ) (m : ℕ) :
    (iterConv3x3Ones i m).support ⊆ Combinatorics.Grid.intLInfBall i m := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  rw [Combinatorics.Grid.mem_intLInfBall]
  by_contra! hgt
  exact hk (iterConv3x3Ones_eq_zero_of_gt hgt)

/-- `WildfireDetection.iterConv3x3Prob` vanishes whenever $\|i - k\|_\infty > m$. -/
theorem iterConv3x3Prob_eq_zero_of_gt {i k : Fin 2 → ℤ} {m : ℕ}
    (h : m < Combinatorics.Grid.intLInfDist i k) :
    iterConv3x3Prob i m k = 0 := by
  rw [iterConv3x3Prob_apply_eq_div_pow, iterConv3x3Ones_eq_zero_of_gt h, zero_div]

private def stepToward (i k : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun c ↦ if k c < i c then k c + 1 else if i c < k c then k c - 1 else k c

/-- Every lattice point $k$ in the closed $\ell_\infty$ ball $B^\infty_m(i)$ is reached by at least
one $m$-step $3 \times 3$ path from $i$, so `WildfireDetection.iterConv3x3Ones` $i\;m\;k \ge 1$. -/
theorem one_le_iterConv3x3Ones_of_mem_ball {i k : Fin 2 → ℤ} {m : ℕ}
    (hk : k ∈ Combinatorics.Grid.intLInfBall i m) :
    1 ≤ iterConv3x3Ones i m k := by
  induction m generalizing k with
  | zero =>
    rw [Combinatorics.Grid.intLInfBall_zero, Finset.mem_singleton] at hk
    subst hk
    simp
  | succ m ih =>
    rw [iterConv3x3Ones_succ_apply]
    let j := stepToward i k
    have hk_coord := Combinatorics.Grid.intLInfDist_le_iff.mp
      (Combinatorics.Grid.mem_intLInfBall.mp hk)
    have hj_step : j ∈ Combinatorics.Grid.intLInfBall k 1 := by
      rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_le_iff]
      intro c
      dsimp [j, stepToward]
      split_ifs <;> omega
    have hj_ball : j ∈ Combinatorics.Grid.intLInfBall i m := by
      rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_le_iff]
      intro c
      have hc := hk_coord c
      dsimp [j, stepToward]
      split_ifs <;> omega
    exact (ih hj_ball).trans
      (Finset.single_le_sum (fun x _ ↦ iterConv3x3Ones_nonneg i m x) hj_step)

/-- The support of `WildfireDetection.iterConv3x3Ones` $i\;m$ is equal to the closed $\ell_\infty$
ball $B^\infty_m(i)$. -/
@[simp, grind =]
theorem support_iterConv3x3Ones_eq (i : Fin 2 → ℤ) (m : ℕ) :
    (iterConv3x3Ones i m).support = Combinatorics.Grid.intLInfBall i m :=
  Finset.Subset.antisymm (support_iterConv3x3Ones_subset i m) fun _ hk ↦
    Finsupp.mem_support_iff.mpr (by linarith [one_le_iterConv3x3Ones_of_mem_ball hk])

/-- Strict positivity of `WildfireDetection.iterConv3x3Prob` throughout $B^\infty_m(i)$. -/
theorem iterConv3x3Prob_pos_of_mem_ball {i k : Fin 2 → ℤ} {m : ℕ}
    (hk : k ∈ Combinatorics.Grid.intLInfBall i m) :
    0 < iterConv3x3Prob i m k := by
  rw [iterConv3x3Prob_apply_eq_div_pow]
  exact div_pos (by linarith [one_le_iterConv3x3Ones_of_mem_ball hk]) (by positivity)

/-- The support of `WildfireDetection.iterConv3x3Prob` $i\;m$ is equal to the closed $\ell_\infty$
ball $B^\infty_m(i)$. -/
@[simp, grind =]
theorem support_iterConv3x3Prob_eq (i : Fin 2 → ℤ) (m : ℕ) :
    (iterConv3x3Prob i m).support = Combinatorics.Grid.intLInfBall i m := by
  ext k
  rw [Finsupp.mem_support_iff]
  refine ⟨fun hk ↦ ?_, fun hk ↦ (iterConv3x3Prob_pos_of_mem_ball hk).ne'⟩
  rw [Combinatorics.Grid.mem_intLInfBall]
  by_contra! hgt
  exact hk (iterConv3x3Prob_eq_zero_of_gt hgt)

/-- Applying `WildfireDetection.conv3x3OnesStep` multiplies total mass by $9$. -/
theorem sum_conv3x3OnesStep (f : (Fin 2 → ℤ) →₀ ℝ) :
    (conv3x3OnesStep f).sum (fun _ v ↦ v) = 9 * f.sum (fun _ v ↦ v) := by
  classical
  rw [conv3x3OnesStep_def,
    Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  have hball : ∀ (j : Fin 2 → ℤ) (v : ℝ),
      ((Combinatorics.Grid.intLInfBall j 1).sum fun k ↦ Finsupp.single k v).sum (fun _ w ↦ w) =
        9 * v := by
    intro j v
    rw [Finsupp.sum_finsetSum _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simp only [Finsupp.sum_single_index, Finset.sum_const, nsmul_eq_mul, card_intLInfBall_one]
    norm_num
  simp_rw [hball]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]

/-- Exact total mass of the $m$-fold $3 \times 3$ ones convolution:
$\sum_k C^{(m)}_i(k) = 9^m$. -/
@[simp, grind =]
theorem sum_iterConv3x3Ones (i : Fin 2 → ℤ) (m : ℕ) :
    (iterConv3x3Ones i m).sum (fun _ v ↦ v) = (9 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterConv3x3Ones_succ, sum_conv3x3OnesStep, ih, pow_succ']

/-- Sum of `WildfireDetection.iterConv3x3Ones` $i\;m$ over its support ball $B^\infty_m(i)$ equals
$9^m$. -/
theorem sum_ball_iterConv3x3Ones (i : Fin 2 → ℤ) (m : ℕ) :
    ∑ k ∈ Combinatorics.Grid.intLInfBall i m, iterConv3x3Ones i m k = (9 : ℝ) ^ m := by
  rw [← support_iterConv3x3Ones_eq]
  exact sum_iterConv3x3Ones i m

/-- Exact probability mass conservation for the $m$-step uniform $3 \times 3$ random walk:
$\sum_k P^{(m)}_i(k) = 1$. -/
@[simp, grind =]
theorem sum_iterConv3x3Prob (i : Fin 2 → ℤ) (m : ℕ) :
    (iterConv3x3Prob i m).sum (fun _ v ↦ v) = 1 := by
  rw [Finsupp.sum, support_iterConv3x3Prob_eq]
  simp_rw [iterConv3x3Prob_apply_eq_div_pow, ← Finset.sum_div, sum_ball_iterConv3x3Ones]
  exact div_self (by positivity)

/-- Sum of `WildfireDetection.iterConv3x3Prob` $i\;m$ over $B^\infty_m(i)$ equals $1$. -/
theorem sum_ball_iterConv3x3Prob (i : Fin 2 → ℤ) (m : ℕ) :
    ∑ k ∈ Combinatorics.Grid.intLInfBall i m, iterConv3x3Prob i m k = 1 := by
  rw [← support_iterConv3x3Prob_eq]
  exact sum_iterConv3x3Prob i m

/-- Every $m$-step transition probability `WildfireDetection.iterConv3x3Prob` $i\;m\;k$ is at most
$1$. -/
theorem iterConv3x3Prob_le_one (i : Fin 2 → ℤ) (m : ℕ) (k : Fin 2 → ℤ) :
    iterConv3x3Prob i m k ≤ 1 := by
  by_cases hk : k ∈ Combinatorics.Grid.intLInfBall i m
  · rw [← sum_ball_iterConv3x3Prob i m]
    exact Finset.single_le_sum (fun x _ ↦ iterConv3x3Prob_nonneg i m x) hk
  · rw [Combinatorics.Grid.mem_intLInfBall, not_le] at hk
    rw [iterConv3x3Prob_eq_zero_of_gt hk]
    exact zero_le_one

/-- Every entry of `WildfireDetection.iterConv3x3Ones` $i\;m$ is bounded above by $9^m$. -/
theorem iterConv3x3Ones_le_pow (i : Fin 2 → ℤ) (m : ℕ) (k : Fin 2 → ℤ) :
    iterConv3x3Ones i m k ≤ (9 : ℝ) ^ m := by
  have h := iterConv3x3Prob_le_one i m k
  rw [iterConv3x3Prob_apply_eq_div_pow, div_le_one (by positivity)] at h
  exact h

/-- Translation invariance of `WildfireDetection.iterConv3x3Ones`. -/
@[simp, grind =]
theorem iterConv3x3Ones_add_translate (i k δ : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Ones (i + δ) m (k + δ) = iterConv3x3Ones i m k := by
  induction m generalizing k with
  | zero =>
    classical
    simp only [iterConv3x3Ones_zero, Finsupp.single_apply, add_left_inj]
  | succ m ih =>
    rw [iterConv3x3Ones_succ_apply, iterConv3x3Ones_succ_apply]
    refine Finset.sum_nbij' (fun j ↦ j - δ) (fun j ↦ j + δ) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rw [Combinatorics.Grid.mem_intLInfBall] at hy ⊢
      have htr := Combinatorics.Grid.intLInfDist_add_right k (y - δ) δ
      rw [sub_add_cancel] at htr
      omega
    · intro j hj
      rw [Combinatorics.Grid.mem_intLInfBall] at hj ⊢
      simpa using hj
    · exact fun _ _ ↦ sub_add_cancel _ _
    · exact fun _ _ ↦ add_sub_cancel_right _ _
    · intro y _
      simpa [sub_add_cancel] using ih (y - δ)

/-- Central-inversion invariance of `WildfireDetection.iterConv3x3Ones`. -/
@[simp, grind =]
theorem iterConv3x3Ones_neg (i k : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Ones (-i) m (-k) = iterConv3x3Ones i m k := by
  induction m generalizing k with
  | zero =>
    classical
    simp only [iterConv3x3Ones_zero, Finsupp.single_apply, neg_inj]
  | succ m ih =>
    rw [iterConv3x3Ones_succ_apply, iterConv3x3Ones_succ_apply]
    refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rw [Combinatorics.Grid.mem_intLInfBall] at hy ⊢
      have hneg := Combinatorics.Grid.intLInfDist_neg k (-y)
      rw [neg_neg] at hneg
      omega
    · intro j hj
      rw [Combinatorics.Grid.mem_intLInfBall] at hj ⊢
      exact (Combinatorics.Grid.intLInfDist_neg k j).trans_le hj
    · exact fun _ _ ↦ neg_neg _
    · exact fun _ _ ↦ neg_neg _
    · intro y _
      simpa [neg_neg] using ih (-y)

/-- Symmetry of `WildfireDetection.iterConv3x3Ones` in the source cell $i$ and target cell $k$. -/
theorem iterConv3x3Ones_comm (i k : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Ones i m k = iterConv3x3Ones k m i := by
  calc
    iterConv3x3Ones i m k
      = iterConv3x3Ones (-i) m (-k) := (iterConv3x3Ones_neg i k m).symm
    _ = iterConv3x3Ones (-i + (i + k)) m (-k + (i + k)) :=
        (iterConv3x3Ones_add_translate (-i) (-k) (i + k) m).symm
    _ = iterConv3x3Ones k m i := by
        have hi : -i + (i + k) = k := neg_add_cancel_left i k
        have hk : -k + (i + k) = i := by rw [add_comm i k, neg_add_cancel_left]
        rw [hi, hk]

/-- Translation invariance of `WildfireDetection.iterConv3x3Prob`. -/
@[simp, grind =]
theorem iterConv3x3Prob_add_translate (i k δ : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Prob (i + δ) m (k + δ) = iterConv3x3Prob i m k := by
  rw [iterConv3x3Prob_apply_eq_div_pow, iterConv3x3Prob_apply_eq_div_pow,
    iterConv3x3Ones_add_translate]

/-- Symmetry of `WildfireDetection.iterConv3x3Prob` in the source cell $i$ and target cell $k$. -/
theorem iterConv3x3Prob_comm (i k : Fin 2 → ℤ) (m : ℕ) :
    iterConv3x3Prob i m k = iterConv3x3Prob k m i := by
  rw [iterConv3x3Prob_apply_eq_div_pow, iterConv3x3Prob_apply_eq_div_pow, iterConv3x3Ones_comm]

end StructuralProperties

section CoverageKernels

/-- Capped partial-coverage coefficient $\min(1, C^{(m)}_i(k) / m)$ obtained from $m$ iterations of
the $3 \times 3$ ones convolution divided by $m$, guarded to the Kronecker delta $\delta_{ik}$ when
$m = 0$. -/
noncomputable def appendixConvCoeff (m : ℕ) (i k : Fin 2 → ℤ) : ℝ :=
  if m = 0 then (if k = i then 1 else 0) else min 1 (iterConv3x3Ones i m k / (m : ℝ))

/-- Definitional unfolding of `WildfireDetection.appendixConvCoeff`. -/
lemma appendixConvCoeff_def (m : ℕ) (i k : Fin 2 → ℤ) :
    appendixConvCoeff m i k =
      if m = 0 then (if k = i then 1 else 0) else min 1 (iterConv3x3Ones i m k / (m : ℝ)) :=
  rfl

/-- Zero-step evaluation of `WildfireDetection.appendixConvCoeff`: Kronecker delta $\delta_{ik}$. -/
@[simp, grind =]
lemma appendixConvCoeff_zero (i k : Fin 2 → ℤ) :
    appendixConvCoeff 0 i k = if k = i then 1 else 0 :=
  rfl

/-- Evaluation of `WildfireDetection.appendixConvCoeff` for $m \ne 0$. -/
lemma appendixConvCoeff_of_ne_zero {m : ℕ} (hm : m ≠ 0) (i k : Fin 2 → ℤ) :
    appendixConvCoeff m i k = min 1 (iterConv3x3Ones i m k / (m : ℝ)) := by
  simp [appendixConvCoeff_def, hm]

/-- Nonnegativity of `WildfireDetection.appendixConvCoeff`. -/
theorem appendixConvCoeff_nonneg (m : ℕ) (i k : Fin 2 → ℤ) :
    0 ≤ appendixConvCoeff m i k := by
  rw [appendixConvCoeff_def]
  split_ifs with hm hki
  · exact zero_le_one
  · exact le_rfl
  · exact le_min zero_le_one (div_nonneg (iterConv3x3Ones_nonneg i m k) (Nat.cast_nonneg m))

/-- Upper bound `WildfireDetection.appendixConvCoeff` $\le 1$. -/
theorem appendixConvCoeff_le_one (m : ℕ) (i k : Fin 2 → ℤ) :
    appendixConvCoeff m i k ≤ 1 := by
  rw [appendixConvCoeff_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact min_le_left 1 _

/-- Symmetry of `WildfireDetection.appendixConvCoeff` in $(i, k)$. -/
theorem appendixConvCoeff_comm (m : ℕ) (i k : Fin 2 → ℤ) :
    appendixConvCoeff m i k = appendixConvCoeff m k i := by
  by_cases hm : m = 0
  · subst hm
    simp only [appendixConvCoeff_zero, eq_comm]
  · rw [appendixConvCoeff_of_ne_zero hm, appendixConvCoeff_of_ne_zero hm, iterConv3x3Ones_comm]

/-- Translation invariance of `WildfireDetection.appendixConvCoeff`. -/
@[simp, grind =]
theorem appendixConvCoeff_add_translate (m : ℕ) (i k δ : Fin 2 → ℤ) :
    appendixConvCoeff m (i + δ) (k + δ) = appendixConvCoeff m i k := by
  by_cases hm : m = 0
  · subst hm
    simp only [appendixConvCoeff_zero, add_left_inj]
  · rw [appendixConvCoeff_of_ne_zero hm, appendixConvCoeff_of_ne_zero hm,
      iterConv3x3Ones_add_translate]

/-- `WildfireDetection.appendixConvCoeff` vanishes whenever $\|i - k\|_\infty > m$. -/
theorem appendixConvCoeff_eq_zero_of_gt {m : ℕ} {i k : Fin 2 → ℤ}
    (h : m < Combinatorics.Grid.intLInfDist i k) :
    appendixConvCoeff m i k = 0 := by
  by_cases hm : m = 0
  · subst hm
    have hne : k ≠ i := by
      rintro rfl
      simp at h
    simp [hne]
  · rw [appendixConvCoeff_of_ne_zero hm, iterConv3x3Ones_eq_zero_of_gt h, zero_div,
      min_eq_right zero_le_one]

/-- `WildfireDetection.appendixConvCoeff` vanishes outside the closed $\ell_\infty$ ball
$B^\infty_m(i)$. -/
theorem appendixConvCoeff_eq_zero_of_notMem_ball {m : ℕ} {i k : Fin 2 → ℤ}
    (hk : k ∉ Combinatorics.Grid.intLInfBall i m) :
    appendixConvCoeff m i k = 0 := by
  rw [Combinatorics.Grid.mem_intLInfBall, not_le] at hk
  exact appendixConvCoeff_eq_zero_of_gt hk

/-- Quantitative lower bound $1/m \le \gamma_{ik}$ for `WildfireDetection.appendixConvCoeff` on
$B^\infty_m(i)$ when $1 \le m$. -/
theorem one_div_le_appendixConvCoeff_of_mem_ball {m : ℕ} {i k : Fin 2 → ℤ}
    (hm : 1 ≤ m) (hk : k ∈ Combinatorics.Grid.intLInfBall i m) :
    (1 : ℝ) / (m : ℝ) ≤ appendixConvCoeff m i k := by
  rw [appendixConvCoeff_of_ne_zero (by omega)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine le_min (div_le_one_of_le₀ hm_ge hm_pos.le) ?_
  exact div_le_div_of_nonneg_right (one_le_iterConv3x3Ones_of_mem_ball hk) hm_pos.le

/-- Strict positivity of `WildfireDetection.appendixConvCoeff` on $B^\infty_m(i)$ for $1 \le m$. -/
theorem appendixConvCoeff_pos_of_mem_ball {m : ℕ} {i k : Fin 2 → ℤ}
    (hm : 1 ≤ m) (hk : k ∈ Combinatorics.Grid.intLInfBall i m) :
    0 < appendixConvCoeff m i k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact (div_pos zero_lt_one hm_pos).trans_le (one_div_le_appendixConvCoeff_of_mem_ball hm hk)

/-- Closed form of `WildfireDetection.appendixConvCoeff` at $m = 1$: exact indicator of the
$3 \times 3$ closed $\ell_\infty$ neighborhood $B^\infty_1(i)$. -/
@[simp, grind =]
theorem appendixConvCoeff_one (i k : Fin 2 → ℤ) :
    appendixConvCoeff 1 i k = if k ∈ Combinatorics.Grid.intLInfBall i 1 then 1 else 0 := by
  rw [appendixConvCoeff_of_ne_zero one_ne_zero, Nat.cast_one, div_one, iterConv3x3Ones_one_apply]
  split_ifs <;> simp

/-- Cumulative expected number of visits $\sum_{t=1}^m P^{(t)}_i(k)$ to cell $k \in \mathbb{Z}^2$
during steps $t = 1, \dots, m$ of the uniform $3 \times 3$ random walk starting at
$i \in \mathbb{Z}^2$. -/
noncomputable def expectedWalkVisits (m : ℕ) (i k : Fin 2 → ℤ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 m, iterConv3x3Prob i t k

/-- Definitional unfolding of `WildfireDetection.expectedWalkVisits`. -/
lemma expectedWalkVisits_def (m : ℕ) (i k : Fin 2 → ℤ) :
    expectedWalkVisits m i k = ∑ t ∈ Finset.Icc 1 m, iterConv3x3Prob i t k :=
  rfl

/-- Zero-step evaluation of `WildfireDetection.expectedWalkVisits` is $0$. -/
@[simp, grind =]
lemma expectedWalkVisits_zero (i k : Fin 2 → ℤ) :
    expectedWalkVisits 0 i k = 0 := by
  simp [expectedWalkVisits_def]

/-- Nonnegativity of `WildfireDetection.expectedWalkVisits`. -/
theorem expectedWalkVisits_nonneg (m : ℕ) (i k : Fin 2 → ℤ) :
    0 ≤ expectedWalkVisits m i k :=
  Finset.sum_nonneg fun t _ ↦ iterConv3x3Prob_nonneg i t k

/-- Monotonicity of `WildfireDetection.expectedWalkVisits` with respect to the horizon $m$. -/
theorem expectedWalkVisits_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (i k : Fin 2 → ℤ) :
    expectedWalkVisits m₁ i k ≤ expectedWalkVisits m₂ i k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun t _ _ ↦ iterConv3x3Prob_nonneg i t k

/-- Symmetry of `WildfireDetection.expectedWalkVisits` in $(i, k)$. -/
theorem expectedWalkVisits_comm (m : ℕ) (i k : Fin 2 → ℤ) :
    expectedWalkVisits m i k = expectedWalkVisits m k i := by
  rw [expectedWalkVisits_def, expectedWalkVisits_def]
  exact Finset.sum_congr rfl fun t _ ↦ iterConv3x3Prob_comm i k t

/-- Translation invariance of `WildfireDetection.expectedWalkVisits`. -/
@[simp, grind =]
theorem expectedWalkVisits_add_translate (m : ℕ) (i k δ : Fin 2 → ℤ) :
    expectedWalkVisits m (i + δ) (k + δ) = expectedWalkVisits m i k := by
  rw [expectedWalkVisits_def, expectedWalkVisits_def]
  exact Finset.sum_congr rfl fun t _ ↦ iterConv3x3Prob_add_translate i k δ t

/-- `WildfireDetection.expectedWalkVisits` vanishes whenever $\|i - k\|_\infty > m$. -/
theorem expectedWalkVisits_eq_zero_of_gt {m : ℕ} {i k : Fin 2 → ℤ}
    (h : m < Combinatorics.Grid.intLInfDist i k) :
    expectedWalkVisits m i k = 0 := by
  rw [expectedWalkVisits_def]
  refine Finset.sum_eq_zero fun t ht ↦ iterConv3x3Prob_eq_zero_of_gt ?_
  have htm := (Finset.mem_Icc.mp ht).2
  omega

/-- Strict positivity of `WildfireDetection.expectedWalkVisits` on $B^\infty_m(i)$ for $1 \le m$. -/
theorem expectedWalkVisits_pos_of_mem_ball {m : ℕ} {i k : Fin 2 → ℤ}
    (hm : 1 ≤ m) (hk : k ∈ Combinatorics.Grid.intLInfBall i m) :
    0 < expectedWalkVisits m i k := by
  rw [expectedWalkVisits_def]
  have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
  exact (iterConv3x3Prob_pos_of_mem_ball hk).trans_le
    (Finset.single_le_sum (fun t _ ↦ iterConv3x3Prob_nonneg i t k) hm_mem)

/-- Total expected visits over $B^\infty_m(i)$ across steps $t = 1, \dots, m$ equals $m$. -/
@[simp, grind =]
theorem sum_ball_expectedWalkVisits (m : ℕ) (i : Fin 2 → ℤ) :
    ∑ k ∈ Combinatorics.Grid.intLInfBall i m, expectedWalkVisits m i k = (m : ℝ) := by
  simp_rw [expectedWalkVisits_def]
  rw [Finset.sum_comm]
  have hstep : ∀ t ∈ Finset.Icc 1 m,
      ∑ k ∈ Combinatorics.Grid.intLInfBall i m, iterConv3x3Prob i t k = 1 := by
    intro t ht
    have htm : t ≤ m := (Finset.mem_Icc.mp ht).2
    rw [← Finset.sum_subset (Combinatorics.Grid.intLInfBall_mono i htm), sum_ball_iterConv3x3Prob]
    intro k _ hnot
    rw [Combinatorics.Grid.mem_intLInfBall, not_le] at hnot
    exact iterConv3x3Prob_eq_zero_of_gt hnot
  rw [Finset.sum_congr rfl hstep, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]

/-- Capped partial-coverage kernel $\min(1, \sum_{t=1}^m P^{(t)}_i(k))$ induced by the uniform
$3 \times 3$ random walk over $m$ steps. -/
noncomputable def uniformWalkKernel (m : ℕ) (i k : Fin 2 → ℤ) : ℝ :=
  min 1 (expectedWalkVisits m i k)

/-- Definitional unfolding of `WildfireDetection.uniformWalkKernel`. -/
lemma uniformWalkKernel_def (m : ℕ) (i k : Fin 2 → ℤ) :
    uniformWalkKernel m i k = min 1 (expectedWalkVisits m i k) :=
  rfl

/-- Zero-step evaluation of `WildfireDetection.uniformWalkKernel` is $0$. -/
@[simp, grind =]
lemma uniformWalkKernel_zero (i k : Fin 2 → ℤ) :
    uniformWalkKernel 0 i k = 0 := by
  simp [uniformWalkKernel_def]

/-- Nonnegativity of `WildfireDetection.uniformWalkKernel`. -/
theorem uniformWalkKernel_nonneg (m : ℕ) (i k : Fin 2 → ℤ) :
    0 ≤ uniformWalkKernel m i k :=
  le_min zero_le_one (expectedWalkVisits_nonneg m i k)

/-- Upper bound `WildfireDetection.uniformWalkKernel` $\le 1$. -/
theorem uniformWalkKernel_le_one (m : ℕ) (i k : Fin 2 → ℤ) :
    uniformWalkKernel m i k ≤ 1 :=
  min_le_left 1 _

/-- Monotonicity of `WildfireDetection.uniformWalkKernel` with respect to the horizon $m$. -/
theorem uniformWalkKernel_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (i k : Fin 2 → ℤ) :
    uniformWalkKernel m₁ i k ≤ uniformWalkKernel m₂ i k :=
  min_le_min_left 1 (expectedWalkVisits_mono h i k)

/-- Symmetry of `WildfireDetection.uniformWalkKernel` in $(i, k)$. -/
theorem uniformWalkKernel_comm (m : ℕ) (i k : Fin 2 → ℤ) :
    uniformWalkKernel m i k = uniformWalkKernel m k i := by
  rw [uniformWalkKernel_def, uniformWalkKernel_def, expectedWalkVisits_comm]

/-- Translation invariance of `WildfireDetection.uniformWalkKernel`. -/
@[simp, grind =]
theorem uniformWalkKernel_add_translate (m : ℕ) (i k δ : Fin 2 → ℤ) :
    uniformWalkKernel m (i + δ) (k + δ) = uniformWalkKernel m i k := by
  rw [uniformWalkKernel_def, uniformWalkKernel_def, expectedWalkVisits_add_translate]

/-- `WildfireDetection.uniformWalkKernel` vanishes whenever $\|i - k\|_\infty > m$. -/
theorem uniformWalkKernel_eq_zero_of_gt {m : ℕ} {i k : Fin 2 → ℤ}
    (h : m < Combinatorics.Grid.intLInfDist i k) :
    uniformWalkKernel m i k = 0 := by
  rw [uniformWalkKernel_def, expectedWalkVisits_eq_zero_of_gt h, min_eq_right zero_le_one]

/-- `WildfireDetection.uniformWalkKernel` vanishes outside $B^\infty_m(i)$. -/
theorem uniformWalkKernel_eq_zero_of_notMem_ball {m : ℕ} {i k : Fin 2 → ℤ}
    (hk : k ∉ Combinatorics.Grid.intLInfBall i m) :
    uniformWalkKernel m i k = 0 := by
  rw [Combinatorics.Grid.mem_intLInfBall, not_le] at hk
  exact uniformWalkKernel_eq_zero_of_gt hk

/-- Strict positivity of `WildfireDetection.uniformWalkKernel` on $B^\infty_m(i)$ for $1 \le m$. -/
theorem uniformWalkKernel_pos_of_mem_ball {m : ℕ} {i k : Fin 2 → ℤ}
    (hm : 1 ≤ m) (hk : k ∈ Combinatorics.Grid.intLInfBall i m) :
    0 < uniformWalkKernel m i k :=
  lt_min zero_lt_one (expectedWalkVisits_pos_of_mem_ball hm hk)

/-- Closed form of `WildfireDetection.uniformWalkKernel` at $m = 1$: equal to $1/9$ on
$B^\infty_1(i)$ and $0$ outside. -/
@[simp, grind =]
theorem uniformWalkKernel_one (i k : Fin 2 → ℤ) :
    uniformWalkKernel 1 i k =
      if k ∈ Combinatorics.Grid.intLInfBall i 1 then (1 / 9 : ℝ) else 0 := by
  rw [uniformWalkKernel_def, expectedWalkVisits_def, Finset.Icc_self, Finset.sum_singleton,
    iterConv3x3Prob_apply_eq_div_pow, pow_one, iterConv3x3Ones_one_apply]
  split_ifs
  · exact min_eq_right (by norm_num)
  · norm_num

/-- Aggregated charging-station accessibility $K_i(\bm{x}^c) =
\min(1, \sum_{k \in \mathcal{I}_c} \gamma_{ik} x^c_k)$ at cell $i \in \mathbb{Z}^2$ from an
integer charger placement $\bm{x}^c : (\mathrm{Fin}\,2 \to \mathbb{Z}) \to \mathbb{N}$ over
candidate sites $\mathcal{I}_c$, capped at $1$. -/
noncomputable def aggregatedChargerKernel (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (Ic : Finset (Fin 2 → ℤ)) (xc : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) : ℝ :=
  min 1 (∑ k ∈ Ic, γ i k * (xc k : ℝ))

/-- Definitional unfolding of `WildfireDetection.aggregatedChargerKernel`. -/
lemma aggregatedChargerKernel_def (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (Ic : Finset (Fin 2 → ℤ)) (xc : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) :
    aggregatedChargerKernel γ Ic xc i = min 1 (∑ k ∈ Ic, γ i k * (xc k : ℝ)) :=
  rfl

/-- Over an empty candidate charger set $\mathcal{I}_c = \emptyset$,
`WildfireDetection.aggregatedChargerKernel` vanishes identically. -/
@[simp, grind =]
lemma aggregatedChargerKernel_empty (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (xc : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) :
    aggregatedChargerKernel γ ∅ xc i = 0 := by
  simp [aggregatedChargerKernel_def]

/-- When no charging stations are placed ($\bm{x}^c \equiv 0$), the aggregated charger kernel
vanishes identically. -/
@[simp, grind =]
theorem aggregatedChargerKernel_zero (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (Ic : Finset (Fin 2 → ℤ)) (i : Fin 2 → ℤ) :
    aggregatedChargerKernel γ Ic 0 i = 0 := by
  simp [aggregatedChargerKernel_def]

/-- `WildfireDetection.aggregatedChargerKernel` vanishes whenever $\bm{x}^c$ is zero on every site
in $\mathcal{I}_c$. -/
theorem aggregatedChargerKernel_eq_zero_of_eq_zero_on (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (Ic : Finset (Fin 2 → ℤ)) {xc : (Fin 2 → ℤ) → ℕ} (i : Fin 2 → ℤ)
    (hxc : ∀ k ∈ Ic, xc k = 0) :
    aggregatedChargerKernel γ Ic xc i = 0 := by
  rw [aggregatedChargerKernel_def, Finset.sum_eq_zero, min_eq_right zero_le_one]
  intro k hk
  simp [hxc k hk]

/-- Upper bound `WildfireDetection.aggregatedChargerKernel` $\le 1$. -/
theorem aggregatedChargerKernel_le_one (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (Ic : Finset (Fin 2 → ℤ)) (xc : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) :
    aggregatedChargerKernel γ Ic xc i ≤ 1 :=
  min_le_left 1 _

/-- Nonnegativity of `WildfireDetection.aggregatedChargerKernel` for any nonnegative kernel
$0 \le \gamma$. -/
theorem aggregatedChargerKernel_nonneg {γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    (hγ : 0 ≤ γ) (Ic : Finset (Fin 2 → ℤ)) (xc : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) :
    0 ≤ aggregatedChargerKernel γ Ic xc i :=
  le_min zero_le_one
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ i k) (Nat.cast_nonneg (xc k)))

/-- Pointwise monotonicity of `WildfireDetection.aggregatedChargerKernel` in the charger placement
$\bm{x}^c$ for any nonnegative kernel $0 \le \gamma$. -/
theorem aggregatedChargerKernel_mono {γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    (hγ : 0 ≤ γ) (Ic : Finset (Fin 2 → ℤ)) {xc₁ xc₂ : (Fin 2 → ℤ) → ℕ}
    (hxc : xc₁ ≤ xc₂) (i : Fin 2 → ℤ) :
    aggregatedChargerKernel γ Ic xc₁ i ≤ aggregatedChargerKernel γ Ic xc₂ i := by
  rw [aggregatedChargerKernel_def, aggregatedChargerKernel_def]
  refine min_le_min_left 1 (Finset.sum_le_sum fun k _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hxc k)) (hγ i k)

/-- Subadditivity of `WildfireDetection.aggregatedChargerKernel` in the charger placement
$\bm{x}^c$ for any nonnegative kernel $0 \le \gamma$. -/
theorem aggregatedChargerKernel_add_le {γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    (hγ : 0 ≤ γ) (Ic : Finset (Fin 2 → ℤ)) (xc₁ xc₂ : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) :
    aggregatedChargerKernel γ Ic (xc₁ + xc₂) i ≤
      aggregatedChargerKernel γ Ic xc₁ i + aggregatedChargerKernel γ Ic xc₂ i := by
  rw [aggregatedChargerKernel_def, aggregatedChargerKernel_def, aggregatedChargerKernel_def]
  let A := ∑ k ∈ Ic, γ i k * (xc₁ k : ℝ)
  let B := ∑ k ∈ Ic, γ i k * (xc₂ k : ℝ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ i k) (Nat.cast_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ i k) (Nat.cast_nonneg _)
  have hsum : (∑ k ∈ Ic, γ i k * ((xc₁ + xc₂) k : ℝ)) = A + B := by
    simp only [A, B, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  rcases le_total 1 A with h1A | hA1
  · have hminA : min 1 A = 1 := min_eq_left h1A
    have hminB : 0 ≤ min 1 B := le_min zero_le_one hB
    linarith [min_le_left 1 (A + B)]
  · rcases le_total 1 B with h1B | hB1
    · have hminB : min 1 B = 1 := min_eq_left h1B
      have hminA : 0 ≤ min 1 A := le_min zero_le_one hA
      linarith [min_le_left 1 (A + B)]
    · rw [min_eq_right hA1, min_eq_right hB1]
      exact min_le_right 1 (A + B)

/-- Restricting the candidate charger set $\mathcal{I}_c$ to $\mathcal{I}_c \cap B^\infty_m(i)$
leaves `WildfireDetection.aggregatedChargerKernel` unchanged whenever $\gamma_{ik} = 0$ outside
$B^\infty_m(i)$. -/
theorem aggregatedChargerKernel_filter_ball_eq (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (Ic : Finset (Fin 2 → ℤ)) (xc : (Fin 2 → ℤ) → ℕ) (i : Fin 2 → ℤ) (m : ℕ)
    (hvanish : ∀ k ∉ Combinatorics.Grid.intLInfBall i m, γ i k = 0) :
    aggregatedChargerKernel γ
        (Ic.filter fun k ↦ k ∈ Combinatorics.Grid.intLInfBall i m) xc i =
      aggregatedChargerKernel γ Ic xc i := by
  rw [aggregatedChargerKernel_def, aggregatedChargerKernel_def]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
  rw [Finset.mem_filter, not_and] at hnot
  rw [hvanish k (hnot hk), zero_mul]

/-- Evaluating `WildfireDetection.aggregatedChargerKernel` on a single charger placed at
$k_0 \in \mathcal{I}_c$ recovers the individual partial-coverage weight $\gamma_{ik_0}$ whenever
$\gamma_{ik_0} \le 1$. -/
theorem aggregatedChargerKernel_single_of_le_one (γ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    {Ic : Finset (Fin 2 → ℤ)} {k₀ : Fin 2 → ℤ} (hk₀ : k₀ ∈ Ic) (i : Fin 2 → ℤ)
    (hle : γ i k₀ ≤ 1) :
    aggregatedChargerKernel γ Ic (Pi.single k₀ 1) i = γ i k₀ := by
  classical
  rw [aggregatedChargerKernel_def, Finset.sum_eq_single k₀]
  · simp [min_eq_right hle]
  · intro k _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hnot
    exact absurd hk₀ hnot

end CoverageKernels

end Papers.arxiv_2609_11829
