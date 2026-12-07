module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2606_01685.HighDemand
public import Papers.arxiv_2606_01685.ProductStep
public import Papers.arxiv_2606_01685.RecursionBounds

/-!
# Recursive Construction and Asymptotic Upper Bound on Hypercube Optimal Pebbling

This module combines the probabilistic high-demand fiber construction, the Cartesian product
composition step, and the certified recursion-parameter estimates to construct solvable pebbling
distributions on the $n$-dimensional hypercube $Q_n$ (`SimpleGraph.hypercubeGraph n`) of size
$O((4/3)^n)$:

1. **Recursive solvable distribution and normalized ratio**: `SimpleGraph.recursiveHypercubeDist`
   constructs $D_n : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{N}$ by well-founded recursion
   on $n$, placing $2^{\lfloor n/5 \rfloor}$ pebbles per vertex below `pebblingCertifiedCutoff`
   ($N_0$) and composing high-demand fiber distributions on $Q_{a(n)}$ ($\delta = n^{-2}$) across
   occupied piles of $D_{m(n)}$ above $N_0$, so $|D_n| \le (1 + n^{-2}) |D_{m(n)}| (4/3)^{a(n)}$ and
   `SimpleGraph.recursiveHypercubeRatio` ($R_n = |D_n| / (4/3)^n$) satisfies
   $R_n \le (1 + n^{-2}) R_{m(n)} \le (1 + 2 n^{-2}) R_{m(n)}$.
2. **Certified uniform upper bound**: `SimpleGraph.ratio_le_pebblingCertifiedConst_of_recurrence`
   telescopes the multiplicative loss to $R_n \le C_{\mathrm{Lean}}$ (`pebblingCertifiedConst`) for
   all $n \in \mathbb{N}$, yielding $o(Q_n) \le |D_n| \le C_{\mathrm{Lean}} (4/3)^n$ both for
   `optimalPebblingNumber` and for `IsOptimalPebblingNumber`.
3. **Asymptotic upper bound**: deduces $o(Q_n) = O((4/3)^n)$ as $n \to \infty$
   (`optimalPebblingNumber_hypercubeGraph_isBigO`) and its positive-constant existential form
   (`exists_const_optimalPebblingNumber_hypercubeGraph_le`).

## Main declarations
- `SimpleGraph.recursiveHypercubeDist`, `SimpleGraph.recursiveHypercubeRatio`: recursively
  constructed solvable pebbling distribution $D_n$ on $Q_n$ and normalized ratio
  $R_n = |D_n| / (4/3)^n$.
- `SimpleGraph.isPebblingSolvable_recursiveHypercubeDist`,
  `SimpleGraph.two_pow_div_five_le_recursiveHypercubeDist`,
  `SimpleGraph.pebblingSize_recursiveHypercubeDist_le_step`,
  `SimpleGraph.recursiveHypercubeRatio_le_step`,
  `SimpleGraph.recursiveHypercubeRatio_le_two_step`: solvability, pile-size invariant, and step
  recurrence inequalities.
- `SimpleGraph.recursiveHypercubeRatio_le_pebblingCertifiedConst`,
  `SimpleGraph.pebblingSize_recursiveHypercubeDist_le`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst`,
  `SimpleGraph.le_pebblingCertifiedConst_of_isOptimalPebblingNumber_hypercubeGraph`: uniform
  certified upper bounds $R_n \le C_{\mathrm{Lean}}$ and $o(Q_n) \le C_{\mathrm{Lean}} (4/3)^n$.
- `SimpleGraph.optimalPebblingNumber_hypercubeGraph_isBigO`,
  `SimpleGraph.exists_const_optimalPebblingNumber_hypercubeGraph_le`: asymptotic upper bound
  $o(Q_n) = O((4/3)^n)$.

## Source correspondence
- `main.tex` (`arXiv:2606.01685v2`):
  - `\label{def:parameters}`, `\label{lem:recurrence}`: `SimpleGraph.recursiveHypercubeDist`,
    `SimpleGraph.recursiveHypercubeDist_of_lt`,
    `SimpleGraph.pebblingSize_recursiveHypercubeDist_of_lt`,
    `SimpleGraph.recursiveHypercubeRatio`, `SimpleGraph.recursiveHypercubeRatio_def`,
    `SimpleGraph.recursiveHypercubeRatio_nonneg`,
    `SimpleGraph.isPebblingSolvable_recursiveHypercubeDist`,
    `SimpleGraph.two_pow_div_five_le_recursiveHypercubeDist`,
    `SimpleGraph.pebblingSize_recursiveHypercubeDist_le_step`,
    `SimpleGraph.recursiveHypercubeRatio_le_step`,
    `SimpleGraph.recursiveHypercubeRatio_le_two_step`.
  - `\label{lem:loss}`, `\label{thm:certified}`:
    `SimpleGraph.recursiveHypercubeRatio_of_lt`,
    `SimpleGraph.recursiveHypercubeRatio_le_pebblingBaseRatioSum`,
    `SimpleGraph.recursiveHypercubeRatio_le_pebblingCertifiedConst`,
    `SimpleGraph.pebblingSize_recursiveHypercubeDist_le`,
    `SimpleGraph.optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst`,
    `SimpleGraph.le_pebblingCertifiedConst_of_isOptimalPebblingNumber_hypercubeGraph`.
  - `\label{thm:upper}`: `SimpleGraph.optimalPebblingNumber_hypercubeGraph_isBigO`,
    `SimpleGraph.exists_const_optimalPebblingNumber_hypercubeGraph_le`.

## Formalization Notes
None.
-/

public section

namespace SimpleGraph

/-! ### 1. Recursive Solvable Distribution $D_n$ and Normalized Ratio $R_n$ -/

private lemma exists_recursive_step_dist {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n)
    {E : (Fin (pebblingCoarseDim n) → Bool) → ℕ}
    (hE_solv : (hypercubeGraph (pebblingCoarseDim n)).IsPebblingSolvable E)
    (hE_pile : ∀ z : Fin (pebblingCoarseDim n) → Bool,
      0 < E z → 2 ^ (pebblingCoarseDim n / 5) ≤ E z) :
    ∃ D : (Fin n → Bool) → ℕ,
      (hypercubeGraph n).IsPebblingSolvable D ∧
      (pebblingSize D : ℝ) ≤
        (1 + (n : ℝ) ^ (-2 : ℤ)) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ pebblingFiberDim n ∧
      ∀ u : Fin n → Bool, 0 < D u → 2 ^ (n / 5) ≤ D u := by
  have ha_cut : pebblingDemandDimCutoff ≤ pebblingFiberDim n := by
    rw [pebblingDemandDimCutoff_def]
    exact ten_pow_eight_le_pebblingFiberDim hn
  have hδ_lo : ((pebblingFiberDim n : ℝ) ^ (-3 : ℤ)) ≤ (n : ℝ) ^ (-2 : ℤ) :=
    pebblingFiberDim_inv_cube_le hn
  have hδ_hi : (n : ℝ) ^ (-2 : ℤ) ≤ 1 / 2 := inv_sq_le_half_of_cutoff hn
  have hpile_exp : 2 ^ (n / 5) ≤ 2 ^ (pebblingFiberDim n / 3) :=
    Nat.pow_le_pow_right (by omega) (div_five_le_pebblingFiberDim_div_three hn)
  refine exists_isPebblingSolvable_hypercubeGraph_of_product
    (pebblingFiberDim_add_coarseDim hn).symm hE_solv fun z hz ↦ ?_
  have hT :
      pebblingDemandMultConst * ((n : ℝ) ^ (-2 : ℤ)) ^ (-2 : ℤ) * (pebblingFiberDim n : ℝ) *
        (2 : ℝ) ^ (pebblingDemandExpConst *
          Real.sqrt ((pebblingFiberDim n : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ)))) ≤
        (E z : ℝ) := by
    rw [pebblingDemandMultConst_def, pebblingDemandExpConst_def]
    exact (demand_threshold_le_two_pow_coarseDim_div_five hn).trans (Nat.cast_le.mpr (hE_pile z hz))
  obtain ⟨_, F_z, hF_solv, hF_size, hF_pile⟩ :=
    exists_highDemand_hypercube_dist_concrete ha_cut hδ_lo hδ_hi hT
  exact ⟨F_z, hF_solv, hF_size, fun x hx ↦ hpile_exp.trans (hF_pile x hx)⟩

private abbrev RecursiveHypercubeSubtype (n : ℕ) :=
  { D : (Fin n → Bool) → ℕ //
    (hypercubeGraph n).IsPebblingSolvable D ∧
    ∀ u : Fin n → Bool, 0 < D u → 2 ^ (n / 5) ≤ D u }

private noncomputable def recursiveHypercubeStep (n : ℕ)
    (rec : ∀ m, m < n → RecursiveHypercubeSubtype m) : RecursiveHypercubeSubtype n :=
  if hn : pebblingCertifiedCutoff ≤ n then
    let prev := rec (pebblingCoarseDim n) (pebblingCoarseDim_lt hn)
    have hex := exists_recursive_step_dist hn prev.2.1 prev.2.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2⟩
  else
    ⟨fun _ ↦ 2 ^ (n / 5),
      (hypercubeGraph n).isPebblingSolvable_const_one.mono_dist (fun _ ↦ Nat.one_le_two_pow),
      fun _ _ ↦ le_rfl⟩

private noncomputable def recursiveHypercubePack (n : ℕ) : RecursiveHypercubeSubtype n :=
  Nat.lt_wfRel.wf.fix recursiveHypercubeStep n

private lemma recursiveHypercubePack_eq (n : ℕ) :
    recursiveHypercubePack n = recursiveHypercubeStep n (fun m _ ↦ recursiveHypercubePack m) :=
  Nat.lt_wfRel.wf.fix_eq recursiveHypercubeStep n

/-- Recursively constructed solvable pebbling distribution $D_n$ on `hypercubeGraph n` ($Q_n$):
places $2^{\lfloor n/5 \rfloor}$ pebbles at every vertex for $n < N_0$, and composes high-demand
fiber distributions on $Q_{a(n)}$ across the occupied piles of $D_{m(n)}$ for $n \ge N_0$. -/
noncomputable def recursiveHypercubeDist (n : ℕ) : (Fin n → Bool) → ℕ :=
  (recursiveHypercubePack n).1

end SimpleGraph

end

@[expose] public section

namespace SimpleGraph

/-- Below `pebblingCertifiedCutoff`, `recursiveHypercubeDist n` places $2^{\lfloor n/5 \rfloor}$
pebbles at every vertex of $Q_n$. -/
theorem recursiveHypercubeDist_of_lt {n : ℕ} (hn : n < pebblingCertifiedCutoff) :
    recursiveHypercubeDist n = fun _ : Fin n → Bool ↦ 2 ^ (n / 5) := by
  unfold recursiveHypercubeDist
  rw [recursiveHypercubePack_eq, recursiveHypercubeStep]
  simp [Nat.not_le_of_gt hn]

/-- Below `pebblingCertifiedCutoff`, `recursiveHypercubeDist n` has total pebble size
$2^n \cdot 2^{\lfloor n/5 \rfloor}$. -/
theorem pebblingSize_recursiveHypercubeDist_of_lt {n : ℕ} (hn : n < pebblingCertifiedCutoff) :
    pebblingSize (recursiveHypercubeDist n) = 2 ^ n * 2 ^ (n / 5) := by
  rw [recursiveHypercubeDist_of_lt hn, pebblingSize_const]
  simp

/-- Normalized pebbling size ratio $R_n = |D_n| / (4/3)^n$ of `recursiveHypercubeDist n`. -/
noncomputable def recursiveHypercubeRatio (n : ℕ) : ℝ :=
  (pebblingSize (recursiveHypercubeDist n) : ℝ) / ((4 : ℝ) / 3) ^ n

/-- Definitional formula for `SimpleGraph.recursiveHypercubeRatio`. -/
theorem recursiveHypercubeRatio_def (n : ℕ) :
    recursiveHypercubeRatio n =
      (pebblingSize (recursiveHypercubeDist n) : ℝ) / ((4 : ℝ) / 3) ^ n :=
  rfl

/-- For every dimension $n$, `recursiveHypercubeRatio n` is nonnegative. -/
theorem recursiveHypercubeRatio_nonneg (n : ℕ) : 0 ≤ recursiveHypercubeRatio n := by
  rw [recursiveHypercubeRatio_def]
  positivity

/-- For every dimension $n$, `recursiveHypercubeDist n` is `1`-solvable on `hypercubeGraph n`. -/
theorem isPebblingSolvable_recursiveHypercubeDist (n : ℕ) :
    (hypercubeGraph n).IsPebblingSolvable (recursiveHypercubeDist n) :=
  (recursiveHypercubePack n).2.1

/-- Every occupied vertex of `recursiveHypercubeDist n` holds at least $2^{\lfloor n/5 \rfloor}$
pebbles. -/
theorem two_pow_div_five_le_recursiveHypercubeDist {n : ℕ} {u : Fin n → Bool}
    (hu : 0 < recursiveHypercubeDist n u) :
    2 ^ (n / 5) ≤ recursiveHypercubeDist n u :=
  (recursiveHypercubePack n).2.2 u hu

/-- Above `pebblingCertifiedCutoff`, the total pebble size of `recursiveHypercubeDist n` satisfies
$|D_n| \le (1 + n^{-2}) |D_{m(n)}| (4/3)^{a(n)}$. -/
theorem pebblingSize_recursiveHypercubeDist_le_step {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    (pebblingSize (recursiveHypercubeDist n) : ℝ) ≤
      (1 + (n : ℝ) ^ (-2 : ℤ)) *
        (pebblingSize (recursiveHypercubeDist (pebblingCoarseDim n)) : ℝ) *
        ((4 : ℝ) / 3) ^ pebblingFiberDim n := by
  conv_lhs =>
    unfold recursiveHypercubeDist
    rw [recursiveHypercubePack_eq, recursiveHypercubeStep]
  simp only [hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_recursive_step_dist hn
    (recursiveHypercubePack (pebblingCoarseDim n)).2.1
    (recursiveHypercubePack (pebblingCoarseDim n)).2.2)).2.1

/-- Above `pebblingCertifiedCutoff`, the normalized ratio satisfies the exact step bound
$R_n \le (1 + n^{-2}) R_{m(n)}$. -/
theorem recursiveHypercubeRatio_le_step {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    recursiveHypercubeRatio n ≤
      (1 + (n : ℝ) ^ (-2 : ℤ)) * recursiveHypercubeRatio (pebblingCoarseDim n) := by
  rw [recursiveHypercubeRatio_def, recursiveHypercubeRatio_def]
  have hpart : ((4 : ℝ) / 3) ^ n =
      ((4 : ℝ) / 3) ^ pebblingFiberDim n * ((4 : ℝ) / 3) ^ pebblingCoarseDim n := by
    rw [← pow_add, pebblingFiberDim_add_coarseDim hn]
  rw [hpart, div_le_iff₀ (by positivity)]
  refine (pebblingSize_recursiveHypercubeDist_le_step hn).trans_eq ?_
  have hpos : ((4 : ℝ) / 3) ^ pebblingCoarseDim n ≠ 0 := by positivity
  field_simp [hpos]

/-- Above `pebblingCertifiedCutoff`, the normalized ratio satisfies the relaxed recurrence
$R_n \le (1 + 2 n^{-2}) R_{m(n)}$. -/
theorem recursiveHypercubeRatio_le_two_step {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    recursiveHypercubeRatio n ≤
      (1 + 2 * (n : ℝ) ^ (-2 : ℤ)) * recursiveHypercubeRatio (pebblingCoarseDim n) := by
  refine (recursiveHypercubeRatio_le_step hn).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-2 : ℤ) by positivity])
    (recursiveHypercubeRatio_nonneg (pebblingCoarseDim n))

/-! ### 2. Certified Global Upper Bound -/

/-- Below `pebblingCertifiedCutoff`, the normalized ratio equals
$2^{\lfloor b/5 \rfloor} (3/2)^b$. -/
theorem recursiveHypercubeRatio_of_lt {b : ℕ} (hb : b < pebblingCertifiedCutoff) :
    recursiveHypercubeRatio b = (2 : ℝ) ^ (b / 5) * ((3 : ℝ) / 2) ^ b := by
  rw [recursiveHypercubeRatio_def, pebblingSize_recursiveHypercubeDist_of_lt hb]
  push_cast
  rw [mul_comm ((2 : ℝ) ^ b), mul_div_assoc, ← div_pow]
  norm_num

/-- Below `pebblingCertifiedCutoff`, `recursiveHypercubeRatio b` is bounded above by
`pebblingBaseRatioSum` ($R_{\mathrm{base}}$). -/
theorem recursiveHypercubeRatio_le_pebblingBaseRatioSum
    {b : ℕ} (hb : b < pebblingCertifiedCutoff) :
    recursiveHypercubeRatio b ≤ pebblingBaseRatioSum := by
  rw [recursiveHypercubeRatio_of_lt hb]
  exact two_pow_div_five_mul_three_halves_pow_le_pebblingBaseRatioSum hb

/-- Uniform certified ratio bound: for every $n \in \mathbb{N}$,
$R_n \le C_{\mathrm{Lean}}$ (`pebblingCertifiedConst`). -/
theorem recursiveHypercubeRatio_le_pebblingCertifiedConst (n : ℕ) :
    recursiveHypercubeRatio n ≤ pebblingCertifiedConst :=
  ratio_le_pebblingCertifiedConst_of_recurrence
    recursiveHypercubeRatio_nonneg
    (fun _ hb ↦ recursiveHypercubeRatio_le_pebblingBaseRatioSum hb)
    (fun _ hn ↦ recursiveHypercubeRatio_le_two_step hn)
    n

/-- Uniform certified size bound on `recursiveHypercubeDist n`: for every $n \in \mathbb{N}$,
$|D_n| \le C_{\mathrm{Lean}} (4/3)^n$. -/
theorem pebblingSize_recursiveHypercubeDist_le (n : ℕ) :
    (pebblingSize (recursiveHypercubeDist n) : ℝ) ≤
      pebblingCertifiedConst * ((4 : ℝ) / 3) ^ n := by
  have h := recursiveHypercubeRatio_le_pebblingCertifiedConst n
  rwa [recursiveHypercubeRatio_def, div_le_iff₀ (by positivity)] at h

/-- Certified global upper bound on the optimal pebbling number of the $n$-cube: for every
$n \in \mathbb{N}$, $o(Q_n) \le C_{\mathrm{Lean}} (4/3)^n$. -/
theorem optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst (n : ℕ) :
    ((hypercubeGraph n).optimalPebblingNumber : ℝ) ≤
      pebblingCertifiedConst * ((4 : ℝ) / 3) ^ n :=
  (Nat.cast_le.mpr
    ((hypercubeGraph n).optimalPebblingNumber_le_of_isPebblingSolvable
      (isPebblingSolvable_recursiveHypercubeDist n))).trans
    (pebblingSize_recursiveHypercubeDist_le n)

/-- Certified relational upper bound: any integer $k$ satisfying the relational predicate
`(hypercubeGraph n).IsOptimalPebblingNumber k` satisfies $k \le C_{\mathrm{Lean}} (4/3)^n$. -/
theorem le_pebblingCertifiedConst_of_isOptimalPebblingNumber_hypercubeGraph {n k : ℕ}
    (hk : (hypercubeGraph n).IsOptimalPebblingNumber k) :
    (k : ℝ) ≤ pebblingCertifiedConst * ((4 : ℝ) / 3) ^ n := by
  rw [isOptimalPebblingNumber_iff.mp hk]
  exact optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst n

/-! ### 3. Asymptotic Upper Bound on Hypercube Optimal Pebbling -/

/-- Asymptotic upper bound on the optimal pebbling number of the $n$-dimensional hypercube:
$o(Q_n) = O((4/3)^n)$ as $n \to \infty$. -/
theorem optimalPebblingNumber_hypercubeGraph_isBigO :
    (fun n : ℕ ↦ ((hypercubeGraph n).optimalPebblingNumber : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ ((4 : ℝ) / 3) ^ n) := by
  refine Asymptotics.IsBigO.of_bound pebblingCertifiedConst (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst n

/-- Existential constant form of the hypercube optimal pebbling upper bound: there exists a
strictly positive constant $C > 0$ such that $o(Q_n) \le C (4/3)^n$ for every $n \in \mathbb{N}$. -/
theorem exists_const_optimalPebblingNumber_hypercubeGraph_le :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      ((hypercubeGraph n).optimalPebblingNumber : ℝ) ≤ C * ((4 : ℝ) / 3) ^ n :=
  ⟨pebblingCertifiedConst, pebblingCertifiedConst_pos,
    optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst⟩

end SimpleGraph
