module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkExamples

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kinetic Transport Networks: Literal Scalar `V`-Valued Input Operators & Section 5 Theorems

This module formalizes the literal velocity-space disturbance input space $U = V =
L^1(v_{\min}, v_{\max})$ from Section 5 of `arXiv:2604.11031v1` (`u(t) := u(t, ·) ∈ V` and
`K := (M, 0)^⊤ : V → ℓ(V) × ℓ(V)` in eqs. `(5.2)`, `(5.7)–(5.9)`, `(5.17)`, `(5.19)`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Row-sum $\ell^1$ boundedness (`HasRowSumL1Bound`, `rowSumL1Norm`)**:
   the exact necessary and sufficient condition $\sum_{i \in J} |\sum_{j \in J} M_{ij}| < \infty$
   (with every row summable) ensuring that `u ↦ (∑' j, M i j) • u` defines a bounded linear
   operator `scalarRoutingCLM : VelocitySpace vmin vmax →L[ℝ] JunctionSpace J vmin vmax` and
   `networkScalarInputK : VelocitySpace vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax`
   (necessity proved in `hasRowSumL1Bound_of_memℓp_scalarInput`).
2. **Sharp counterexamples to unguarded Section 5 claims**:
   - `exists_hasColumnL1Bound_pos_not_rowSummable` and
     `not_memℓp_scalarInput_of_hasColumnL1Bound`: on `J = ℕ` with
     $M_{ij} = \frac{1}{2}\delta_{ij} + \frac{1}{16} (1/2)^{i+j} > 0$, `HasColumnL1Bound M` holds
     (`colNormSup M ≤ 5 / 8 < 1`), yet `¬ HasRowSumL1Bound M` and for every `w₀ ≠ 0` in `V`,
     `i ↦ (∑' j, M i j) • w₀` fails to lie in `ℓ¹(ℕ; V)`.
   - `exists_networkScalarInputK_norm_gt_colNormSup`: on `J = ℕ` with $M_{0, j} = 2^{-(j+2)}$ and
     $M_{i+1, j} = 2^{-(i+1+j+10)}$, `0 < M i j`, `HasColumnL1Bound M`, `HasRowSumL1Bound M`, and
     `colNormSup M = 257 / 1024 < 1`, yet `colNormSup M < ‖networkScalarInputK 1 2 M ...‖ =
     257 / 512`, refuting eq. `(5.19)` `‖K‖ ≤ ‖M‖`.
3. **Literal $V$-input Section 5 well-posedness and Theorem 5.1**:
   well-posedness (`networkScalar_wellPosedness`) and Theorem 5.1 (`networkScalar_isExpLpISS_iff`,
   `networkScalar_isExpISS_iff`) for $u \in L^p_{\mathrm{loc}}(\mathbb{R}_+; V)$
   (see `KineticNetworkScalarISS.lean` for repaired Corollary 5.1 and Examples 5.1 & 5.2).

## Main declarations

* `Papers.arxiv_2604_11031.HasRowSumL1Bound`, `Papers.arxiv_2604_11031.rowSumL1Norm`,
  `Papers.arxiv_2604_11031.hasRowSumL1Bound_of_memℓp_scalarInput`
* `Papers.arxiv_2604_11031.scalarRoutingCLM`,
  `Papers.arxiv_2604_11031.networkScalarInputK`,
  `Papers.arxiv_2604_11031.norm_networkScalarInputK_eq`
* `Papers.arxiv_2604_11031.exists_hasColumnL1Bound_pos_not_rowSummable`,
  `Papers.arxiv_2604_11031.not_memℓp_scalarInput_of_hasColumnL1Bound`,
  `Papers.arxiv_2604_11031.exists_networkScalarInputK_norm_gt_colNormSup`
* `Papers.arxiv_2604_11031.networkScalar_wellPosedness`,
  `Papers.arxiv_2604_11031.networkScalar_isExpLpISS_iff`,
  `Papers.arxiv_2604_11031.networkScalar_isExpISS_iff`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (lines
  895, 1006, 1011–1024, 1059–1120, eqs. `(5.2)`, `(5.7)`–`(5.14)`).

## Formalization notes

* `Yassine_ISS.tex` specifies `u(t) := u(t, ·) ∈ V` and `K = (M, 0)^⊤ : V → ℓ(V) × ℓ(V)`, but
  `HasColumnL1Bound M` alone does not guarantee row summability into `ℓ(V)` (refuted by
  `not_memℓp_scalarInput_of_hasColumnL1Bound`), and eq. `(5.19)` `‖K‖ ≤ ‖M‖` fails on `V` even
  when `∑ i j |M i j| < ∞` (refuted by `exists_networkScalarInputK_norm_gt_colNormSup`).
  This module formalizes the literal `V`-input formulation under explicit `HasRowSumL1Bound M`,
  while `KineticNetworkWellPosedness.lean` / `KineticNetworkISS.lean` formalize the repaired
  junction-indexed `JunctionSpace` formulation.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Row-Sum $\ell^1$ Boundedness and Scalar Input Operators on $V$ -/

section ScalarInputOperators

/-- Row-sum $\ell^1$ summability condition on a routing matrix $M : J \to J \to \mathbb{R}$:
every row $j \mapsto M_{ij}$ is summable, and the row-sum sequence $i \mapsto |\sum_j M_{ij}|$
is summable (exact necessary and sufficient condition for $u \mapsto ((\sum_j M_{ij}) u)_i$ to
define a bounded operator $V \to \bm{\ell}(V)$ when $V$ is nontrivial). -/
@[expose] def HasRowSumL1Bound {J : Type*} (M : J → J → ℝ) : Prop :=
  (∀ i : J, Summable (fun j : J ↦ M i j)) ∧
    Summable (fun i : J ↦ |∑' j : J, M i j|)

/-- Definitional unfolding of `HasRowSumL1Bound`. -/
theorem hasRowSumL1Bound_def {J : Type*} (M : J → J → ℝ) :
    HasRowSumL1Bound M =
      ((∀ i : J, Summable (fun j : J ↦ M i j)) ∧
        Summable (fun i : J ↦ |∑' j : J, M i j|)) := by rfl

/-- Total $\ell^1(J \times J)$ summability `Summable (fun p : J × J ↦ |M p.1 p.2|)`
implies `HasRowSumL1Bound M`. -/
theorem hasRowSumL1Bound_of_summable_abs {J : Type*} {M : J → J → ℝ}
    (habs : Summable (fun p : J × J ↦ |M p.1 p.2|)) :
    HasRowSumL1Bound M := by
  have hprod := (summable_prod_of_nonneg (fun p : J × J ↦ abs_nonneg (M p.1 p.2))).mp habs
  have hrow_abs : ∀ i : J, Summable (fun j : J ↦ |M i j|) := fun i ↦ hprod.1 i
  refine ⟨fun i ↦ (hrow_abs i).of_abs, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) hprod.2
  have hrow_norm : Summable (fun j : J ↦ ‖M i j‖) := by
    simpa only [Real.norm_eq_abs] using hrow_abs i
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hrow_norm

/-- Row-sum $\ell^1$ norm $\sum_{i \in J} |\sum_{j \in J} M_{ij}|$, equal to the exact operator
norm of `scalarRoutingCLM` and `networkScalarInputK` when `vmin < vmax`. -/
noncomputable def rowSumL1Norm {J : Type*} (M : J → J → ℝ) : ℝ :=
  ∑' i : J, |∑' j : J, M i j|

/-- Definitional unfolding of `rowSumL1Norm`. -/
theorem rowSumL1Norm_def {J : Type*} (M : J → J → ℝ) :
    rowSumL1Norm M = ∑' i : J, |∑' j : J, M i j| := by rfl

/-- Nonnegativity `0 ≤ rowSumL1Norm M`. -/
theorem rowSumL1Norm_nonneg {J : Type*} (M : J → J → ℝ) : 0 ≤ rowSumL1Norm M :=
  tsum_nonneg fun _ ↦ abs_nonneg _

/-- Scalar-input routing operator $V \toL[\mathbb{R}] \bm{\ell}(V)$ mapping
$u \mapsto \left(\left(\sum_{j \in J} M_{ij}\right) u\right)_{i \in J}$. -/
noncomputable def scalarRoutingCLM {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hrow : HasRowSumL1Bound M) :
    VelocitySpace vmin vmax →L[ℝ] JunctionSpace J vmin vmax :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ (∑' j : J, M i j) • u, by
        have hsum : Summable (fun i : J ↦ ‖(∑' j : J, M i j) • u‖) := by
          simp only [norm_smul, Real.norm_eq_abs]
          exact hrow.2.mul_right ‖u‖
        exact memℓp_gen (by simpa [ENNReal.toReal_one] using hsum)⟩
      map_add' := fun u₁ u₂ ↦ lp.ext <| funext fun i ↦ by
        change (∑' j : J, M i j) • (u₁ + u₂) =
          (∑' j : J, M i j) • u₁ + (∑' j : J, M i j) • u₂
        exact smul_add _ _ _
      map_smul' := fun c u ↦ lp.ext <| funext fun i ↦ by
        change (∑' j : J, M i j) • (c • u) = c • ((∑' j : J, M i j) • u)
        exact smul_comm _ _ _ }
    (rowSumL1Norm M)
    (fun u ↦ by
      have hsum : Summable (fun i : J ↦ ‖(∑' j : J, M i j) • u‖) := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact hrow.2.mul_right ‖u‖
      have hmem : Memℓp (fun i : J ↦ (∑' j : J, M i j) • u) 1 :=
        memℓp_gen (by simpa [ENNReal.toReal_one] using hsum)
      have htsum_eq : (∑' i : J, ‖(∑' j : J, M i j) • u‖) = rowSumL1Norm M * ‖u‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
        rw [hrow.2.tsum_mul_right ‖u‖, ← rowSumL1Norm_def]
      have hnorm : ‖(⟨fun i ↦ (∑' j : J, M i j) • u, hmem⟩ : JunctionSpace J vmin vmax)‖ =
          ∑' i : J, ‖(∑' j : J, M i j) • u‖ := by
        simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
          (⟨fun i ↦ (∑' j : J, M i j) • u, hmem⟩ : JunctionSpace J vmin vmax)).tsum_eq.symm
      exact (hnorm.trans htsum_eq).le)

/-- Coordinate evaluation of `scalarRoutingCLM`. -/
@[simp, grind =]
theorem scalarRoutingCLM_apply {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hrow : HasRowSumL1Bound M) (u : VelocitySpace vmin vmax) (i : J) :
    scalarRoutingCLM vmin vmax M hrow u i = (∑' j : J, M i j) • u := by rfl

/-- Exact operator norm upper bound `‖scalarRoutingCLM vmin vmax M hrow‖ ≤ rowSumL1Norm M`. -/
theorem norm_scalarRoutingCLM_le {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hrow : HasRowSumL1Bound M) :
    ‖scalarRoutingCLM vmin vmax M hrow‖ ≤ rowSumL1Norm M :=
  LinearMap.mkContinuous_norm_le _ (rowSumL1Norm_nonneg M) _

/-- Exact operator norm equality `‖scalarRoutingCLM vmin vmax M hrow‖ = rowSumL1Norm M`
whenever `vmin < vmax`. -/
theorem norm_scalarRoutingCLM_eq {J : Type*} {vmin vmax : ℝ} (hv : vmin < vmax)
    (M : J → J → ℝ) (hrow : HasRowSumL1Bound M) :
    ‖scalarRoutingCLM vmin vmax M hrow‖ = rowSumL1Norm M := by
  refine le_antisymm (norm_scalarRoutingCLM_le vmin vmax M hrow) ?_
  have hlen : 0 < vmax - vmin := sub_pos.mpr hv
  let c : ℝ := (vmax - vmin)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hlen
  have hmem_w : MemLp (fun _ : ℝ ↦ c) 1 (velocityMeasure vmin vmax) := memLp_const c
  let w₀ : VelocitySpace vmin vmax := hmem_w.toLp (fun _ ↦ c)
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hmem_w.aestronglyMeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_pos hc_pos,
      ENNReal.toReal_ofReal hlen.le]
    exact inv_mul_cancel₀ hlen.ne'
  have hsum : HasSum (fun i : J ↦ |∑' j : J, M i j|)
      ‖scalarRoutingCLM vmin vmax M hrow w₀‖ := by
    have hs := lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (scalarRoutingCLM vmin vmax M hrow w₀)
    simpa only [ENNReal.toReal_one, Real.rpow_one, scalarRoutingCLM_apply, norm_smul,
      Real.norm_eq_abs, hw₀_norm, mul_one] using hs
  calc rowSumL1Norm M
      = ‖scalarRoutingCLM vmin vmax M hrow w₀‖ := hsum.tsum_eq
    _ ≤ ‖scalarRoutingCLM vmin vmax M hrow‖ * ‖w₀‖ :=
        (scalarRoutingCLM vmin vmax M hrow).le_opNorm w₀
    _ = ‖scalarRoutingCLM vmin vmax M hrow‖ := by rw [hw₀_norm, mul_one]

/-- **Necessity of `HasRowSumL1Bound M` for literal `V`-valued inputs**: whenever every row of `M`
is summable and there exists a nonzero vector `w₀ : VelocitySpace vmin vmax` mapped into
`ℓ¹(J; V)` by `i ↦ (∑' j, M i j) • w₀`, `HasRowSumL1Bound M` necessarily holds. -/
theorem hasRowSumL1Bound_of_memℓp_scalarInput {J : Type*} {vmin vmax : ℝ}
    (M : J → J → ℝ) (hrows : ∀ i : J, Summable (fun j : J ↦ M i j))
    (hmem_ex : ∃ w₀ : VelocitySpace vmin vmax, w₀ ≠ 0 ∧
      Memℓp (fun i : J ↦ (∑' j : J, M i j) • w₀) 1) :
    HasRowSumL1Bound M := by
  refine ⟨hrows, ?_⟩
  rcases hmem_ex with ⟨w₀, hw₀, hmem⟩
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hsum : Summable (fun i : J ↦ ‖(∑' j : J, M i j) • w₀‖) := by
    simpa [ENNReal.toReal_one] using hmem.summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  refine (hsum.mul_right ‖w₀‖⁻¹).congr fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_inv_cancel₀ hw₀_pos.ne', mul_one]

/-- Positivity of `scalarRoutingCLM` when `0 ≤ M i j` for all `i, j`. -/
theorem scalarRoutingCLM_nonneg {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hrow : HasRowSumL1Bound M) (hpos : ∀ i j : J, 0 ≤ M i j)
    {u : VelocitySpace vmin vmax} (hu : 0 ≤ u) :
    0 ≤ scalarRoutingCLM vmin vmax M hrow u := by
  rw [lp.nonneg_iff]
  intro i
  rw [scalarRoutingCLM_apply]
  exact smul_nonneg (tsum_nonneg fun j ↦ hpos i j) hu

/-- Literal Section 5 boundary input operator
$K : V \toL[\mathbb{R}] \bm{\ell}(V) \times \bm{\ell}(V)$, $u \mapsto ((\sum_j M_{ij} u)_i, 0)$,
matching eqs. `(5.2)` and `(5.14)`. -/
noncomputable def networkScalarInputK {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hrow : HasRowSumL1Bound M) :
    VelocitySpace vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 1 (scalarRoutingCLM vmin vmax M hrow u, 0)
      map_add' := fun u₁ u₂ ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_add _ u₁ u₂) (zero_add 0).symm
      map_smul' := fun c u ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_smul _ c u) (smul_zero c).symm }
    (rowSumL1Norm M)
    (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst,
        WithLp.toLp_snd, norm_zero, add_zero]
      exact ((scalarRoutingCLM vmin vmax M hrow).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (norm_scalarRoutingCLM_le vmin vmax M hrow) (norm_nonneg u)))

/-- Definitional evaluation of `networkScalarInputK`. -/
@[simp, grind =]
theorem networkScalarInputK_apply {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hrow : HasRowSumL1Bound M) (u : VelocitySpace vmin vmax) :
    networkScalarInputK vmin vmax M hrow u =
      WithLp.toLp 1 (scalarRoutingCLM vmin vmax M hrow u, 0) := by rfl

/-- Exact norm upper bound `‖networkScalarInputK vmin vmax M hrow‖ ≤ rowSumL1Norm M`. -/
theorem norm_networkScalarInputK_le {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hrow : HasRowSumL1Bound M) :
    ‖networkScalarInputK vmin vmax M hrow‖ ≤ rowSumL1Norm M :=
  LinearMap.mkContinuous_norm_le _ (rowSumL1Norm_nonneg M) _

/-- Exact norm equality `‖networkScalarInputK vmin vmax M hrow‖ = rowSumL1Norm M`
when `vmin < vmax`. -/
theorem norm_networkScalarInputK_eq {J : Type*} {vmin vmax : ℝ} (hv : vmin < vmax)
    (M : J → J → ℝ) (hrow : HasRowSumL1Bound M) :
    ‖networkScalarInputK vmin vmax M hrow‖ = rowSumL1Norm M := by
  refine le_antisymm (norm_networkScalarInputK_le vmin vmax M hrow) ?_
  rw [← norm_scalarRoutingCLM_eq hv M hrow]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have hnorm : ‖scalarRoutingCLM vmin vmax M hrow u‖ =
      ‖networkScalarInputK vmin vmax M hrow u‖ := by
    rw [networkScalarInputK_apply, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_zero, add_zero]
  rw [hnorm]
  exact (networkScalarInputK vmin vmax M hrow).le_opNorm u

/-- Positivity of `networkScalarInputK` when `0 ≤ M i j` for all `i, j`. -/
theorem networkScalarInputK_nonneg {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hrow : HasRowSumL1Bound M) (hpos : ∀ i j : J, 0 ≤ M i j)
    {u : VelocitySpace vmin vmax} (hu : 0 ≤ u) :
    0 ≤ networkScalarInputK vmin vmax M hrow u := by
  rw [networkScalarInputK_apply, toLp_prod_nonneg_iff]
  exact ⟨scalarRoutingCLM_nonneg hrow hpos hu, le_rfl⟩

end ScalarInputOperators

/-! ### 2. Counterexamples: Column-$\ell^1$ Failure of Row-Summability & Eq. `(5.19)` `‖K‖ ≤ ‖M‖` -/

section Counterexamples

private lemma hasSum_half_shift_nat (k : ℕ) :
    HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + k)) ((1 / 2 : ℝ) ^ k * 2) := by
  have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + k)) =
      fun i : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ i := by
    ext i; rw [pow_add, mul_comm]
  rw [heq]
  exact hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ k)

/-- **Counterexample 1(a) (column-$\ell^1$ boundedness does not imply row-$\ell^1$ boundedness)**:
on `J = ℕ`, let $M_{ij} := \frac{1}{2}\delta_{ij} + \frac{1}{16} (1/2)^{i + j}$. Then
`0 < M i j` for all `i, j`, `HasColumnL1Bound M` holds with `colNormSup M ≤ 5 / 8 < 1`, yet every
row sum satisfies $\sum_j M_{ij} \ge \frac{1}{2}$, so `¬ HasRowSumL1Bound M`. -/
theorem exists_hasColumnL1Bound_pos_not_rowSummable :
    let M : ℕ → ℕ → ℝ := fun i j ↦
      (if i = j then (1 / 2 : ℝ) else 0) + (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j)
    (∀ i j : ℕ, 0 < M i j) ∧
      HasColumnL1Bound M ∧
      colNormSup M ≤ (5 / 8 : ℝ) ∧
      ¬ HasRowSumL1Bound M := by
  intro M
  have hpos : ∀ i j : ℕ, 0 < M i j := fun i j ↦ by
    dsimp [M]; split_ifs <;> positivity
  have hcol : ∀ j : ℕ,
      HasSum (fun i : ℕ ↦ |M i j|) ((1 / 2 : ℝ) + (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ j * 2)) := by
    intro j
    have hdiag : HasSum (fun i : ℕ ↦ if i = j then (1 / 2 : ℝ) else 0) (1 / 2 : ℝ) := by
      simpa using hasSum_ite_eq j (1 / 2 : ℝ)
    have htail : HasSum (fun i : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j))
        ((1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ j * 2)) :=
      (hasSum_half_shift_nat j).mul_left (1 / 16 : ℝ)
    refine (hdiag.add htail).congr_fun fun i ↦ ?_
    dsimp [M]
    rw [abs_of_pos (by split_ifs <;> positivity)]
  have hcol_le : ∀ j : ℕ, (∑' i : ℕ, |M i j|) ≤ (5 / 8 : ℝ) := fun j ↦ by
    rw [(hcol j).tsum_eq]
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hM : HasColumnL1Bound M := by
    rw [hasColumnL1Bound_def]
    exact ⟨5 / 8, by norm_num, fun j ↦ ⟨(hcol j).summable, hcol_le j⟩⟩
  have hsup_le : colNormSup M ≤ (5 / 8 : ℝ) := by
    rw [colNormSup_def]
    exact ciSup_le hcol_le
  have hrow_ge : ∀ i : ℕ, (1 / 2 : ℝ) ≤ |∑' j : ℕ, M i j| := fun i ↦ by
    have hrow_sum : HasSum (fun j : ℕ ↦ M i j)
        ((1 / 2 : ℝ) + (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ i * 2)) := by
      have hdiag : HasSum (fun j : ℕ ↦ if i = j then (1 / 2 : ℝ) else 0) (1 / 2 : ℝ) := by
        simpa [eq_comm] using hasSum_ite_eq i (1 / 2 : ℝ)
      have htail : HasSum (fun j : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j))
          ((1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ i * 2)) := by
        refine ((hasSum_half_shift_nat i).mul_left (1 / 16 : ℝ)).congr_fun fun j ↦ ?_
        rw [add_comm i j]
      exact hdiag.add htail
    rw [hrow_sum.tsum_eq, abs_of_pos (by positivity)]
    have : 0 ≤ (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ i * 2) := by positivity
    linarith
  refine ⟨hpos, hM, hsup_le, fun hnot ↦ ?_⟩
  have hlim : Tendsto (fun i : ℕ ↦ |∑' j : ℕ, M i j|) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hnot.2.tendsto_cofinite_zero
  have hhalf : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hrow_ge)
  norm_num at hhalf

/-- **Counterexample 1(b) (literal `V → ℓ(V)` failure under `HasColumnL1Bound M`)**: for the
strictly positive column-$\ell^1$ bounded matrix $M$ above and **every** nonzero `w₀ : VelocitySpace
vmin vmax`, the sequence `i ↦ (∑' j : ℕ, M i j) • w₀` fails to be in `ℓ¹(ℕ; V)` (and hence
`K_V w₀ ∉ NetworkBoundarySpace ℕ vmin vmax`). -/
theorem not_memℓp_scalarInput_of_hasColumnL1Bound {vmin vmax : ℝ}
    {w₀ : VelocitySpace vmin vmax} (hw₀ : w₀ ≠ 0) :
    let M : ℕ → ℕ → ℝ := fun i j ↦
      (if i = j then (1 / 2 : ℝ) else 0) + (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j)
    ¬ Memℓp (fun i : ℕ ↦ (∑' j : ℕ, M i j) • w₀) 1 := by
  intro M hmem
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hsum : Summable (fun i : ℕ ↦ ‖(∑' j : ℕ, M i j) • w₀‖) := by
    have h1 := hmem.summable (by simp)
    simpa [ENNReal.toReal_one] using h1
  have hrow_sum : ∀ i : ℕ, (1 / 2 : ℝ) ≤ |∑' j : ℕ, M i j| := fun i ↦ by
    have hs : HasSum (fun j : ℕ ↦ M i j)
        ((1 / 2 : ℝ) + (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ i * 2)) := by
      have hdiag : HasSum (fun j : ℕ ↦ if i = j then (1 / 2 : ℝ) else 0) (1 / 2 : ℝ) := by
        simpa [eq_comm] using hasSum_ite_eq i (1 / 2 : ℝ)
      have htail : HasSum (fun j : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j))
          ((1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ i * 2)) := by
        refine ((hasSum_half_shift_nat i).mul_left (1 / 16 : ℝ)).congr_fun fun j ↦ ?_
        rw [add_comm i j]
      exact hdiag.add htail
    rw [hs.tsum_eq, abs_of_pos (by positivity)]
    have : 0 ≤ (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ i * 2) := by positivity
    linarith
  have hlim : Tendsto (fun i : ℕ ↦ ‖(∑' j : ℕ, M i j) • w₀‖) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero
  have hlb : (1 / 2 : ℝ) * ‖w₀‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim <| Eventually.of_forall fun i ↦ by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hrow_sum i) hw₀_pos.le
  nlinarith

/-- **Counterexample 2 (refutation of Corollary 5.1 eq. `(5.19)` `‖K‖ ≤ ‖M‖` on `V`)**:
on `J = ℕ`, let $M_{0, j} := 2^{-(j + 2)}$ and $M_{i + 1, j} := 2^{-(i + 1 + j + 10)}$.
Then `0 < M i j` for all `i, j`, `HasColumnL1Bound M` and `HasRowSumL1Bound M` hold with
`colNormSup M = 257 / 1024 < 1`, yet on `V = L¹(1, 2)`,
`‖networkScalarInputK 1 2 M hrow‖ = rowSumL1Norm M = 257 / 512 > 257 / 1024 = colNormSup M`. -/
theorem exists_networkScalarInputK_norm_gt_colNormSup :
    let M : ℕ → ℕ → ℝ := fun i j ↦
      if i = 0 then (1 / 2 : ℝ) ^ (j + 2) else (1 / 2 : ℝ) ^ (i + j + 10)
    (∀ i j : ℕ, 0 < M i j) ∧
      HasColumnL1Bound M ∧
      ∃ hrow : HasRowSumL1Bound M,
        colNormSup M = (257 / 1024 : ℝ) ∧
        colNormSup M < 1 ∧
        ‖networkScalarInputK 1 2 M hrow‖ = (257 / 512 : ℝ) ∧
        colNormSup M < ‖networkScalarInputK 1 2 M hrow‖ := by
  intro M
  have hpos : ∀ i j : ℕ, 0 < M i j := fun i j ↦ by
    dsimp [M]; split_ifs <;> positivity
  have hcol : ∀ j : ℕ,
      HasSum (fun i : ℕ ↦ |M i j|) ((1 / 2 : ℝ) ^ (j + 2) + (1 / 2 : ℝ) ^ (j + 10)) := by
    intro j
    have htail : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (j + 11))) ((1 / 2 : ℝ) ^ (j + 10)) := by
      have h := hasSum_half_shift_nat (j + 11)
      have heq : (1 / 2 : ℝ) ^ (j + 11) * 2 = (1 / 2 : ℝ) ^ (j + 10) := by
        rw [pow_succ]; ring
      rwa [heq] at h
    have hsum_all :
        HasSum (fun i : ℕ ↦ if i = 0 then (1 / 2 : ℝ) ^ (j + 2) else (1 / 2 : ℝ) ^ (i + j + 10))
          ((1 / 2 : ℝ) ^ (j + 2) + (1 / 2 : ℝ) ^ (j + 10)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte]
      have hshift :
          (fun n : ℕ ↦
              if n + 1 = 0 then (1 / 2 : ℝ) ^ (j + 2) else (1 / 2 : ℝ) ^ (n + 1 + j + 10)) =
            fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (j + 11)) := by
        ext k
        simp [Nat.add_eq_zero_iff, one_ne_zero, and_false, add_assoc, add_comm, add_left_comm]
      rw [hshift, add_sub_cancel_left]
      exact htail
    exact hsum_all.congr_fun fun i ↦ by rw [abs_of_pos (hpos i j)]
  have hcol_le : ∀ j : ℕ, (∑' i : ℕ, |M i j|) ≤ (257 / 1024 : ℝ) := fun j ↦ by
    rw [(hcol j).tsum_eq]
    have h1 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (j + 10) ≤ (1 / 2 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hM : HasColumnL1Bound M := by
    rw [hasColumnL1Bound_def]
    exact ⟨257 / 1024, by norm_num, fun j ↦ ⟨(hcol j).summable, hcol_le j⟩⟩
  have hcol_sup : colNormSup M = (257 / 1024 : ℝ) := by
    rw [colNormSup_def]
    refine le_antisymm (ciSup_le hcol_le) ?_
    have h0 : ∑' i : ℕ, |M i 0| = (257 / 1024 : ℝ) := by
      rw [(hcol 0).tsum_eq]; norm_num
    have hbd : BddAbove (Set.range fun j : ℕ ↦ ∑' i : ℕ, |M i j|) :=
      ⟨257 / 1024, by rintro _ ⟨j, rfl⟩; exact hcol_le j⟩
    exact h0.symm.trans_le (le_ciSup hbd 0)
  have hrow0 : HasSum (fun j : ℕ ↦ M 0 j) (1 / 2 : ℝ) := by
    have h := hasSum_half_shift_nat 2
    have heq : (1 / 2 : ℝ) ^ 2 * 2 = (1 / 2 : ℝ) := by norm_num
    rw [heq] at h
    exact h.congr_fun fun j ↦ by simp only [M, ↓reduceIte, add_comm j 2]
  have hrow_succ : ∀ k : ℕ, HasSum (fun j : ℕ ↦ M (k + 1) j) ((1 / 2 : ℝ) ^ (k + 10)) := by
    intro k
    have h := hasSum_half_shift_nat (k + 11)
    have heq_sum : (1 / 2 : ℝ) ^ (k + 11) * 2 = (1 / 2 : ℝ) ^ (k + 10) := by
      rw [pow_succ]; ring
    rw [heq_sum] at h
    exact h.congr_fun fun j ↦ by
      have hne : k + 1 ≠ 0 := Nat.add_one_ne_zero k
      have hexp : j + (k + 11) = k + 1 + j + 10 := by omega
      simp only [M, ite_eq_right hne, hexp]
  have hrow_all : ∀ i : ℕ, Summable (fun j : ℕ ↦ M i j) := fun i ↦ by
    cases i with
    | zero => exact hrow0.summable
    | succ k => exact (hrow_succ k).summable
  have hrow_outer : HasSum (fun i : ℕ ↦ |∑' j : ℕ, M i j|) (257 / 512 : ℝ) := by
    have htail : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 10)) (1 / 512 : ℝ) := by
      have h := hasSum_half_shift_nat 10
      have heq : (1 / 2 : ℝ) ^ 10 * 2 = (1 / 512 : ℝ) := by norm_num
      rwa [heq] at h
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one]
    rw [hrow0.tsum_eq, abs_of_pos (by norm_num),
      show (257 / 512 : ℝ) - 1 / 2 = 1 / 512 by norm_num]
    exact htail.congr_fun fun k ↦ by rw [(hrow_succ k).tsum_eq, abs_of_pos (by positivity)]
  refine ⟨hpos, hM, ⟨hrow_all, hrow_outer.summable⟩, hcol_sup,
    by rw [hcol_sup]; norm_num, ?_, ?_⟩
  · rw [norm_networkScalarInputK_eq (by norm_num : (1 : ℝ) < 2) M ⟨hrow_all, hrow_outer.summable⟩,
      rowSumL1Norm_def, hrow_outer.tsum_eq]
  · rw [hcol_sup,
      norm_networkScalarInputK_eq (by norm_num : (1 : ℝ) < 2) M ⟨hrow_all, hrow_outer.summable⟩,
      rowSumL1Norm_def, hrow_outer.tsum_eq]
    norm_num

end Counterexamples

/-! ### 3. Section 5 Boundary-Control Solutions & Theorem 5.1 for Literal `u(t) ∈ V` -/

section ScalarWellPosednessAndTheorem51

/-- Coupled representation identity for literal `VelocitySpace`-valued boundary input `u : V`:
if `z ∈ D(\tilde{A})` satisfies `G z = P z + K_V u`, then
$\mathrm{embed}(\tilde{A} z) = \mathcal{A}_{-1} z + (B_{\mathcal{A}} \circ K_V) u$. -/
theorem embed_networkMaxOp_eq_of_scalarBoundaryEq {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M)
    {ζ : (networkMaxOp hl hr hcoeff).domain} {u : VelocitySpace vmin vmax}
    (hbc : networkTraceG hl hr hcoeff ζ =
      networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ζ +
        networkScalarInputK vmin vmax M hrow u) :
    ExtrapolationSpace.embed
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkMaxOp hl hr hcoeff ζ) =
      extrapolatedGeneratorCLM
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (ζ : NetworkStateSpace J l r vmin vmax) +
      ((networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).comp (networkScalarInputK vmin vmax M hrow)) u := by
  rw [embed_networkMaxOp_eq_add_networkBoundaryControlB (hcoeff := hcoeff), hbc,
    add_sub_cancel_left, ContinuousLinearMap.comp_apply]

/-- Weiss $L^p$-admissibility of `(networkCoupledSemigroup, B_c ∘ networkScalarInputK)` for all
`p ∈ [1, ∞]`. -/
theorem isLpAdmissible_networkBoundaryControlB_comp_scalar {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      ((networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).comp (networkScalarInputK vmin vmax M hrow))
      p :=
  isLpAdmissible_comp_right
    (isLpAdmissible_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos p)
    (networkScalarInputK vmin vmax M hrow)

/-- Zero-class $L^p$-admissibility of `(networkCoupledSemigroup, B_c ∘ networkScalarInputK)`
for every `1 < p ≤ ∞`. -/
theorem isZeroClassLpAdmissible_networkBoundaryControlB_comp_scalar {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsZeroClassLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      ((networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).comp (networkScalarInputK vmin vmax M hrow))
      p :=
  (isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
    hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow 1).isZeroClassLpAdmissible_of_lt hp

/-- Mild augmented state trajectory $\zeta(t) = (z(t), \check{z}^t) \in X$ of eq. `(5.7)`
for initial data `(f₀, φ₀) ∈ X` and literal velocity-space disturbance
`u ∈ L^p_{loc}(ℝ₊; VelocitySpace vmin vmax)`. -/
def networkScalarMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    NetworkStateSpace J l r vmin vmax :=
  mildSolution
    (isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow p)
    (WithLp.toLp 1 (f₀, φ₀)) hu t

theorem networkScalarMildState_def {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu t =
      mildSolution
        (isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr hr_bdd
          hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow p)
        (WithLp.toLp 1 (f₀, φ₀)) hu t := by rfl

/-- First component `z(t) = [ζ(t)]₁ ∈ X^{\mathsf{e}}` (eq. `(5.13)`) for literal
`u ∈ L^p_{loc}(ℝ₊; V)`. -/
def networkScalarEdgeSolution {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    EdgeSpace J l vmin vmax :=
  (networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
    hM_pos hrow p f₀ φ₀ hu t).fst

theorem networkScalarEdgeSolution_def {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu t =
      (networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu t).fst := by rfl

@[simp]
theorem networkScalarMildState_zero {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) :
    networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu 0 =
      WithLp.toLp 1 (f₀, φ₀) :=
  mildSolution_zero
    (isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr hr_bdd
      hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow p)
    (WithLp.toLp 1 (f₀, φ₀)) hu

@[simp]
theorem networkScalarEdgeSolution_zero {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) :
    networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu 0 = f₀ := by
  rw [networkScalarEdgeSolution_def, networkScalarMildState_zero (hcoeff := hcoeff)]; rfl

theorem norm_networkScalarEdgeSolution_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    ‖networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos hrow p f₀ φ₀ hu t‖ ≤
      ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu t‖ := by
  rw [networkScalarEdgeSolution_def, WithLp.prod_norm_eq_of_L1]
  linarith [norm_nonneg (networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
    hη hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu t).snd]

@[simp]
theorem embed_networkScalarMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    ExtrapolationSpace.embed
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos hrow p f₀ φ₀ hu t) =
      mildTrajectoryExtrapolated
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkScalarInputK vmin vmax M hrow) (WithLp.toLp 1 (f₀, φ₀)) u t :=
  embed_mildSolution
    (isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr hr_bdd
      hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow p)
    (WithLp.toLp 1 (f₀, φ₀)) hu t

/-- Continuity of `networkScalarMildState` on `[0, ∞)` across `p ∈ [1, ∞]`. -/
theorem continuousOn_networkScalarMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) :
    ContinuousOn
      (networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu)
      (Set.Ici 0) := by
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · exact (isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr hr_bdd
      hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow 1).continuousOn_mildSolution
      ENNReal.one_ne_top _ hu
  · have hzc := isZeroClassLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf
      hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow hp1
    have heq : networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos hrow p f₀ φ₀ hu =
        mildSolution hzc.isLpAdmissible (WithLp.toLp 1 (f₀, φ₀)) hu := by
      ext t
      apply ExtrapolationSpace.embed_injective T
      exact (embed_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
        hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu t).trans
        (embed_mildSolution hzc.isLpAdmissible _ hu t).symm
    rw [heq]
    exact hzc.continuousOn_mildSolution _ hu

/-- Continuity of `networkScalarEdgeSolution` on `[0, ∞)` across `p ∈ [1, ∞]`. -/
theorem continuousOn_networkScalarEdgeSolution {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) :
    ContinuousOn
      (networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos hrow p f₀ φ₀ hu)
      (Set.Ici 0) :=
  Continuous.comp_continuousOn (WithLp.continuous_fst 1 _ _)
    (continuousOn_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu)

/-- Uniqueness of mild solutions to eq. `(5.7)` on `[0, ∞)` for
`u ∈ L^p_{loc}(ℝ₊; V)`. -/
theorem eqOn_networkScalarMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u)
    {w : ℝ → NetworkStateSpace J l r vmin vmax}
    (hw : ∀ t : ℝ, 0 ≤ t →
      ExtrapolationSpace.embed
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos) (w t) =
        mildTrajectoryExtrapolated
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos)
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos)
          (networkScalarInputK vmin vmax M hrow) (WithLp.toLp 1 (f₀, φ₀)) u t) :
    Set.EqOn w
      (networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu)
      (Set.Ici 0) := fun t ht ↦
  ExtrapolationSpace.embed_injective
    (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
      hM hM_pos)
    ((hw t ht).trans (embed_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu t).symm)

/-- Uniform-in-`p` finite-horizon norm estimate on `networkScalarMildState`. -/
theorem norm_networkScalarMildState_le_uniform {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) {τ : ℝ} (hτ : 0 ≤ τ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → VelocitySpace vmin vmax} (hu : MemLpLoc p u) :
    let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let hadm₁ := isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow 1
    ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos hrow p f₀ φ₀ hu τ‖ ≤
      (max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) + 1) *
        (‖f₀‖ + ‖φ₀‖ + lpNormOn p τ u) := by
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  let hadm₁ := isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr
    hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow 1
  have hu₁ : MemLpLoc 1 u := fun t ht ↦ (hu t ht).mono_exponent Fact.out
  let z₀ : NetworkStateSpace J l r vmin vmax := WithLp.toLp 1 (f₀, φ₀)
  have hsol_eq : networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos hrow p f₀ φ₀ hu τ = mildSolution hadm₁ z₀ hu₁ τ :=
    ExtrapolationSpace.embed_injective T
      ((embed_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos hrow p f₀ φ₀ hu τ).trans (embed_mildSolution hadm₁ z₀ hu₁ τ).symm)
  have h1_le_p : lpNormOn 1 τ u ≤ max 1 τ * lpNormOn p τ u := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [lpNormOn_of_nonpos 1 le_rfl, lpNormOn_of_nonpos p le_rfl, mul_zero]
    have hu_p : MemLp u p (intervalMeasure τ) := hu.memLp_intervalMeasure τ
    have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · simp
      · have hp1 : 1 ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
        linarith [div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)]
    have hexp_le_one : 1 - 1 / p.toReal ≤ 1 := by
      have : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
      linarith
    have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (Fact.out : (1 : ℝ≥0∞) ≤ p) hu_p.aestronglyMeasurable
    rw [ENNReal.toReal_one, div_one, intervalMeasure_univ] at hcmp
    have hfin : eLpNorm u p (intervalMeasure τ) * ENNReal.ofReal τ ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top hu_p.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hexp_nn ENNReal.ofReal_ne_top)
    have hrpow_le : τ ^ (1 - 1 / p.toReal) ≤ max 1 τ := by
      rcases le_or_gt τ 1 with hτ1 | hτ1
      · exact (Real.rpow_le_one hτ_pos.le hτ1 hexp_nn).trans (le_max_left 1 τ)
      · calc τ ^ (1 - 1 / p.toReal)
            ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1.le hexp_le_one
          _ = τ := Real.rpow_one τ
          _ ≤ max 1 τ := le_max_right 1 τ
    calc lpNormOn 1 τ u
        ≤ (eLpNorm u p (intervalMeasure τ) * ENNReal.ofReal τ ^ (1 - 1 / p.toReal)).toReal :=
          ENNReal.toReal_mono hfin hcmp
      _ = lpNormOn p τ u * τ ^ (1 - 1 / p.toReal) := by
          rw [ENNReal.toReal_mul, ← lpNormOn_def, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal hτ_pos.le]
      _ ≤ lpNormOn p τ u * max 1 τ :=
          mul_le_mul_of_nonneg_left hrpow_le (lpNormOn_nonneg p τ u)
      _ = max 1 τ * lpNormOn p τ u := mul_comm _ _
  let C : ℝ := max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hT_le : ‖T.realOperator τ‖ ≤ C := by
    dsimp [C]; linarith [le_max_left ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ)]
  have hc₁_le : admissibilityConst hadm₁ τ * max 1 τ ≤ C := by
    dsimp [C]; linarith [le_max_right ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ)]
  have hnorm_in : ‖liftedInputMap hadm₁ τ hu₁‖ ≤ C * lpNormOn p τ u := by
    calc ‖liftedInputMap hadm₁ τ hu₁‖
        ≤ admissibilityConst hadm₁ τ * lpNormOn 1 τ u := norm_liftedInputMap_le hadm₁ τ hu₁
      _ ≤ admissibilityConst hadm₁ τ * (max 1 τ * lpNormOn p τ u) :=
          mul_le_mul_of_nonneg_left h1_le_p (admissibilityConst_nonneg hadm₁ τ)
      _ = (admissibilityConst hadm₁ τ * max 1 τ) * lpNormOn p τ u := by ring
      _ ≤ C * lpNormOn p τ u :=
          mul_le_mul_of_nonneg_right hc₁_le (lpNormOn_nonneg p τ u)
  have hz₀_norm : ‖z₀‖ = ‖f₀‖ + ‖φ₀‖ := by
    dsimp [z₀]; rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hsol_eq, mildSolution_def]
  calc ‖T.realOperator τ z₀ + liftedInputMap hadm₁ τ hu₁‖
      ≤ ‖T.realOperator τ z₀‖ + ‖liftedInputMap hadm₁ τ hu₁‖ := norm_add_le _ _
    _ ≤ ‖T.realOperator τ‖ * ‖z₀‖ + C * lpNormOn p τ u :=
        add_le_add ((T.realOperator τ).le_opNorm z₀) hnorm_in
    _ ≤ C * ‖z₀‖ + C * lpNormOn p τ u :=
        add_le_add_left (mul_le_mul_of_nonneg_right hT_le (norm_nonneg z₀)) _
    _ = C * (‖f₀‖ + ‖φ₀‖ + lpNormOn p τ u) := by rw [hz₀_norm]; ring

/-- Bundled well-posedness for the literal `VelocitySpace`-input kinetic transport network
system `(5.7)` (`u ∈ L^p_{loc}(ℝ₊; V)`) across `p ∈ [1, ∞]`. -/
theorem networkScalar_wellPosedness {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let B := networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let K := networkScalarInputK vmin vmax M hrow
    (∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
        {u : ℝ → VelocitySpace vmin vmax}, MemLpLoc p u →
      ∃ ζ : ℝ → NetworkStateSpace J l r vmin vmax,
        ContinuousOn ζ (Set.Ici 0) ∧
        ζ 0 = WithLp.toLp 1 (f₀, φ₀) ∧
        (∀ t : ℝ, 0 ≤ t →
          ExtrapolationSpace.embed T (ζ t) =
            mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t) ∧
        (∀ w : ℝ → NetworkStateSpace J l r vmin vmax,
          (∀ t : ℝ, 0 ≤ t →
            ExtrapolationSpace.embed T (w t) =
              mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t) →
          Set.EqOn w ζ (Set.Ici 0))) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
        {u : ℝ → VelocitySpace vmin vmax}, MemLpLoc p u →
        ∀ w : ℝ → NetworkStateSpace J l r vmin vmax,
          (∀ t : ℝ, 0 ≤ t →
            ExtrapolationSpace.embed T (w t) =
              mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t) →
          ‖w τ‖ ≤ C * (‖f₀‖ + ‖φ₀‖ + lpNormOn p τ u)) := by
  refine ⟨fun f₀ φ₀ u hu ↦ ⟨networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu,
    continuousOn_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu,
    networkScalarMildState_zero hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos hrow p f₀ φ₀ hu,
    fun t _ ↦ embed_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu t,
    fun w hw ↦ eqOn_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ hu hw⟩, ?_⟩
  intro τ hτ
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  let hadm₁ := isLpAdmissible_networkBoundaryControlB_comp_scalar hvmin hv hl hl_inf hl_bdd hr
    hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow 1
  let C : ℝ := max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) :=
      le_max_of_le_left (norm_nonneg _)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun f₀ φ₀ u hu w hw ↦ ?_⟩
  rw [eqOn_networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos hrow p f₀ φ₀ hu hw hτ]
  exact norm_networkScalarMildState_le_uniform hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos hrow hτ p f₀ φ₀ hu

/-- **Theorem 5.1 (eq. `(5.12)`) for literal `V`-valued inputs**:
under standing assumptions (`0 < lInf l`, `lSup l < ∞`, `rSup r < ∞`, `betaSup < ∞`, `varSup < ∞`,
`0 ≤ M`, `HasColumnL1Bound M`, `HasRowSumL1Bound M`, `IsPositiveStieltjesFamily η r`), for every
`p ∈ [1, ∞]`, the coupled network with `networkScalarInputK` (`u ∈ L^p_{loc}(ℝ₊; V)`) is
exponentially $L^p$-ISS if and only if $r(\Lambda) < 1$. -/
theorem networkScalar_isExpLpISS_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsExpLpISS
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkScalarInputK vmin vmax M hrow) p ↔
      gelfandRadius
        (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 :=
  (isExpLpISS_iff_of_lpAdmissible_one _ _ _
    (isLpAdmissible_one_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos) p).trans
    (networkCoupledSemigroup_growthBound_lt_zero_iff_transmissionOp hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos)

/-- $p = \infty$ specialization of Theorem 5.1 for literal `V`-valued inputs. -/
theorem networkScalar_isExpISS_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M) :
    IsExpISS
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkScalarInputK vmin vmax M hrow) ↔
      gelfandRadius
        (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 :=
  networkScalar_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
    hM hM_pos hrow ⊤

end ScalarWellPosednessAndTheorem51

end Papers.arxiv_2604_11031

end

