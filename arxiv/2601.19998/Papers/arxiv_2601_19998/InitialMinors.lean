module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Díaz, Esmeralda Mainar, "Total
   Positivity of Analytic Bases through Symmetric Functions", arXiv:2601.19998v1,
   https://arxiv.org/abs/2601.19998v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Papers.arxiv_2601_19998.Defs

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Fin.StrictAnti

/-!
# Initial Minor Expansions and Total Positivity Criteria

Formalization of Section 3 (`\label{sec:BD_factor}`) of Díaz and Mainar,
*Total Positivity of Analytic Bases through Symmetric Functions* (`arXiv:2601.19998`), under
standard Lean axioms.

## Main declarations

* Taylor expansion bridge: `hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv`,
  `hasSum_taylorSeries_of_hasFPowerSeriesOnBall`,
  `summable_norm_taylorSeries_of_hasFPowerSeriesOnBall`, and
  `hasFPowerSeriesOnBall_iteratedDeriv`.
* Master collocation determinant expansion: `det_collocationMatrix_hasSum_of_hasSum` and
  `det_collocationMatrix_hasSum`.
* Theorem 1 (`\label{theo1}`, `\label{MWT}`, `\label{MWTt}`, and center-`a` remark):
  `initialMinor_collocationMatrix_hasSum_at`, `initialTransposeMinor_collocationMatrix_hasSum_at`,
  `initialMinor_collocationMatrix_hasSum`, `initialTransposeMinor_collocationMatrix_hasSum`,
  and their `tsum` / `Summable` forms.
* Corollary 1 (`\label{initialP}` and repaired `\label{initialtransP}`):
  `boundedYoungDiagrams`, `initialMinor_polyBasis_eq_sum`,
  `initialTransposeMinor_polyBasis_eq_sum`, and their `tsum` forms over `PartitionsBounded (n - j)`.
* Theorem 2 (`\label{theoWF}`) and derivative-system criterion:
  `isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian`,
  `isTPSystemOn_Ioi_of_isTotallyNonnegRect_infiniteWronskian`,
  `isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian`, plus counterexamples
  documenting the radius-of-convergence, index, and converse hypotheses.

## Source correspondence

* Section 3 (`\label{theo1}`): `initialMinor_collocationMatrix_hasSum`,
  `initialTransposeMinor_collocationMatrix_hasSum`, `initialMinor_collocationMatrix_tsum`,
  `initialTransposeMinor_collocationMatrix_tsum`, and `*_at` variants.
* Section 3 (`\label{initialP}`, `\label{initialtransP}`):
  `initialMinor_polyBasis_eq_sum`, `initialTransposeMinor_polyBasis_eq_sum`.
* Section 3 (`\label{theoWF}`): `isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian`,
  `isTPSystemOn_Ioi_of_isTotallyNonnegRect_infiniteWronskian`,
  `isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian`.

## Formalization notes

* Under the literal falling-power Vandermonde convention `\label{eq:V}`, Theorem 1 (`\label{MWT}`)
  exhibits a sign discrepancy on the linear basis `(1, x)` at `x = (1, 2)`
  (`erratum_eq_V_sign_counterexample`).
* In Theorem 1 and Theorem 2, real analyticity on an interval $I \subseteq \mathbb{R}$ alone does
  not guarantee convergence of the Maclaurin series on $I$ (e.g., $(1 + x^2)^{-1}$ is real analytic
  on $\mathbb{R}$, yet its Maclaurin series diverges at $x = 2$, recorded in
  `erratum_thm1_convergence_counterexample`; $(1 - x)^{-1}$ is analytic on $(-1, 1)$ with TP
  infinite Wronskian at $0$, yet is not TP on $(0, \infty)$, recorded in
  `erratum_thm2_domain_counterexample`). The repaired theorems assume convergence of the Taylor
  series on a ball around the expansion point.
* In Corollary 1 (`\label{initialtransP}`), the literal formula writes $A[j, \lambda]$ and
  $s_\lambda(x_{i-j+1}, \dots, x_i)$ instead of $A[i, \lambda]$ and $s_\lambda(x_1, \dots, x_j)$
  (`erratum_corollary1_initialtransP_counterexample`), and uses $M_{\mathbf{f},\mathbf{x}}^t$
  instead of $M_{\mathbf{p},\mathbf{x}}^t$.
* In the second theorem of Section 3 (line 355), neither implication holds as stated over arbitrary
  $I$: $(1, x)$ has TP infinite Wronskian at $0$ yet is not TP on $\mathbb{R}$
  (`erratum_thm3_domain_counterexample`), and $f(x) = x - 1$ is real analytic with every
  derivative system $\mathbf{f}_k$ TP on $(1, \infty)$ yet its infinite Wronskian at $0$ is not TP
  (`erratum_thm3_converse_counterexample`).
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2601_19998

/-! ### 1. Taylor series convergence and translation invariance helpers -/

section TaylorHelpers

/-- Translating all variables by a constant leaves `vandermondeDet` unchanged. -/
theorem vandermondeDet_sub_const {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (a : R) :
    vandermondeDet (fun r ↦ y r - a) = vandermondeDet y := by
  simp only [vandermondeDet_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- Translating all variables by a constant leaves `fallingVandermondeDet` unchanged. -/
theorem fallingVandermondeDet_sub_const {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (a : R) :
    fallingVandermondeDet (fun r ↦ y r - a) = fallingVandermondeDet y := by
  rw [fallingVandermondeDet_eq, fallingVandermondeDet_eq, vandermondeDet_sub_const]

/-- If `g : ℝ → ℝ` has power series `p` on `Metric.eball a r`, then `p` equals the Taylor series
of `g` at `a`. -/
theorem hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) :
    p = FormalMultilinearSeries.ofScalars ℝ (fun k ↦ iteratedDeriv k g a / k.factorial) := by
  have h1 : HasFPowerSeriesAt g p a := hg.hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ iteratedDeriv k g a / k.factorial)) a :=
    hg.analyticAt.hasFPowerSeriesAt
  exact h1.eq_formalMultilinearSeries h2

/-- Taylor series `HasSum` on the ball of convergence of a `HasFPowerSeriesOnBall`. -/
theorem hasSum_taylorSeries_of_hasFPowerSeriesOnBall {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) {y : ℝ} (hy : y ∈ Metric.eball a r) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k g a / k.factorial * (y - a) ^ k) (g y) := by
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hg
  have hs := hg.hasSum_sub hy
  rw [hp] at hs
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

/-- Absolute summability of the Taylor series on the ball of convergence. -/
theorem summable_norm_taylorSeries_of_hasFPowerSeriesOnBall {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) {y : ℝ} (hy : y ∈ Metric.eball a r) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k g a / k.factorial * (y - a) ^ k‖) := by
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hg
  have hball : y - a ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [Metric.mem_eball, eDist_eq_eNorm_sub] at hy
    exact hy.trans_le hg.r_le
  have hs := p.summable_norm_apply hball
  rw [hp] at hs
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

/-- One-dimensional version of `HasFPowerSeriesOnBall.fderiv`: if `g : ℝ → ℝ` has a power series
on `Metric.eball a r`, then so does `deriv g` on the same ball. -/
theorem hasFPowerSeriesOnBall_deriv {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ}
    {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p a r) :
    ∃ q : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (deriv g) q a r := by
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hderiv : deriv g = ev ∘ fderiv ℝ g := by
    ext x
    rfl
  rw [hderiv]
  exact ⟨_, ev.comp_hasFPowerSeriesOnBall hg.fderiv⟩

/-- Iterated derivatives of a function with a power series on `Metric.eball a r` also admit a
power series on `Metric.eball a r`. -/
theorem hasFPowerSeriesOnBall_iteratedDeriv {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {a : ℝ} {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p a r) (k : ℕ) :
    ∃ q : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (iteratedDeriv k g) q a r := by
  induction k with
  | zero => exact ⟨p, by simpa only [iteratedDeriv_zero] using hg⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    rw [iteratedDeriv_succ]
    exact hasFPowerSeriesOnBall_deriv hq

end TaylorHelpers

/-! ### 2. Master expansion for a `j × j` collocation determinant -/

section MasterExpansion

/-- Bijection between pairs `(⟨η, hη⟩, σ)` of a strictly decreasing `j`-tuple of naturals and a
permutation `σ : Equiv.Perm (Fin j)`, and injective `j`-tuples `k : Fin j → ℕ`, via `η ∘ σ`. -/
private noncomputable def strictAntiPermEquivInj (j : ℕ) :
    {η : Fin j → ℕ // StrictAnti η} × Equiv.Perm (Fin j) ≃
      {k : Fin j → ℕ // Function.Injective k} where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun k :=
    ⟨⟨k.1 ∘ Tuple.sortDesc k.1, k.2.strictAnti_sortDesc⟩, (Tuple.sortDesc k.1)⁻¹⟩
  left_inv p := by
    have hτ : Tuple.sortDesc (p.1.1 ∘ p.2) = p.2⁻¹ := by
      refine StrictAnti.perm_eq (f := p.1.1 ∘ p.2)
        ((p.2.injective_comp p.1.1).mpr p.1.2.injective).strictAnti_sortDesc ?_
      simpa [Function.comp_assoc] using p.1.2
    ext m
    · simp [hτ]
    · simp [hτ]
  right_inv k := by
    ext m
    simp

/-- Bijection between Young diagrams with at most `j` rows and strictly decreasing `j`-tuples of
naturals, via `μ.betaNumber j`. -/
private noncomputable def youngDiagramLeEquivStrictAnti (j : ℕ) :
    {μ : YoungDiagram // μ.colLen 0 ≤ j} ≃ {η : Fin j → ℕ // StrictAnti η} where
  toFun μ := ⟨fun s : Fin j ↦ μ.1.betaNumber j s.1, μ.1.strictAnti_betaNumber j⟩
  invFun η :=
    let h := YoungDiagram.exists_eq_betaNumber_of_strictAnti η.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv μ := by
    ext1
    have h := YoungDiagram.exists_eq_betaNumber_of_strictAnti (μ.1.strictAnti_betaNumber j)
    refine YoungDiagram.eq_of_betaNumber_eq (Classical.choose_spec h).1 μ.2 fun s hs ↦ ?_
    exact (Classical.choose_spec h).2 ⟨s, hs⟩
  right_inv η := by
    ext s
    have h := YoungDiagram.exists_eq_betaNumber_of_strictAnti η.2
    exact (Classical.choose_spec h).2 s

/-- Step 1 of the expansion: expand `(collocationMatrix g y).det` as an absolutely convergent sum
over all multi-indices `k : Fin j → ℕ`. -/
private theorem det_collocationMatrix_hasSum_multiIndex {j : ℕ} (g : Fin j → ℝ → ℝ)
    (y : Fin j → ℝ) (a : ℝ)
    (hsum : ∀ m r : Fin j,
      HasSum (fun k : ℕ ↦ iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k) (g m (y r)))
    (habs : ∀ m r : Fin j,
      Summable (fun k : ℕ ↦ ‖iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k‖)) :
    HasSum
        (fun k : Fin j → ℕ ↦
          (∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
            (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det)
        (collocationMatrix g y).det ∧
      Summable
        (fun k : Fin j → ℕ ↦
          ‖(∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
            (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det‖) := by
  have hσ_hasSum (σ : Equiv.Perm (Fin j)) :
      HasSum
        (fun k : Fin j → ℕ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin j, g m (y (σ m))) := by
    have hprod := TauCeti.hasSum_prod_of_summable_norm (f := fun m k ↦
        iteratedDeriv k (g m) a / k.factorial * (y (σ m) - a) ^ k)
      (fun m ↦ hsum m (σ m)) (fun m ↦ habs m (σ m))
    exact hprod.mul_left ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hσ_abs (σ : Equiv.Perm (Fin j)) :
      Summable (fun k : Fin j → ℕ ↦ ‖((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m)‖) := by
    have hnorm := TauCeti.summable_norm_prod_of_summable_norm (f := fun m k ↦
        iteratedDeriv k (g m) a / k.factorial * (y (σ m) - a) ^ k)
      (fun m ↦ habs m (σ m))
    simpa only [norm_mul] using hnorm.mul_left ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖
  have hdet :
      (∑ σ : Equiv.Perm (Fin j),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin j, g m (y (σ m))) =
        (collocationMatrix g y).det := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [collocationMatrix_apply]
  have heq (k : Fin j → ℕ) :
      (∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m)) =
        (∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
          (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det := by
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    rw [← mul_assoc, mul_left_comm ((∏ m : Fin j, _)), mul_assoc]
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin j))))
    fun σ _ ↦ hσ_hasSum σ
  rw [hdet] at hsum_all
  have habs_all :
      Summable (fun k : Fin j → ℕ ↦ ‖∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_sum_le Finset.univ _)
      (summable_sum fun σ _ ↦ hσ_abs σ)
  exact ⟨hsum_all.congr_fun (fun k ↦ (heq k).symm),
    habs_all.congr (fun k ↦ congrArg norm (heq k))⟩

/-- Helper identifying the `StrictAnti` beta-number summand with the `YoungDiagram` term
`V(y) * (C_μ⁻¹ * W_{g, a}^t[j, μ] * s_μ(y - a))`. -/
private theorem det_collocationMatrix_term_eq {j : ℕ} (g : Fin j → ℝ → ℝ) (y : Fin j → ℝ) (a : ℝ)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ j}) :
    (∏ m : Fin j, (((youngDiagramLeEquivStrictAnti j μ).1 m).factorial : ℝ)⁻¹) *
        (Matrix.of fun r m : Fin j ↦ (y r - a) ^ ((youngDiagramLeEquivStrictAnti j μ).1 m)).det *
        (Matrix.of fun s m : Fin j ↦
          iteratedDeriv ((youngDiagramLeEquivStrictAnti j μ).1 s) (g m) a).det =
      vandermondeDet y *
        ((partitionFactorialProd j μ.1 : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 *
          schurEval μ.1 (fun r ↦ y r - a)) := by
  dsimp only [youngDiagramLeEquivStrictAnti, Equiv.coe_fn_mk]
  have hfact :
      (∏ m : Fin j, ((μ.1.betaNumber j m.1).factorial : ℝ)⁻¹) =
        (partitionFactorialProd j μ.1 : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, partitionFactorialProd_eq_prod_betaNumber, Nat.cast_prod]
  have hwr :
      (Matrix.of fun s m : Fin j ↦ iteratedDeriv (μ.1.betaNumber j s.1) (g m) a).det =
        (-1 : ℝ) ^ (j * (j - 1) / 2) *
          infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 := by
    have hdet :=
      det_betaNumber_iteratedDeriv_eq_sign_mul_infinitePartitionMinor g a j j le_rfl le_rfl μ.1
    convert hdet using 2
    ext s m
    simp [zero_add]
  have hpow :
      (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (μ.1.betaNumber j m.1)).det =
        (-1 : ℝ) ^ (j * (j - 1) / 2) *
          (vandermondeDet y * schurEval μ.1 (fun r ↦ y r - a)) := by
    have hsub :
        (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (μ.1.betaNumber j m.1)) =
          (Matrix.of fun r s : Fin j ↦
            (y r - a) ^ (μ.1.rowLen (j - 1 - s.1) + s.1)).submatrix id Fin.revPerm := by
      ext r m
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
        YoungDiagram.betaNumber_def]
      rw [show j - (m.1 + 1) = j - 1 - m.1 by omega,
        show j - 1 - (j - 1 - m.1) = m.1 by omega]
    rw [hsub, Matrix.det_permute', sign_fin_revPerm,
      det_risingExp_eq_vandermondeDet_mul_schurEval μ.2, vandermondeDet_sub_const]
    simp [Units.val_pow_eq_pow_val]
  rw [hfact, hwr, hpow]
  set ε : ℝ := (-1 : ℝ) ^ (j * (j - 1) / 2)
  have hε : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (partitionFactorialProd j μ.1 : ℝ)⁻¹ *
        (ε * (vandermondeDet y * schurEval μ.1 (fun r ↦ y r - a))) *
        (ε * infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1)
      = (ε * ε) * (vandermondeDet y *
          ((partitionFactorialProd j μ.1 : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 *
            schurEval μ.1 (fun r ↦ y r - a))) := by ring
    _ = vandermondeDet y *
          ((partitionFactorialProd j μ.1 : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 *
            schurEval μ.1 (fun r ↦ y r - a)) := by rw [hε, one_mul]

/-- Step 2–5 of the expansion: group injective multi-indices by strictly decreasing sequences
`η = μ.betaNumber j` and permutations `σ : Equiv.Perm (Fin j)`, identify the Wronskian and Schur
factors, and extend to all `μ : YoungDiagram`. -/
theorem det_collocationMatrix_hasSum_of_hasSum {j : ℕ} (g : Fin j → ℝ → ℝ) (y : Fin j → ℝ)
    (a : ℝ)
    (hsum : ∀ m r : Fin j,
      HasSum (fun k : ℕ ↦ iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k) (g m (y r)))
    (habs : ∀ m r : Fin j,
      Summable (fun k : ℕ ↦ ‖iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k‖)) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a)))
        (collocationMatrix g y).det ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a))‖) := by
  obtain ⟨hsum1, habs1⟩ := det_collocationMatrix_hasSum_multiIndex g y a hsum habs
  let term1 : (Fin j → ℕ) → ℝ := fun k ↦
    (∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
      (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det
  have hsupp1 : ∀ k ∉ Set.range (Subtype.val :
      {k : Fin j → ℕ // Function.Injective k} → Fin j → ℕ), term1 k = 0 := by
    intro k hk
    by_contra hne0
    apply hk
    refine ⟨⟨k, ?_⟩, rfl⟩
    by_contra hninj
    obtain ⟨m₁, m₂, hkm, hne⟩ := by simpa [Function.Injective] using hninj
    have hdet0 : (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [hkm])
    exact hne0 (by simp [term1, hdet0])
  have hsum2 :
      HasSum (fun k : {k : Fin j → ℕ // Function.Injective k} ↦ term1 k.1)
        (collocationMatrix g y).det :=
    (Subtype.val_injective.hasSum_iff hsupp1).mpr hsum1
  have habs2 :
      Summable (fun k : {k : Fin j → ℕ // Function.Injective k} ↦ ‖term1 k.1‖) :=
    habs1.subtype _
  have hsum3 := (strictAntiPermEquivInj j).hasSum_iff.mpr hsum2
  have habs3 := (strictAntiPermEquivInj j).summable_iff.mpr habs2
  have hfiber_eq (η : {η : Fin j → ℕ // StrictAnti η}) (σ : Equiv.Perm (Fin j)) :
      term1 (strictAntiPermEquivInj j (η, σ)).1 =
        (∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹) *
          ((Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).det *
            ((Equiv.Perm.sign σ : ℝ) *
              ∏ m : Fin j, iteratedDeriv (η.1 (σ m)) (g m) a)) := by
    have hmat :
        (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 (σ m))) =
          (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).submatrix id σ := by
      ext r m
      simp
    have hfact :
        (∏ m : Fin j, ((η.1 (σ m)).factorial : ℝ)⁻¹) =
          ∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹ :=
      Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    simp only [term1, strictAntiPermEquivInj, Equiv.coe_fn_mk, Function.comp_apply, div_eq_mul_inv,
      Finset.prod_mul_distrib, hfact, hmat, Matrix.det_permute']
    ring
  have hsum4 :
      HasSum
        (fun η : {η : Fin j → ℕ // StrictAnti η} ↦
          ∑ σ : Equiv.Perm (Fin j), term1 (strictAntiPermEquivInj j (η, σ)).1)
        (collocationMatrix g y).det :=
    hsum3.prod_fiberwise fun _ ↦ hasSum_fintype _
  have habs4 :
      Summable
        (fun η : {η : Fin j → ℕ // StrictAnti η} ↦
          ‖∑ σ : Equiv.Perm (Fin j), term1 (strictAntiPermEquivInj j (η, σ)).1‖) := by
    have hsig :
        Summable (fun p : Σ _ : {η : Fin j → ℕ // StrictAnti η}, Equiv.Perm (Fin j) ↦
          ‖term1 (strictAntiPermEquivInj j ⟨p.1, p.2⟩).1‖) :=
      (Equiv.sigmaEquivProd _ _).summable_iff.mpr habs3
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_) hsig.sigma
    have hle := norm_sum_le (Finset.univ : Finset (Equiv.Perm (Fin j)))
      fun σ ↦ term1 (strictAntiPermEquivInj j (η, σ)).1
    simpa [tsum_fintype] using hle
  have hsum_strict (η : {η : Fin j → ℕ // StrictAnti η}) :
      (∑ σ : Equiv.Perm (Fin j), term1 (strictAntiPermEquivInj j (η, σ)).1) =
        (∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹) *
          (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).det *
          (Matrix.of fun s m : Fin j ↦ iteratedDeriv (η.1 s) (g m) a).det := by
    simp_rw [hfiber_eq, ← Finset.mul_sum]
    have hdet :
        (∑ σ : Equiv.Perm (Fin j),
            (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin j, iteratedDeriv (η.1 (σ m)) (g m) a) =
          (Matrix.of fun s m : Fin j ↦ iteratedDeriv (η.1 s) (g m) a).det := by
      rw [Matrix.det_apply']
      simp
    rw [hdet]
    ring
  simp_rw [hsum_strict] at hsum4 habs4
  have hsum5 := (youngDiagramLeEquivStrictAnti j).hasSum_iff.mpr hsum4
  have habs5 := (youngDiagramLeEquivStrictAnti j).summable_iff.mpr habs4
  let termY : YoungDiagram → ℝ := fun μ ↦
    vandermondeDet y *
      ((partitionFactorialProd j μ : ℝ)⁻¹ *
        infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
        schurEval μ (fun r ↦ y r - a))
  have hsum6 : HasSum (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ j} ↦ termY μ.1)
      (collocationMatrix g y).det := by
    simpa only [Function.comp_def, det_collocationMatrix_term_eq] using hsum5
  have habs6 : Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ j} ↦ ‖termY μ.1‖) := by
    simpa only [Function.comp_def, det_collocationMatrix_term_eq] using habs5
  have hsuppY : ∀ μ ∉ Set.range (Subtype.val :
      {μ : YoungDiagram // μ.colLen 0 ≤ j} → YoungDiagram), termY μ = 0 := by
    intro μ hμ
    by_contra hne0
    apply hμ
    refine ⟨⟨μ, ?_⟩, rfl⟩
    by_contra hlt
    have hschur0 : schurEval μ (fun r ↦ y r - a) = 0 :=
      schurEval_eq_zero_of_lt_colLen (not_le.mp hlt) _
    exact hne0 (by simp [termY, hschur0])
  have hsum7 : HasSum termY (collocationMatrix g y).det :=
    (Subtype.val_injective.hasSum_iff hsuppY).mp hsum6
  have hsuppYnorm : ∀ μ ∉ Set.range (Subtype.val :
      {μ : YoungDiagram // μ.colLen 0 ≤ j} → YoungDiagram), ‖termY μ‖ = 0 := by
    intro μ hμ
    rw [hsuppY μ hμ, norm_zero]
  have habs7 : Summable (fun μ ↦ ‖termY μ‖) :=
    (Subtype.val_injective.summable_iff hsuppYnorm).mp habs6
  exact ⟨hsum7, habs7⟩

/-- Master collocation determinant expansion under `HasFPowerSeriesOnBall` around `a`. -/
theorem det_collocationMatrix_hasSum {j : ℕ} {g : Fin j → ℝ → ℝ} {y : Fin j → ℝ} {a : ℝ}
    (hg : ∀ m : Fin j, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (g m) p a r ∧ ∀ k : Fin j, y k ∈ Metric.eball a r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a)))
        (collocationMatrix g y).det ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a))‖) := by
  refine det_collocationMatrix_hasSum_of_hasSum g y a (fun m r ↦ ?_) (fun m r ↦ ?_)
  · obtain ⟨p, rad, hp, hy⟩ := hg m
    exact hasSum_taylorSeries_of_hasFPowerSeriesOnBall hp (hy r)
  · obtain ⟨p, rad, hp, hy⟩ := hg m
    exact summable_norm_taylorSeries_of_hasFPowerSeriesOnBall hp (hy r)

end MasterExpansion

/-! ### 3. Theorem 1: Initial minor expansions in Schur polynomials -/

section Theorem1

/-- Center-`a` initial minor expansion (`HasSum` and absolute summability) for
`\det M_{f, x}[i-j+1, …, i | 1, …, j]`. -/
theorem initialMinor_collocationMatrix_hasSum_at {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    {a : ℝ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (leadingNodes f j (hji.trans hin) m) p a r ∧
        ∀ k : Fin j, initialNodes x j i hji hin k ∈ Metric.eball a r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (fun r ↦ initialNodes x j i hji hin r - a)))
        (initialMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (fun r ↦ initialNodes x j i hji hin r - a))‖) := by
  have hmin : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (leadingNodes f j (hji.trans hin)) a)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
  simp_rw [← hmin, initialMinor_collocationMatrix]
  exact det_collocationMatrix_hasSum hf

/-- Center-`a` transpose initial minor expansion (`HasSum` and absolute summability) for
`\det M_{f, x}^T[i-j+1, …, i | 1, …, j]`. -/
theorem initialTransposeMinor_collocationMatrix_hasSum_at {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} {a : ℝ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (initialNodes f j i hji hin m) p a r ∧
        ∀ k : Fin j, leadingNodes x j (hji.trans hin) k ∈ Metric.eball a r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ *
              schurEval μ (fun r ↦ leadingNodes x j (hji.trans hin) r - a)))
        (initialTransposeMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ *
              schurEval μ (fun r ↦ leadingNodes x j (hji.trans hin) r - a))‖) := by
  have hmin : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (initialNodes f j i hji hin) a)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
    ext r k
    simp [initialNodes_apply, initialRowEmb_apply]
  simp_rw [← hmin, initialTransposeMinor_collocationMatrix]
  exact det_collocationMatrix_hasSum hf

/-- Initial minor expansion around `a = 0` (`HasSum` form):
`\det M_{f, x}[i-j+1, …, i | 1, …, j] = V(x_{i-j+1}, …, x_i) ∑_λ C_λ⁻¹ W_f^t[j, λ] s_λ(…)`. -/
theorem initialMinor_collocationMatrix_hasSum {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (initialNodes x j i hji hin)))
        (initialMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (initialNodes x j i hji hin))‖) := by
  have hsub : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (leadingNodes f j (hji.trans hin) m) p 0 r ∧
        ∀ k : Fin j, initialNodes x j i hji hin k ∈ Metric.eball 0 r := by
    intro m
    obtain ⟨p, r, hp, hx⟩ := hf (initialColEmb j (hji.trans hin) m)
    exact ⟨p, r, hp, fun k ↦ hx (initialRowEmb j i hji hin k)⟩
  simpa only [sub_zero, ← infiniteWronskian_def] using
    initialMinor_collocationMatrix_hasSum_at j i hji hin hsub

/-- Transpose initial minor expansion around `a = 0` (`HasSum` form):
`\det M_{f, x}^T[i-j+1, …, i | 1, …, j] = V(x_1, …, x_j) ∑_λ C_λ⁻¹ W_f^t[i, λ] s_λ(…)`. -/
theorem initialTransposeMinor_collocationMatrix_hasSum {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j i hji hin μ *
              schurEval μ (leadingNodes x j (hji.trans hin))))
        (initialTransposeMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j i hji hin μ *
              schurEval μ (leadingNodes x j (hji.trans hin)))‖) := by
  have hsub : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (initialNodes f j i hji hin m) p 0 r ∧
        ∀ k : Fin j, leadingNodes x j (hji.trans hin) k ∈ Metric.eball 0 r := by
    intro m
    obtain ⟨p, r, hp, hx⟩ := hf (initialRowEmb j i hji hin m)
    exact ⟨p, r, hp, fun k ↦ hx (initialColEmb j (hji.trans hin) k)⟩
  simpa only [sub_zero, ← infiniteWronskian_def] using
    initialTransposeMinor_collocationMatrix_hasSum_at j i hji hin hsub

/-- Initial minor expansion around `a = 0` (`tsum` form). -/
theorem initialMinor_collocationMatrix_tsum {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    initialMinor (collocationMatrix f x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑' μ : YoungDiagram,
          (partitionFactorialProd j μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskian f)ᵀ j j le_rfl (hji.trans hin) μ *
            schurEval μ (initialNodes x j i hji hin) := by
  rw [← (initialMinor_collocationMatrix_hasSum j i hji hin hf).1.tsum_eq, tsum_mul_left]

/-- Transpose initial minor expansion around `a = 0` (`tsum` form). -/
theorem initialTransposeMinor_collocationMatrix_tsum {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    initialTransposeMinor (collocationMatrix f x) j i hji hin =
      vandermondeDet (leadingNodes x j (hji.trans hin)) *
        ∑' μ : YoungDiagram,
          (partitionFactorialProd j μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskian f)ᵀ j i hji hin μ *
            schurEval μ (leadingNodes x j (hji.trans hin)) := by
  rw [← (initialTransposeMinor_collocationMatrix_hasSum j i hji hin hf).1.tsum_eq, tsum_mul_left]

/-- Analytic-on-ball formulation of the initial minor expansion, deriving `HasFPowerSeriesOnBall`
via `AnalyticOn.hasFPowerSeriesOnSubball` from convergence-radius bounds. -/
theorem initialMinor_collocationMatrix_tsum_of_analyticOn {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} {a : ℝ} {r : ℝ≥0∞} (hr_pos : 0 < r) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (han : ∀ m : Fin n, AnalyticOn ℝ (f m) (Metric.eball a r))
    (hrad : ∀ m : Fin n,
      r ≤ (FormalMultilinearSeries.ofScalars ℝ
        (fun k ↦ iteratedDeriv k (f m) a / k.factorial)).radius)
    (hx : ∀ k : Fin n, x k ∈ Metric.eball a r) :
    initialMinor (collocationMatrix f x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑' μ : YoungDiagram,
          (partitionFactorialProd j μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ *
            schurEval μ (fun r ↦ initialNodes x j i hji hin r - a) := by
  have hf : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r' : ℝ≥0∞),
        HasFPowerSeriesOnBall (leadingNodes f j (hji.trans hin) m) p a r' ∧
        ∀ k : Fin j, initialNodes x j i hji hin k ∈ Metric.eball a r' := by
    intro m
    let m' := initialColEmb j (hji.trans hin) m
    exact ⟨_, r, (han m').hasFPowerSeriesOnSubball hr_pos (hrad m'),
      fun k ↦ hx (initialRowEmb j i hji hin k)⟩
  rw [← (initialMinor_collocationMatrix_hasSum_at j i hji hin hf).1.tsum_eq, tsum_mul_left]

end Theorem1

/-! ### 4. Corollary 1: Polynomial bases -/

section Corollary1

/-- The finite set of Young diagrams fitting inside an `r × c` rectangle
(`μ.colLen 0 ≤ r` and `μ.rowLen 0 ≤ c`). -/
noncomputable def boundedYoungDiagrams (r c : ℕ) : Finset YoungDiagram := by
  classical
  have hfin : {μ : YoungDiagram | μ.colLen 0 ≤ r ∧ μ.rowLen 0 ≤ c}.Finite := by
    refine Set.Finite.of_finite_image (f := YoungDiagram.cells) ?_
      fun _ _ _ _ h ↦ YoungDiagram.ext h
    refine ((Finset.powerset (Finset.range r ×ˢ Finset.range c)).finite_toSet).subset ?_
    rintro _ ⟨μ, ⟨hr, hc⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, YoungDiagram.mem_cells,
      Finset.mem_product, Finset.mem_range, Prod.forall]
    intro a b hab
    exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le b) hab)).trans_le hr,
      (YoungDiagram.mem_iff_lt_rowLen.mp
        (μ.up_left_mem (Nat.zero_le a) le_rfl hab)).trans_le hc⟩
  exact hfin.toFinset

/-- Membership characterization for `boundedYoungDiagrams`. -/
@[simp, grind =]
theorem mem_boundedYoungDiagrams_iff (r c : ℕ) (μ : YoungDiagram) :
    μ ∈ boundedYoungDiagrams r c ↔ μ.colLen 0 ≤ r ∧ μ.rowLen 0 ≤ c := by
  classical
  simp [boundedYoungDiagrams]

/-- Every Young diagram in `boundedYoungDiagrams j (n - j)` satisfies `μ.rowLen 0 + j ≤ n` when
`j ≤ n`. -/
theorem rowLen_add_le_of_mem_boundedYoungDiagrams {n j : ℕ} (hjn : j ≤ n) {μ : YoungDiagram}
    (hμ : μ ∈ boundedYoungDiagrams j (n - j)) :
    μ.rowLen 0 + j ≤ n := by
  have h := (mem_boundedYoungDiagrams_iff j (n - j) μ).mp hμ
  omega

/-- Iterated derivatives at `0` of a polynomial `x ↦ ∑ k : Fin n, A m k * x ^ k.1`. -/
private theorem iteratedDeriv_polyBasis_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n)
    (r : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ ∑ k : Fin n, A m k * x ^ k.1) 0 =
      if h : r < n then (r.factorial : ℝ) * A m ⟨r, h⟩ else 0 := by
  have hcont : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ r (fun x : ℝ ↦ A m k * x ^ k.1) 0 := fun k _ ↦
    (contDiff_const.mul (contDiff_id.pow k.1)).contDiffAt
  rw [iteratedDeriv_fun_sum hcont]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp [mul_comm]
    · intro k _ hk
      have hne : r ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : r ≠ k.1 := fun h ↦ hr (h ▸ k.isLt)
    simp [hne]

/-- A polynomial `x ↦ ∑ k : Fin n, A m k * x ^ k.1` equals its Maclaurin series everywhere. -/
private theorem hasSum_polyBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) (y : ℝ) :
    HasSum
        (fun r : ℕ ↦
          iteratedDeriv r (fun z : ℝ ↦ ∑ k : Fin n, A m k * z ^ k.1) 0 / r.factorial * y ^ r)
        (∑ k : Fin n, A m k * y ^ k.1) ∧
      Summable
        (fun r : ℕ ↦
          ‖iteratedDeriv r (fun z : ℝ ↦ ∑ k : Fin n, A m k * z ^ k.1) 0 /
            r.factorial * y ^ r‖) := by
  let g : ℕ → ℝ := fun r ↦
    iteratedDeriv r (fun z : ℝ ↦ ∑ k : Fin n, A m k * z ^ k.1) 0 / r.factorial * y ^ r
  have hzero : ∀ r ∉ Finset.range n, g r = 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    simp [g, iteratedDeriv_polyBasis_zero, hr]
  have hsum : HasSum g (∑ r ∈ Finset.range n, g r) := hasSum_sum_of_ne_finset_zero hzero
  have hval : (∑ r ∈ Finset.range n, g r) = ∑ k : Fin n, A m k * y ^ k.1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, iteratedDeriv_polyBasis_zero, k.isLt, Nat.factorial_ne_zero]
  rw [hval] at hsum
  have habs : Summable (fun r ↦ ‖g r‖) := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun r hr ↦ ?_
    simp [hzero r hr]
  exact ⟨hsum, habs⟩

/-- Identity `(W_p^t)_{m, r} = r! · A_{m, r}` for `r < n` and `0` for `n ≤ r`. -/
private theorem infiniteWronskian_polyBasis_transpose_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) (r : ℕ) :
    (infiniteWronskian (fun i z ↦ ∑ k : Fin n, A i k * z ^ k.1))ᵀ m r =
      if h : r < n then (r.factorial : ℝ) * A m ⟨r, h⟩ else 0 := by
  simp [infiniteWronskian_apply, iteratedDeriv_polyBasis_zero]

/-- Polynomial-basis initial minor expansion (finite-sum form): for
`p_m(x) = ∑_{k < n} A_{m, k} x^k`, the initial minor expands over `boundedYoungDiagrams j (n - j)`
with coefficients `A[j, μ]`. -/
theorem initialMinor_polyBasis_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑ μ ∈ (boundedYoungDiagrams j (n - j)).attach,
          finitePartitionMinor A j j le_rfl (hji.trans hin) μ.1
            (rowLen_add_le_of_mem_boundedYoungDiagrams (hji.trans hin) μ.2) *
            schurEval μ.1 (initialNodes x j i hji hin) := by
  intro p
  have hjn : j ≤ n := hji.trans hin
  have hExp := (det_collocationMatrix_hasSum_of_hasSum (leadingNodes p j hjn)
    (initialNodes x j i hji hin) 0
    (fun m r ↦ by
      simpa only [sub_zero, leadingNodes_apply] using (hasSum_polyBasis A _ _).1)
    (fun m r ↦ by
      simpa only [sub_zero, leadingNodes_apply] using (hasSum_polyBasis A _ _).2)).1
  simp only [sub_zero, ← initialMinor_collocationMatrix] at hExp
  have hW_eq : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (leadingNodes p j hjn) 0)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskian p)ᵀ j j le_rfl hjn μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
  simp_rw [hW_eq] at hExp
  have hvanish : ∀ μ ∉ boundedYoungDiagrams j (n - j),
      vandermondeDet (initialNodes x j i hji hin) *
        ((partitionFactorialProd j μ : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskian p)ᵀ j j le_rfl hjn μ *
          schurEval μ (initialNodes x j i hji hin)) = 0 := by
    intro μ hμ
    rw [mem_boundedYoungDiagrams_iff, not_and_or, not_le, not_le] at hμ
    rcases hμ with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · by_cases hj0 : j = 0
      · subst hj0
        have hcol0 : 0 < μ.colLen 0 := by
          have hn0 : 0 < μ.rowLen 0 := by omega
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hn0)
        simp [schurEval_eq_zero_of_lt_colLen hcol0]
      · have hpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hcols0 : ∀ r : Fin n, ∀ k : ℕ, n ≤ k → (infiniteWronskian p)ᵀ r k = 0 := by
          intro r k hk
          rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_right (not_lt.mpr hk)]
        rw [infinitePartitionMinor_eq_zero_of_cols_zero hcols0 hpos le_rfl hjn (by omega)]
        simp
  have hsum_fin := hExp.tsum_eq.symm
  rw [tsum_eq_sum hvanish, ← Finset.mul_sum] at hsum_fin
  rw [hsum_fin]
  congr 1
  rw [← Finset.sum_attach (boundedYoungDiagrams j (n - j))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hμb := rowLen_add_le_of_mem_boundedYoungDiagrams hjn μ.2
  have hBA : ∀ r c : Fin n, (infiniteWronskian p)ᵀ r c.1 =
      (A * Matrix.diagonal fun d : Fin n ↦ (d.1.factorial : ℝ)) r c := by
    intro r c
    rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_left c.isLt, Matrix.mul_diagonal]
    simp [mul_comm]
  rw [infinitePartitionMinor_eq_finitePartitionMinor hBA j j le_rfl hjn μ.1 hμb,
    finitePartitionMinor_mul_diagonal_factorial, ← mul_assoc,
    inv_mul_cancel₀ (partitionFactorialProd_cast_ne_zero j μ.1), one_mul]

/-- Polynomial-basis initial minor expansion (`tsum` form over `PartitionsBounded (n - j)`). -/
theorem initialMinor_polyBasis_eq_tsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑' μ : PartitionsBounded (n - j),
          finitePartitionMinor A j j le_rfl (hji.trans hin) μ.1
            (by have h : μ.1.rowLen 0 ≤ n - j := μ.2; omega) *
            schurEval μ.1 (initialNodes x j i hji hin) := by
  classical
  intro p
  have hjn : j ≤ n := hji.trans hin
  rw [initialMinor_polyBasis_eq_sum A x j i hji hin]
  congr 1
  let s : Finset (PartitionsBounded (n - j)) :=
    (boundedYoungDiagrams j (n - j)).attach.map
      { toFun := fun μ ↦ ⟨μ.1, ((mem_boundedYoungDiagrams_iff j (n - j) μ.1).mp μ.2).2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : PartitionsBounded (n - j) ↦ z.1) h) }
  symm
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_map]
    rfl
  · intro μ hμ
    have hnot : ¬ (μ.1.colLen 0 ≤ j ∧ μ.1.rowLen 0 ≤ n - j) := by
      intro ⟨hc, hr⟩
      apply hμ
      simp only [s, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨μ.1, (mem_boundedYoungDiagrams_iff j (n - j) μ.1).mpr ⟨hc, hr⟩⟩, rfl⟩
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · have hmem : μ.1.rowLen 0 ≤ n - j := μ.2
      omega

/-- Polynomial-basis transpose initial minor expansion (finite-sum form): for
`p_m(x) = ∑_{k < n} A_{m, k} x^k`, the transpose initial minor expands over
`boundedYoungDiagrams j (n - j)` with coefficients `A[i, μ]` and Schur polynomials at the leading
nodes `(x_1, …, x_j)`. -/
theorem initialTransposeMinor_polyBasis_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialTransposeMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (leadingNodes x j (hji.trans hin)) *
        ∑ μ ∈ (boundedYoungDiagrams j (n - j)).attach,
          finitePartitionMinor A j i hji hin μ.1
            (rowLen_add_le_of_mem_boundedYoungDiagrams (hji.trans hin) μ.2) *
            schurEval μ.1 (leadingNodes x j (hji.trans hin)) := by
  intro p
  have hjn : j ≤ n := hji.trans hin
  have hExp := (det_collocationMatrix_hasSum_of_hasSum (initialNodes p j i hji hin)
    (leadingNodes x j hjn) 0
    (fun m r ↦ by
      simpa only [sub_zero, initialNodes_apply] using (hasSum_polyBasis A _ _).1)
    (fun m r ↦ by
      simpa only [sub_zero, initialNodes_apply] using (hasSum_polyBasis A _ _).2)).1
  simp only [sub_zero, ← initialTransposeMinor_collocationMatrix] at hExp
  have hW_eq : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (initialNodes p j i hji hin) 0)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskian p)ᵀ j i hji hin μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
    ext r k
    simp [p, initialNodes_apply, initialRowEmb_apply]
  simp_rw [hW_eq] at hExp
  have hvanish : ∀ μ ∉ boundedYoungDiagrams j (n - j),
      vandermondeDet (leadingNodes x j hjn) *
        ((partitionFactorialProd j μ : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskian p)ᵀ j i hji hin μ *
          schurEval μ (leadingNodes x j hjn)) = 0 := by
    intro μ hμ
    rw [mem_boundedYoungDiagrams_iff, not_and_or, not_le, not_le] at hμ
    rcases hμ with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · by_cases hj0 : j = 0
      · subst hj0
        have hcol0 : 0 < μ.colLen 0 := by
          have hn0 : 0 < μ.rowLen 0 := by omega
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hn0)
        simp [schurEval_eq_zero_of_lt_colLen hcol0]
      · have hpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hcols0 : ∀ r : Fin n, ∀ k : ℕ, n ≤ k → (infiniteWronskian p)ᵀ r k = 0 := by
          intro r k hk
          rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_right (not_lt.mpr hk)]
        rw [infinitePartitionMinor_eq_zero_of_cols_zero hcols0 hpos hji hin (by omega)]
        simp
  have hsum_fin := hExp.tsum_eq.symm
  rw [tsum_eq_sum hvanish, ← Finset.mul_sum] at hsum_fin
  rw [hsum_fin]
  congr 1
  rw [← Finset.sum_attach (boundedYoungDiagrams j (n - j))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hμb := rowLen_add_le_of_mem_boundedYoungDiagrams hjn μ.2
  have hBA : ∀ r c : Fin n, (infiniteWronskian p)ᵀ r c.1 =
      (A * Matrix.diagonal fun d : Fin n ↦ (d.1.factorial : ℝ)) r c := by
    intro r c
    rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_left c.isLt, Matrix.mul_diagonal]
    simp [mul_comm]
  rw [infinitePartitionMinor_eq_finitePartitionMinor hBA j i hji hin μ.1 hμb,
    finitePartitionMinor_mul_diagonal_factorial, ← mul_assoc,
    inv_mul_cancel₀ (partitionFactorialProd_cast_ne_zero j μ.1), one_mul]

/-- Polynomial-basis transpose initial minor expansion (`tsum` form over
`PartitionsBounded (n - j)`). -/
theorem initialTransposeMinor_polyBasis_eq_tsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialTransposeMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (leadingNodes x j (hji.trans hin)) *
        ∑' μ : PartitionsBounded (n - j),
          finitePartitionMinor A j i hji hin μ.1
            (by have h : μ.1.rowLen 0 ≤ n - j := μ.2; omega) *
            schurEval μ.1 (leadingNodes x j (hji.trans hin)) := by
  classical
  intro p
  have hjn : j ≤ n := hji.trans hin
  rw [initialTransposeMinor_polyBasis_eq_sum A x j i hji hin]
  congr 1
  let s : Finset (PartitionsBounded (n - j)) :=
    (boundedYoungDiagrams j (n - j)).attach.map
      { toFun := fun μ ↦ ⟨μ.1, ((mem_boundedYoungDiagrams_iff j (n - j) μ.1).mp μ.2).2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : PartitionsBounded (n - j) ↦ z.1) h) }
  symm
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_map]
    rfl
  · intro μ hμ
    have hnot : ¬ (μ.1.colLen 0 ≤ j ∧ μ.1.rowLen 0 ≤ n - j) := by
      intro ⟨hc, hr⟩
      apply hμ
      simp only [s, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨μ.1, (mem_boundedYoungDiagrams_iff j (n - j) μ.1).mpr ⟨hc, hr⟩⟩, rfl⟩
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · have hmem : μ.1.rowLen 0 ≤ n - j := μ.2
      omega

end Corollary1

/-! ### 5. Theorem 2 and derivative-system total positivity criterion -/

section Theorem2AndDerivativeSystems

/-- Open-ball radius total positivity criterion: if every `f m` admits a Maclaurin power series on
`Metric.eball 0 r` and the infinite Wronskian `W_f` is totally nonnegative, then `f` is totally
positive on `{x : ℝ | 0 < x ∧ x ∈ Metric.eball 0 r}`. -/
theorem isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian {n : ℕ} {f : Fin n → ℝ → ℝ}
    {r : ℝ≥0∞}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) :
    IsTPSystemOn f {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} := by
  intro x hx hmono k rows cols hrows hcols
  have hsub_ps : ∀ m : Fin k,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r' : ℝ≥0∞),
        HasFPowerSeriesOnBall ((f ∘ cols) m) p 0 r' ∧
        ∀ l : Fin k, (x ∘ rows) l ∈ Metric.eball 0 r' := by
    intro m
    obtain ⟨p, hp⟩ := hf_ps (cols m)
    exact ⟨p, r, hp, fun l ↦ (hx (rows l)).2⟩
  have hdet_eq : ((collocationMatrix f x).submatrix rows cols).det =
      (collocationMatrix (f ∘ cols) (x ∘ rows)).det := by
    rw [collocationMatrix_submatrix_square]
  rw [hdet_eq]
  have hsum := (det_collocationMatrix_hasSum hsub_ps).1
  refine hsum.nonneg fun μ ↦ ?_
  have hV : 0 ≤ vandermondeDet (x ∘ rows) :=
    (vandermondeDet_pos_of_strictMono (hmono.comp hrows)).le
  have hC : 0 ≤ (partitionFactorialProd k μ : ℝ)⁻¹ :=
    inv_nonneg.mpr (partitionFactorialProd_cast_pos k μ).le
  have hW_sub : (infiniteWronskianAt (f ∘ cols) 0).IsTotallyNonnegRect := by
    have hsub := hf_tp.submatrix strictMono_id hcols
    convert hsub using 1
    ext k m
    rfl
  have hW : 0 ≤ infinitePartitionMinor (infiniteWronskianAt (f ∘ cols) 0)ᵀ
      k k le_rfl le_rfl μ :=
    infinitePartitionMinor_wronskian_nonneg hW_sub k k le_rfl le_rfl μ
  have hS : 0 ≤ schurEval μ (fun l ↦ (x ∘ rows) l - 0) :=
    schurEval_nonneg_of_nonneg μ fun l ↦ by
      simp only [sub_zero, Function.comp_apply]
      exact (hx (rows l)).1.le
  exact mul_nonneg hV (mul_nonneg (mul_nonneg hC hW) hS)

/-- Total positivity on `(0, ∞)` when every `f m` is represented by its Maclaurin series on all
of `ℝ` (`r = ⊤`) and `infiniteWronskian f` is totally nonnegative. -/
theorem isTPSystemOn_Ioi_of_isTotallyNonnegRect_infiniteWronskian {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 ⊤)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) :
    IsTPSystemOn f (Set.Ioi 0) := by
  have h := isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian hf_ps hf_tp
  refine h.mono fun y hy ↦ ⟨hy, ?_⟩
  simp

/-- Total positivity on `(0, R)` when every `f m` admits a Maclaurin power series on
`Metric.eball 0 (ENNReal.ofReal R)` and `infiniteWronskian f` is totally nonnegative. -/
theorem isTPSystemOn_Ioo_of_isTotallyNonnegRect_infiniteWronskian {n : ℕ} {f : Fin n → ℝ → ℝ}
    {R : ℝ}
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 (ENNReal.ofReal R))
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) :
    IsTPSystemOn f (Set.Ioo 0 R) := by
  have h := isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian hf_ps hf_tp
  refine h.mono fun y hy ↦ ⟨hy.1, ?_⟩
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hy.1]
  exact ENNReal.ofReal_lt_ofReal_iff (hy.1.trans hy.2) |>.mpr hy.2

/-- Forward derivative-system total positivity criterion: if `W_f` is totally nonnegative and each
`f m` admits a Maclaurin power series on `Metric.eball 0 r`, then every derivative system
`f_k = (iteratedDeriv k (f 0), …, iteratedDeriv k (f (n-1)))` is totally positive on
`{y | 0 < y ∧ y ∈ Metric.eball 0 r}`. -/
theorem isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian {n : ℕ}
    {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) (k : ℕ) :
    IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} :=
  isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian
    (fun m ↦ let ⟨_, hp⟩ := hf_ps m; hasFPowerSeriesOnBall_iteratedDeriv hp k)
    (isTotallyNonnegRect_infiniteWronskian_iteratedDeriv hf_tp k)

/-- Global `(0, ∞)` specialization of the forward derivative-system criterion when `r = ⊤`. -/
theorem isTPSystemOn_Ioi_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian {n : ℕ}
    {f : Fin n → ℝ → ℝ}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 ⊤)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) (k : ℕ) :
    IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) (Set.Ioi 0) := by
  have h := isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian hf_ps hf_tp k
  refine h.mono fun y hy ↦ ⟨hy, ?_⟩
  simp

/-! #### Source discrepancy counterexamples for Section 3 -/

/-- Counterexample showing that using the falling-power Vandermonde determinant
(`fallingVandermondeDet`) reverses the sign of the Maclaurin–Schur initial-minor expansion at
`n = 2`: on the polynomial basis `(1, x)` at `x = (1, 2)`, `initialMinor = 1`, whereas
`fallingVandermondeDet x * ∑' ... = -1`. -/
theorem erratum_eq_V_sign_counterexample :
    let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, id]
    let x : Fin 2 → ℝ := ![1, 2]
    initialMinor (collocationMatrix f x) 2 2 le_rfl le_rfl = 1 ∧
      fallingVandermondeDet x *
        ∑' μ : YoungDiagram,
          (partitionFactorialProd 2 μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskian f)ᵀ 2 2 le_rfl le_rfl μ *
            schurEval μ (initialNodes x 2 2 le_rfl le_rfl) = -1 := by
  intro f x
  have hinit : initialMinor (collocationMatrix f x) 2 2 le_rfl le_rfl = 1 := by
    rw [initialMinor_self, Matrix.det_fin_two]
    norm_num [f, x]
  have hf_poly : f = fun m z ↦ ∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) m k * z ^ k.1 := by
    ext m z
    fin_cases m <;> simp [f, Matrix.one_apply]
  have hExp := (det_collocationMatrix_hasSum_of_hasSum f x 0
    (fun m r ↦ by
      rw [hf_poly]
      simpa only [sub_zero] using (hasSum_polyBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) m (x r)).1)
    (fun m r ↦ by
      rw [hf_poly]
      simpa only [sub_zero] using
        (hasSum_polyBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) m (x r)).2)).1
  have htsum_eq := hExp.tsum_eq
  rw [tsum_mul_left, show vandermondeDet x = 1 from by rw [vandermondeDet_two]; norm_num [x],
    one_mul, show (collocationMatrix f x).det = 1 from by simpa [initialMinor_self] using hinit]
    at htsum_eq
  have hsum_one :
      (∑' μ : YoungDiagram,
        (partitionFactorialProd 2 μ : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskian f)ᵀ 2 2 le_rfl le_rfl μ *
          schurEval μ (initialNodes x 2 2 le_rfl le_rfl)) = 1 := by
    rw [initialNodes_id]
    simpa only [sub_zero, infiniteWronskian_def] using htsum_eq
  refine ⟨hinit, ?_⟩
  rw [show fallingVandermondeDet x = -1 from fallingVandermondeDet_fin_two_example, hsum_one,
    mul_one]

/-- Counterexample showing real analyticity on `ℝ` alone does not guarantee convergence of the
Maclaurin-Schur expansion: `f 0 x = (1 + x^2)⁻¹` is real analytic on all of `ℝ`, yet at `x 0 = 2`
the Maclaurin-Schur series does not converge to `1 / 5` (its `(2m)`-term has absolute value
`4 ^ m ≥ 1`). -/
theorem erratum_thm1_convergence_counterexample :
    let f : Fin 1 → ℝ → ℝ := ![fun x ↦ (1 + x ^ 2)⁻¹]
    let x : Fin 1 → ℝ := ![2]
    AnalyticOnNhd ℝ (f 0) Set.univ ∧
      initialMinor (collocationMatrix f x) 1 1 le_rfl le_rfl = 1 / 5 ∧
      ¬ HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (initialNodes x 1 1 le_rfl le_rfl) *
            ((partitionFactorialProd 1 μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ 1 1 le_rfl le_rfl μ *
              schurEval μ (initialNodes x 1 1 le_rfl le_rfl)))
        (initialMinor (collocationMatrix f x) 1 1 le_rfl le_rfl) := by
  intro f x
  have han : AnalyticOnNhd ℝ (f 0) Set.univ := by
    intro y _
    refine (analyticAt_const.add (analyticAt_id.pow 2)).inv ?_
    intro h
    dsimp only [Pi.add_apply, Pi.pow_apply, id_eq] at h
    linarith [sq_nonneg y]
  have hinit : initialMinor (collocationMatrix f x) 1 1 le_rfl le_rfl = 1 / 5 := by
    rw [initialMinor_self, Matrix.det_fin_one]
    norm_num [f, x]
  refine ⟨han, hinit, fun hsum ↦ ?_⟩
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦ if Even k then (-1 : ℝ) ^ (k / 2) else 0
  have hps0 : HasFPowerSeriesOnBall (f 0) p 0 1 := by
    refine ⟨?_, zero_lt_one, ?_⟩
    · refine p.le_radius_of_bound 1 fun k ↦ ?_
      dsimp only [p]
      rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
        Real.norm_eq_abs]
      split_ifs <;> simp
    · intro z hz
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hz
      have hz2 : |-(z ^ 2)| < 1 := by
        rw [abs_neg, abs_pow]
        exact pow_lt_one₀ (abs_nonneg z) hz (by decide)
      have hgeom : HasSum (fun m : ℕ ↦ (-(z ^ 2)) ^ m) (1 + z ^ 2)⁻¹ := by
        simpa only [sub_neg_eq_add] using hasSum_geometric_of_abs_lt_one hz2
      have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by
        dsimp only at hab
        omega
      have hsub :
          HasSum (fun k : ℕ ↦ if Even k then (-1 : ℝ) ^ (k / 2) * z ^ k else 0) (1 + z ^ 2)⁻¹ := by
        rw [← hinj.hasSum_iff (f := fun k : ℕ ↦ if Even k then (-1 : ℝ) ^ (k / 2) * z ^ k else 0)]
        · convert hgeom using 1
          ext m
          simp only [Function.comp_apply, even_two, Even.mul_right, ite_true,
            Nat.mul_div_right _ zero_lt_two]
          ring
        · intro k hk
          rw [Set.mem_range, not_exists] at hk
          have hnot : ¬ Even k := fun ⟨m, hm⟩ ↦ hk m (by omega)
          simp [hnot]
      convert hsub using 1
      · ext k
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        split_ifs <;> simp
      · simp [f]
  have hderiv (m : ℕ) :
      iteratedDeriv (2 * m) (f 0) 0 / ((2 * m).factorial : ℝ) = (-1 : ℝ) ^ m := by
    have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hps0
    have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q (2 * m) fun _ ↦ (1 : ℝ)) hp
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      even_two, Even.mul_right, ite_true, Nat.mul_div_right _ zero_lt_two] at hcoeff
    exact hcoeff.symm
  let μ_seq : ℕ → YoungDiagram := fun m ↦
    YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ 2 * m) (fun _ _ _ ↦ le_rfl)
  have hμ_inj : Function.Injective μ_seq := by
    intro a b hab
    have hrow := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) hab
    have ha : (μ_seq a).rowLen 0 = 2 * a := YoungDiagram.rowLen_ofRowLensFin _ _ 0
    have hb : (μ_seq b).rowLen 0 = 2 * b := YoungDiagram.rowLen_ofRowLensFin _ _ 0
    omega
  have htend :
      Filter.Tendsto
        (fun m : ℕ ↦
          vandermondeDet (initialNodes x 1 1 le_rfl le_rfl) *
            ((partitionFactorialProd 1 (μ_seq m) : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ 1 1 le_rfl le_rfl (μ_seq m) *
              schurEval (μ_seq m) (initialNodes x 1 1 le_rfl le_rfl)))
        Filter.atTop (nhds 0) :=
    (hsum.summable.comp_injective hμ_inj).tendsto_atTop_zero
  have hterm (m : ℕ) :
      vandermondeDet (initialNodes x 1 1 le_rfl le_rfl) *
          ((partitionFactorialProd 1 (μ_seq m) : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskian f)ᵀ 1 1 le_rfl le_rfl (μ_seq m) *
            schurEval (μ_seq m) (initialNodes x 1 1 le_rfl le_rfl)) =
        (-1 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) := by
    have hcol : (μ_seq m).colLen 0 ≤ 1 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    have hrow : (μ_seq m).rowLen 0 = 2 * m := YoungDiagram.rowLen_ofRowLensFin _ _ 0
    have hV : vandermondeDet (initialNodes x 1 1 le_rfl le_rfl) = 1 := vandermondeDet_one _
    have hC : partitionFactorialProd 1 (μ_seq m) = (2 * m).factorial := by
      rw [partitionFactorialProd_one, hrow]
    have hW : infinitePartitionMinor (infiniteWronskian f)ᵀ 1 1 le_rfl le_rfl (μ_seq m) =
        iteratedDeriv (2 * m) (f 0) 0 := by
      rw [infinitePartitionMinor_def, Matrix.det_fin_one]
      have hc0 : initialColEmb 1 le_rfl 0 = 0 := Fin.eq_zero _
      simp [infiniteWronskian_apply, hrow, hc0]
    have hS : schurEval (μ_seq m) (initialNodes x 1 1 le_rfl le_rfl) = (2 : ℝ) ^ (2 * m) := by
      have hx_eq : initialNodes x 1 1 le_rfl le_rfl = fun _ : Fin 1 ↦ (2 : ℝ) := by
        ext k
        simp [Fin.eq_zero k, x]
      rw [hx_eq, schurEval_fin_one_of_colLen_le_one hcol, hrow]
    rw [hV, one_mul, hC, hW, hS, ← div_eq_inv_mul, hderiv]
  simp_rw [hterm] at htend
  have hnorm : Filter.Tendsto (fun m : ℕ ↦ ‖(-1 : ℝ) ^ m * (2 : ℝ) ^ (2 * m)‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using htend.norm
  have hge : ∀ m : ℕ, 1 ≤ ‖(-1 : ℝ) ^ m * (2 : ℝ) ^ (2 * m)‖ := fun m ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_pow,
      abs_of_pos two_pos]
    exact one_le_pow₀ (by norm_num)
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hge
  linarith

/-- Counterexample showing that local analyticity around `0` with a totally nonnegative infinite
Wronskian does not imply total positivity on `(0, ∞)`: `f 0 x = (1 - x)⁻¹` is analytic on
`(-1, 1)` with infinite Wronskian `(k!)` at `0`, yet `f 0 2 = -1 < 0`. -/
theorem erratum_thm2_domain_counterexample :
    let f : Fin 1 → ℝ → ℝ := ![fun x ↦ (1 - x)⁻¹]
    AnalyticOnNhd ℝ (f 0) (Set.Ioo (-1) 1) ∧
      (infiniteWronskian f).IsTotallyNonnegRect ∧
      ¬ IsTPSystemOn f (Set.Ioi 0) := by
  intro f
  have han : AnalyticOnNhd ℝ (f 0) (Set.Ioo (-1) 1) := by
    intro y hy
    refine (analyticAt_const.sub analyticAt_id).inv ?_
    intro h
    dsimp only [Pi.sub_apply, id_eq] at h
    linarith [hy.1, hy.2]
  have hps : HasFPowerSeriesOnBall (f 0) (formalMultilinearSeries_geometric ℝ ℝ) 0 1 :=
    hasFPowerSeriesOnBall_inv_one_sub ℝ ℝ
  have hderiv (k : ℕ) : iteratedDeriv k (f 0) 0 = (k.factorial : ℝ) := by
    have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hps
    rw [formalMultilinearSeries_geometric_eq_ofScalars] at hp
    have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ (1 : ℝ)) hp
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (div_eq_iff hfac).mp hcoeff.symm |>.trans (one_mul _)
  have htp : (infiniteWronskian f).IsTotallyNonnegRect := by
    intro m rows cols _ hcols
    rcases m with _ | _ | m
    · rw [Matrix.det_isEmpty]
      norm_num
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, infiniteWronskian_apply]
      have h0 : cols 0 = 0 := Fin.eq_zero (cols 0)
      rw [h0, hderiv]
      exact Nat.cast_nonneg _
    · have hcard := Fintype.card_le_of_injective cols hcols.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      omega
  refine ⟨han, htp, fun hTP ↦ ?_⟩
  have hnn : (collocationMatrix f ![2]).IsTotallyNonnegRect :=
    hTP ![2] (fun _ ↦ by norm_num) (fun a b hab ↦
      absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _))
  have hpos := hnn.entry_nonneg 0 0
  norm_num [f] at hpos

/-- Counterexample for the polynomial-basis transpose initial minor formula when the Schur
arguments and matrix row index are mismatched: at `n = 2, j = 1, i = 2`, `A = ![![1, 1], ![0, 1]]`
(`p₀(t) = 1 + t`, `p₁(t) = t`), `x = ![1, 2]`, the mismatched formula evaluates to `3`, whereas the
actual transpose initial minor equals `1`. -/
theorem erratum_corollary1_initialtransP_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let p : Fin 2 → ℝ → ℝ := fun m z ↦ ∑ k : Fin 2, A m k * z ^ k.1
    let x : Fin 2 → ℝ := ![1, 2]
    initialTransposeMinor (collocationMatrix p x) 1 2 (by decide) (by decide) = 1 ∧
      vandermondeDet (leadingNodes x 1 (by decide)) *
        ∑ μ ∈ (boundedYoungDiagrams 1 1).attach,
          finitePartitionMinor A 1 1 le_rfl (by decide) μ.1
            (rowLen_add_le_of_mem_boundedYoungDiagrams (by decide) μ.2) *
            schurEval μ.1 (initialNodes x 1 2 (by decide) (by decide)) = 3 := by
  classical
  intro A p x
  refine ⟨?_, ?_⟩
  · rw [initialTransposeMinor_eq_det_submatrix, Matrix.det_fin_one]
    simp [p, A, x, Fin.sum_univ_two, initialRowEmb_apply, initialColEmb_apply]
  · rw [vandermondeDet_one, one_mul]
    let μ₀ : YoungDiagram := ⊥
    let μ₁ : YoungDiagram := YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ 1) (fun _ _ _ ↦ le_rfl)
    have hμ₁_row : μ₁.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
    have hμ₁_col : μ₁.colLen 0 ≤ 1 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    have hne : μ₀ ≠ μ₁ := by
      intro h
      have h0 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) h
      have hl : μ₀.rowLen 0 = 0 := by simp [μ₀]
      omega
    have hset : boundedYoungDiagrams 1 1 = {μ₀, μ₁} := by
      ext μ
      rw [mem_boundedYoungDiagrams_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hcol, hrow⟩
        have hcases : μ.rowLen 0 = 0 ∨ μ.rowLen 0 = 1 := by omega
        rcases hcases with h0 | h1
        · left
          rw [YoungDiagram.ext_iff]
          refine Finset.ext fun c ↦ ?_
          simp only [μ₀, YoungDiagram.mem_cells]
          constructor
          · intro hc
            have hr : c.1 < 1 := (YoungDiagram.mem_iff_lt_colLen.mp
              (μ.up_left_mem le_rfl (Nat.zero_le c.2) hc)).trans_le hcol
            have hrc : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
            have hle : μ.rowLen c.1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 c.1 (Nat.zero_le _)
            omega
          · intro hc
            simp at hc
        · right
          refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
          rcases r with _ | r
          · rw [h1, hμ₁_row]
          · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (by omega)),
              YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ₁_col.trans (by omega))]
      · rintro (rfl | rfl)
        · simp [μ₀]
        · exact ⟨hμ₁_col, by rw [hμ₁_row]⟩
    let g : YoungDiagram → ℝ := fun μ ↦
      if h : μ.rowLen 0 + 1 ≤ 2 then
        finitePartitionMinor A 1 1 le_rfl (by decide) μ h *
          schurEval μ (initialNodes x 1 2 (by decide) (by decide))
      else 0
    have hattach :
        (∑ μ ∈ (boundedYoungDiagrams 1 1).attach,
            finitePartitionMinor A 1 1 le_rfl (by decide) μ.1
              (rowLen_add_le_of_mem_boundedYoungDiagrams (by decide) μ.2) *
              schurEval μ.1 (initialNodes x 1 2 (by decide) (by decide))) =
          ∑ μ ∈ boundedYoungDiagrams 1 1, g μ := by
      rw [← Finset.sum_attach (boundedYoungDiagrams 1 1) g]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      dsimp only [g]
      rw [dite_eq_left (rowLen_add_le_of_mem_boundedYoungDiagrams (by decide) μ.2)]
    rw [hattach, hset, Finset.sum_pair hne]
    have hr0 : initialRowEmb 1 1 le_rfl (by decide : 1 ≤ 2) 0 = 0 :=
      Fin.ext (by rw [initialRowEmb_apply]; simp)
    have hp0 : ∀ h : μ₀.rowLen 0 + 1 ≤ 2, partitionFinColEmb 1 μ₀ h 0 = 0 := fun _ ↦
      Fin.ext (by rw [partitionFinColEmb_apply]; simp [μ₀])
    have hp1 : ∀ h : μ₁.rowLen 0 + 1 ≤ 2, partitionFinColEmb 1 μ₁ h 0 = 1 := fun _ ↦
      Fin.ext (by rw [partitionFinColEmb_apply]; simp [hμ₁_row])
    have hA0 : finitePartitionMinor A 1 1 le_rfl (by decide) μ₀ (by simp [μ₀]) = 1 := by
      rw [finitePartitionMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply, hr0, hp0]
      simp [A]
    have hA1 : finitePartitionMinor A 1 1 le_rfl (by decide) μ₁ (by rw [hμ₁_row]) = 1 := by
      rw [finitePartitionMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply, hr0, hp1]
      simp [A]
    have hx2 : initialNodes x 1 2 (by decide) (by decide) = fun _ : Fin 1 ↦ (2 : ℝ) := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp [x]
    have hs1 : schurEval μ₁ (initialNodes x 1 2 (by decide) (by decide)) = 2 := by
      rw [hx2, schurEval_fin_one_of_colLen_le_one hμ₁_col, hμ₁_row]
      norm_num
    have hs0 : schurEval μ₀ (initialNodes x 1 2 (by decide) (by decide)) = 1 := by
      simp [μ₀]
    have hg0 : g μ₀ = 1 := by
      dsimp only [g]
      rw [dite_eq_left (by simp [μ₀]), hA0, hs0, mul_one]
    have hg1 : g μ₁ = 2 := by
      dsimp only [g]
      rw [dite_eq_left (by rw [hμ₁_row]), hA1, hs1, mul_comm, mul_one]
    rw [hg0, hg1]
    norm_num

/-- Counterexample showing that total nonnegativity of the infinite Wronskian at `0` does not
imply total positivity on all of `ℝ`: `(1, x)` has totally nonnegative infinite Wronskian at `0`,
yet is not TP on `ℝ`. -/
theorem erratum_thm3_domain_counterexample :
    let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, id]
    (infiniteWronskian f).IsTotallyNonnegRect ∧ ¬ IsTPSystemOn f Set.univ := by
  intro f
  have hW_eq : ∀ k (m : Fin 2),
      infiniteWronskian f k m = if k = 0 ∧ m = 0 then 1 else if k = 1 ∧ m = 1 then 1 else 0 := by
    intro k m
    fin_cases m
    · rcases k with _ | _ | k <;> simp [f, iteratedDeriv_const]
    · rcases k with _ | _ | k <;> simp [f, iteratedDeriv_id]
  have htp : (infiniteWronskian f).IsTotallyNonnegRect := by
    intro k rows cols hrows hcols
    rcases k with _ | _ | _ | k
    · simp
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, hW_eq]
      split_ifs <;> norm_num
    · have hlt_c := hcols (show (0 : Fin 2) < 1 by decide)
      have hlt_r := hrows (show (0 : Fin 2) < 1 by decide)
      have hc0 : cols 0 = 0 := by omega
      have hc1 : cols 1 = 1 := by omega
      have hr1_ne0 : rows 1 ≠ 0 := by omega
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, hW_eq, hc0, hc1, hr1_ne0]
      by_cases hr0 : rows 0 = 0 <;> by_cases hr1 : rows 1 = 1 <;> simp [hr0, hr1]
    · have hcard := Fintype.card_le_of_injective cols hcols.injective
      simp at hcard
  refine ⟨htp, fun hTP ↦ ?_⟩
  have hnn : (collocationMatrix f ![-2, -1]).IsTotallyNonnegRect :=
    hTP ![-2, -1] (fun _ ↦ Set.mem_univ _) (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all)
  have hneg := hnn.entry_nonneg 0 1
  norm_num [f] at hneg

/-- Counterexample showing that total positivity of every derivative system `f_k` on an interval `I`
not constraining `0` does not imply total nonnegativity of `infiniteWronskian f` at `0`:
`f = (x ↦ x - 1)` is analytic on `I = Set.Ioi 1` and every `f_k` is TP on `I`, yet
`infiniteWronskian f` has `(0, 0)`-entry `-1 < 0`. -/
theorem erratum_thm3_converse_counterexample :
    let f : Fin 1 → ℝ → ℝ := ![fun x ↦ x - 1]
    AnalyticOnNhd ℝ (f 0) (Set.Ioi 1) ∧
      (∀ k : ℕ, IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) (Set.Ioi 1)) ∧
      ¬ (infiniteWronskian f).IsTotallyNonnegRect := by
  intro f
  have han : AnalyticOnNhd ℝ (f 0) (Set.Ioi 1) := by
    intro y _
    exact analyticAt_id.sub analyticAt_const
  have hd0 (x : ℝ) : iteratedDeriv 0 (f 0) x = x - 1 := rfl
  have hd1 (x : ℝ) : iteratedDeriv 1 (f 0) x = 1 := by
    rw [iteratedDeriv_one]
    change deriv (fun z : ℝ ↦ z - 1) x = 1
    simp
  have hd2 {k : ℕ} (hk : 2 ≤ k) (x : ℝ) : iteratedDeriv k (f 0) x = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction d generalizing x with
    | zero =>
      rw [zero_add, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ]
      have hfn : iteratedDeriv 1 (f 0) = fun _ : ℝ ↦ (1 : ℝ) := funext hd1
      rw [hfn]
      simp
    | succ d ih =>
      rw [show d + 1 + 2 = (d + 2) + 1 by omega, iteratedDeriv_succ]
      have hzero : iteratedDeriv (d + 2) (f 0) = fun _ : ℝ ↦ (0 : ℝ) :=
        funext fun z ↦ ih z (by omega)
      rw [hzero]
      simp
  refine ⟨han, fun k x hx hmono r rows cols hrows hcols ↦ ?_, fun htp ↦ ?_⟩
  · rcases r with _ | _ | r
    · simp
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, collocationMatrix_apply]
      have hc0 : cols 0 = 0 := Fin.eq_zero _
      rw [hc0]
      rcases k with _ | _ | k
      · rw [hd0]
        have hx1 : 1 < x (rows 0) := hx (rows 0)
        linarith
      · rw [hd1]
        norm_num
      · rw [hd2 (by omega)]
    · have hcard := Fintype.card_le_of_injective rows hrows.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      omega
  · have hneg := htp.entry_nonneg 0 0
    simp only [infiniteWronskian_apply, iteratedDeriv_zero] at hneg
    norm_num [f] at hneg

end Theorem2AndDerivativeSystems

end Papers.arxiv_2601_19998
