module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.Topology.Instances.Matrix

/-!
# Submodular D-Optimal Boundary for Regression Segment Selection

Formalization of the submodular D-optimal boundary and spectral-minimum non-submodularity for
Koopman/EDMDc trajectory-segment selection (`main.tex`, Subsection
"Submodular D-optimal boundary" in Section 5.5, lines 394–406, and Section 6, Table 1,
lines 412–430), proved under standard Lean axioms.

Given a candidate segment index type `V`, segment row counts `m : V → ℕ`, active regressor
dimension `p : ℕ`, segment regression blocks `Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ`, and
regularization `eps : ℝ`, the regularized Gram matrix, D-optimal log-determinant objective,
normalized objective, and minimum-eigenvalue spectral objective are:

* `Papers.arxiv_2605_09545.dOptGram eps Phi S = eps • 1 + ∑ i ∈ S, (Phi i)ᵀ * Phi i`,
* `Papers.arxiv_2605_09545.dOptObjective eps Phi S = Real.log (dOptGram eps Phi S).det`,
* `Papers.arxiv_2605_09545.dOptNormalizedObjective eps Phi S =`
  `dOptObjective eps Phi S - dOptObjective eps Phi ∅`,
* `Papers.arxiv_2605_09545.lambdaMinGram eps Phi S = (dOptGram eps Phi S).lambdaMin`.

For `0 < eps`, `dOptGram eps Phi S` is positive definite (`posDef_dOptGram`) and Loewner-monotone
in `S` (`dOptGram_le_of_subset`), `dOptObjective eps Phi` is monotone (`monotone_dOptObjective`)
and submodular (`isSubmodular_dOptObjective`), `dOptNormalizedObjective eps Phi` is a polymatroid
rank function (`isPolymatroidFn_dOptNormalizedObjective`), and greedy marginal-gain selection with
budget `1 ≤ B` over any finite candidate pool `D : Finset V` satisfies the `(1 - Real.exp (-1))`
approximation bound (`greedy_dOptObjective_approx`). By contrast, although `lambdaMinGram eps Phi`
is monotone (`monotone_lambdaMinGram`), it fails to be submodular on `V = Fin 2`, `p = 2` for
every `eps : ℝ` (`not_isSubmodular_lambdaMinGram`), explaining why mixed objectives incorporating
minimum-spectrum terms (`state_min`, `reg_min`) do not inherit the global submodular guarantee.

## Main declarations

* `Papers.arxiv_2605_09545.dOptGram`, `Papers.arxiv_2605_09545.dOptObjective`,
  `Papers.arxiv_2605_09545.dOptNormalizedObjective`,
  `Papers.arxiv_2605_09545.lambdaMinGram`: regularized Gram matrix, D-optimal objective,
  normalized objective, and minimum-eigenvalue spectral objective.
* `Papers.arxiv_2605_09545.dOptGram_isSymm`, `Papers.arxiv_2605_09545.posDef_dOptGram`,
  `Papers.arxiv_2605_09545.dOptGram_le_of_subset`: symmetry, positive definiteness, and Loewner
  monotonicity of the regularized Gram matrix.
* `Papers.arxiv_2605_09545.monotone_dOptObjective`,
  `Papers.arxiv_2605_09545.isSubmodular_dOptObjective`,
  `Papers.arxiv_2605_09545.isPolymatroidFn_dOptNormalizedObjective`: monotonicity,
  submodularity, and polymatroid rank structure of the D-optimal objective.
* `Papers.arxiv_2605_09545.greedy_dOptObjective_approx_and_pow`,
  `Papers.arxiv_2605_09545.greedy_dOptObjective_approx`: `(1 - (1 - 1 / B) ^ B)` and
  `(1 - exp (-1))` greedy approximation guarantees for budgeted D-optimal segment selection.
* `Papers.arxiv_2605_09545.monotone_lambdaMinGram`,
  `Papers.arxiv_2605_09545.twoCoordBlocks`,
  `Papers.arxiv_2605_09545.not_isSubmodular_lambdaMinGram`: monotonicity and failure of
  submodularity for minimum-eigenvalue spectral objectives (`state_min` / `reg_min`).
* `Papers.arxiv_2605_09545.dOptWitnessCounts`, `Papers.arxiv_2605_09545.dOptWitnessBlocks`,
  `Papers.arxiv_2605_09545.dOptWitness_strictMono`,
  `Papers.arxiv_2605_09545.dOptWitness_strict_diminishing_returns`,
  `Papers.arxiv_2605_09545.dOptWitness_greedy_approx`: concrete `V = Fin 3`, `p = 2`, `eps = 1`
  non-vacuity witnesses.

## Source correspondence

* `main.tex`, Subsection "Submodular D-optimal boundary" (lines 394–406) and Section 6, Table 1
  (lines 412–430).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open scoped Matrix MatrixOrder

/-! ### D-Optimal Gram Matrix and Objective Definitions -/

section Defs

variable {V : Type*} {m : V → ℕ} {p : ℕ}

/-- Regularized regression Gram matrix
$\epsilon I_p + \sum_{i \in S} \Phi_i^{\mathrm{T}} \Phi_i$ associated with a finite subset `S`
of candidate regression blocks `Phi`. -/
def dOptGram (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V) :
    Matrix (Fin p) (Fin p) ℝ :=
  eps • (1 : Matrix (Fin p) (Fin p) ℝ) + ∑ i ∈ S, (Phi i)ᵀ * Phi i

/-- Definitional formula for `dOptGram`. -/
theorem dOptGram_def (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V) :
    dOptGram eps Phi S =
      eps • (1 : Matrix (Fin p) (Fin p) ℝ) + ∑ i ∈ S, (Phi i)ᵀ * Phi i := by rfl

/-- Entrywise evaluation of `dOptGram`. -/
@[simp, grind =]
theorem dOptGram_apply (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V)
    (a b : Fin p) :
    dOptGram eps Phi S a b =
      (if a = b then eps else 0) + ∑ i ∈ S, ∑ r : Fin (m i), Phi i r a * Phi i r b := by
  simp only [dOptGram_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_boole, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- On the empty set, `dOptGram` reduces to `eps • 1`. -/
@[simp, grind =]
theorem dOptGram_empty (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    dOptGram eps Phi ∅ = eps • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  simp [dOptGram_def]

/-- Inserting an element `i ∉ S` adds the Gram block `(Phi i)ᵀ * Phi i`. -/
theorem dOptGram_insert_of_notMem [DecidableEq V] (eps : ℝ)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) {i : V} {S : Finset V} (hi : i ∉ S) :
    dOptGram eps Phi (insert i S) = dOptGram eps Phi S + (Phi i)ᵀ * Phi i := by
  rw [dOptGram_def, dOptGram_def, Finset.sum_insert hi]
  abel

/-- Pure regression D-optimal objective
$F(S) = \log\det(\epsilon I_p + \sum_{i \in S} \Phi_i^{\mathrm{T}} \Phi_i)$. -/
def dOptObjective (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V) : ℝ :=
  Real.log (dOptGram eps Phi S).det

/-- Definitional formula for `dOptObjective`. -/
theorem dOptObjective_def (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ)
    (S : Finset V) :
    dOptObjective eps Phi S = Real.log (dOptGram eps Phi S).det := by rfl

/-- Evaluation of `dOptObjective` on the empty set for positive regularization. -/
@[simp, grind =]
theorem dOptObjective_empty {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    dOptObjective eps Phi ∅ = (p : ℝ) * Real.log eps := by
  rw [dOptObjective_def, dOptGram_empty, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one, ← Real.rpow_natCast, Real.log_rpow heps]

/-- Empty-set-normalized D-optimal objective
`dOptObjective eps Phi S - dOptObjective eps Phi ∅`. -/
def dOptNormalizedObjective (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ)
    (S : Finset V) : ℝ :=
  dOptObjective eps Phi S - dOptObjective eps Phi ∅

/-- Definitional formula for `dOptNormalizedObjective`. -/
theorem dOptNormalizedObjective_def (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ)
    (S : Finset V) :
    dOptNormalizedObjective eps Phi S =
      dOptObjective eps Phi S - dOptObjective eps Phi ∅ := by rfl

/-- The normalized D-optimal objective vanishes on the empty set. -/
@[simp, grind =]
theorem dOptNormalizedObjective_empty (eps : ℝ)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    dOptNormalizedObjective eps Phi ∅ = 0 := by
  simp [dOptNormalizedObjective_def]

/-- Marginal returns of `dOptNormalizedObjective` coincide with those of `dOptObjective`. -/
@[simp, grind =]
theorem marginalReturn_dOptNormalizedObjective [DecidableEq V] (eps : ℝ)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (e : V) (S : Finset V) :
    marginalReturn (dOptNormalizedObjective eps Phi) e S =
      marginalReturn (dOptObjective eps Phi) e S := by
  rw [marginalReturn_def, marginalReturn_def, dOptNormalizedObjective_def,
    dOptNormalizedObjective_def]
  ring

/-- Minimum-eigenvalue spectral objective
$\lambda_{\min}(\epsilon I_p + \sum_{i \in S} \Phi_i^{\mathrm{T}} \Phi_i)$ associated with a
finite subset `S` of candidate regression blocks `Phi`. -/
def lambdaMinGram (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V) : ℝ :=
  (dOptGram eps Phi S).lambdaMin

/-- Definitional formula for `lambdaMinGram`. -/
theorem lambdaMinGram_def (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ)
    (S : Finset V) :
    lambdaMinGram eps Phi S = (dOptGram eps Phi S).lambdaMin := by rfl

end Defs

/-! ### Positive Definiteness, Monotonicity, and Submodularity -/

section MonotoneSubmodular

variable {V : Type*} {m : V → ℕ} {p : ℕ}

private lemma posSemidef_transpose_mul_self_real {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma posSemidef_sum_gram (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ)
    (S : Finset V) :
    (∑ i ∈ S, (Phi i)ᵀ * Phi i).PosSemidef :=
  Matrix.posSemidef_sum S fun i _ ↦ posSemidef_transpose_mul_self_real (Phi i)

/-- The regularized Gram matrix `dOptGram eps Phi S` is symmetric for every finite subset `S`. -/
theorem dOptGram_isSymm (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V) :
    (dOptGram eps Phi S).IsSymm := by
  rw [dOptGram_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_sum]
  refine congrArg (eps • (1 : Matrix (Fin p) (Fin p) ℝ) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For strictly positive regularization `0 < eps`, the regularized Gram matrix
`dOptGram eps Phi S` is positive definite for every finite subset `S`. -/
theorem posDef_dOptGram {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (S : Finset V) :
    (dOptGram eps Phi S).PosDef := by
  rw [dOptGram_def]
  exact (Matrix.PosDef.one.smul heps).add_posSemidef (posSemidef_sum_gram Phi S)

/-- Adding candidate segments increases `dOptGram` in the Loewner partial order. -/
theorem dOptGram_le_of_subset (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ)
    {S T : Finset V} (hST : S ⊆ T) :
    dOptGram eps Phi S ≤ dOptGram eps Phi T := by
  classical
  rw [Matrix.le_iff, dOptGram_def, dOptGram_def, add_sub_add_left_eq_sub,
    ← Finset.sum_sdiff hST, add_sub_cancel_right]
  exact posSemidef_sum_gram Phi (T \ S)

/-- For `0 < eps`, the pure regression D-optimal objective `dOptObjective eps Phi` is monotone
with respect to subset inclusion. -/
theorem monotone_dOptObjective {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    Monotone (dOptObjective eps Phi) := by
  intro S T hST
  have hS : (dOptGram eps Phi S).PosDef := posDef_dOptGram heps Phi S
  have hle : dOptGram eps Phi S ≤ dOptGram eps Phi T := dOptGram_le_of_subset eps Phi hST
  rw [dOptObjective_def, dOptObjective_def]
  exact Real.log_le_log hS.det_pos (hS.posSemidef.det_le_det hle)

/-- The minimum-eigenvalue spectral objective `lambdaMinGram eps Phi` is monotone with respect to
subset inclusion. -/
theorem monotone_lambdaMinGram (eps : ℝ) (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    Monotone (lambdaMinGram eps Phi) := by
  intro S T hST
  rw [lambdaMinGram_def, lambdaMinGram_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    have hS := ((dOptGram_isSymm eps Phi S).le_lambdaMin_iff_smul_one_le _).mp le_rfl
    exact ((dOptGram_isSymm eps Phi T).le_lambdaMin_iff_smul_one_le _).mpr
      (hS.trans (dOptGram_le_of_subset eps Phi hST))

private lemma trace_mul_nonneg_of_posSemidef {X Δ : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hΔ : Δ.PosSemidef) : 0 ≤ (X * Δ).trace := by
  simpa using hX.trace_transpose_mul_mul_mul_nonneg hΔ 1

private lemma log_det_add_sub_log_det_anti {A B Δ : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) (hΔ : Δ.PosSemidef) :
    Real.log (B + Δ).det - Real.log B.det ≤ Real.log (A + Δ).det - Real.log A.det := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)
  have hAΔ : (A + Δ).PosDef := hA.add_posSemidef hΔ
  have hBΔ : (B + Δ).PosDef := hB.add_posSemidef hΔ
  rw [Matrix.log_det_sub_eq_integral_trace_of_posDef hB hBΔ,
    Matrix.log_det_sub_eq_integral_trace_of_posDef hA hAΔ]
  simp only [add_sub_cancel_left]
  have hcont : ∀ {M : Matrix (Fin p) (Fin p) ℝ}, M.PosDef →
      ContinuousOn (fun t : ℝ ↦ ((M + t • Δ)⁻¹ * Δ).trace) (Set.Icc 0 1) := by
    intro M hM t ht
    have hpd : (M + t • Δ).PosDef := hM.add_posSemidef (hΔ.smul ht.1)
    have hpath : ContinuousAt (fun s : ℝ ↦ M + s • Δ) t := by fun_prop
    have hinv : ContinuousAt (fun s : ℝ ↦ (M + s • Δ)⁻¹) t := hpath.matrix_inv hpd.det_pos.ne'
    exact ((continuous_id.matrix_trace.continuousAt).comp
      (hinv.mul continuousAt_const)).continuousWithinAt
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hcont hB).intervalIntegrable_of_Icc zero_le_one)
    ((hcont hA).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  have htΔ : (t • Δ).PosSemidef := hΔ.smul ht.1
  have hAt : (A + t • Δ).PosDef := hA.add_posSemidef htΔ
  have hABt : A + t • Δ ≤ B + t • Δ := by
    rw [Matrix.le_iff, add_sub_add_right_eq_sub, ← Matrix.le_iff]
    exact hAB
  have hX : ((A + t • Δ)⁻¹ - (B + t • Δ)⁻¹).PosSemidef :=
    Matrix.le_iff.mp (hAt.inv_le_inv hABt)
  have htr : 0 ≤ (((A + t • Δ)⁻¹ - (B + t • Δ)⁻¹) * Δ).trace :=
    trace_mul_nonneg_of_posSemidef hX hΔ
  rwa [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr

/-- For `0 < eps`, the pure regression D-optimal objective `dOptObjective eps Phi` is submodular
on `Finset V`. -/
theorem isSubmodular_dOptObjective [DecidableEq V] {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    TauCeti.IsSubmodular (dOptObjective eps Phi) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  let Δ : Matrix (Fin p) (Fin p) ℝ := ∑ i ∈ B \ A, (Phi i)ᵀ * Phi i
  have hΔ : Δ.PosSemidef := posSemidef_sum_gram Phi (B \ A)
  have hAB_eq : dOptGram eps Phi (A ⊔ B) = dOptGram eps Phi A + Δ := by
    rw [dOptGram_def, dOptGram_def, ← Finset.union_sdiff_self_eq_union,
      Finset.sum_union Finset.disjoint_sdiff, add_assoc]
  have hB_eq : dOptGram eps Phi B = dOptGram eps Phi (A ⊓ B) + Δ := by
    have hsplit : (A ∩ B) ∪ (B \ A) = B := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    have hdisj : Disjoint (A ∩ B) (B \ A) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    rw [dOptGram_def, dOptGram_def]
    conv_lhs => rw [← hsplit, Finset.sum_union hdisj, ← add_assoc]
  have hineq := log_det_add_sub_log_det_anti
    (posDef_dOptGram heps Phi (A ⊓ B))
    (dOptGram_le_of_subset eps Phi Finset.inter_subset_left) hΔ
  rw [← hB_eq, ← hAB_eq, ← dOptObjective_def, ← dOptObjective_def,
    ← dOptObjective_def, ← dOptObjective_def] at hineq
  linarith

/-- For `0 < eps`, the normalized D-optimal objective `dOptNormalizedObjective eps Phi` is a
polymatroid rank function (`f ∅ = 0`, monotone, and submodular). -/
theorem isPolymatroidFn_dOptNormalizedObjective [DecidableEq V] {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) :
    IsPolymatroidFn (dOptNormalizedObjective eps Phi) := by
  rw [isPolymatroidFn_iff]
  refine ⟨dOptNormalizedObjective_empty eps Phi, ?_, ?_⟩
  · intro S T hST
    rw [dOptNormalizedObjective_def, dOptNormalizedObjective_def]
    exact sub_le_sub_right (monotone_dOptObjective heps Phi hST) _
  · rw [TauCeti.isSubmodular_def]
    intro A B
    have hsub := (isSubmodular_dOptObjective heps Phi).apply A B
    simp only [dOptNormalizedObjective_def]
    linarith

end MonotoneSubmodular

/-! ### Non-Submodularity of Minimum-Eigenvalue Spectral Objectives -/

section NonSubmodularSpectral

/-- Two `1 × 2` unit coordinate regression blocks on `V = Fin 2`: block `0` excites coordinate `0`
(`[1, 0]`) and block `1` excites coordinate `1` (`[0, 1]`). -/
def twoCoordBlocks (i : Fin 2) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = i then 1 else 0

/-- Definitional formula for `twoCoordBlocks`. -/
theorem twoCoordBlocks_def (i : Fin 2) :
    twoCoordBlocks i = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `twoCoordBlocks`. -/
@[simp, grind =]
theorem twoCoordBlocks_apply (i : Fin 2) (r : Fin 1) (j : Fin 2) :
    twoCoordBlocks i r j = if j = i then 1 else 0 := by rfl

private lemma eps_le_lambdaMinGram_twoCoordBlocks (eps : ℝ) (S : Finset (Fin 2)) :
    eps ≤ lambdaMinGram eps twoCoordBlocks S := by
  rw [lambdaMinGram_def]
  have hle : eps • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ dOptGram eps twoCoordBlocks S := by
    rw [ ← dOptGram_empty eps twoCoordBlocks]
    exact dOptGram_le_of_subset eps twoCoordBlocks (Finset.empty_subset S)
  exact ((dOptGram_isSymm eps twoCoordBlocks S).le_lambdaMin_iff_smul_one_le eps).mpr hle

private lemma lambdaMinGram_twoCoordBlocks_le_diag (eps : ℝ) (S : Finset (Fin 2)) (j : Fin 2) :
    lambdaMinGram eps twoCoordBlocks S ≤ dOptGram eps twoCoordBlocks S j j := by
  rw [lambdaMinGram_def]
  have hle := ((dOptGram_isSymm eps twoCoordBlocks S).le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := j)
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    sub_nonneg] using hdiag

/-- On `twoCoordBlocks`, `lambdaMinGram` evaluates to `eps` on `∅`, `{0}`, and `{1}`, and jumps
to `eps + 1` on `{0, 1}`. -/
theorem lambdaMinGram_twoCoordBlocks_values (eps : ℝ) :
    lambdaMinGram eps twoCoordBlocks ∅ = eps ∧
      lambdaMinGram eps twoCoordBlocks {0} = eps ∧
      lambdaMinGram eps twoCoordBlocks {1} = eps ∧
      lambdaMinGram eps twoCoordBlocks {0, 1} = eps + 1 := by
  have h0 : lambdaMinGram eps twoCoordBlocks ∅ = eps :=
    le_antisymm ((lambdaMinGram_twoCoordBlocks_le_diag eps ∅ 0).trans_eq (by simp))
      (eps_le_lambdaMinGram_twoCoordBlocks eps ∅)
  have hs0 : lambdaMinGram eps twoCoordBlocks {0} = eps :=
    le_antisymm ((lambdaMinGram_twoCoordBlocks_le_diag eps {0} 1).trans_eq (by simp))
      (eps_le_lambdaMinGram_twoCoordBlocks eps {0})
  have hs1 : lambdaMinGram eps twoCoordBlocks {1} = eps :=
    le_antisymm ((lambdaMinGram_twoCoordBlocks_le_diag eps {1} 0).trans_eq (by simp))
      (eps_le_lambdaMinGram_twoCoordBlocks eps {1})
  have hgram12 :
      dOptGram eps twoCoordBlocks {0, 1} = (eps + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    rw [dOptGram_apply, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    fin_cases a <;> fin_cases b <;> simp
  have hs01 : lambdaMinGram eps twoCoordBlocks {0, 1} = eps + 1 := by
    refine le_antisymm ?_ ?_
    · refine (lambdaMinGram_twoCoordBlocks_le_diag eps {0, 1} 0).trans_eq ?_
      rw [hgram12]
      simp
    · rw [lambdaMinGram_def]
      exact ((dOptGram_isSymm eps twoCoordBlocks {0, 1}).le_lambdaMin_iff_smul_one_le
        (eps + 1)).mpr (hgram12.symm.le)
  exact ⟨h0, hs0, hs1, hs01⟩

/-- Failure of submodularity for the minimum-eigenvalue spectral objective: on `V = Fin 2` and
`p = 2` with orthogonal coordinate blocks `twoCoordBlocks`, `lambdaMinGram eps twoCoordBlocks` is
not submodular for any `eps : ℝ` (`f {0, 1} + f ∅ = 2 * eps + 1 > 2 * eps = f {0} + f {1}`). -/
theorem not_isSubmodular_lambdaMinGram (eps : ℝ) :
    ¬ TauCeti.IsSubmodular (lambdaMinGram eps twoCoordBlocks) := by
  intro hsub
  obtain ⟨h0, hs0, hs1, hs01⟩ := lambdaMinGram_twoCoordBlocks_values eps
  have h := hsub.apply ({0} : Finset (Fin 2)) {1}
  rw [show ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} by decide,
    show ({0} : Finset (Fin 2)) ⊓ {1} = ∅ by decide, hs01, h0, hs0, hs1] at h
  linarith

end NonSubmodularSpectral

/-! ### Budgeted Greedy `(1 - exp (-1))` Approximation Guarantee -/

section GreedyApprox

variable {V : Type*} [DecidableEq V] {m : V → ℕ} {p : ℕ}

/-- Both the exact `(1 - (1 - 1 / B) ^ B)` and asymptotic `(1 - Real.exp (-1))` greedy
approximation bounds for the D-optimal objective under budget `1 ≤ B` over a finite candidate
library `D`. -/
theorem greedy_dOptObjective_approx_and_pow {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (D : Finset V) {B : ℕ} (hB : 1 ≤ B)
    {T : Finset V} (hTD : T ⊆ D) (hTB : T.card ≤ B) :
    let S_G := greedyPoolSet (fun x S ↦ dOptObjective eps Phi (insert x S)) D B
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (dOptObjective eps Phi T - dOptObjective eps Phi ∅) ≤
        dOptObjective eps Phi S_G - dOptObjective eps Phi ∅ ∧
      (1 - Real.exp (-1)) * (dOptObjective eps Phi T - dOptObjective eps Phi ∅) ≤
        dOptObjective eps Phi S_G - dOptObjective eps Phi ∅ := by
  intro S_G
  let f := dOptNormalizedObjective eps Phi
  have hf : IsPolymatroidFn f := isPolymatroidFn_dOptNormalizedObjective heps Phi
  let score : V → Finset V → ℝ := fun x S ↦ dOptObjective eps Phi (insert x S)
  let seq := greedyPoolSeq score D
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  have hP : 0 ≤ f T := hf.nonneg T
  have hα : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ i < B, (1 : ℝ) / B * (f T - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i _
    have hsum_i : ∑ j ∈ Finset.range i, A j = f (seq i) :=
      sum_step_gains_greedyPoolSeq f hf.map_empty score D i
    rw [hsum_i]
    have hAi_nonneg : 0 ≤ A i :=
      sub_nonneg.mpr (hf.monotone (subset_greedyPoolStep score D (seq i)))
    by_cases hrem : f T - f (seq i) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hB_pos.le) hrem).trans
        hAi_nonneg
    · push Not at hrem
      let Ri := T \ seq i
      have hRi_ne : Ri.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hRi0
        have hTsub : T ⊆ seq i := Finset.sdiff_eq_empty_iff_subset.mp hRi0
        linarith [hf.monotone hTsub]
      have hD_ne : D.Nonempty := hRi_ne.mono (Finset.sdiff_subset.trans hTD)
      obtain ⟨m_opt, _, hm_eq, hm_max⟩ :=
        exists_mem_greedyPoolStep (score := score) (S := seq i) hD_ne
      have hRi_card : Ri.card ≤ B := (Finset.card_le_card Finset.sdiff_subset).trans hTB
      have hT_le : f T - f (seq i) ≤ contractSetFn f (seq i) Ri := by
        rw [contractSetFn_def]
        have hsubT : T ⊆ Ri ∪ seq i := by
          intro x hx
          by_cases hx_seq : x ∈ seq i
          · exact Finset.mem_union_right _ hx_seq
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_seq⟩)
        linarith [hf.monotone hsubT]
      have hsub_sum : contractSetFn f (seq i) Ri ≤ ∑ x ∈ Ri, marginalReturn f x (seq i) := by
        have h1 := submodular_le_sum_singleton (contractSetFn_empty_right f (seq i))
          (hf.submodular.contractSetFn (seq i)) Ri
        refine h1.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
        rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
      have hterm : ∀ x ∈ Ri, marginalReturn f x (seq i) ≤ A i := by
        intro x hx
        have hxD : x ∈ D := hTD (Finset.sdiff_subset hx)
        have hsc : dOptObjective eps Phi (insert x (seq i)) ≤
            dOptObjective eps Phi (insert m_opt (seq i)) := hm_max x hxD
        have hsc_f : f (insert x (seq i)) ≤ f (insert m_opt (seq i)) := by
          simpa only [f, dOptNormalizedObjective_def] using
            sub_le_sub_right hsc (dOptObjective eps Phi ∅)
        dsimp [A, seq]
        rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
        exact sub_le_sub_right hsc_f (f (seq i))
      have hsum_le : ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ (B : ℝ) * A i := by
        calc
          ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ ∑ _x ∈ Ri, A i := Finset.sum_le_sum hterm
          _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B : ℝ) * A i :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hAi_nonneg
      have hmain : f T - f (seq i) ≤ (B : ℝ) * A i := hT_le.trans (hsub_sum.trans hsum_le)
      rw [one_div_mul_eq_div, div_le_iff₀ hB_pos]
      linarith
  have htot : ∑ j ∈ Finset.range B, A j = f S_G :=
    sum_step_gains_greedyPoolSeq f hf.map_empty score D B
  have hgain := greedy_approx_of_step_gain hB hP hα hstep
  rw [htot] at hgain
  simpa only [f, dOptNormalizedObjective_def] using hgain

/-- Classical `(1 - 1 / e)` greedy D-optimal guarantee: for `0 < eps`, finite candidate pool
`D : Finset V`, and budget `1 ≤ B`, the greedy set
`S_G = greedyPoolSet (fun x S ↦ dOptObjective eps Phi (insert x S)) D B` satisfies
`(1 - Real.exp (-1)) * (dOptObjective eps Phi T - dOptObjective eps Phi ∅) ≤
  dOptObjective eps Phi S_G - dOptObjective eps Phi ∅`
for every `T ⊆ D` with `T.card ≤ B`. -/
theorem greedy_dOptObjective_approx {eps : ℝ} (heps : 0 < eps)
    (Phi : (i : V) → Matrix (Fin (m i)) (Fin p) ℝ) (D : Finset V) {B : ℕ} (hB : 1 ≤ B)
    {T : Finset V} (hTD : T ⊆ D) (hTB : T.card ≤ B) :
    (1 - Real.exp (-1)) * (dOptObjective eps Phi T - dOptObjective eps Phi ∅) ≤
      dOptObjective eps Phi
        (greedyPoolSet (fun x S ↦ dOptObjective eps Phi (insert x S)) D B) -
        dOptObjective eps Phi ∅ :=
  (greedy_dOptObjective_approx_and_pow heps Phi D hB hTD hTB).2

end GreedyApprox

/-! ### Concrete Non-Vacuity Witness (`V = Fin 3`, `p = 2`, `eps = 1`) -/

section Witness

/-- Segment row counts `(1, 2, 3)` for the `Fin 3` non-vacuity witness. -/
def dOptWitnessCounts : Fin 3 → ℕ := fun i ↦ i.val + 1

/-- Definitional formula for `dOptWitnessCounts`. -/
theorem dOptWitnessCounts_def (i : Fin 3) : dOptWitnessCounts i = i.val + 1 := by rfl

/-- Explicit `Fin 3` regression block family with `p = 2` active columns:
block `0` excites coordinate `0` (`[4, 0]`), block `1` excites coordinate `1` (`[0, 4]` padded
with a zero row), and block `2` excites `[3, 3]` (padded with zero rows). -/
def dOptWitnessBlocks : (i : Fin 3) → Matrix (Fin (dOptWitnessCounts i)) (Fin 2) ℝ
  | 0 => Matrix.of fun _ j ↦ if j = 0 then 4 else 0
  | 1 => Matrix.of fun r j ↦ if r.val = 0 ∧ j = 1 then 4 else 0
  | 2 => Matrix.of fun r _ ↦ if r.val = 0 then 3 else 0

/-- Definitional evaluation of `dOptWitnessBlocks` at each segment index. -/
@[simp, grind =]
theorem dOptWitnessBlocks_apply (i : Fin 3) (r : Fin (dOptWitnessCounts i)) (j : Fin 2) :
    dOptWitnessBlocks i r j =
      match i with
      | 0 => if j = 0 then 4 else 0
      | 1 => if r.val = 0 ∧ j = 1 then 4 else 0
      | 2 => if r.val = 0 then 3 else 0 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

private lemma dOptWitness_gram_block_zero :
    (dOptWitnessBlocks 0)ᵀ * dOptWitnessBlocks 0 =
      Matrix.of fun a b : Fin 2 ↦ if a = 0 ∧ b = 0 then (16 : ℝ) else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dOptWitnessBlocks_apply]
  rw [Finset.sum_fin_eq_sum_range,
    show dOptWitnessCounts 0 = 1 by rw [dOptWitnessCounts_def]; decide]
  simp only [Finset.sum_range_one]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma dOptWitness_gram_block_one :
    (dOptWitnessBlocks 1)ᵀ * dOptWitnessBlocks 1 =
      Matrix.of fun a b : Fin 2 ↦ if a = 1 ∧ b = 1 then (16 : ℝ) else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dOptWitnessBlocks_apply]
  rw [Finset.sum_fin_eq_sum_range,
    show dOptWitnessCounts 1 = 2 by rw [dOptWitnessCounts_def]; decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma dOptWitness_gram_block_two :
    (dOptWitnessBlocks 2)ᵀ * dOptWitnessBlocks 2 = Matrix.of fun (_ _ : Fin 2) ↦ (9 : ℝ) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dOptWitnessBlocks_apply]
  rw [Finset.sum_fin_eq_sum_range,
    show dOptWitnessCounts 2 = 3 by rw [dOptWitnessCounts_def]; decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private lemma ite_matrix_apply (P : Prop) [Decidable P] (M : Matrix (Fin 2) (Fin 2) ℝ)
    (a b : Fin 2) :
    (if P then M else 0) a b = if P then M a b else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma dOptWitness_det_eval (S : Finset (Fin 3)) :
    (dOptGram 1 dOptWitnessBlocks S).det =
      (1 + (if (0 : Fin 3) ∈ S then (16 : ℝ) else 0) + (if (2 : Fin 3) ∈ S then 9 else 0)) *
        (1 + (if (1 : Fin 3) ∈ S then 16 else 0) + (if (2 : Fin 3) ∈ S then 9 else 0)) -
      (if (2 : Fin 3) ∈ S then 9 else 0) * (if (2 : Fin 3) ∈ S then 9 else 0) := by
  have hsum : ∑ i ∈ S, (dOptWitnessBlocks i)ᵀ * dOptWitnessBlocks i =
      (if (0 : Fin 3) ∈ S then (dOptWitnessBlocks 0)ᵀ * dOptWitnessBlocks 0 else 0) +
      (if (1 : Fin 3) ∈ S then (dOptWitnessBlocks 1)ᵀ * dOptWitnessBlocks 1 else 0) +
      (if (2 : Fin 3) ∈ S then (dOptWitnessBlocks 2)ᵀ * dOptWitnessBlocks 2 else 0) := by
    let g : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i ↦ if i ∈ S then (dOptWitnessBlocks i)ᵀ * dOptWitnessBlocks i else 0
    have hsplit : ∑ i : Fin 3, g i =
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ S), g i +
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), g i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ S) g).symm
    have h1 : Finset.univ.filter (fun i : Fin 3 ↦ i ∈ S) = S := by ext i; simp
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i ∉ S), g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [g, (Finset.mem_filter.mp hi).2]
    have h3 : ∑ i ∈ S, g i = ∑ i ∈ S, (dOptWitnessBlocks i)ᵀ * dOptWitnessBlocks i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [g, hi]
    rw [h1, h2, add_zero, h3] at hsplit
    rw [← hsplit, Fin.sum_univ_three]
  have hentry : ∀ a b : Fin 2,
      (dOptGram 1 dOptWitnessBlocks S) a b =
        (if a = b then (1 : ℝ) else 0) +
          (if (0 : Fin 3) ∈ S then if a = 0 ∧ b = 0 then 16 else 0 else 0) +
          (if (1 : Fin 3) ∈ S then if a = 1 ∧ b = 1 then 16 else 0 else 0) +
          (if (2 : Fin 3) ∈ S then 9 else 0) := by
    intro a b
    rw [dOptGram_def, hsum, dOptWitness_gram_block_zero, dOptWitness_gram_block_one,
      dOptWitness_gram_block_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ite_matrix_apply, Matrix.of_apply]
    ring
  rw [Matrix.det_fin_two, hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, and_self, false_and, and_false,
    ite_self, zero_add]
  ring

private lemma dOptWitness_obj_empty : dOptObjective 1 dOptWitnessBlocks ∅ = 0 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_zero : dOptObjective 1 dOptWitnessBlocks {0} = Real.log 17 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_one : dOptObjective 1 dOptWitnessBlocks {1} = Real.log 17 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_two : dOptObjective 1 dOptWitnessBlocks {2} = Real.log 19 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_zero_one :
    dOptObjective 1 dOptWitnessBlocks {0, 1} = Real.log 289 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_zero_two :
    dOptObjective 1 dOptWitnessBlocks {0, 2} = Real.log 179 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_one_two :
    dOptObjective 1 dOptWitnessBlocks {1, 2} = Real.log 179 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

private lemma dOptWitness_obj_univ :
    dOptObjective 1 dOptWitnessBlocks Finset.univ = Real.log 595 := by
  rw [dOptObjective_def, dOptWitness_det_eval]
  norm_num

/-- Strict monotonicity witness on `V = Fin 3`, `p = 2`, `eps = 1`: along the chain
`∅ ⊂ {0} ⊂ {0, 2} ⊂ Finset.univ`, `dOptObjective 1 dOptWitnessBlocks` attains strictly increasing
values `0 < log 17 < log 179 < log 595`. -/
theorem dOptWitness_strictMono :
    dOptObjective 1 dOptWitnessBlocks ∅ = 0 ∧
      dOptObjective 1 dOptWitnessBlocks {0} = Real.log 17 ∧
      dOptObjective 1 dOptWitnessBlocks {0, 2} = Real.log 179 ∧
      dOptObjective 1 dOptWitnessBlocks Finset.univ = Real.log 595 ∧
      dOptObjective 1 dOptWitnessBlocks ∅ < dOptObjective 1 dOptWitnessBlocks {0} ∧
      dOptObjective 1 dOptWitnessBlocks {0} < dOptObjective 1 dOptWitnessBlocks {0, 2} ∧
      dOptObjective 1 dOptWitnessBlocks {0, 2} <
        dOptObjective 1 dOptWitnessBlocks Finset.univ := by
  rw [dOptWitness_obj_empty, dOptWitness_obj_zero, dOptWitness_obj_zero_two,
    dOptWitness_obj_univ]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact Real.log_pos (by norm_num)
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  · exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Strict diminishing-returns witness on `V = Fin 3`, `p = 2`, `eps = 1`: adding segment `2` to
`{0}` gives a strictly smaller marginal gain than adding `2` to `∅`
(`log (179 / 17) < log 19`). -/
theorem dOptWitness_strict_diminishing_returns :
    marginalReturn (dOptObjective 1 dOptWitnessBlocks) 2 {0} <
      marginalReturn (dOptObjective 1 dOptWitnessBlocks) 2 ∅ := by
  rw [marginalReturn_def, marginalReturn_def,
    show insert (2 : Fin 3) ({0} : Finset (Fin 3)) = ({0, 2} : Finset (Fin 3)) by decide,
    show insert (2 : Fin 3) (∅ : Finset (Fin 3)) = ({2} : Finset (Fin 3)) by decide,
    dOptWitness_obj_zero_two, dOptWitness_obj_zero, dOptWitness_obj_two, dOptWitness_obj_empty,
    sub_zero, ← Real.log_div (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Greedy non-vacuity witness on `V = Fin 3`, `p = 2`, `eps = 1` with candidate pool
`D = Finset.univ` and budget `B = 2`: greedy selection chooses `{0, 2}` or `{1, 2}` with objective
`log 179`, which is strictly below the optimal `{0, 1}` value `log 289` while still satisfying the
`(1 - Real.exp (-1))` approximation guarantee. -/
theorem dOptWitness_greedy_approx :
    let D : Finset (Fin 3) := Finset.univ
    let S_G := greedyPoolSet (fun x S ↦ dOptObjective 1 dOptWitnessBlocks (insert x S)) D 2
    dOptObjective 1 dOptWitnessBlocks S_G = Real.log 179 ∧
      dOptObjective 1 dOptWitnessBlocks {0, 1} = Real.log 289 ∧
      dOptObjective 1 dOptWitnessBlocks S_G < dOptObjective 1 dOptWitnessBlocks {0, 1} ∧
      (1 - Real.exp (-1)) * dOptNormalizedObjective 1 dOptWitnessBlocks {0, 1} ≤
        dOptNormalizedObjective 1 dOptWitnessBlocks S_G := by
  intro D S_G
  let score : Fin 3 → Finset (Fin 3) → ℝ :=
    fun x S ↦ dOptObjective 1 dOptWitnessBlocks (insert x S)
  let seq := greedyPoolSeq score D
  have hseq1 : seq 1 = {2} := by
    obtain ⟨m₀, _, hm₀_eq, hm₀_max⟩ :=
      exists_mem_greedyPoolStep (score := score) (S := ∅) (D := D) Finset.univ_nonempty
    have hm₀_cases : m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 := by
      fin_cases m₀ <;> simp
    have hm₀ : m₀ = 2 := by
      rcases hm₀_cases with rfl | rfl | rfl
      · exfalso
        have h := hm₀_max 2 (Finset.mem_univ 2)
        dsimp [score] at h
        rw [dOptWitness_obj_two, dOptWitness_obj_zero] at h
        linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 17) (by norm_num : (17 : ℝ) < 19)]
      · exfalso
        have h := hm₀_max 2 (Finset.mem_univ 2)
        dsimp [score] at h
        rw [dOptWitness_obj_two, dOptWitness_obj_one] at h
        linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 17) (by norm_num : (17 : ℝ) < 19)]
      · rfl
    dsimp [seq]
    rw [greedyPoolSeq_succ, greedyPoolSeq_zero, hm₀_eq, hm₀,
      show insert (2 : Fin 3) (∅ : Finset (Fin 3)) = ({2} : Finset (Fin 3)) by decide]
  have hSG_val : dOptObjective 1 dOptWitnessBlocks S_G = Real.log 179 := by
    obtain ⟨m₁, _, hm₁_eq, hm₁_max⟩ :=
      exists_mem_greedyPoolStep (score := score) (S := seq 1) (D := D) Finset.univ_nonempty
    have hS_G_eq : S_G = insert m₁ {2} := by
      change greedyPoolSeq score D 2 = insert m₁ {2}
      rw [greedyPoolSeq_succ, hm₁_eq, hseq1]
    have hm₁_cases : m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 := by
      fin_cases m₁ <;> simp
    rcases hm₁_cases with rfl | rfl | rfl
    · rw [hS_G_eq,
        show insert (0 : Fin 3) ({2} : Finset (Fin 3)) = ({0, 2} : Finset (Fin 3)) by decide,
        dOptWitness_obj_zero_two]
    · rw [hS_G_eq,
        show insert (1 : Fin 3) ({2} : Finset (Fin 3)) = ({1, 2} : Finset (Fin 3)) by decide,
        dOptWitness_obj_one_two]
    · exfalso
      have h := hm₁_max 0 (Finset.mem_univ 0)
      dsimp [score] at h
      rw [hseq1,
        show insert (0 : Fin 3) ({2} : Finset (Fin 3)) = ({0, 2} : Finset (Fin 3)) by decide,
        show insert (2 : Fin 3) ({2} : Finset (Fin 3)) = ({2} : Finset (Fin 3)) by decide,
        dOptWitness_obj_zero_two, dOptWitness_obj_two] at h
      linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 19) (by norm_num : (19 : ℝ) < 179)]
  have happrox := greedy_dOptObjective_approx (eps := 1) zero_lt_one dOptWitnessBlocks D
    (B := 2) (by decide) (T := {0, 1}) (Finset.subset_univ _) (by decide)
  refine ⟨hSG_val, dOptWitness_obj_zero_one, ?_, ?_⟩
  · rw [hSG_val, dOptWitness_obj_zero_one]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · simpa only [dOptNormalizedObjective_def] using happrox

end Witness

end Papers.arxiv_2605_09545
