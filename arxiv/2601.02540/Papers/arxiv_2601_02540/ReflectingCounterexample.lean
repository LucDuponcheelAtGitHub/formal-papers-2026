module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02540.ReflectingConservation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interior-Interpolating Multidimensional SBP Counterexample for Reflecting SATs

Genuine-carrier witness accompanying Section 4.2 of `arXiv:2601.02540v2`
(`Hyp_SGN_2D__arXiv.tex:782-879`, Theorem 4.3) under standard Lean
axioms:

1. **First-order 2D interior-interpolating multidimensional SBP operator on $[-1, 1]^2$**:
   rational 3-node interior grid `xInt1D = (-3/4, 0, 3/4)` with positive quadrature weights
   `wInt1D = (16/27, 22/27, 16/27)`, derivative matrix `dInt1D`, and dense boundary extrapolation
   matrix `rInt1D`, lifted to $[-1, 1]^2$ with boundary surface measure `sqBoundaryMeasure` and
   outward normal field `sqOuterNormal` (`isMultidimSBPOperator_interior2D`).
2. **Failure of mass and energy conservation without diagonal lifted boundary matrices**:
   at a smooth wet-bed state $\boldsymbol{h} > 0$ with $g = 981/100$ and $\lambda = 500$
   satisfying `SatisfiesReflectingSGNAt`, both the discrete water mass rate
   $\mathbf{1}^T M \boldsymbol{h}_t = -56/27$ and the discrete energy rate
   $\mathbf{1}^T M \boldsymbol{E}_t = -3052/75$ are nonzero
   (`not_conservation_reflecting_of_interiorInterp`).

## Main declarations

- `Papers.arxiv_2601_02540.xInt1D`, `Papers.arxiv_2601_02540.wInt1D`,
  `Papers.arxiv_2601_02540.mInt1D`, `Papers.arxiv_2601_02540.dInt1D`,
  `Papers.arxiv_2601_02540.rInt1D`
- `Papers.arxiv_2601_02540.sqDomain`, `Papers.arxiv_2601_02540.sqBoundaryMeasure`,
  `Papers.arxiv_2601_02540.sqOuterNormal`, `Papers.arxiv_2601_02540.xInt2D`,
  `Papers.arxiv_2601_02540.xbInt2D`, `Papers.arxiv_2601_02540.nbInt2D`,
  `Papers.arxiv_2601_02540.rInt2D`
- `Papers.arxiv_2601_02540.isMultidimSBPOperator_interior2D`,
  `Papers.arxiv_2601_02540.not_conservation_reflecting_of_interiorInterp`

## Source correspondence

- `Hyp_SGN_2D__arXiv.tex:428-471` (Definition 2.3):
  `isMultidimSBPOperator_interior2D`.
- `Hyp_SGN_2D__arXiv.tex:782-879` (Theorem 4.3):
  `not_conservation_reflecting_of_interiorInterp`.

This module documents that the identity $\mathbf{1}^T R^T B N_j R (\boldsymbol{h}\boldsymbol{u}_j) =
\boldsymbol{h}^T (R^T B N_j R) \boldsymbol{u}_j$ invoked in
Theorem 4.3 requires diagonal lifted boundary matrices
$R^T B N_x R, R^T B N_y R$ (which hold unconditionally for all 2D Kronecker SBP operators in
`conservation_reflecting_tensor`), rather than diagonal $M$ and $B$ alone. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix MeasureTheory
open scoped Kronecker
open NumericalAnalysis.SummationByParts (boundaryMatrix)

private lemma isDiag_mulVec_apply {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} (hE : E.IsDiag) (x : ι → ℝ) (i : ι) :
    (E *ᵥ x) i = E i i * x i := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hE hj.symm, zero_mul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]

private lemma transpose_kronecker_eq {α β γ δ : Type*}
    (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-! ### 1D and 2D Interior-Interpolating SBP Operator Components -/

/-- Three-node 1D interior grid $(-3/4, 0, 3/4)$ on $[-1, 1]$. -/
noncomputable def xInt1D : Fin 3 → ℝ := ![-3 / 4, 0, 3 / 4]

/-- Positive 1D quadrature weights $(16/27, 22/27, 16/27)$ on `xInt1D`. -/
noncomputable def wInt1D : Fin 3 → ℝ := ![16 / 27, 22 / 27, 16 / 27]

/-- Diagonal 1D mass matrix $\mathrm{diag}(16/27, 22/27, 16/27)$ on `xInt1D`. -/
noncomputable def mInt1D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal wInt1D

/-- First-order accurate 1D derivative matrix on the interior grid `xInt1D`. -/
noncomputable def dInt1D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2, 8 / 3, -2 / 3], ![-2 / 3, 0, 2 / 3], ![2 / 3, -8 / 3, 2]]

/-- Dense 1D boundary extrapolation matrix mapping interior values at `xInt1D` to $\{-1, 1\}$. -/
noncomputable def rInt1D : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![14 / 9, -7 / 9, 2 / 9], ![2 / 9, -7 / 9, 14 / 9]]

/-- Reference square domain $\Omega = [-1, 1]^2 \subseteq \mathbb{R}^2$. -/
def sqDomain : Set (Fin 2 → ℝ) :=
  {q : Fin 2 → ℝ | q 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ q 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Parameterization $t \mapsto (-1, t)$ of the left edge of $[-1, 1]^2$. -/
def sqEdgeLeft (t : ℝ) : Fin 2 → ℝ := ![-1, t]

/-- Parameterization $t \mapsto (1, t)$ of the right edge of $[-1, 1]^2$. -/
def sqEdgeRight (t : ℝ) : Fin 2 → ℝ := ![1, t]

/-- Parameterization $t \mapsto (t, -1)$ of the bottom edge of $[-1, 1]^2$. -/
def sqEdgeBottom (t : ℝ) : Fin 2 → ℝ := ![t, -1]

/-- Parameterization $t \mapsto (t, 1)$ of the top edge of $[-1, 1]^2$. -/
def sqEdgeTop (t : ℝ) : Fin 2 → ℝ := ![t, 1]

/-- One-dimensional Lebesgue measure restricted to the open interval $(-1, 1)$. -/
noncomputable def openEdgeMeasure1D : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)

/-- One-dimensional arc-length boundary measure on $\partial([-1, 1]^2)$ obtained by pushing
`openEdgeMeasure1D` forward along the four open edges of $[-1, 1]^2$. -/
noncomputable def sqBoundaryMeasure : Measure (Fin 2 → ℝ) :=
  Measure.map sqEdgeLeft openEdgeMeasure1D + Measure.map sqEdgeRight openEdgeMeasure1D +
    Measure.map sqEdgeBottom openEdgeMeasure1D + Measure.map sqEdgeTop openEdgeMeasure1D

/-- Outward unit normal vector field on the four open edges of $\partial([-1, 1]^2)$. -/
noncomputable def sqOuterNormal (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if q 0 = -1 then ![-1, 0] else if q 0 = 1 then ![1, 0]
  else if q 1 = -1 then ![0, -1] else ![0, 1]

/-- Two-dimensional $3 \times 3$ interior volume node coordinates on $[-1, 1]^2$. -/
noncomputable def xInt2D (k : Fin 3 × Fin 3) : Fin 2 → ℝ := ![xInt1D k.1, xInt1D k.2]

/-- Two-dimensional boundary quadrature node coordinates on the four edges of
$\partial([-1, 1]^2)$. -/
noncomputable def xbInt2D : (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → Fin 2 → ℝ
  | Sum.inl (s, ky) => ![if s = 0 then -1 else 1, xInt1D ky]
  | Sum.inr (kx, s) => ![xInt1D kx, if s = 0 then -1 else 1]

/-- Discrete outward unit normal vectors at the boundary quadrature nodes `xbInt2D`. -/
def nbInt2D : (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → Fin 2 → ℝ
  | Sum.inl (s, _) => ![if s = 0 then -1 else 1, 0]
  | Sum.inr (_, s) => ![0, if s = 0 then -1 else 1]

/-- Stacked 2D boundary extrapolation matrix built from `rInt1D ⊗ₖ I_3` and `I_3 ⊗ₖ rInt1D`. -/
noncomputable def rInt2D :
    Matrix ((Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) (Fin 3 × Fin 3) ℝ :=
  Matrix.of (Sum.elim (fun i ↦ (rInt1D ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) i)
    (fun i ↦ ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ rInt1D) i))

/-! ### Verification of `IsMultidimSBPOperator` and Non-Conservation Witness -/

private lemma mem_frontier_sqDomain_of_coord_eq {q : Fin 2 → ℝ} (hq : q ∈ sqDomain)
    (hb : (q 0 = -1 ∨ q 0 = 1) ∨ (q 1 = -1 ∨ q 1 = 1)) : q ∈ frontier sqDomain := by
  refine ⟨subset_closure hq, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hshift : ∀ (j : Fin 2) (δ : ℝ), |δ| < ε → Function.update q j (q j + δ) ∈ sqDomain := by
    intro j δ hδ; apply hball; rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k
    by_cases hk : k = j
    · subst hk; simpa [Real.dist_eq] using hδ
    · simp [hk, hε]
  rcases hb with (h0 | h0) | (h1 | h1)
  · have hm := (hshift 0 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1
    simp only [Function.update_self, h0] at hm; linarith [hm.1]
  · have hm := (hshift 0 (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).1
    simp only [Function.update_self, h0] at hm; linarith [hm.2]
  · have hm := (hshift 1 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).2
    simp only [Function.update_self, h1] at hm; linarith [hm.1]
  · have hm := (hshift 1 (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2
    simp only [Function.update_self, h1] at hm; linarith [hm.2]

private lemma mvPoly_deg_le_one_eq (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ 1) :
    ∃ c0 c1 c2 : ℝ,
      (∀ q : Fin 2 → ℝ, MvPolynomial.eval q P = c0 + c1 * q 0 + c2 * q 1) ∧
      (∀ q : Fin 2 → ℝ, MvPolynomial.eval q (MvPolynomial.pderiv 0 P) = c1) ∧
      (∀ q : Fin 2 → ℝ, MvPolynomial.eval q (MvPolynomial.pderiv 1 P) = c2) := by
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (P.coeff 0) +
    MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (P.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1
  have hPQ : P = Q := by
    ext m
    have hQ : Q.coeff m = (if 0 = m then P.coeff 0 else 0) +
        (if Finsupp.single 0 1 = m then P.coeff (Finsupp.single 0 1) else 0) +
        (if Finsupp.single 1 1 = m then P.coeff (Finsupp.single 1 1) else 0) := by
      simp [Q, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X]
    rw [hQ]
    by_cases hgt : 1 < m 0 + m 1
    · have h0 : (0 : Fin 2 →₀ ℕ) ≠ m := fun h ↦ by rw [← h] at hgt; simp at hgt
      have h1 : Finsupp.single (0 : Fin 2) 1 ≠ m := fun h ↦ by rw [← h] at hgt; simp at hgt
      have h2 : Finsupp.single (1 : Fin 2) 1 ≠ m := fun h ↦ by rw [← h] at hgt; simp at hgt
      have hPm : P.coeff m = 0 := by
        by_contra hne
        have hdeg := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hP
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg; omega
      simp [h0, h1, h2, hPm]
    · have hm01 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      rcases hm01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain rfl : m = 0 := by ext j; fin_cases j <;> simp [ha, hb]
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      · obtain rfl : m = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [ha, hb]
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      · obtain rfl : m = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [ha, hb]
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
  refine ⟨P.coeff 0, P.coeff (Finsupp.single 0 1), P.coeff (Finsupp.single 1 1),
    fun q ↦ by conv_lhs => rw [hPQ]; simp [Q],
    fun q ↦ by
      conv_lhs => rw [hPQ]
      simp [Q, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)],
    fun q ↦ by
      conv_lhs => rw [hPQ]
      simp [Q, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]⟩

private lemma integral_openEdgeMeasure1D_linear (a b : ℝ) :
    ∫ t, (a + b * t) ∂openEdgeMeasure1D = 2 * a := by
  change ∫ t in Set.Ioo (-1 : ℝ) 1, (a + b * t) = 2 * a
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ a * t + (b / 2) * t ^ 2) (a + b * x) x := fun x _ ↦
    (((hasDerivAt_id' x).const_mul a).fun_add
      (((hasDerivAt_id' x).pow 2).const_mul (b / 2))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  ring

/-- The 2D interior-interpolating operator tuple `(dInt1D ⊗ₖ I_3, I_3 ⊗ₖ dInt1D, mInt1D ⊗ₖ mInt1D,
rInt2D, tensorBoundaryMass mInt1D mInt1D)` on $[-1, 1]^2$ is a valid first-order multidimensional
SBP operator with diagonal volume mass matrix and diagonal boundary mass matrix. -/
theorem isMultidimSBPOperator_interior2D :
    IsMultidimSBPOperator sqDomain sqBoundaryMeasure sqOuterNormal 1 xInt2D xbInt2D nbInt2D
      ![dInt1D ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ), (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ dInt1D]
      (mInt1D ⊗ₖ mInt1D) rInt2D (tensorBoundaryMass mInt1D mInt1D)
      ![tensorNormalX 3 3, tensorNormalY 3 3] := by
  have hm_symm : mInt1D.IsSymm := Matrix.isSymm_diagonal wInt1D
  have hm_pos : mInt1D.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [wInt1D]
  have hsbp1D : mInt1D * dInt1D + dInt1Dᵀ * mInt1D = rInt1Dᵀ * boundaryMatrix * rInt1D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mInt1D, wInt1D, dInt1D, rInt1D, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.diagonal_apply]
  have hcontL : Continuous sqEdgeLeft :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩
  have hcontR : Continuous sqEdgeRight :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩
  have hcontB : Continuous sqEdgeBottom :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩
  have hcontT : Continuous sqEdgeTop :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩
  have hmeas_nout : ∀ j : Fin 2, Measurable (fun q : Fin 2 → ℝ ↦ sqOuterNormal q j) := fun j ↦ by
    have heq : (fun q : Fin 2 → ℝ ↦ sqOuterNormal q j) = fun q ↦
        if q 0 = -1 then (![-1, 0] : Fin 2 → ℝ) j else if q 0 = 1 then (![1, 0] : Fin 2 → ℝ) j
        else if q 1 = -1 then (![0, -1] : Fin 2 → ℝ) j else (![0, 1] : Fin 2 → ℝ) j := by
      ext q; simp only [sqOuterNormal]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const (Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
          measurable_const measurable_const))
  obtain ⟨hlifted_x, hlifted_y⟩ := tensor_lifted_boundary_general rInt1D rInt1D mInt1D mInt1D
  rw [isMultidimSBPOperator_iff]
  refine ⟨?_, ?_, ?_, ?_, hm_symm.kronecker hm_symm, hm_pos.kronecker hm_pos, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨kx, ky⟩; fin_cases kx <;> fin_cases ky <;> norm_num [sqDomain, xInt2D, xInt1D]
  · rintro (⟨s, ky⟩ | ⟨kx, s⟩) <;> fin_cases s
    · exact mem_frontier_sqDomain_of_coord_eq
        (by fin_cases ky <;> norm_num [sqDomain, xbInt2D, xInt1D]) (Or.inl (Or.inl rfl))
    · exact mem_frontier_sqDomain_of_coord_eq
        (by fin_cases ky <;> norm_num [sqDomain, xbInt2D, xInt1D]) (Or.inl (Or.inr rfl))
    · exact mem_frontier_sqDomain_of_coord_eq
        (by fin_cases kx <;> norm_num [sqDomain, xbInt2D, xInt1D]) (Or.inr (Or.inl rfl))
    · exact mem_frontier_sqDomain_of_coord_eq
        (by fin_cases kx <;> norm_num [sqDomain, xbInt2D, xInt1D]) (Or.inr (Or.inr rfl))
  · have hmset : MeasurableSet (frontier sqDomain)ᶜ := isClosed_frontier.measurableSet.compl
    have hedge0 : ∀ (e : ℝ → Fin 2 → ℝ), Continuous e →
        (∀ t ∈ Set.Ioo (-1 : ℝ) 1, e t ∈ frontier sqDomain) →
        (Measure.map e openEdgeMeasure1D) (frontier sqDomain)ᶜ = 0 := fun e he hmem ↦ by
      rw [Measure.map_apply he.measurable hmset, openEdgeMeasure1D,
        Measure.restrict_apply (he.measurable hmset),
        show e ⁻¹' (frontier sqDomain)ᶜ ∩ Set.Ioo (-1 : ℝ) 1 = ∅ by
          ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_and]; exact fun hne ht ↦ hne (hmem t ht),
        measure_empty]
    simp only [sqBoundaryMeasure, FunLike.coe_add, Pi.add_apply]
    rw [hedge0 sqEdgeLeft hcontL (fun t ht ↦ mem_frontier_sqDomain_of_coord_eq
        ⟨by norm_num [sqEdgeLeft], ⟨ht.1.le, ht.2.le⟩⟩ (Or.inl (Or.inl rfl))),
      hedge0 sqEdgeRight hcontR (fun t ht ↦ mem_frontier_sqDomain_of_coord_eq
        ⟨by norm_num [sqEdgeRight], ⟨ht.1.le, ht.2.le⟩⟩ (Or.inl (Or.inr rfl))),
      hedge0 sqEdgeBottom hcontB (fun t ht ↦ mem_frontier_sqDomain_of_coord_eq
        ⟨⟨ht.1.le, ht.2.le⟩, by norm_num [sqEdgeBottom]⟩ (Or.inr (Or.inl rfl))),
      hedge0 sqEdgeTop hcontT (fun t ht ↦ mem_frontier_sqDomain_of_coord_eq
        ⟨⟨ht.1.le, ht.2.le⟩, by norm_num [sqEdgeTop]⟩ (Or.inr (Or.inr rfl)))]; simp
  · intro j φ hφ
    obtain ⟨c0, c1, c2, heval, hp0, hp1⟩ := mvPoly_deg_le_one_eq φ hφ
    ext ⟨kx, ky⟩
    fin_cases j
    · fin_cases kx <;> fin_cases ky <;>
        simp [heval, hp0, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          Matrix.one_apply, xInt2D, xInt1D, dInt1D] <;> norm_num <;> ring
    · fin_cases kx <;> fin_cases ky <;>
        simp [heval, hp1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          Matrix.one_apply, xInt2D, xInt1D, dInt1D] <;> norm_num <;> ring
  · rw [tensorBoundaryMass_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]
    simp [hm_symm.eq, transpose_kronecker_eq]
  · have hdiagB : tensorBoundaryMass mInt1D mInt1D =
        Matrix.diagonal (Sum.elim (fun p : Fin 2 × Fin 3 ↦ wInt1D p.2)
          (fun p : Fin 3 × Fin 2 ↦ wInt1D p.1)) := by
      ext (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩) <;>
        simp [tensorBoundaryMass_def, mInt1D, Matrix.diagonal_apply, Matrix.one_apply,
          Prod.ext_iff] <;> split_ifs <;> tauto
    rw [hdiagB, Matrix.posDef_diagonal_iff]
    rintro (⟨_, ky⟩ | ⟨kx, _⟩)
    · fin_cases ky <;> norm_num [wInt1D]
    · fin_cases kx <;> norm_num [wInt1D]
  · rintro (⟨s, _⟩ | ⟨_, s⟩) <;> fin_cases s <;> norm_num [nbInt2D, Fin.sum_univ_two]
  · exact Filter.Eventually.of_forall fun q ↦ by
      simp only [sqOuterNormal]; split_ifs <;> norm_num [Fin.sum_univ_two]
  · intro j; fin_cases j
    · ext (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩)
      · fin_cases s1 <;> fin_cases s2 <;>
          simp [tensorNormalX_def, nbInt2D, Matrix.diagonal_apply, Matrix.one_apply, Prod.ext_iff]
      · simp [tensorNormalX_def]
      · simp [tensorNormalX_def]
      · simp [tensorNormalX_def, nbInt2D, Matrix.diagonal_apply]
    · ext (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩)
      · simp [tensorNormalY_def, nbInt2D, Matrix.diagonal_apply]
      · simp [tensorNormalY_def]
      · simp [tensorNormalY_def]
      · fin_cases s1 <;> fin_cases s2 <;>
          simp [tensorNormalY_def, nbInt2D, Matrix.diagonal_apply, Matrix.one_apply,
            Prod.ext_iff]; split_ifs <;> norm_num
  · intro j φ ψ hdeg
    by_cases hφ0 : φ = 0
    · subst hφ0; simp
    by_cases hψ0 : ψ = 0
    · subst hψ0; simp [Matrix.mulVec, dotProduct]
    have hsum_deg : φ.totalDegree + ψ.totalDegree ≤ 1 := by
      rwa [← MvPolynomial.totalDegree_mul_of_isDomain hφ0 hψ0]
    obtain ⟨a0, a1, a2, ha, _, _⟩ := mvPoly_deg_le_one_eq φ (by omega)
    obtain ⟨b0, b1, b2, hb, _, _⟩ := mvPoly_deg_le_one_eq ψ (by omega)
    obtain ⟨c0, c1, c2, hc, _, _⟩ := mvPoly_deg_le_one_eq (φ * ψ) hdeg
    have hmul_eq : ∀ q : Fin 2 → ℝ,
        MvPolynomial.eval q φ * MvPolynomial.eval q ψ = c0 + c1 * q 0 + c2 * q 1 :=
      fun q ↦ by rw [← MvPolynomial.eval_mul, hc q]
    have hc1 : a0 * b1 + a1 * b0 = c1 := by
      have hq1 := hmul_eq ![1, 0]; have hq2 := hmul_eq ![-1, 0]; have hq3 := hmul_eq ![2, 0]
      simp only [ha, hb, Matrix.cons_val_zero, Matrix.cons_val_one] at hq1 hq2 hq3; linarith
    have hc2 : a0 * b2 + a2 * b0 = c2 := by
      have hq1 := hmul_eq ![0, 1]; have hq2 := hmul_eq ![0, -1]; have hq3 := hmul_eq ![0, 2]
      simp only [ha, hb, Matrix.cons_val_zero, Matrix.cons_val_one] at hq1 hq2 hq3; linarith
    let gfn : Fin 2 → (Fin 2 → ℝ) → ℝ :=
      fun idx q ↦ MvPolynomial.eval q φ * MvPolynomial.eval q ψ * sqOuterNormal q idx
    have hg_sm : ∀ idx : Fin 2, StronglyMeasurable (gfn idx) := fun idx ↦ by
      rw [show gfn idx = fun q ↦ (c0 + c1 * q 0 + c2 * q 1) * sqOuterNormal q idx by
        ext q; simp [gfn, hmul_eq q]]
      exact ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
        (continuous_const.mul (continuous_apply 1))).measurable.mul
          (hmeas_nout idx) |>.stronglyMeasurable
    have hedge_int : ∀ (idx : Fin 2) (e : ℝ → Fin 2 → ℝ) (A B : ℝ), Continuous e →
        (∀ t ∈ Set.Ioo (-1 : ℝ) 1, gfn idx (e t) = A + B * t) →
        Integrable (gfn idx) (Measure.map e openEdgeMeasure1D) ∧
          ∫ q, gfn idx q ∂Measure.map e openEdgeMeasure1D = 2 * A := fun idx e A B he hae ↦ by
      have hlin_int : Integrable (fun t ↦ A + B * t) openEdgeMeasure1D :=
        (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hae_eq : (fun t ↦ A + B * t) =ᵐ[openEdgeMeasure1D] fun t ↦ gfn idx (e t) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hae t ht).symm
      refine ⟨(integrable_map_measure (hg_sm idx).aestronglyMeasurable he.aemeasurable).mpr
        (hlin_int.congr hae_eq), ?_⟩
      rw [integral_map_of_stronglyMeasurable he.measurable (hg_sm idx),
        ← integral_congr_ae hae_eq, integral_openEdgeMeasure1D_linear]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain ⟨hiL, hvL⟩ := hedge_int 0 sqEdgeLeft (-(c0 - c1)) (-c2) hcontL fun t _ ↦ by
        simp only [gfn, hmul_eq, sqEdgeLeft, sqOuterNormal, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte]; ring
      obtain ⟨hiR, hvR⟩ := hedge_int 0 sqEdgeRight (c0 + c1) c2 hcontR fun t _ ↦ by
        have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp only [gfn, hmul_eq, sqEdgeRight, sqOuterNormal, Matrix.cons_val_zero,
          Matrix.cons_val_one, hne, ↓reduceIte]; ring
      obtain ⟨hiB, hvB⟩ := hedge_int 0 sqEdgeBottom 0 0 hcontB fun t ht ↦ by
        simp [gfn, hmul_eq, sqEdgeBottom, sqOuterNormal, ht.1.ne', ht.2.ne]
      obtain ⟨hiT, hvT⟩ := hedge_int 0 sqEdgeTop 0 0 hcontT fun t ht ↦ by
        have h3 : (1 : ℝ) ≠ -1 := by norm_num
        simp [gfn, hmul_eq, sqEdgeTop, sqOuterNormal, ht.1.ne', ht.2.ne, h3]
      have hrhs : ∫ q, gfn 0 q ∂sqBoundaryMeasure = 4 * c1 := by
        simp only [sqBoundaryMeasure]
        rw [integral_add_measure ((hiL.add_measure hiR).add_measure hiB) hiT,
          integral_add_measure (hiL.add_measure hiR) hiB,
          integral_add_measure hiL hiR, hvL, hvR, hvB, hvT]; ring
      change _ = ∫ q, gfn 0 q ∂sqBoundaryMeasure
      rw [hrhs, Matrix.cons_val_zero]; dsimp only [rInt2D]; rw [hlifted_x]
      simp only [ha, hb, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
        xInt2D, xInt1D, rInt1D, mInt1D, wInt1D, Matrix.diagonal_apply]
      norm_num; linarith
    · obtain ⟨hiL, hvL⟩ := hedge_int 1 sqEdgeLeft 0 0 hcontL fun t _ ↦ by
        simp [gfn, hmul_eq, sqEdgeLeft, sqOuterNormal]
      obtain ⟨hiR, hvR⟩ := hedge_int 1 sqEdgeRight 0 0 hcontR fun t _ ↦ by
        have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp [gfn, hmul_eq, sqEdgeRight, sqOuterNormal, hne]
      obtain ⟨hiB, hvB⟩ := hedge_int 1 sqEdgeBottom (-(c0 - c2)) (-c1) hcontB fun t ht ↦ by
        simp only [gfn, hmul_eq, sqEdgeBottom, sqOuterNormal, Matrix.cons_val_zero,
          Matrix.cons_val_one, ht.1.ne', ht.2.ne, ↓reduceIte]; ring
      obtain ⟨hiT, hvT⟩ := hedge_int 1 sqEdgeTop (c0 + c2) c1 hcontT fun t ht ↦ by
        have h3 : (1 : ℝ) ≠ -1 := by norm_num
        simp only [gfn, hmul_eq, sqEdgeTop, sqOuterNormal, Matrix.cons_val_zero,
          Matrix.cons_val_one, ht.1.ne', ht.2.ne, h3, ↓reduceIte]; ring
      have hrhs : ∫ q, gfn 1 q ∂sqBoundaryMeasure = 4 * c2 := by
        simp only [sqBoundaryMeasure]
        rw [integral_add_measure ((hiL.add_measure hiR).add_measure hiB) hiT,
          integral_add_measure (hiL.add_measure hiR) hiB,
          integral_add_measure hiL hiR, hvL, hvR, hvB, hvT]; ring
      change _ = ∫ q, gfn 1 q ∂sqBoundaryMeasure
      rw [hrhs, Matrix.cons_val_one, Matrix.cons_val_zero]; dsimp only [rInt2D]; rw [hlifted_y]
      simp only [ha, hb, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
        xInt2D, xInt1D, rInt1D, mInt1D, wInt1D, Matrix.diagonal_apply]
      norm_num; linarith
  · intro j; fin_cases j
    · exact (kronecker_sbp_first dInt1D mInt1D mInt1D).trans (by rw [hsbp1D, ← hlifted_x]; rfl)
    · exact (kronecker_sbp_second mInt1D dInt1D mInt1D).trans (by rw [hsbp1D, ← hlifted_y]; rfl)

/-- Genuine-carrier counterexample showing that diagonal lifted boundary matrices cannot be
omitted in `conservation_reflecting`: there exists a first-order 2D multidimensional SBP operator
on $[-1, 1]^2$ with diagonal $M$ and diagonal $B$, together with a wet-bed state
$\boldsymbol{h} > 0$ at $g = 981 / 100$ and $\lambda = 500$ satisfying `SatisfiesReflectingSGNAt`,
for which both the discrete mass rate and discrete energy rate are nonzero. -/
theorem not_conservation_reflecting_of_interiorInterp :
    ∃ (Ω : Set (Fin 2 → ℝ)) (σ : Measure (Fin 2 → ℝ)) (nOut : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (X : Fin 3 × Fin 3 → Fin 2 → ℝ)
      (XB nb : (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → Fin 2 → ℝ)
      (Dx Dy M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
      (R : Matrix ((Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) (Fin 3 × Fin 3) ℝ)
      (B Nx Ny :
        Matrix ((Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) ((Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) ℝ)
      (b h u v w η ht ut vt wt ηt : Fin 3 × Fin 3 → ℝ),
      IsMultidimSBPOperator Ω σ nOut 1 X XB nb ![Dx, Dy] M R B ![Nx, Ny] ∧
      M.IsDiag ∧ B.IsDiag ∧ (∀ k, 0 < h k) ∧
      SatisfiesReflectingSGNAt (981 / 100) 500 Dx Dy M R B Nx Ny b
        h u v w η ht ut vt wt ηt ∧
      (1 : Fin 3 × Fin 3 → ℝ) ⬝ᵥ (M *ᵥ ht) ≠ 0 ∧
      (1 : Fin 3 × Fin 3 → ℝ) ⬝ᵥ (M *ᵥ (dEdh (981 / 100) 500 b h u v w η * ht +
        dEdu h u * ut + dEdv h v * vt + dEdw h w * wt + dEdeta 500 h η * ηt)) ≠ 0 := by
  let Dx := dInt1D ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Dy := (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ dInt1D
  let M := mInt1D ⊗ₖ mInt1D
  let B := tensorBoundaryMass mInt1D mInt1D
  let Nx := tensorNormalX 3 3; let Ny := tensorNormalY 3 3
  let h : Fin 3 × Fin 3 → ℝ := fun k ↦ (![1, 2, 1] : Fin 3 → ℝ) k.1
  let u : Fin 3 × Fin 3 → ℝ := fun k ↦ (![1, 0, 0] : Fin 3 → ℝ) k.1
  let v : Fin 3 × Fin 3 → ℝ := 0; let w : Fin 3 × Fin 3 → ℝ := 0
  let b : Fin 3 × Fin 3 → ℝ := 0; let η : Fin 3 × Fin 3 → ℝ := h
  let ht : Fin 3 × Fin 3 → ℝ := -reflectingContSplit Dx Dy M rInt2D B Nx Ny h u v
  let ut : Fin 3 × Fin 3 → ℝ :=
    fun k ↦ -momentumSplitX (981 / 100) 500 Dx Dy b h u v η k / h k
  let ηt : Fin 3 × Fin 3 → ℝ := -etaTransportSplit Dx Dy b u v η
  have hh_pos : ∀ k, 0 < h k := by rintro ⟨kx, _⟩; fin_cases kx <;> norm_num [h]
  have hM_diag : M.IsDiag :=
    (Matrix.isDiag_diagonal wInt1D).kronecker (Matrix.isDiag_diagonal wInt1D)
  have hB_diag : B.IsDiag := by
    rintro (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩) hne <;>
      simp [B, tensorBoundaryMass_def, mInt1D, Matrix.diagonal_apply, Matrix.one_apply,
        Prod.ext_iff] at hne ⊢ <;> tauto
  have hM_pos : M.PosDef := isMultidimSBPOperator_interior2D.posDef_M
  have hlifted_x : rInt2Dᵀ * B * Nx * rInt2D =
      (rInt1Dᵀ * boundaryMatrix * rInt1D) ⊗ₖ mInt1D :=
    (tensor_lifted_boundary_general rInt1D rInt1D mInt1D mInt1D).1
  have hsol : SatisfiesReflectingSGNAt (981 / 100) 500 Dx Dy M rInt2D B Nx Ny b
      h u v w η ht ut 0 0 ηt := by
    rw [satisfiesReflectingSGNAt_iff]
    refine ⟨neg_add_cancel _, ?_, ?_, ?_, neg_add_cancel _⟩
    · ext k; have := (hh_pos k).ne'
      simp only [ut, Pi.add_apply, Pi.mul_apply, Pi.zero_apply]; field_simp; ring
    · ext ⟨kx, ky⟩; fin_cases kx <;> fin_cases ky <;>
        simp [v, b, η, h, u, momentumSplitY_def, Dy, Dx, dInt1D,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          Matrix.one_apply] <;> norm_num
    · ext k; simp [w, η, div_self (hh_pos k).ne']
  refine ⟨sqDomain, sqBoundaryMeasure, sqOuterNormal, xInt2D, xbInt2D, nbInt2D,
    Dx, Dy, M, rInt2D, B, Nx, Ny, b, h, u, v, w, η, ht, ut, 0, 0, ηt,
    isMultidimSBPOperator_interior2D, hM_diag, hB_diag, hh_pos, hsol, ?_, ?_⟩
  · have hm_val : (1 : Fin 3 × Fin 3 → ℝ) ⬝ᵥ (M *ᵥ ht) = -56 / 27 := by
      have hsaty0 : reflectingSAT M rInt2D B Ny (h * v) = 0 := by
        rw [show h * v = 0 by ext; simp [v], reflectingSAT_def, Matrix.mulVec_zero]
      rw [show ht = -reflectingContSplit Dx Dy M rInt2D B Nx Ny h u v from rfl,
        Matrix.mulVec_neg, dotProduct_neg, reflectingContSplit_def, hsaty0, sub_zero,
        Matrix.mulVec_sub, dotProduct_sub, mulVec_reflectingSAT hM_pos, hlifted_x]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.diagonal_apply, periodicContSplit_apply,
        Pi.one_apply, Pi.mul_apply, M, Dx, Dy, mInt1D, wInt1D, dInt1D, rInt1D, h, u, v]
      norm_num
    rw [hm_val]; norm_num
  · have he_neg : -((1 : Fin 3 × Fin 3 → ℝ) ⬝ᵥ
        (M *ᵥ (dEdh (981 / 100) 500 b h u v w η * ht +
          dEdu h u * ut + dEdv h v * 0 + dEdw h w * 0 + dEdeta 500 h η * ηt))) =
        3052 / 75 := by
      rw [reflecting_energy_rate_decomp hsol]
      have hsq : η ^ 2 / h = h := by
        ext k; have := (hh_pos k).ne'; simp only [η, Pi.div_apply, Pi.pow_apply]; field_simp
      have hnhs0 : reflectingNHSPart 500 Dx Dy M rInt2D B Nx Ny b h u v w η = 0 := by
        rw [reflectingNHSPart_def]
        suffices hvec :
            (fun i ↦ (1 / 6 : ℝ) * (w i) ^ 2 + (500 / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
              reflectingContSplit Dx Dy M rInt2D B Nx Ny h u v +
            u * nonHydrostaticMomSplit 500 Dx b h η +
            v * nonHydrostaticMomSplit 500 Dy b h η +
            (fun i ↦ (1 / 3 : ℝ) * w i) *
              (verticalMomSplit Dx Dy h u v w - fun i ↦ 500 * (1 - η i / h i)) +
            dEdeta 500 h η * (etaTransportSplit Dx Dy b u v η - w) = 0 by
          rw [hvec, Matrix.mulVec_zero, dotProduct_zero]
        ext k
        have hk : h k ≠ 0 := (hh_pos k).ne'
        have hk2 : (h k) ^ 2 ≠ 0 := pow_ne_zero 2 hk
        have hdb : (Dx *ᵥ b) k = 0 := by simp [b]
        simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, nonHydrostaticMomSplit_apply,
          dEdeta_apply, hsq, hdb, w, v, η, div_self hk, div_self hk2]; ring
      rw [hnhs0, add_zero, reflectingSWPart_def]
      have hsaty0 : reflectingSAT M rInt2D B Ny (h * v) = 0 := by
        rw [show h * v = 0 by ext; simp [v], reflectingSAT_def, Matrix.mulVec_zero]
      have hsatx := mulVec_reflectingSAT hM_pos rInt2D B Nx (h * u)
      rw [hlifted_x] at hsatx
      have hsatx_k : ∀ k, M k k * reflectingSAT M rInt2D B Nx (h * u) k =
          (((rInt1Dᵀ * boundaryMatrix * rInt1D) ⊗ₖ mInt1D) *ᵥ (h * u)) k := fun k ↦ by
        simpa only [isDiag_mulVec_apply hM_diag] using congr_fun hsatx k
      simp only [dotProduct, isDiag_mulVec_apply hM_diag, reflectingContSplit_def, hsaty0,
        sub_zero, Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, one_mul]
      have hsum_eq : (∑ k : Fin 3 × Fin 3,
          M k k * (((1 / 2 : ℝ) * (u k) ^ 2 + (1 / 2 : ℝ) * (v k) ^ 2 +
              (981 / 100 : ℝ) * h k + (981 / 100 : ℝ) * b k) *
            (periodicContSplit Dx Dy h u v k - reflectingSAT M rInt2D B Nx (h * u) k) +
            u k * shallowWaterMomSplit (981 / 100) Dx Dy b h u v k +
            v k * shallowWaterMomSplit (981 / 100) Dy Dx b h v u k)) =
          ∑ k : Fin 3 × Fin 3, (M k k * (((1 / 2 : ℝ) * (u k) ^ 2 + (981 / 100 : ℝ) * h k) *
              periodicContSplit Dx Dy h u v k +
            u k * shallowWaterMomSplit (981 / 100) Dx Dy 0 h u 0 k) -
          ((1 / 2 : ℝ) * (u k) ^ 2 + (981 / 100 : ℝ) * h k) *
            (((rInt1Dᵀ * boundaryMatrix * rInt1D) ⊗ₖ mInt1D) *ᵥ (h * u)) k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [v, b, Pi.zero_apply]
        calc _ = ((1 / 2 : ℝ) * (u k) ^ 2 + (981 / 100 : ℝ) * h k) *
              (M k k * periodicContSplit Dx Dy h u 0 k -
                M k k * reflectingSAT M rInt2D B Nx (h * u) k) +
              M k k * (u k * shallowWaterMomSplit (981 / 100) Dx Dy 0 h u 0 k) := by ring
          _ = _ := by rw [hsatx_k k]; ring
      rw [hsum_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        periodicContSplit_apply, shallowWaterMomSplit_apply,
        Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Pi.mul_apply, Pi.add_apply, Pi.pow_apply, M, Dx, Dy, mInt1D, wInt1D, dInt1D, rInt1D, h, u]
      norm_num
    intro he0; rw [he0, neg_zero] at he_neg; norm_num at he_neg

end Papers.arxiv_2601_02540
