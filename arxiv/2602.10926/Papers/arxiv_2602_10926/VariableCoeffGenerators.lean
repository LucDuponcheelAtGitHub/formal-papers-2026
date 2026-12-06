module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_10926.ConstCoeffLevyKhintchine
public import Papers.arxiv_2602_10926.PositivityProperties
public import Papers.arxiv_2602_10926.ResolventGenerators

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Variable-Coefficient Generators of Positivity-Preserving Semigroups

Formalization of Chapter 10, Section 10.2 (*Generators of $\mathbb{R}^n$-Positivity Preserving
Semi-Groups*) and the Chapter 10 Problem (lines 5444–5743 of
`2026-02-10_MomenteOperators.tex`) of Philipp J. di Dio,
*Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from analysis to
algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».zeroConstCoeffs`,
  `Papers.«arxiv-2602.10926».zeroConstDegPreserving`: removing the degree-zero coefficient from a
  differential series and extracting the scalar shift $a_0 \cdot \mathrm{id}$.
* `Papers.«arxiv-2602.10926».smul_one_add_mem_fdSet`,
  `Papers.«arxiv-2602.10926».fdExp_smul_one_add`,
  `Papers.«arxiv-2602.10926».smul_one_add_mem_kPosGeneratorSet_iff`: constant-shift invariance
  $a_0 \cdot \mathrm{id} + B \in \mathfrak{d}_{\mathrm{Pos}(K)} \iff B \in
  \mathfrak{d}_{\mathrm{Pos}(K)}$.
* `Papers.«arxiv-2602.10926».frozenCoeffOp_mem_posGeneratorSet_iff`: equivalence between
  $A_y \in \mathfrak{d}_+$ and `HasConstCoeffLevyKhintchineRepr` of
  $(a_\alpha(y))_{\alpha \ne 0}$.
* `Papers.«arxiv-2602.10926».kPosGeneratorSet_diffOpOfCoeffs_of_frozenCoeffOp`: frozen-coefficient
  sufficiency for closed $K \subseteq \mathbb{R}^n$ (Theorem 134).
* `Papers.«arxiv-2602.10926».posGeneratorSet_diffOpOfCoeffs_iff`,
  `Papers.«arxiv-2602.10926».mainPosGeneratorsGeneral`: complete Lévy–Khintchine characterization
  of degree-preserving generators in $\mathfrak{d}_+$ (Theorem 135).
* `Papers.«arxiv-2602.10926».smul_eulerDeriv1_mem_kPosGeneratorSet_Ici`,
  `Papers.«arxiv-2602.10926».neg_pderiv_notMem_kPosGeneratorSet_Ici`,
  `Papers.«arxiv-2602.10926».frozenCoeffOp_smul_eulerDeriv1_notMem_kPosGeneratorSet_Ici`:
  scaling generator $a x\partial_x$ on $[0, \infty)$ showing frozen-coefficient failure for
  $a < 0$ (Remark 136).
* `Papers.«arxiv-2602.10926».neg_eulerDeriv1_mem_kPosGeneratorSet_Icc`,
  `Papers.«arxiv-2602.10926».neg_pderiv_notMem_kPosGeneratorSet_Icc`,
  `Papers.«arxiv-2602.10926».chapter10_problem_counterexample`: Chapter 10 Problem
  counterexample on $K = [-1, 1]$ with $A = -x\partial_x$.

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 10, §10.2 & Problems, lines 5444–5743):
  - Theorem 134 (lines 5462–5555): `kPosGeneratorSet_diffOpOfCoeffs_of_frozenCoeffOp`,
    `kPosGeneratorSet_diffOpOfCoeffs_div_factorial_of_frozenCoeffOp`.
  - Theorem 135 (lines 5561–5687): `posGeneratorSet_diffOpOfCoeffs_iff`,
    `mainPosGeneratorsGeneral`.
  - Remark 136 (lines 5690–5728): `smul_eulerDeriv1_mem_kPosGeneratorSet_Ici`,
    `neg_pderiv_notMem_kPosGeneratorSet_Ici`,
    `frozenCoeffOp_smul_eulerDeriv1_notMem_kPosGeneratorSet_Ici`.
  - Chapter 10 Problem (lines 5736–5742): `neg_eulerDeriv1_mem_kPosGeneratorSet_Icc`,
    `neg_pderiv_notMem_kPosGeneratorSet_Icc`, `chapter10_problem_counterexample`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Filter Function MeasureTheory MvPolynomial Set Topology
open scoped ENNReal Matrix

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
private abbrev PolyEnd (n : ℕ) := Module.End ℝ (MvPolynomial (Fin n) ℝ)
private abbrev FinCLM (m : ℕ) := (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)

/-! ### 1. Constant-Shift Invariance and Frozen-Coefficient Lévy–Khintchine Bridge -/

section ConstantShiftAndBridge

variable {n : ℕ}

private lemma mvPolynomial_eq_C_of_totalDegree_le_zero {f : Poly n} (hf : f.totalDegree ≤ 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext α; by_cases h0 : α = 0
  · subst h0; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm h0))]
    by_contra hne
    have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hf
    have hpos : 0 < multiDeg α := Nat.pos_of_ne_zero (mt (multiDeg_eq_zero_iff α).mp h0)
    change multiDeg α ≤ 0 at hle; omega

/-- Replacing the zero-th coefficient family entry `q 0` with `0`. -/
@[nolint defsWithUnderscore]
def zeroConstCoeffs (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℝ :=
  if α = 0 then 0 else q α

/-- Definitional formula for `zeroConstCoeffs`. -/
theorem zeroConstCoeffs_def (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    zeroConstCoeffs q α = if α = 0 then 0 else q α := by rfl

/-- Evaluation formula for `zeroConstCoeffs`. -/
@[simp, grind =]
theorem zeroConstCoeffs_apply (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    zeroConstCoeffs q α = if α = 0 then 0 else q α := by rfl

/-- Zeroing the constant-term differential coefficient of a `DegPreservingDiffSeries`. -/
@[nolint defsWithUnderscore]
def zeroConstDegPreserving (p : DegPreservingDiffSeries n ℝ) : DegPreservingDiffSeries n ℝ where
  coeffs := zeroConstCoeffs p.coeffs
  totalDegree_le α := by by_cases h0 : α = 0 <;> simp [h0, p.totalDegree_le α]

/-- Definitional formula for `zeroConstDegPreserving`. -/
theorem zeroConstDegPreserving_def (p : DegPreservingDiffSeries n ℝ) (α : Fin n →₀ ℕ) :
    (zeroConstDegPreserving p).coeffs α = zeroConstCoeffs p.coeffs α := by rfl

/-- Coefficient evaluation for `zeroConstDegPreserving`. -/
@[simp, grind =]
theorem zeroConstDegPreserving_coeffs (p : DegPreservingDiffSeries n ℝ) :
    (zeroConstDegPreserving p).coeffs = zeroConstCoeffs p.coeffs := by rfl

private lemma diffOpOfCoeffs_split_zero (q : (Fin n →₀ ℕ) → Poly n) :
    diffOpOfCoeffs q = (LinearMap.mulLeft ℝ (q 0)) + diffOpOfCoeffs (zeroConstCoeffs q) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply, diffOpOfCoeffs_apply, diffOpOfCoeffs_apply]
  have h0 : (0 : Fin n →₀ ℕ) ∈ multiIndexLe n f.totalDegree := mem_multiIndexLe.mpr (by simp)
  conv_lhs => rw [← Finset.add_sum_erase _ _ h0]
  conv_rhs => rhs; rw [← Finset.add_sum_erase _ _ h0]
  simp only [iterPDeriv_zero, LinearMap.id_apply, zeroConstCoeffs_apply, ↓reduceIte, zero_mul,
    zero_add]
  congr 1; exact Finset.sum_congr rfl fun α hα ↦ by simp [(Finset.mem_erase.mp hα).1]

/-- For a degree-preserving differential series `p`, `p.coeffs 0` is a scalar constant `a₀` and
`diffOpOfCoeffs p.coeffs = a₀ • 1 + diffOpOfCoeffs (zeroConstDegPreserving p).coeffs`. -/
theorem diffOpOfCoeffs_degPreserving_eq_smul_one_add (p : DegPreservingDiffSeries n ℝ) :
    diffOpOfCoeffs p.coeffs =
      ((p.coeffs 0).coeff 0) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) +
        diffOpOfCoeffs (zeroConstDegPreserving p).coeffs := by
  rw [diffOpOfCoeffs_split_zero p.coeffs]; congr 1; refine LinearMap.ext fun f ↦ ?_
  have hc : p.coeffs 0 = MvPolynomial.C ((p.coeffs 0).coeff 0) :=
    mvPolynomial_eq_C_of_totalDegree_le_zero (by simpa using p.totalDegree_le 0)
  conv_lhs => rw [LinearMap.mulLeft_apply, hc, ← MvPolynomial.smul_eq_C_mul]
  rfl

/-- Splitting `frozenCoeffOp q y` into its scalar constant term `(q 0).eval y • 1` plus the
zero-constant-term frozen operator `frozenCoeffOp (zeroConstCoeffs q) y`. -/
theorem frozenCoeffOp_eq_smul_one_add (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) : frozenCoeffOp q y =
      (MvPolynomial.eval y (q 0)) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) +
        frozenCoeffOp (zeroConstCoeffs q) y := by
  rw [frozenCoeffOp_def, diffOpOfCoeffs_split_zero]; congr 1
  · refine LinearMap.ext fun f ↦ ?_
    rw [LinearMap.mulLeft_apply, ← MvPolynomial.smul_eq_C_mul]; rfl
  · rw [frozenCoeffOp_def]; congr 1; funext α; by_cases h0 : α = 0 <;> simp [h0]

/-- Specialization of `frozenCoeffOp_eq_smul_one_add` for a `DegPreservingDiffSeries`: the scalar
shift `(p.coeffs 0).coeff 0` is independent of `y`. -/
theorem frozenCoeffOp_degPreserving_eq_smul_one_add (p : DegPreservingDiffSeries n ℝ)
    (y : Fin n → ℝ) : frozenCoeffOp p.coeffs y =
      ((p.coeffs 0).coeff 0) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) +
        frozenCoeffOp (zeroConstDegPreserving p).coeffs y := by
  have hc : p.coeffs 0 = MvPolynomial.C ((p.coeffs 0).coeff 0) :=
    mvPolynomial_eq_C_of_totalDegree_le_zero (by simpa using p.totalDegree_le 0)
  rw [frozenCoeffOp_eq_smul_one_add, zeroConstDegPreserving_coeffs]
  conv_lhs => arg 1; arg 1; rw [hc, MvPolynomial.eval_C]

private lemma isEvolutionSolution_exp_smul_fdExp (a₀ : ℝ) {B : PolyEnd n} (hB : B ∈ fdSet n)
    (f₀ : Poly n) : IsEvolutionSolution (a₀ • (1 : PolyEnd n) + B) f₀
      (fun t ↦ Real.exp (t * a₀) • fdExp B hB t f₀) := by
  rw [isEvolutionSolution_def]
  have hfun : ∀ α, (fun r ↦ (Real.exp (r * a₀) • fdExp B hB r f₀).coeff α) =
      fun r ↦ Real.exp (r * a₀) * (fdExp B hB r f₀).coeff α :=
    fun α ↦ funext fun r ↦ by simp [smul_eq_mul]
  refine ⟨by simp, fun α s _ ↦ ?_, fun α s ↦ ?_⟩
  · rw [hfun α]
    have h1 : AnalyticAt ℝ (fun r : ℝ ↦ NormedSpace.exp (r * a₀)) s :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) (s * a₀)).comp
        (f := fun r : ℝ ↦ r * a₀) ((analyticAt_id (𝕜 := ℝ) (z := s)).mul analyticAt_const)
    have hexp : AnalyticAt ℝ (fun r : ℝ ↦ Real.exp (r * a₀)) s := by
      simpa only [Real.exp_eq_exp_ℝ] using h1
    exact hexp.mul (analyticOnNhd_coeff_fdExp hB f₀ α s trivial)
  · rw [hfun α]
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r * a₀)) (Real.exp (s * a₀) * a₀) s := by
      simpa using ((hasDerivAt_id s).mul_const a₀).exp
    refine (hd1.mul (hasDerivAt_coeff_fdExp hB f₀ α s)).congr_deriv ?_
    rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul]
    conv_rhs => rw [← MvPolynomial.lcoeff_apply (R := ℝ), map_add, map_smul, map_smul, map_smul]
    simp only [MvPolynomial.lcoeff_apply, smul_eq_mul]; ring

/-- Adding a scalar multiple of the identity preserves membership in `fdSet n`. -/
theorem smul_one_add_mem_fdSet (a₀ : ℝ) {B : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hB : B ∈ fdSet n) : a₀ • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) + B ∈ fdSet n := by
  rw [mem_fdSet_iff, hasWellDefinedSemigroup_def]
  exact ⟨fun t ↦ Real.exp (t * a₀) • fdExp B hB t, isEvolutionSolution_exp_smul_fdExp a₀ hB⟩

/-- Equivalence for membership in `fdSet n` under adding a scalar multiple of the identity. -/
theorem smul_one_add_mem_fdSet_iff (a₀ : ℝ) {B : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    a₀ • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) + B ∈ fdSet n ↔ B ∈ fdSet n := by
  refine ⟨fun h ↦ ?_, smul_one_add_mem_fdSet a₀⟩
  have hB : B = (-a₀) • (1 : PolyEnd n) + (a₀ • (1 : PolyEnd n) + B) := by
    rw [← add_assoc, ← add_smul, neg_add_cancel, zero_smul, zero_add]
  exact hB ▸ smul_one_add_mem_fdSet (-a₀) h

/-- Semigroup exponential identity $e^{t(a_0 \cdot \mathrm{id} + B)} = e^{t a_0} e^{t B}$ for
$B \in \mathfrak{d}$. -/
theorem fdExp_smul_one_add (a₀ : ℝ) {B : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hB : B ∈ fdSet n) (t : ℝ) :
    fdExp (a₀ • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) + B)
        (smul_one_add_mem_fdSet a₀ hB) t = Real.exp (t * a₀) • fdExp B hB t :=
  LinearMap.ext fun f₀ ↦ (eq_fdExp_of_isEvolutionSolution (smul_one_add_mem_fdSet a₀ hB)
    (isEvolutionSolution_exp_smul_fdExp a₀ hB f₀) t).symm

/-- Adding $a_0 \cdot \mathrm{id}$ preserves membership in `kPosGeneratorSet K` for every
$K \subseteq \mathbb{R}^n$ and every $a_0 \in \mathbb{R}$. -/
theorem smul_one_add_mem_kPosGeneratorSet_iff (K : Set (Fin n → ℝ)) (a₀ : ℝ)
    {B : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    a₀ • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) + B ∈ kPosGeneratorSet K ↔
      B ∈ kPosGeneratorSet K := by
  simp only [mem_kPosGeneratorSet_iff, smul_one_add_mem_fdSet_iff]
  refine ⟨fun ⟨hB, hpres⟩ ↦ ⟨hB, fun t ht ↦ ?_⟩, fun ⟨hB, hpres⟩ ↦ ⟨hB, fun t ht ↦ ?_⟩⟩
  · have hsmul := (hpres t ht).smul (Real.exp_pos (-(t * a₀))).le
    rwa [fdExp_smul_one_add a₀ hB t, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul] at hsmul
  · rw [fdExp_smul_one_add a₀ hB t]; exact (hpres t ht).smul (Real.exp_pos (t * a₀)).le

/-- Adding $a_0 \cdot \mathrm{id}$ preserves membership in `posGeneratorSet n` for every
$a_0 \in \mathbb{R}$. -/
theorem smul_one_add_mem_posGeneratorSet_iff (a₀ : ℝ)
    {B : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    a₀ • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) + B ∈ posGeneratorSet n ↔
      B ∈ posGeneratorSet n := by
  rw [← kPosGeneratorSet_univ]; exact smul_one_add_mem_kPosGeneratorSet_iff Set.univ a₀

/-- Identification of a zero-constant-term frozen operator `frozenCoeffOp q y` with
`constCoeffToPolyOp n (constCoeffGenOfSeq a ha0).1`. -/
theorem frozenCoeffOp_eq_constCoeffToPolyOp_constCoeffGenOfSeq
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} (hq0 : q 0 = 0) (y : Fin n → ℝ) :
    frozenCoeffOp q y = constCoeffToPolyOp n (constCoeffGenOfSeq
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) (by simp [hq0])).1 := by
  refine LinearMap.ext fun p ↦ ?_
  rw [frozenCoeffOp_def, constCoeffToPolyOp_apply]; congr 2; funext α
  rw [constCoeffGenOfSeq_apply,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]

/-- Equivalence between `frozenCoeffOp q y ∈ posGeneratorSet n` (when `q 0 = 0`) and the
Lévy–Khintchine representation `HasConstCoeffLevyKhintchineRepr`. -/
theorem frozenCoeffOp_zeroConst_mem_posGeneratorSet_iff
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} (hq0 : q 0 = 0) (y : Fin n → ℝ) :
    frozenCoeffOp q y ∈ posGeneratorSet n ↔ HasConstCoeffLevyKhintchineRepr
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  let a : (Fin n →₀ ℕ) → ℝ := fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)
  have ha0 : a 0 = 0 := by simp [a, hq0]
  let A : constCoeffLieAlg n := constCoeffGenOfSeq a ha0
  have hOp : frozenCoeffOp q y = constCoeffToPolyOp n A.1 :=
    frozenCoeffOp_eq_constCoeffToPolyOp_constCoeffGenOfSeq hq0 y
  have hiff_cone : frozenCoeffOp q y ∈ posGeneratorSet n ↔ A ∈ constCoeffPosGenCone n := by
    rw [mem_posGeneratorSet_iff, mem_constCoeffPosGenCone_iff]
    refine ⟨fun ⟨_, hpres⟩ t ht ↦ ?_, fun hcone ↦ ⟨hOp ▸ constCoeffToPolyOp_mem_fdSet A.1,
      fun t ht ↦ ?_⟩⟩
    · rw [mem_constCoeffPosGroup_iff, ← fdExp_constCoeffToPolyOp A t]
      simpa only [hOp] using hpres t ht
    · have hmem := mem_constCoeffPosGroup_iff.mp (hcone t ht)
      rw [← fdExp_constCoeffToPolyOp A t] at hmem; simpa only [hOp] using hmem
  exact hiff_cone.trans (constCoeffGenOfSeq_mem_posGenCone_iff a ha0)

/-- Equivalence between `frozenCoeffOp q y ∈ posGeneratorSet n` and the Lévy–Khintchine
representation `HasConstCoeffLevyKhintchineRepr` of the zeroed rescaled sequence at `y`. -/
theorem frozenCoeffOp_mem_posGeneratorSet_iff
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    frozenCoeffOp q y ∈ posGeneratorSet n ↔ HasConstCoeffLevyKhintchineRepr
      (fun α ↦ if α = 0 then 0 else (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  rw [frozenCoeffOp_eq_smul_one_add q y, smul_one_add_mem_posGeneratorSet_iff,
    frozenCoeffOp_zeroConst_mem_posGeneratorSet_iff (q := zeroConstCoeffs q) (by simp) y]
  have hseq : (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (zeroConstCoeffs q α)) =
      fun α ↦ if α = 0 then 0 else (multiFactorial α : ℝ) * MvPolynomial.eval y (q α) :=
    funext fun α ↦ by by_cases h0 : α = 0 <;> simp [h0]
  rw [hseq]

end ConstantShiftAndBridge

/-! ### 2. Finite-Dimensional Euler Limit and Canonical Subspace Extraction -/

section FiniteDimEulerAndCanon

variable {n : ℕ}

private def endConjEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) : Module.End ℝ E ≃ₐ[ℝ] Module.End ℝ F where
  toFun L := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  invFun M := e.symm.toLinearMap.comp (M.comp e.toLinearMap)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp [mul_apply_eq_comp]
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

private def endToFinCLM (W : Type*) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    Module.End ℝ W ≃ₐ[ℝ] FinCLM (Module.finrank ℝ W) :=
  (endConjEquiv (Module.finBasis ℝ W).equivFun).trans
    (Module.End.toContinuousLinearMap (Fin (Module.finrank ℝ W) → ℝ))

private lemma pow_mem_of_invariant (T : PolyEnd n) (W : Submodule ℝ (Poly n))
    (hW : ∀ p ∈ W, T p ∈ W) (k : ℕ) : ∀ p ∈ W, (T ^ k) p ∈ W := fun p hp ↦ by
  induction k generalizing p with
  | zero => simpa using hp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ (ih p hp)

private lemma restrict_pow_eq (T : PolyEnd n) (W : Submodule ℝ (Poly n)) (hW : ∀ p ∈ W, T p ∈ W)
    (k : ℕ) (hWk : ∀ p ∈ W, (T ^ k) p ∈ W) : (T ^ k).restrict hWk = (T.restrict hW) ^ k := by
  induction k with
  | zero => exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  | succ k ih =>
    refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
    change (T ^ (k + 1)) p = (((T.restrict hW) ^ (k + 1)) ⟨p, hp⟩).1
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change T ((T ^ k) p) = T ((((T.restrict hW) ^ k) ⟨p, hp⟩).1)
    rw [← ih (pow_mem_of_invariant T W hW k)]; rfl

private lemma exp_endToFinCLM_eq_fdExp {d : ℕ} {T : PolyEnd n} (hT_fd : T ∈ fdSet n)
    (hT_inv : ∀ f ∈ mvPolyDegreeLE n d, T f ∈ mvPolyDegreeLE n d) (t : ℝ) :
    let _ : FiniteDimensional ℝ (mvPolyDegreeLE n d) := finiteDimensional_mvPolyDegreeLE n d
    let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ (mvPolyDegreeLE n d))) :=
      TauCeti.normedAlgebraRatOfReal
    NormedSpace.exp (t • endToFinCLM (mvPolyDegreeLE n d) (T.restrict hT_inv)) =
      endToFinCLM (mvPolyDegreeLE n d)
        ((fdExp T hT_fd t).restrict (fun _ hf ↦ fdExp_mem_of_invariant hT_fd hT_inv t hf)) := by
  let V := mvPolyDegreeLE n d
  have _ : FiniteDimensional ℝ V := finiteDimensional_mvPolyDegreeLE n d
  let eb := (Module.finBasis ℝ V).equivFun; let e := endToFinCLM V
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ V)) := TauCeti.normedAlgebraRatOfReal
  have hinv : ∀ f ∈ V, fdExp T hT_fd t f ∈ V :=
    fun _ hf ↦ fdExp_mem_of_invariant hT_fd hT_inv t hf
  refine ContinuousLinearMap.ext fun v ↦ eb.symm.injective (Subtype.ext ?_)
  have hfd := fdExp_restrict_eq_normedSpace_exp hT_fd V hT_inv eb t (eb.symm v).2
  simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply] at hfd
  have h1 : ((eb.symm (NormedSpace.exp (t • e (T.restrict hT_inv)) v) : V) : Poly n) =
      fdExp T hT_fd t (eb.symm v).1 := by
    rw [show e (T.restrict hT_inv) = (eb.toLinearMap.comp
      ((T.restrict hT_inv).comp eb.symm.toLinearMap)).toContinuousLinearMap from rfl, ← hfd]
  have h2 : ((eb.symm (e ((fdExp T hT_fd t).restrict hinv) v) : V) : Poly n) =
      fdExp T hT_fd t (eb.symm v).1 := by
    rw [show e ((fdExp T hT_fd t).restrict hinv) v =
      eb (((fdExp T hT_fd t).restrict hinv) (eb.symm v)) from rfl, eb.symm_apply_apply]; rfl
  exact h1.trans h2.symm

private lemma tendsto_one_add_pow_of_tendsto_nsmul {m : ℕ} {u : ℕ → FinCLM m} {M : FinCLM m}
    (hu : Tendsto (fun k : ℕ ↦ (k : ℝ) • u k) atTop (𝓝 M)) :
    let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
    Tendsto (fun k : ℕ ↦ (1 + u k) ^ k) atTop (𝓝 (NormedSpace.exp M)) := by
  let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
  have hinv0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let B : ℝ := ‖M‖ + 1
  have hbound : ∀ᶠ k : ℕ in atTop, ‖(k : ℝ) • u k‖ ≤ B := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds M one_pos)] with k hk
    have hle := norm_add_le M ((k : ℝ) • u k - M); rw [add_sub_cancel] at hle
    rw [dist_eq_norm] at hk; linarith
  have hu_le : ∀ᶠ k : ℕ in atTop, ‖u k‖ ≤ B * (k : ℝ)⁻¹ := by
    filter_upwards [hbound, eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    rw [show ‖u k‖ = ‖(k : ℝ) • u k‖ * (k : ℝ)⁻¹ by
      rw [norm_smul, Real.norm_of_nonneg hk_pos.le, mul_right_comm, mul_inv_cancel₀ hk_pos.ne',
        one_mul]]
    exact mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hk_pos.le)
  have hu0 : Tendsto u atTop (𝓝 0) :=
    squeeze_zero_norm' hu_le (by simpa using (tendsto_const_nhds (x := B)).mul hinv0)
  obtain ⟨C, hC⟩ := (NormedSpace.isBigO_log_one_add_sub_quadratic ℝ (FinCLM m)).bound
  let C' : ℝ := max C 0
  have hdiff0 : Tendsto (fun k : ℕ ↦ (k : ℝ) • (NormedSpace.log (1 + u k) - u k))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_const_nhds.mul (hinv0.pow 2)).add (tendsto_const_nhds.mul hinv0) :
        Tendsto (fun k : ℕ ↦ C' * B ^ 3 * ((k : ℝ)⁻¹) ^ 2 + 2⁻¹ * B ^ 2 * (k : ℝ)⁻¹)
          atTop (𝓝 0))
    filter_upwards [hu0.eventually hC, hu_le, eventually_ge_atTop 1] with k hk hbu hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hk
    have htri : ‖NormedSpace.log (1 + u k) - u k‖ ≤ C' * ‖u k‖ ^ 3 + 2⁻¹ * ‖u k‖ ^ 2 := by
      rw [show NormedSpace.log (1 + u k) - u k =
          (NormedSpace.log (1 + u k) - (u k - (2⁻¹ : ℝ) • u k ^ 2)) - (2⁻¹ : ℝ) • u k ^ 2 by abel]
      refine (norm_sub_le _ _).trans (add_le_add (hk.trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) 3))) ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' (u k) (by omega)) (by norm_num)
    rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
    have hC' : 0 ≤ C' := le_max_right C 0
    have hpow3 := pow_le_pow_left₀ (norm_nonneg _) hbu 3
    have hpow2 := pow_le_pow_left₀ (norm_nonneg _) hbu 2
    calc (k : ℝ) * ‖NormedSpace.log (1 + u k) - u k‖
        ≤ (k : ℝ) * (C' * ‖u k‖ ^ 3 + 2⁻¹ * ‖u k‖ ^ 2) := mul_le_mul_of_nonneg_left htri hk_pos.le
      _ ≤ (k : ℝ) * (C' * (B * (k : ℝ)⁻¹) ^ 3 + 2⁻¹ * (B * (k : ℝ)⁻¹) ^ 2) := by gcongr
      _ = C' * B ^ 3 * ((k : ℝ)⁻¹) ^ 2 + 2⁻¹ * B ^ 2 * (k : ℝ)⁻¹ := by field_simp [hk_pos.ne']
  have hlog_tend : Tendsto (fun k : ℕ ↦ k • NormedSpace.log (1 + u k)) atTop (𝓝 M) := by
    rw [show (fun k : ℕ ↦ k • NormedSpace.log (1 + u k)) =
        fun k : ℕ ↦ (k : ℝ) • (NormedSpace.log (1 + u k) - u k) + (k : ℝ) • u k from
      funext fun k ↦ by
        rw [← Nat.cast_smul_eq_nsmul ℝ k (NormedSpace.log (1 + u k)), smul_sub, sub_add_cancel]]
    simpa using hdiff0.add hu
  refine (((NormedSpace.exp_analytic (𝕂 := ℝ) M).continuousAt.tendsto).comp hlog_tend).congr' ?_
  filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk
  dsimp only [Function.comp_apply]
  rw [NormedSpace.exp_nsmul, NormedSpace.exp_log_of_mem_ball
    (by simpa [Metric.mem_ball, dist_eq_norm] using hk)]

private noncomputable def canonOnSub (d : ℕ) (L : Module.End ℝ (mvPolyDegreeLE n d))
    (γ : Fin n →₀ ℕ) : Poly n :=
  if hγ : multiDeg γ ≤ d then
    ((multiFactorial γ : ℝ)⁻¹) • ((L ⟨monomial γ 1, mem_mvPolyDegreeLE_iff.mpr
        ((totalDegree_monomial_le γ 1).trans hγ)⟩).1 -
      (Finset.Iio γ).attach.sum fun δ ↦ canonOnSub d L δ.1 * iterPDeriv δ.1 (monomial γ 1))
  else 0
termination_by multiDeg γ
decreasing_by exact multiDeg_lt_of_lt (Finset.mem_Iio.mp δ.2)

private lemma canonOnSub_eq (d : ℕ) (L : Module.End ℝ (mvPolyDegreeLE n d))
    {γ : Fin n →₀ ℕ} (hγ : multiDeg γ ≤ d) : canonOnSub d L γ = ((multiFactorial γ : ℝ)⁻¹) •
      ((L ⟨monomial γ 1, mem_mvPolyDegreeLE_iff.mpr
          ((totalDegree_monomial_le γ 1).trans hγ)⟩).1 -
        ∑ δ ∈ Finset.Iio γ, canonOnSub d L δ * iterPDeriv δ (monomial γ 1)) := by
  conv_lhs => rw [canonOnSub]; simp only [hγ, ↓reduceDIte]
  congr 2
  exact Finset.sum_attach (Finset.Iio γ) (fun δ ↦ canonOnSub d L δ * iterPDeriv δ (monomial γ 1))

private lemma canonOnSub_eq_zero_of_lt {d : ℕ} (L : Module.End ℝ (mvPolyDegreeLE n d))
    {γ : Fin n →₀ ℕ} (hγ : ¬ multiDeg γ ≤ d) : canonOnSub d L γ = 0 := by
  conv_lhs => rw [canonOnSub]; simp [hγ]

private lemma canonOnSub_add (d : ℕ) (L₁ L₂ : Module.End ℝ (mvPolyDegreeLE n d))
    (γ : Fin n →₀ ℕ) : canonOnSub d (L₁ + L₂) γ = canonOnSub d L₁ γ + canonOnSub d L₂ γ := by
  suffices h : ∀ k : ℕ, ∀ β : Fin n →₀ ℕ, multiDeg β = k →
      canonOnSub d (L₁ + L₂) β = canonOnSub d L₁ β + canonOnSub d L₂ β from h _ γ rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hβ; by_cases hβd : multiDeg β ≤ d
    · rw [canonOnSub_eq d _ hβd, canonOnSub_eq d _ hβd, canonOnSub_eq d _ hβd]
      have hsum : (∑ δ ∈ Finset.Iio β, canonOnSub d (L₁ + L₂) δ * iterPDeriv δ (monomial β 1)) =
          (∑ δ ∈ Finset.Iio β, canonOnSub d L₁ δ * iterPDeriv δ (monomial β 1)) +
            ∑ δ ∈ Finset.Iio β, canonOnSub d L₂ δ * iterPDeriv δ (monomial β 1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun δ hδ ↦ by
          rw [ih (multiDeg δ) (hβ ▸ multiDeg_lt_of_lt (Finset.mem_Iio.mp hδ)) δ rfl, add_mul]
      rw [hsum, LinearMap.add_apply, Submodule.coe_add, ← smul_add]; congr 1; abel
    · simp [canonOnSub_eq_zero_of_lt _ hβd]

private lemma canonOnSub_smul (d : ℕ) (c : ℝ) (L : Module.End ℝ (mvPolyDegreeLE n d))
    (γ : Fin n →₀ ℕ) : canonOnSub d (c • L) γ = c • canonOnSub d L γ := by
  suffices h : ∀ k : ℕ, ∀ β : Fin n →₀ ℕ, multiDeg β = k →
      canonOnSub d (c • L) β = c • canonOnSub d L β from h _ γ rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hβ; by_cases hβd : multiDeg β ≤ d
    · rw [canonOnSub_eq d _ hβd, canonOnSub_eq d _ hβd]
      have hsum : (∑ δ ∈ Finset.Iio β, canonOnSub d (c • L) δ * iterPDeriv δ (monomial β 1)) =
          c • ∑ δ ∈ Finset.Iio β, canonOnSub d L δ * iterPDeriv δ (monomial β 1) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun δ hδ ↦ by
          rw [ih (multiDeg δ) (hβ ▸ multiDeg_lt_of_lt (Finset.mem_Iio.mp hδ)) δ rfl,
            smul_mul_assoc]
      rw [hsum, LinearMap.smul_apply, Submodule.coe_smul_of_tower, ← smul_sub, smul_smul,
        mul_comm, ← smul_smul]
    · simp [canonOnSub_eq_zero_of_lt _ hβd]

private noncomputable def canonOnSubLinear (d : ℕ) (γ : Fin n →₀ ℕ) :
    Module.End ℝ (mvPolyDegreeLE n d) →ₗ[ℝ] Poly n where
  toFun L := canonOnSub d L γ
  map_add' L₁ L₂ := canonOnSub_add d L₁ L₂ γ
  map_smul' c L := canonOnSub_smul d c L γ

private lemma canonOnSub_restrict_eq_canonicalCoeffs {d : ℕ} {T : PolyEnd n}
    (hT : ∀ p ∈ mvPolyDegreeLE n d, T p ∈ mvPolyDegreeLE n d)
    {γ : Fin n →₀ ℕ} (hγ : multiDeg γ ≤ d) :
    canonOnSub d (T.restrict hT) γ = canonicalCoeffs T γ := by
  suffices h : ∀ k : ℕ, ∀ β : Fin n →₀ ℕ, multiDeg β = k → multiDeg β ≤ d →
      canonOnSub d (T.restrict hT) β = canonicalCoeffs T β from h _ γ rfl hγ
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hβ hβd; rw [canonOnSub_eq d _ hβd, canonicalCoeffs_eq]
    have hsum :
        (∑ δ ∈ Finset.Iio β, canonOnSub d (T.restrict hT) δ * iterPDeriv δ (monomial β 1)) =
          ∑ δ ∈ Finset.Iio β, canonicalCoeffs T δ * iterPDeriv δ (monomial β 1) :=
      Finset.sum_congr rfl fun δ hδ ↦ by
        have hlt := multiDeg_lt_of_lt (Finset.mem_Iio.mp hδ)
        rw [ih (multiDeg δ) (hβ ▸ hlt) δ rfl (hlt.le.trans hβd)]
    rw [hsum]; rfl

end FiniteDimEulerAndCanon

/-! ### 3. Frozen-Coefficient Sufficiency for Closed $K$ (Theorem 134) -/

section PropGenK

variable {n : ℕ}

private lemma isKPositivityPreserver_pow {K : Set (Fin n → ℝ)} {T : PolyEnd n}
    (hT : IsKPositivityPreserver K T) (k : ℕ) : IsKPositivityPreserver K (T ^ k) := by
  induction k with
  | zero => exact isKPositivityPreserver_id K
  | succ k ih =>
    intro f hf x hx; rw [pow_succ', mul_apply_eq_comp]; exact hT _ (ih f hf) x hx

private lemma totalDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → Poly n) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)

private lemma multiDeg_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n →₀ ℕ) :
    multiDeg (∑ i ∈ s, f i) = ∑ i ∈ s, multiDeg (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multiDeg_add, ih]

private lemma poly_eq_sum_multiIndexLe {f : Poly n} {d : ℕ} (hf : f.totalDegree ≤ d) :
    f = ∑ β ∈ multiIndexLe n d, f.coeff β • monomial β (1 : ℝ) := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  rw [Finset.sum_subset (fun γ hγ ↦ mem_multiIndexLe.mpr
    ((MvPolynomial.le_totalDegree hγ).trans hf)) fun γ _ hγ ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hγ, MvPolynomial.monomial_zero]]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma frozenCoeffOp_zeroConst_totalDegree_lt {p₀ : DegPreservingDiffSeries n ℝ}
    (hp0 : p₀.coeffs 0 = 0) (y : Fin n → ℝ) (f : Poly n) :
    (f.totalDegree = 0 → frozenCoeffOp p₀.coeffs y f = 0) ∧
      (∀ d : ℕ, f.totalDegree ≤ d + 1 → (frozenCoeffOp p₀.coeffs y f).totalDegree ≤ d) := by
  refine ⟨fun hf0 ↦ ?_, fun d hfd ↦ ?_⟩
  · rw [frozenCoeffOp_def, diffOpOfCoeffs_apply, hf0, multiIndexLe_zero, Finset.sum_singleton]
    simp [hp0]
  · rw [frozenCoeffOp_def, diffOpOfCoeffs_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦ ?_)
    by_cases h0 : α = 0
    · subst h0; simp [hp0]
    · have hpos : 0 < multiDeg α := Nat.pos_of_ne_zero (mt (multiDeg_eq_zero_iff α).mp h0)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_iterPDeriv_le α f).trans (by omega)

private lemma pow_frozenCoeffOp_zeroConst_eq_zero {p₀ : DegPreservingDiffSeries n ℝ}
    (hp0 : p₀.coeffs 0 = 0) (y : Fin n → ℝ) :
    ∀ d (f : Poly n), f.totalDegree ≤ d → ((frozenCoeffOp p₀.coeffs y) ^ (d + 1)) f = 0 := by
  intro d; induction d with
  | zero =>
    intro f hf; rw [pow_one]
    exact (frozenCoeffOp_zeroConst_totalDegree_lt hp0 y f).1 (Nat.eq_zero_of_le_zero hf)
  | succ d ih =>
    intro f hf; rw [pow_succ, mul_apply_eq_comp]
    exact ih _ ((frozenCoeffOp_zeroConst_totalDegree_lt hp0 y f).2 d hf)

private lemma frozenCoeffOp_preserves_totalDegree (q : (Fin n →₀ ℕ) → Poly n)
    (y : Fin n → ℝ) (d : ℕ) (f : Poly n) (hf : f.totalDegree ≤ d) :
    (frozenCoeffOp q y f).totalDegree ≤ d := by
  rw [frozenCoeffOp_def, diffOpOfCoeffs_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact ((totalDegree_iterPDeriv_le α f).trans (Nat.sub_le _ _)).trans hf

private lemma fdExp_frozenCoeffOp_zeroConst_eq_sum {p₀ : DegPreservingDiffSeries n ℝ}
    (hp0 : p₀.coeffs 0 = 0) (y : Fin n → ℝ) {d : ℕ} {f : Poly n} (hf : f.totalDegree ≤ d)
    (t : ℝ) : fdExp (frozenCoeffOp p₀.coeffs y)
      (preserves_totalDegree_mem_fdSet fun D g hg ↦
        frozenCoeffOp_preserves_totalDegree p₀.coeffs y D g hg) t f =
      ∑ k ∈ Finset.range (d + 1),
        (t ^ k / (k.factorial : ℝ)) • (((frozenCoeffOp p₀.coeffs y) ^ k) f) := by
  let By := frozenCoeffOp p₀.coeffs y
  have hBy : By ∈ fdSet n := preserves_totalDegree_mem_fdSet fun D g hg ↦
    frozenCoeffOp_preserves_totalDegree p₀.coeffs y D g hg
  ext α; rw [MvPolynomial.coeff_sum]
  have hzero_out : ∀ k ∉ Finset.range (d + 1),
      (t ^ k / (k.factorial : ℝ)) * ((By ^ k) f).coeff α = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hpow : (By ^ k) f = 0 := by
      rw [show k = (k - (d + 1)) + (d + 1) by omega, pow_add, mul_apply_eq_comp,
        pow_frozenCoeffOp_zeroConst_eq_zero hp0 y d f hf, map_zero]
    simp [hpow]
  have hsum : (∑ k ∈ Finset.range (d + 1), (t ^ k / (k.factorial : ℝ)) * ((By ^ k) f).coeff α) =
      (∑ k ∈ Finset.range (d + 1), ((t ^ k / (k.factorial : ℝ)) • ((By ^ k) f)).coeff α) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
  exact (hasSum_coeff_fdExp hBy t f α).unique (hsum ▸ hasSum_sum_of_ne_finset_zero hzero_out)

private def finSuccProdEquiv (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cases p.1 p.2
  invFun f := (f 0, fun j ↦ f j.succ)
  left_inv p := by ext <;> simp
  right_inv f := funext (Fin.cases (by simp) (by intro j; simp))

private lemma pow_frozenCoeffOp_eq_sum_tuples (q : (Fin n →₀ ℕ) → Poly n)
    (y : Fin n → ℝ) (k d : ℕ) (f : Poly n) (hf : f.totalDegree ≤ d) :
    ((frozenCoeffOp q y) ^ k) f = ∑ α : (Fin k → ↥(multiIndexLe n d)),
      MvPolynomial.C (MvPolynomial.eval y (∏ j : Fin k, q (α j).1)) *
        iterPDeriv (∑ j : Fin k, (α j).1) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hf_deg : ((frozenCoeffOp q y ^ k) f).totalDegree ≤ d := by
      clear ih; induction k with
      | zero => simpa using hf
      | succ j ihj =>
        rw [pow_succ', mul_apply_eq_comp]
        exact frozenCoeffOp_preserves_totalDegree q y d _ ihj
    conv_lhs => arg 1; rw [frozenCoeffOp_def]
    rw [diffOpOfCoeffs_eq_sum_le _ _ hf_deg, ih f hf,
      ← Finset.sum_attach (multiIndexLe n d), ← Finset.univ_eq_attach]
    simp_rw [map_sum]
    let g : (Fin (k + 1) → ↥(multiIndexLe n d)) → Poly n := fun α ↦
      MvPolynomial.C (MvPolynomial.eval y (∏ j, q (α j).1)) * iterPDeriv (∑ j, (α j).1) f
    have hterm : ∀ (β : ↥(multiIndexLe n d)) (α : Fin k → ↥(multiIndexLe n d)),
        MvPolynomial.C (MvPolynomial.eval y (q β.1)) *
          iterPDeriv β.1 (MvPolynomial.C (MvPolynomial.eval y (∏ j : Fin k, q (α j).1)) *
            iterPDeriv (∑ j : Fin k, (α j).1) f) = g (finSuccProdEquiv _ k (β, α)) := by
      intro β α; conv_lhs => arg 2; arg 2; rw [← MvPolynomial.smul_eq_C_mul]
      rw [map_smul, MvPolynomial.smul_eq_C_mul, ← iterPDeriv_add, ← mul_assoc,
        ← MvPolynomial.C_mul, ← map_mul]
      dsimp only [g]; congr 2
      · rw [Fin.prod_univ_succ]; rfl
      · rw [Fin.sum_univ_succ]; rfl
    simp_rw [Finset.mul_sum, hterm]; rw [← Fintype.sum_prod_type']
    change (∑ p, g (finSuccProdEquiv ↥(multiIndexLe n d) k p)) = ∑ α, g α
    exact Fintype.sum_equiv (finSuccProdEquiv ↥(multiIndexLe n d) k) _ g fun _ ↦ rfl

private lemma tuple_prod_mul_iterPDeriv_eq_sum_of_le (q : (Fin n →₀ ℕ) → Poly n)
    (k : ℕ) {d D : ℕ} (hdD : d ≤ D) {f : Poly n} (hf : f.totalDegree ≤ d) :
    (∑ α : (Fin k → ↥(multiIndexLe n D)),
        (∏ j : Fin k, q (α j).1) * iterPDeriv (∑ j : Fin k, (α j).1) f) =
      ∑ α : (Fin k → ↥(multiIndexLe n d)),
        (∏ j : Fin k, q (α j).1) * iterPDeriv (∑ j : Fin k, (α j).1) f := by
  let emb : (Fin k → ↥(multiIndexLe n d)) → (Fin k → ↥(multiIndexLe n D)) :=
    fun α j ↦ ⟨(α j).1, multiIndexLe_mono hdD (α j).2⟩
  have hemb_inj : Function.Injective emb := fun α₁ α₂ h ↦ funext fun j ↦
    Subtype.ext (congrArg (Subtype.val : ↥(multiIndexLe n D) → _) (congrFun h j))
  symm; refine Fintype.sum_of_injective emb hemb_inj _ _ (fun β hβ ↦ ?_) (fun _ ↦ rfl)
  obtain ⟨j, hj⟩ : ∃ j : Fin k, ¬ (β j).1 ∈ multiIndexLe n d := by
    by_contra hall; push Not at hall; exact hβ ⟨fun j ↦ ⟨(β j).1, hall j⟩, rfl⟩
  rw [mem_multiIndexLe, not_le] at hj
  have hlt : f.totalDegree < multiDeg (∑ i : Fin k, (β i).1) := by
    rw [multiDeg_sum]
    have hsingle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (multiDeg (β i).1))
      (Finset.mem_univ j)
    omega
  rw [iterPDeriv_eq_zero_of_totalDegree_lt hlt, mul_zero]

private noncomputable def diagIterBasis (p₀ : DegPreservingDiffSeries n ℝ) (k : ℕ)
    (β : Fin n →₀ ℕ) : Poly n :=
  ∑ α : (Fin k → ↥(multiIndexLe n (multiDeg β))),
    (∏ j : Fin k, p₀.coeffs (α j).1) * iterPDeriv (∑ j : Fin k, (α j).1) (monomial β 1)

private noncomputable def diagIterEnd (p₀ : DegPreservingDiffSeries n ℝ) (k : ℕ) : PolyEnd n :=
  (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ (diagIterBasis p₀ k)

private lemma diagIterEnd_monomial_one (p₀ : DegPreservingDiffSeries n ℝ) (k : ℕ)
    (β : Fin n →₀ ℕ) : diagIterEnd p₀ k (monomial β 1) = diagIterBasis p₀ k β := by
  simpa [diagIterEnd, MvPolynomial.coe_basisMonomials] using
    (MvPolynomial.basisMonomials (Fin n) ℝ).constr_basis ℝ (diagIterBasis p₀ k) β

private lemma diagIterEnd_eq_sum_of_le (p₀ : DegPreservingDiffSeries n ℝ) (k : ℕ) {d : ℕ}
    {f : Poly n} (hf : f.totalDegree ≤ d) :
    diagIterEnd p₀ k f = ∑ α : (Fin k → ↥(multiIndexLe n d)),
      (∏ j : Fin k, p₀.coeffs (α j).1) * iterPDeriv (∑ j : Fin k, (α j).1) f := by
  have hpoly := poly_eq_sum_multiIndexLe hf
  conv_lhs => rw [hpoly, map_sum]
  simp_rw [map_smul, diagIterEnd_monomial_one]
  have hβ_eq : ∀ β ∈ multiIndexLe n d, f.coeff β • diagIterBasis p₀ k β =
      ∑ α : (Fin k → ↥(multiIndexLe n d)), f.coeff β •
        ((∏ j : Fin k, p₀.coeffs (α j).1) * iterPDeriv (∑ j : Fin k, (α j).1) (monomial β 1)) :=
    fun β hβ ↦ by
      rw [diagIterBasis, ← Finset.smul_sum]; congr 1
      exact (tuple_prod_mul_iterPDeriv_eq_sum_of_le p₀.coeffs k (mem_multiIndexLe.mp hβ)
        (MvPolynomial.totalDegree_monomial_le β 1)).symm
  rw [Finset.sum_congr rfl hβ_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  conv_rhs => rw [hpoly]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, mul_smul_comm]

private lemma diagIterEnd_invariant (p₀ : DegPreservingDiffSeries n ℝ) (k d : ℕ) :
    ∀ f ∈ mvPolyDegreeLE n d, diagIterEnd p₀ k f ∈ mvPolyDegreeLE n d := fun f hf ↦ by
  rw [mem_mvPolyDegreeLE_iff] at hf ⊢; rw [diagIterEnd_eq_sum_of_le p₀ k hf]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦ ?_)
  by_cases hle : multiDeg (∑ j : Fin k, (α j).1) ≤ d
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hcoeff_deg : (∏ j : Fin k, p₀.coeffs (α j).1).totalDegree ≤
        multiDeg (∑ j : Fin k, (α j).1) := by
      refine (totalDegree_prod_le _ _).trans ?_
      rw [multiDeg_sum]; exact Finset.sum_le_sum fun j _ ↦ p₀.totalDegree_le (α j).1
    have hder_deg : (iterPDeriv (∑ j : Fin k, (α j).1) f).totalDegree ≤
        d - multiDeg (∑ j : Fin k, (α j).1) :=
      (totalDegree_iterPDeriv_le _ f).trans (Nat.sub_le_sub_right hf _)
    omega
  · rw [iterPDeriv_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hf (not_le.mp hle)), mul_zero,
      MvPolynomial.totalDegree_zero]; exact Nat.zero_le d

private lemma diagIterEnd_zero (p₀ : DegPreservingDiffSeries n ℝ) : diagIterEnd p₀ 0 = 1 :=
  LinearMap.ext fun f ↦ by rw [diagIterEnd_eq_sum_of_le p₀ 0 le_rfl]; simp

private lemma diagIterEnd_one (p₀ : DegPreservingDiffSeries n ℝ) :
    diagIterEnd p₀ 1 = diffOpOfCoeffs p₀.coeffs := by
  refine LinearMap.ext fun f ↦ ?_
  rw [diagIterEnd_eq_sum_of_le p₀ 1 le_rfl, diffOpOfCoeffs_apply]
  simp only [Fin.prod_univ_one, Fin.sum_univ_one]
  let e : (Fin 1 → ↥(multiIndexLe n f.totalDegree)) ≃ ↥(multiIndexLe n f.totalDegree) :=
    { toFun := fun α ↦ α 0, invFun := fun β _ ↦ β,
      left_inv := fun α ↦ funext fun i ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun α ↦ p₀.coeffs (α 0).1 * iterPDeriv (α 0).1 f)
    (fun β ↦ p₀.coeffs β.1 * iterPDeriv β.1 f) fun _ ↦ rfl]
  exact Finset.sum_attach (multiIndexLe n f.totalDegree) fun β ↦ p₀.coeffs β * iterPDeriv β f

private lemma diagIterEnd_eq_zero_of_lt {p₀ : DegPreservingDiffSeries n ℝ}
    (hp0 : p₀.coeffs 0 = 0) {k : ℕ} {f : Poly n} (hf : f.totalDegree < k) :
    diagIterEnd p₀ k f = 0 := by
  rw [diagIterEnd_eq_sum_of_le p₀ k le_rfl]; refine Finset.sum_eq_zero fun α _ ↦ ?_
  by_cases hzero : ∃ j : Fin k, (α j).1 = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, hp0]), zero_mul]
  · push Not at hzero
    have hdeg : k ≤ multiDeg (∑ j : Fin k, (α j).1) := by
      rw [multiDeg_sum]; calc k = ∑ _j : Fin k, 1 := by simp
        _ ≤ ∑ j : Fin k, multiDeg (α j).1 := Finset.sum_le_sum fun j _ ↦
            Nat.pos_of_ne_zero (mt (multiDeg_eq_zero_iff (α j).1).mp (hzero j))
    rw [iterPDeriv_eq_zero_of_totalDegree_lt (hf.trans_le hdeg), mul_zero]

private lemma eval_diagIterEnd (p₀ : DegPreservingDiffSeries n ℝ) (k : ℕ) (x : Fin n → ℝ)
    (f : Poly n) : MvPolynomial.eval x (diagIterEnd p₀ k f) =
      MvPolynomial.eval x (((frozenCoeffOp p₀.coeffs x) ^ k) f) := by
  rw [diagIterEnd_eq_sum_of_le p₀ k le_rfl,
    pow_frozenCoeffOp_eq_sum_tuples p₀.coeffs x k f.totalDegree f le_rfl]
  simp_rw [map_sum, map_mul, MvPolynomial.eval_C]

private noncomputable def diagExpOp (p₀ : DegPreservingDiffSeries n ℝ) (t : ℝ) : PolyEnd n :=
  (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ fun β ↦
    ∑ k ∈ Finset.range (multiDeg β + 1), (t ^ k / (k.factorial : ℝ)) • diagIterBasis p₀ k β

private lemma diagExpOp_monomial_one (p₀ : DegPreservingDiffSeries n ℝ) (t : ℝ)
    (β : Fin n →₀ ℕ) : diagExpOp p₀ t (monomial β 1) = ∑ k ∈ Finset.range (multiDeg β + 1),
      (t ^ k / (k.factorial : ℝ)) • diagIterBasis p₀ k β := by
  simpa [diagExpOp, MvPolynomial.coe_basisMonomials] using
    (MvPolynomial.basisMonomials (Fin n) ℝ).constr_basis ℝ
      (fun γ ↦ ∑ k ∈ Finset.range (multiDeg γ + 1),
        (t ^ k / (k.factorial : ℝ)) • diagIterBasis p₀ k γ) β

private lemma diagExpOp_eq_sum_of_le {p₀ : DegPreservingDiffSeries n ℝ}
    (hp0 : p₀.coeffs 0 = 0) (t : ℝ) {d : ℕ} {f : Poly n} (hf : f.totalDegree ≤ d) :
    diagExpOp p₀ t f =
      ∑ k ∈ Finset.range (d + 1), (t ^ k / (k.factorial : ℝ)) • diagIterEnd p₀ k f := by
  have hpoly := poly_eq_sum_multiIndexLe hf
  conv_lhs => rw [hpoly, map_sum]
  simp_rw [map_smul, diagExpOp_monomial_one]
  have hβ_eq : ∀ β ∈ multiIndexLe n d, f.coeff β • (∑ k ∈ Finset.range (multiDeg β + 1),
        (t ^ k / (k.factorial : ℝ)) • diagIterBasis p₀ k β) = ∑ k ∈ Finset.range (d + 1),
        f.coeff β • ((t ^ k / (k.factorial : ℝ)) • diagIterEnd p₀ k (monomial β 1)) :=
    fun β hβ ↦ by
      have hsub : (∑ k ∈ Finset.range (multiDeg β + 1),
          (t ^ k / (k.factorial : ℝ)) • diagIterEnd p₀ k (monomial β 1)) =
          ∑ k ∈ Finset.range (d + 1),
            (t ^ k / (k.factorial : ℝ)) • diagIterEnd p₀ k (monomial β 1) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (mem_multiIndexLe.mp hβ)))
          fun k _ hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        rw [diagIterEnd_eq_zero_of_lt hp0
          ((MvPolynomial.totalDegree_monomial_le β 1).trans_lt hk), smul_zero]
      simp_rw [diagIterEnd_monomial_one] at hsub ⊢; rw [hsub, Finset.smul_sum]
  rw [Finset.sum_congr rfl hβ_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [hpoly]
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, smul_comm]

private lemma diagExpOp_invariant {p₀ : DegPreservingDiffSeries n ℝ} (hp0 : p₀.coeffs 0 = 0)
    (t : ℝ) (d : ℕ) :
    ∀ f ∈ mvPolyDegreeLE n d, diagExpOp p₀ t f ∈ mvPolyDegreeLE n d := fun f hf ↦ by
  rw [diagExpOp_eq_sum_of_le hp0 t (mem_mvPolyDegreeLE_iff.mp hf)]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (diagIterEnd_invariant p₀ k d f hf)

private lemma diagExpOp_restrict_sub_one {p₀ : DegPreservingDiffSeries n ℝ}
    (hp0 : p₀.coeffs 0 = 0) (s : ℝ) (d : ℕ)
    (hB_inv : ∀ f ∈ mvPolyDegreeLE n d, diffOpOfCoeffs p₀.coeffs f ∈ mvPolyDegreeLE n d) :
    (diagExpOp p₀ s).restrict (diagExpOp_invariant hp0 s d) - 1 =
      s • (diffOpOfCoeffs p₀.coeffs).restrict hB_inv + ∑ k ∈ Finset.Ico 2 (d + 1),
        (s ^ k / (k.factorial : ℝ)) •
          (diagIterEnd p₀ k).restrict (diagIterEnd_invariant p₀ k d) := by
  have hGm : (diagExpOp p₀ s).restrict (diagExpOp_invariant hp0 s d) =
      ∑ k ∈ Finset.range (d + 1), (s ^ k / (k.factorial : ℝ)) •
        (diagIterEnd p₀ k).restrict (diagIterEnd_invariant p₀ k d) := by
    refine LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using
      diagExpOp_eq_sum_of_le hp0 s (mem_mvPolyDegreeLE_iff.mp hf)
  have hd0 : (diagIterEnd p₀ 0).restrict (diagIterEnd_invariant p₀ 0 d) = 1 :=
    LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext (by simp [diagIterEnd_zero])
  cases d with
  | zero =>
    have hB0 : (diffOpOfCoeffs p₀.coeffs).restrict hB_inv = 0 := by
      refine LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
      have hdeg0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (mem_mvPolyDegreeLE_iff.mp hf)
      change diffOpOfCoeffs p₀.coeffs f = 0
      rw [diffOpOfCoeffs_apply, hdeg0, multiIndexLe_zero, Finset.sum_singleton, hp0, zero_mul]
    rw [hGm, Finset.range_one, Finset.sum_singleton]; simp [hd0, hB0]
  | succ d' =>
    have h01 : Finset.range (d' + 2) = insert 0 (insert 1 (Finset.Ico 2 (d' + 2))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hd1 : (diagIterEnd p₀ 1).restrict (diagIterEnd_invariant p₀ 1 (d' + 1)) =
        (diffOpOfCoeffs p₀.coeffs).restrict hB_inv :=
      LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext (by simp [diagIterEnd_one])
    rw [hGm, h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, hd0,
      pow_one, Nat.factorial_one, hd1]; abel

private lemma isKPositivityPreserver_diagExpOp {K : Set (Fin n → ℝ)}
    {p₀ : DegPreservingDiffSeries n ℝ} (hp0 : p₀.coeffs 0 = 0)
    (hfrozen : ∀ y ∈ K, frozenCoeffOp p₀.coeffs y ∈ kPosGeneratorSet K)
    {t : ℝ} (ht : 0 ≤ t) : IsKPositivityPreserver K (diagExpOp p₀ t) := by
  intro f hf x hx; rw [diagExpOp_eq_sum_of_le hp0 t le_rfl, map_sum]
  have hsum_eq : (∑ k ∈ Finset.range (f.totalDegree + 1),
        MvPolynomial.eval x ((t ^ k / (k.factorial : ℝ)) • diagIterEnd p₀ k f)) =
      MvPolynomial.eval x (fdExp (frozenCoeffOp p₀.coeffs x)
        (preserves_totalDegree_mem_fdSet fun D g hg ↦
          frozenCoeffOp_preserves_totalDegree p₀.coeffs x D g hg) t f) := by
    rw [fdExp_frozenCoeffOp_zeroConst_eq_sum hp0 x le_rfl t, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul,
        eval_diagIterEnd]
  rw [hsum_eq]; exact (mem_kPosGeneratorSet_iff.mp (hfrozen x hx)).2 t ht f hf x hx

private lemma tendsto_diagExpOp_pow {p₀ : DegPreservingDiffSeries n ℝ} (hp0 : p₀.coeffs 0 = 0)
    (hB_inv : ∀ d : ℕ, ∀ f ∈ mvPolyDegreeLE n d, diffOpOfCoeffs p₀.coeffs f ∈ mvPolyDegreeLE n d)
    (hB_fd : diffOpOfCoeffs p₀.coeffs ∈ fdSet n) (t : ℝ) (d : ℕ) :
    let V := mvPolyDegreeLE n d
    let _ : FiniteDimensional ℝ V := finiteDimensional_mvPolyDegreeLE n d
    Tendsto (fun m : ℕ ↦ endToFinCLM V (((diagExpOp p₀ (t / (m : ℝ))) ^ m).restrict
        (pow_mem_of_invariant _ V (diagExpOp_invariant hp0 _ d) m)))
      atTop (𝓝 (endToFinCLM V ((fdExp (diffOpOfCoeffs p₀.coeffs) hB_fd t).restrict
        (fun _ hf ↦ fdExp_mem_of_invariant hB_fd (hB_inv d) t hf)))) := by
  let V := mvPolyDegreeLE n d
  have _ : FiniteDimensional ℝ V := finiteDimensional_mvPolyDegreeLE n d
  let e := endToFinCLM V
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ V)) := TauCeti.normedAlgebraRatOfReal
  let u : ℕ → FinCLM (Module.finrank ℝ V) := fun m ↦
    e ((diagExpOp p₀ (t / (m : ℝ))).restrict (diagExpOp_invariant hp0 _ d)) - 1
  have hpow_eq : ∀ m : ℕ, e (((diagExpOp p₀ (t / (m : ℝ))) ^ m).restrict
      (pow_mem_of_invariant _ V (diagExpOp_invariant hp0 _ d) m)) = (1 + u m) ^ m := fun m ↦ by
    rw [restrict_pow_eq _ V (diagExpOp_invariant hp0 (t / (m : ℝ)) d), map_pow]; simp [u]
  have hu_eq : ∀ m : ℕ, u m =
      (t / (m : ℝ)) • e ((diffOpOfCoeffs p₀.coeffs).restrict (hB_inv d)) +
        ∑ k ∈ Finset.Ico 2 (d + 1), ((t / (m : ℝ)) ^ k / (k.factorial : ℝ)) •
          e ((diagIterEnd p₀ k).restrict (diagIterEnd_invariant p₀ k d)) := fun m ↦ by
    simp only [u, ← map_one e, ← map_sub, diagExpOp_restrict_sub_one hp0 _ d (hB_inv d),
      map_add, map_smul, map_sum]
  have hsum0 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 2 (d + 1),
      ((m : ℝ) * ((t / (m : ℝ)) ^ k / (k.factorial : ℝ))) •
        e ((diagIterEnd p₀ k).restrict (diagIterEnd_invariant p₀ k d))) atTop (𝓝 0) := by
    rw [show (0 : FinCLM (Module.finrank ℝ V)) = ∑ _k ∈ Finset.Ico 2 (d + 1), 0 by simp]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hinv0 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hpow0 : Tendsto (fun m : ℕ ↦ (t ^ k / (k.factorial : ℝ)) * ((m : ℝ)⁻¹) ^ (k - 1))
        atTop (𝓝 0) := by
      simpa [zero_pow (by omega : k - 1 ≠ 0)] using
        (hinv0.pow (k - 1)).const_mul (t ^ k / (k.factorial : ℝ))
    refine ((hpow0.smul_const (e ((diagIterEnd p₀ k).restrict
      (diagIterEnd_invariant p₀ k d)))).congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_pow : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    congr 1; rw [div_pow, inv_pow, hm_pow]; field_simp [hm_ne]
  have hlim : Tendsto (fun m : ℕ ↦
      t • e ((diffOpOfCoeffs p₀.coeffs).restrict (hB_inv d)) + ∑ k ∈ Finset.Ico 2 (d + 1),
        ((m : ℝ) * ((t / (m : ℝ)) ^ k / (k.factorial : ℝ))) •
          e ((diagIterEnd p₀ k).restrict (diagIterEnd_invariant p₀ k d)))
      atTop (𝓝 (t • e ((diffOpOfCoeffs p₀.coeffs).restrict (hB_inv d)))) := by
    simpa using tendsto_const_nhds.add hsum0
  have hu_tend : Tendsto (fun m : ℕ ↦ (m : ℝ) • u m) atTop
      (𝓝 (t • e ((diffOpOfCoeffs p₀.coeffs).restrict (hB_inv d)))) := by
    refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hu_eq m, smul_add, smul_smul, mul_div_cancel₀ _ hm_ne, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have h := tendsto_one_add_pow_of_tendsto_nsmul hu_tend
  dsimp only [e, V] at hpow_eq h
  simpa only [← hpow_eq, exp_endToFinCLM_eq_fdExp hB_fd (hB_inv d) t] using h

/-- **Theorem 134 (`didio25KPosPresGen`, Thm. 6.11)**: let $K \subseteq
\mathbb{R}^n$ be closed and let $A = \sum_\alpha p_\alpha \partial^\alpha$ preserve every degree
subspace (`p : DegPreservingDiffSeries n ℝ`). If the frozen-coefficient operator
$A_y = \sum_\alpha p_\alpha(y) \partial^\alpha$ belongs to $\mathfrak{d}_{\mathrm{Pos}(K)}$ for
every $y \in K$, then $A \in \mathfrak{d}_{\mathrm{Pos}(K)}$. -/
theorem kPosGeneratorSet_diffOpOfCoeffs_of_frozenCoeffOp {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (p : DegPreservingDiffSeries n ℝ)
    (hfrozen : ∀ y ∈ K, frozenCoeffOp p.coeffs y ∈ kPosGeneratorSet K) :
    diffOpOfCoeffs p.coeffs ∈ kPosGeneratorSet K := by
  let p₀ : DegPreservingDiffSeries n ℝ := zeroConstDegPreserving p
  have hp0 : p₀.coeffs 0 = 0 := by simp [p₀]
  have hfrozen₀ : ∀ y ∈ K, frozenCoeffOp p₀.coeffs y ∈ kPosGeneratorSet K := fun y hy ↦ by
    have h := hfrozen y hy
    rwa [frozenCoeffOp_degPreserving_eq_smul_one_add p y,
      smul_one_add_mem_kPosGeneratorSet_iff] at h
  rw [diffOpOfCoeffs_degPreserving_eq_smul_one_add p, smul_one_add_mem_kPosGeneratorSet_iff]
  let B : PolyEnd n := diffOpOfCoeffs p₀.coeffs
  have hB_inv : ∀ d : ℕ, ∀ f ∈ mvPolyDegreeLE n d, B f ∈ mvPolyDegreeLE n d := fun d f hf ↦
    mem_mvPolyDegreeLE_iff.mpr
      ((preserves_totalDegree_iff_exists_degPreservingDiffSeries B).mpr ⟨p₀, rfl⟩ d f
        (mem_mvPolyDegreeLE_iff.mp hf))
  have hB_fd : B ∈ fdSet n := preserves_totalDegree_mem_fdSet fun d f hf ↦
    mem_mvPolyDegreeLE_iff.mp (hB_inv d f (mem_mvPolyDegreeLE_iff.mpr hf))
  rw [mem_kPosGeneratorSet_iff]; refine ⟨hB_fd, fun t ht ↦ ?_⟩
  let q_m : ℕ → DegPreservingDiffSeries n ℝ := fun m ↦
    ⟨canonicalCoeffs ((diagExpOp p₀ (t / (m : ℝ))) ^ m), fun α ↦
      (preserves_totalDegree_iff _).mp (fun d f hf ↦ mem_mvPolyDegreeLE_iff.mp
        (pow_mem_of_invariant _ (mvPolyDegreeLE n d) (diagExpOp_invariant hp0 _ d) m f
          (mem_mvPolyDegreeLE_iff.mpr hf))) α⟩
  let q_lim : DegPreservingDiffSeries n ℝ :=
    ⟨canonicalCoeffs (fdExp B hB_fd t), fun α ↦
      (preserves_totalDegree_iff _).mp (fun d f hf ↦ mem_mvPolyDegreeLE_iff.mp
        (fdExp_mem_of_invariant hB_fd (hB_inv d) t (mem_mvPolyDegreeLE_iff.mpr hf))) α⟩
  have hmem_m : ∀ m : ℕ, q_m m ∈ {q : DegPreservingDiffSeries n ℝ |
      IsKPositivityPreserver K (diffOpOfCoeffs q.coeffs)} := fun m ↦ by
    change IsKPositivityPreserver K
      (diffOpOfCoeffs (canonicalCoeffs ((diagExpOp p₀ (t / m)) ^ m)))
    rw [diffOpOfCoeffs_canonicalCoeffs]
    exact isKPositivityPreserver_pow
      (isKPositivityPreserver_diagExpOp hp0 hfrozen₀ (div_nonneg ht (Nat.cast_nonneg m))) m
  have htend_series : Tendsto q_m atTop (𝓝 q_lim) := by
    rw [(degPreservingDiffSeriesEquiv n ℝ).toHomeomorph.isEmbedding.tendsto_nhds_iff,
      tendsto_pi_nhds]
    rintro ⟨⟨α, β⟩, hβα⟩
    let d : ℕ := multiDeg α; let V := mvPolyDegreeLE n d
    have _ : FiniteDimensional ℝ V := finiteDimensional_mvPolyDegreeLE n d
    let e := endToFinCLM V
    let φ : FinCLM (Module.finrank ℝ V) →ₗ[ℝ] ℝ :=
      (MvPolynomial.lcoeff ℝ β).comp ((canonOnSubLinear d α).comp e.symm.toLinearMap)
    have hφ_cont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
    have hφ_apply : ∀ L, φ (e L) = (canonOnSub d L α).coeff β := fun L ↦ by
      change (MvPolynomial.lcoeff ℝ β) (canonOnSub d (e.symm (e L)) α) = _
      rw [e.symm_apply_apply, MvPolynomial.lcoeff_apply]
    have hGm_inv : ∀ m : ℕ, ∀ f ∈ V, ((diagExpOp p₀ (t / (m : ℝ))) ^ m) f ∈ V := fun m ↦
      pow_mem_of_invariant _ V (diagExpOp_invariant hp0 _ d) m
    have hExp_inv : ∀ f ∈ V, fdExp B hB_fd t f ∈ V := fun f hf ↦
      fdExp_mem_of_invariant hB_fd (hB_inv d) t hf
    have hval_m : ∀ m : ℕ, (degPreservingDiffSeriesEquiv n ℝ).toHomeomorph (q_m m) ⟨(α, β), hβα⟩ =
        φ (e (((diagExpOp p₀ (t / (m : ℝ))) ^ m).restrict (hGm_inv m))) := fun m ↦ by
      rw [hφ_apply, canonOnSub_restrict_eq_canonicalCoeffs (hGm_inv m) (le_rfl : multiDeg α ≤ d)]
      simp only [ContinuousLinearEquiv.coe_toHomeomorph, degPreservingDiffSeriesEquiv_apply, q_m]
    have hval_lim : (degPreservingDiffSeriesEquiv n ℝ).toHomeomorph q_lim ⟨(α, β), hβα⟩ =
        φ (e ((fdExp B hB_fd t).restrict hExp_inv)) := by
      rw [hφ_apply, canonOnSub_restrict_eq_canonicalCoeffs hExp_inv (le_rfl : multiDeg α ≤ d)]
      simp only [ContinuousLinearEquiv.coe_toHomeomorph, degPreservingDiffSeriesEquiv_apply, q_lim]
    change Tendsto (fun m : ℕ ↦
      (degPreservingDiffSeriesEquiv n ℝ).toHomeomorph (q_m m) ⟨(α, β), hβα⟩) atTop
      (𝓝 ((degPreservingDiffSeriesEquiv n ℝ).toHomeomorph q_lim ⟨(α, β), hβα⟩))
    rw [hval_lim]; exact ((hφ_cont.tendsto _).comp
      (tendsto_diagExpOp_pow hp0 hB_inv hB_fd t d)).congr fun m ↦ (hval_m m).symm
  have hlim_mem := (isClosed_kPositivityPreserver_degPreserving hK).mem_of_tendsto
    htend_series (Eventually.of_forall hmem_m)
  change IsKPositivityPreserver K (diffOpOfCoeffs (canonicalCoeffs (fdExp B hB_fd t))) at hlim_mem
  rwa [diffOpOfCoeffs_canonicalCoeffs] at hlim_mem

/-- Variant of Theorem 134 for a family `a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ`
with $\deg a_\alpha \le |\alpha|$ representing
$A = \sum_{\alpha} \frac{a_\alpha}{\alpha!} \partial^\alpha$. -/
theorem kPosGeneratorSet_diffOpOfCoeffs_div_factorial_of_frozenCoeffOp {K : Set (Fin n → ℝ)}
    (hK : IsClosed K) (a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ multiDeg α)
    (hfrozen : ∀ y ∈ K,
      frozenCoeffOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) y ∈ kPosGeneratorSet K) :
    diffOpOfCoeffs (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) ∈ kPosGeneratorSet K :=
  kPosGeneratorSet_diffOpOfCoeffs_of_frozenCoeffOp hK ⟨fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α,
    fun α ↦ (MvPolynomial.totalDegree_smul_le _ _).trans (ha α)⟩ hfrozen

end PropGenK

/-! ### 4. Complete Degree-Preserving Characterization (Theorem 135) -/

section PosGeneratorsGeneral

variable {n : ℕ}

private lemma frozenCoeffOp_comp_translationOp (q : (Fin n →₀ ℕ) → Poly n) (y z : Fin n → ℝ) :
    (frozenCoeffOp q y).comp (translationOp z) = (translationOp z).comp (frozenCoeffOp q y) := by
  have hq : frozenCoeffOp q y =
      constDiffOp (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
    rw [frozenCoeffOp_def, constDiffOp_def]; congr 1; funext α
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]
  have htr : translationOp z = constDiffOp (fun α ↦ ∏ i : Fin n, z i ^ α i) := by
    refine LinearMap.ext fun p ↦ MvPolynomial.funext fun x ↦ ?_
    rw [eval_translationOp, add_comm x z, eval_add_eq_sum_iterPDeriv p z x, constDiffOp_apply,
      map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, MvPolynomial.eval_C]; ring
  rw [hq, htr, constDiffOp_comm]

private lemma isPositivityPreserver_frozenCoeffOp_canonicalCoeffs_of_posPreserver
    {T : PolyEnd n} (hT : IsPositivityPreserver T) (y : Fin n → ℝ) :
    IsPositivityPreserver (frozenCoeffOp (canonicalCoeffs T) y) := by
  intro f hf x _
  have heq : MvPolynomial.eval x (frozenCoeffOp (canonicalCoeffs T) y f) =
      MvPolynomial.eval y (T (translationOp (x - y) f)) := by
    have hx : x = y + (x - y) := by ring
    conv_lhs => rw [hx, ← eval_translationOp (x - y) y (frozenCoeffOp (canonicalCoeffs T) y f)]
    rw [← LinearMap.comp_apply, ← frozenCoeffOp_comp_translationOp, LinearMap.comp_apply,
      eval_frozenCoeffOp_self, diffOpOfCoeffs_canonicalCoeffs]
  rw [heq]; exact hT _ (isPositivityPreserver_translationOp (x - y) f hf) y trivial

private lemma frozenCoeffOp_invariant_mvPolyDegreeLE (q : (Fin n →₀ ℕ) → Poly n)
    (y : Fin n → ℝ) (d : ℕ) :
    ∀ f ∈ mvPolyDegreeLE n d, frozenCoeffOp q y f ∈ mvPolyDegreeLE n d := fun f hf ↦ by
  rw [mem_mvPolyDegreeLE_iff] at hf ⊢
  exact frozenCoeffOp_preserves_totalDegree q y d f hf

private noncomputable def freezeEndOnSub (d : ℕ) (y : Fin n → ℝ) :
    Module.End ℝ (mvPolyDegreeLE n d) →ₗ[ℝ] Module.End ℝ (mvPolyDegreeLE n d) where
  toFun L := (frozenCoeffOp (canonOnSub d L) y).restrict
    (frozenCoeffOp_invariant_mvPolyDegreeLE (canonOnSub d L) y d)
  map_add' L₁ L₂ := by
    refine LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
    change frozenCoeffOp (canonOnSub d (L₁ + L₂)) y f =
      frozenCoeffOp (canonOnSub d L₁) y f + frozenCoeffOp (canonOnSub d L₂) y f
    rw [frozenCoeffOp_def, frozenCoeffOp_def, frozenCoeffOp_def]
    simp_rw [diffOpOfCoeffs_apply, canonOnSub_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c L := by
    refine LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
    change frozenCoeffOp (canonOnSub d (c • L)) y f = c • frozenCoeffOp (canonOnSub d L) y f
    rw [frozenCoeffOp_def, frozenCoeffOp_def, diffOpOfCoeffs_apply, diffOpOfCoeffs_apply,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [canonOnSub_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.C_mul, mul_assoc]

private lemma freezeEndOnSub_one (d : ℕ) (y : Fin n → ℝ) :
    freezeEndOnSub d y (1 : Module.End ℝ (mvPolyDegreeLE n d)) = 1 := by
  refine LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
  change frozenCoeffOp (canonOnSub d ((LinearMap.id : PolyEnd n).restrict (fun _ h ↦ h))) y f = f
  rw [frozenCoeffOp_def, diffOpOfCoeffs_eq_sum_le _ f (mem_mvPolyDegreeLE_iff.mp hf)]
  have h0 : (0 : Fin n →₀ ℕ) ∈ multiIndexLe n d := mem_multiIndexLe.mpr (by simp)
  rw [Finset.sum_eq_single 0]
  · rw [canonOnSub_restrict_eq_canonicalCoeffs (fun _ h ↦ h) (by simp), canonicalCoeffs_id]; simp
  · intro α hα hα0
    rw [canonOnSub_restrict_eq_canonicalCoeffs (fun _ h ↦ h) (mem_multiIndexLe.mp hα),
      canonicalCoeffs_id]; simp [hα0]
  · exact fun hn ↦ absurd h0 hn

private lemma freezeEndOnSub_restrict {d : ℕ} (y : Fin n → ℝ) {T : PolyEnd n}
    (hT : ∀ f ∈ mvPolyDegreeLE n d, T f ∈ mvPolyDegreeLE n d) :
    freezeEndOnSub d y (T.restrict hT) = (frozenCoeffOp (canonicalCoeffs T) y).restrict
      (frozenCoeffOp_invariant_mvPolyDegreeLE (canonicalCoeffs T) y d) := by
  refine LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
  change frozenCoeffOp (canonOnSub d (T.restrict hT)) y f = frozenCoeffOp (canonicalCoeffs T) y f
  rw [frozenCoeffOp_def, frozenCoeffOp_def,
    diffOpOfCoeffs_eq_sum_le _ f (mem_mvPolyDegreeLE_iff.mp hf),
    diffOpOfCoeffs_eq_sum_le _ f (mem_mvPolyDegreeLE_iff.mp hf)]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [canonOnSub_restrict_eq_canonicalCoeffs hT (mem_multiIndexLe.mp hα)]

private lemma frozenCoeffOp_mem_posGeneratorSet_of_mem_posGeneratorSet
    (p : DegPreservingDiffSeries n ℝ) (hmem : diffOpOfCoeffs p.coeffs ∈ posGeneratorSet n)
    (y : Fin n → ℝ) : frozenCoeffOp p.coeffs y ∈ posGeneratorSet n := by
  let A : PolyEnd n := diffOpOfCoeffs p.coeffs
  have hA_inv : ∀ d : ℕ, ∀ f ∈ mvPolyDegreeLE n d, A f ∈ mvPolyDegreeLE n d := fun d f hf ↦
    mem_mvPolyDegreeLE_iff.mpr
      ((preserves_totalDegree_iff_exists_degPreservingDiffSeries A).mpr ⟨p, rfl⟩ d f
        (mem_mvPolyDegreeLE_iff.mp hf))
  obtain ⟨hA_fd, hA_pos⟩ := mem_posGeneratorSet_iff.mp hmem
  let Ay : PolyEnd n := frozenCoeffOp p.coeffs y
  have hAy_inv := frozenCoeffOp_invariant_mvPolyDegreeLE p.coeffs y
  have hAy_fd : Ay ∈ fdSet n := preserves_totalDegree_mem_fdSet fun d f hf ↦
    mem_mvPolyDegreeLE_iff.mp (hAy_inv d f (mem_mvPolyDegreeLE_iff.mpr hf))
  rw [mem_posGeneratorSet_iff]; refine ⟨hAy_fd, fun t ht f hf x _ ↦ ?_⟩
  let d : ℕ := f.totalDegree; let V := mvPolyDegreeLE n d
  have _ : FiniteDimensional ℝ V := finiteDimensional_mvPolyDegreeLE n d
  let eb := (Module.finBasis ℝ V).equivFun; let e := endToFinCLM V
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ V)) := TauCeti.normedAlgebraRatOfReal
  let ψ : FinCLM (Module.finrank ℝ V) →L[ℝ] FinCLM (Module.finrank ℝ V) :=
    (e.toLinearMap.comp ((freezeEndOnSub d y).comp e.symm.toLinearMap)).toContinuousLinearMap
  have hψ1 : ψ 1 = 1 := by
    simp only [ψ, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      AlgEquiv.toLinearMap_apply, map_one, freezeEndOnSub_one]
  have hψA : ψ (e (A.restrict (hA_inv d))) = e (Ay.restrict (hAy_inv d)) := by
    change e (freezeEndOnSub d y (e.symm (e (A.restrict (hA_inv d))))) =
      e (Ay.restrict (hAy_inv d))
    rw [e.symm_apply_apply, freezeEndOnSub_restrict]; congr 1
    refine LinearMap.ext fun ⟨g, hg⟩ ↦ Subtype.ext ?_
    change frozenCoeffOp (canonicalCoeffs A) y g = frozenCoeffOp p.coeffs y g
    rw [show A = diffOpOfCoeffs p.coeffs from rfl, canonicalCoeffs_diffOpOfCoeffs]
  have hψExp : ∀ s : ℝ, ψ (NormedSpace.exp (s • e (A.restrict (hA_inv d)))) =
      e ((frozenCoeffOp (canonicalCoeffs (fdExp A hA_fd s)) y).restrict
        (frozenCoeffOp_invariant_mvPolyDegreeLE _ y d)) := fun s ↦ by
    rw [exp_endToFinCLM_eq_fdExp hA_fd (hA_inv d) s]
    change e (freezeEndOnSub d y (e.symm (endToFinCLM (mvPolyDegreeLE n d) _))) = _
    rw [show endToFinCLM (mvPolyDegreeLE n d) = e from rfl, e.symm_apply_apply,
      freezeEndOnSub_restrict]
  let MA := e (A.restrict (hA_inv d)); let MAy := e (Ay.restrict (hAy_inv d))
  let u : ℕ → FinCLM (Module.finrank ℝ V) := fun k ↦ ψ (NormedSpace.exp ((t / (k : ℝ)) • MA)) - 1
  have hu_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) • u k) atTop (𝓝 (t • MAy)) := by
    have htend_exp : Tendsto (fun k : ℕ ↦
        (k : ℝ) • (NormedSpace.exp ((t / (k : ℝ)) • MA) - 1)) atTop (𝓝 (t • MA)) := by
      by_cases ht0 : t = 0
      · subst ht0; simp [NormedSpace.exp_zero]
      · have hd0 := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp_smul_const (𝕂 := ℝ) MA 0)
        have hdiv : Tendsto (fun k : ℕ ↦ t / (k : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
          filter_upwards [eventually_ge_atTop 1] with k hk
          exact div_ne_zero ht0 (Nat.cast_ne_zero.mpr (by omega))
        have hbase : Tendsto (fun k : ℕ ↦
            t • ((t / (k : ℝ))⁻¹ • (NormedSpace.exp ((t / (k : ℝ)) • MA) - 1)))
            atTop (𝓝 (t • MA)) := by
          simpa [NormedSpace.exp_zero] using (hd0.comp hdiv).const_smul t
        refine hbase.congr' ?_; filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [smul_smul]; congr 1; field_simp [ht0, hk_ne]
    rw [show t • MAy = ψ (t • MA) from (map_smul ψ t MA).trans (congrArg (t • ·) hψA) |>.symm]
    refine ((ψ.continuous.tendsto _).comp htend_exp).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, u]; rw [map_smul, map_sub, hψ1]
  have hpow_tend := tendsto_one_add_pow_of_tendsto_nsmul hu_tend
  have hpow_eq : ∀ k : ℕ, (1 + u k) ^ k =
      e (((frozenCoeffOp (canonicalCoeffs (fdExp A hA_fd (t / (k : ℝ)))) y) ^ k).restrict
        (pow_mem_of_invariant _ V (frozenCoeffOp_invariant_mvPolyDegreeLE _ y d) k)) := fun k ↦ by
    have h1u : 1 + u k = e ((frozenCoeffOp (canonicalCoeffs (fdExp A hA_fd (t / (k : ℝ))))
        y).restrict (frozenCoeffOp_invariant_mvPolyDegreeLE _ y d)) := by
      dsimp only [u]; rw [hψExp, add_sub_cancel]
    rw [h1u, ← map_pow, ← restrict_pow_eq _ V (frozenCoeffOp_invariant_mvPolyDegreeLE _ y d)]
  let fV : V := ⟨f, mem_mvPolyDegreeLE_iff.mpr le_rfl⟩
  let evalF : FinCLM (Module.finrank ℝ V) → ℝ := fun L ↦
    MvPolynomial.eval x ((eb.symm (L (eb fV)) : V) : Poly n)
  let evalFLin : FinCLM (Module.finrank ℝ V) →ₗ[ℝ] ℝ :=
    { toFun := evalF, map_add' := fun _ _ ↦ by simp [evalF]
      map_smul' := fun c L ↦ by
        dsimp only [evalF]; rw [smul_apply, map_smul, Submodule.coe_smul_of_tower,
          MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul]
        rw [RingHom.id_apply] }
  have heval_lin : Continuous evalF := LinearMap.continuous_of_finiteDimensional evalFLin
  have hev_e : ∀ (T : PolyEnd n) (hT : ∀ g ∈ V, T g ∈ V),
      evalF (e (T.restrict hT)) = MvPolynomial.eval x (T f) := fun T hT ↦ by
    change MvPolynomial.eval x ((eb.symm (eb ((T.restrict hT) (eb.symm (eb fV)))) : V) : Poly n) =
      _
    simp only [LinearEquiv.symm_apply_apply]; rfl
  have hnonneg : ∀ k : ℕ, 0 ≤ evalF ((1 + u k) ^ k) := fun k ↦ by
    rw [hpow_eq k, hev_e]
    have hpos_T := hA_pos (t / (k : ℝ)) (div_nonneg ht (Nat.cast_nonneg k))
    exact (isKPositivityPreserver_pow
      (isPositivityPreserver_frozenCoeffOp_canonicalCoeffs_of_posPreserver hpos_T y) k)
      f hf x trivial
  have hlim_val : evalF (NormedSpace.exp (t • MAy)) =
      MvPolynomial.eval x (fdExp Ay hAy_fd t f) := by
    rw [exp_endToFinCLM_eq_fdExp hAy_fd (hAy_inv d) t, hev_e]
  change 0 ≤ MvPolynomial.eval x (fdExp Ay hAy_fd t f); rw [← hlim_val]
  exact ge_of_tendsto ((heval_lin.tendsto _).comp hpow_tend) (Eventually.of_forall hnonneg)

/-- Equivalence between `diffOpOfCoeffs p.coeffs ∈ posGeneratorSet n` and the
frozen-coefficient condition `∀ y, frozenCoeffOp p.coeffs y ∈ posGeneratorSet n`. -/
theorem posGeneratorSet_diffOpOfCoeffs_iff_frozenCoeffOp (p : DegPreservingDiffSeries n ℝ) :
    diffOpOfCoeffs p.coeffs ∈ posGeneratorSet n ↔
      ∀ y : Fin n → ℝ, frozenCoeffOp p.coeffs y ∈ posGeneratorSet n := by
  refine ⟨frozenCoeffOp_mem_posGeneratorSet_of_mem_posGeneratorSet p, fun h ↦ ?_⟩
  rw [← kPosGeneratorSet_univ] at h ⊢
  exact kPosGeneratorSet_diffOpOfCoeffs_of_frozenCoeffOp isClosed_univ p fun y _ ↦ h y

/-- **Main Theorem (Theorem 135, deg-preserving form)**: for a
degree-preserving differential series `p : DegPreservingDiffSeries n ℝ`, `diffOpOfCoeffs p.coeffs`
generates a positivity preserving semigroup (`∈ posGeneratorSet n`) if and only if at every
$y \in \mathbb{R}^n$ the frozen-coefficient sequence
$(\alpha! p_\alpha(y))_{\alpha \ne 0}$ admits a Lévy–Khintchine representation. -/
theorem posGeneratorSet_diffOpOfCoeffs_iff (p : DegPreservingDiffSeries n ℝ) :
    diffOpOfCoeffs p.coeffs ∈ posGeneratorSet n ↔
      ∀ y : Fin n → ℝ, HasConstCoeffLevyKhintchineRepr
        (fun α ↦ if α = 0 then 0 else
          (multiFactorial α : ℝ) * MvPolynomial.eval y (p.coeffs α)) := by
  rw [posGeneratorSet_diffOpOfCoeffs_iff_frozenCoeffOp]
  exact forall_congr' fun y ↦ frozenCoeffOp_mem_posGeneratorSet_iff p.coeffs y

/-- Any linear operator preserving all degree-bounded subspaces belongs to `posGeneratorSet n`
if and only if its canonical coefficients satisfy the pointwise Lévy–Khintchine
characterization. -/
theorem mem_posGeneratorSet_iff_hasConstCoeffLevyKhintchineRepr_of_preserves_totalDegree
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ (d : ℕ) (f : MvPolynomial (Fin n) ℝ), f.totalDegree ≤ d → (A f).totalDegree ≤ d) :
    A ∈ posGeneratorSet n ↔ ∀ y : Fin n → ℝ, HasConstCoeffLevyKhintchineRepr
      (fun α ↦ if α = 0 then 0 else
        (multiFactorial α : ℝ) * MvPolynomial.eval y (canonicalCoeffs A α)) := by
  obtain ⟨p, rfl⟩ := (preserves_totalDegree_iff_exists_degPreservingDiffSeries A).mp hdeg
  rw [canonicalCoeffs_diffOpOfCoeffs]; exact posGeneratorSet_diffOpOfCoeffs_iff p

private lemma sigmaFinite_of_levyMoments {ν : Measure (Fin n → ℝ)} (hν0 : ν {0} = 0)
    (hν_mom : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) : SigmaFinite ν := by
  by_cases hn : n = 0
  · subst hn
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = {(0 : Fin 0 → ℝ)} := by
      ext x; simp [Subsingleton.elim x 0]
    have : IsFiniteMeasure ν := ⟨by rw [huniv, hν0]; exact ENNReal.zero_lt_top⟩; infer_instance
  · let g : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, (x i) ^ 2
    have hg_int : Integrable g ν := integrable_finsetSum Finset.univ fun i _ ↦
      (hν_mom (Finsupp.single i 2) (by simp)).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Finsupp.single_eq_same, Finset.prod_eq_one fun j hj ↦ by
          simp [(Finset.mem_erase.mp hj).1.symm], mul_one, abs_of_nonneg (sq_nonneg (x i))])
    let s : ℕ → Set (Fin n → ℝ) := fun k ↦ if k = 0 then {0} else {x | (k : ℝ)⁻¹ ≤ g x}
    refine ⟨⟨{ set := s, set_mem := fun _ ↦ trivial, finite := fun k ↦ ?_, spanning := ?_ }⟩⟩
    · by_cases hk : k = 0
      · simp [s, hk, hν0]
      · simp only [s, hk, ↓reduceIte]
        exact hg_int.measure_ge_lt_top (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)))
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; by_cases hx0 : x = 0
      · exact ⟨0, by simp [s, hx0]⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx0 (funext hall)
        have hg_pos : 0 < g x := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hg_pos
        rw [one_div] at hk; refine ⟨k + 1, ?_⟩
        change ((k + 1 : ℕ) : ℝ)⁻¹ ≤ g x; rw [Nat.cast_add, Nat.cast_one]; exact hk.le

private lemma single_add_single_ne_zero (i j : Fin n) :
    Finsupp.single i 1 + Finsupp.single j 1 ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h0
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at hval; omega

/-- **Characterization of Degree-Preserving Generators of Positivity-Preserving Semigroups
(`Main Thm. 6.12`, Theorem 135)**: for $n \in \mathbb{N}$ and a polynomial
coefficient family $a = (a_\alpha)_{\alpha \in \mathbb{N}_0^n}$ with $\deg a_\alpha \le |\alpha|$,
$A = \sum_{\alpha} \frac{a_\alpha}{\alpha!} \partial^\alpha$ belongs to $\mathfrak{d}_+$ if and
only if for every $y \in \mathbb{R}^n$, there exist $b(y) \in \mathbb{R}^n$, a symmetric positive
semidefinite matrix $\Sigma(y) \in \mathbb{R}^{n \times n}$, a scalar $a_0 \in \mathbb{R}$
matching the constant polynomial coefficient, and a $\sigma$-finite measure $\nu_y$ on
$\mathbb{R}^n$ with $\nu_y(\{0\}) = 0$ and $\int_{\mathbb{R}^n} |x^\alpha|\,\mathrm{d}\nu_y(x) <
\infty$ ($|\alpha| \ge 2$) satisfying the pointwise Lévy–Khintchine relations at $y$. -/
theorem mainPosGeneratorsGeneral (n : ℕ) (a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ multiDeg α) :
    diffOpOfCoeffs (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) ∈ posGeneratorSet n ↔
      ∀ y : Fin n → ℝ,
        ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (a₀ : ℝ) (ν : Measure (Fin n → ℝ)),
          SigmaFinite ν ∧ a 0 = MvPolynomial.C a₀ ∧ S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
            (∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
              Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) ∧
            (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
              b i + ∫ x in {x : Fin n → ℝ | 1 ≤ euclideanNorm x}, x i ∂ν) ∧
            (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
              S i j + ∫ x : Fin n → ℝ, x i * x j ∂ν) ∧
            ∀ α : Fin n →₀ ℕ, 3 ≤ multiDeg α →
              MvPolynomial.eval y (a α) = ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν := by
  let p : DegPreservingDiffSeries n ℝ := ⟨fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α,
    fun α ↦ (MvPolynomial.totalDegree_smul_le _ _).trans (ha α)⟩
  have ha_eval : ∀ (y : Fin n → ℝ) (α : Fin n →₀ ℕ), α ≠ 0 →
      (multiFactorial α : ℝ) * MvPolynomial.eval y (p.coeffs α) = MvPolynomial.eval y (a α) :=
    fun y α _ ↦ by dsimp only [p]; rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]
  rw [show diffOpOfCoeffs (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) = diffOpOfCoeffs p.coeffs
      from rfl, posGeneratorSet_diffOpOfCoeffs_iff p]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨_, b, S, ν, hsymm, hS, hν0, hν_mom, h1, h2, h3⟩ :=
      (hasConstCoeffLevyKhintchineRepr_iff _).mp (h y)
    refine ⟨b, S, (a 0).coeff 0, ν, sigmaFinite_of_levyMoments hν0 hν_mom,
      mvPolynomial_eq_C_of_totalDegree_le_zero (by simpa using ha 0),
      hsymm, hS, hν0, hν_mom, fun i ↦ ?_, fun i j ↦ ?_, fun α hα ↦ ?_⟩
    · have hne : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simpa only [hne, ↓reduceIte, ha_eval y _ hne] using h1 i
    · have hne := single_add_single_ne_zero i j
      simpa only [hne, ↓reduceIte, ha_eval y _ hne] using h2 i j
    · have hne : α ≠ 0 := fun h0 ↦ by rw [h0, multiDeg_zero] at hα; omega
      simpa only [hne, ↓reduceIte, ha_eval y α hne] using h3 α hα
  · obtain ⟨b, S, _, ν, _, _, hsymm, hS, hν0, hν_mom, h1, h2, h3⟩ := h y
    refine (hasConstCoeffLevyKhintchineRepr_iff _).mpr ⟨rfl, b, S, ν, hsymm, hS, hν0, hν_mom,
      fun i ↦ ?_, fun i j ↦ ?_, fun α hα ↦ ?_⟩
    · have hne : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simp only [hne, ↓reduceIte, ha_eval y _ hne, h1 i]
    · have hne := single_add_single_ne_zero i j
      simp only [hne, ↓reduceIte, ha_eval y _ hne, h2 i j]
    · have hne : α ≠ 0 := fun h0 ↦ by rw [h0, multiDeg_zero] at hα; omega
      simp only [hne, ↓reduceIte, ha_eval y α hne, h3 α hα]

end PosGeneratorsGeneral

/-! ### 5. Remark 136 and Chapter 10 Problem -/

section RemarkAndProblem

/-- Monomial eigenfunction power identity $(a x\partial_x)^k x^m = (a m)^k x^m$
(Remark 136). -/
theorem smul_eulerDeriv1_pow_X_pow (a : ℝ) (k m : ℕ) :
    ((a • eulerDeriv1) ^ k) (MvPolynomial.X (0 : Fin 1) ^ m) =
      (a * (m : ℝ)) ^ k • (MvPolynomial.X (0 : Fin 1) ^ m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.smul_apply, map_smul,
      eulerDeriv1_X_pow, smul_smul, smul_smul, pow_succ']; congr 1; ring

/-- Explicit semigroup formula $(e^{t a x\partial_x} p)(x) = p(e^{at} x)$
(Remark 136). -/
theorem eval_fdExp_smul_eulerDeriv1 (a t : ℝ) (x : Fin 1 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval x (fdExp (a • eulerDeriv1) (smul_mem_fdSet a eulerDeriv1_mem_fdSet) t p) =
      MvPolynomial.eval (fun _ ↦ Real.exp (a * t) * x 0) p := by
  rw [fdExp_smul_gen eulerDeriv1_mem_fdSet a t, eval_fdExp_eulerDeriv1, mul_comm t a]

/-- **Remark 136 (part 1)**: for every $a \in \mathbb{R}$, $a x\partial_x$
generates a $[0, \infty)$-positivity preserving semigroup. -/
theorem smul_eulerDeriv1_mem_kPosGeneratorSet_Ici (a : ℝ) :
    a • eulerDeriv1 ∈ kPosGeneratorSet {x : Fin 1 → ℝ | 0 ≤ x 0} := by
  rw [mem_kPosGeneratorSet_iff]
  refine ⟨smul_mem_fdSet a eulerDeriv1_mem_fdSet, fun t _ p hp x hx ↦ ?_⟩
  rw [eval_fdExp_smul_eulerDeriv1]; exact hp _ (mul_nonneg (Real.exp_pos _).le hx)

/-- Canonical representation of $x\partial_x$ as a single-term differential operator. -/
theorem eulerDeriv1_eq_diffOpOfCoeffs_single : eulerDeriv1 =
    diffOpOfCoeffs (Pi.single (Finsupp.single (0 : Fin 1) 1) (MvPolynomial.X (0 : Fin 1))) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [eulerDeriv1_apply, diffOpOfCoeffs_single, iterPDeriv_single_one]

/-- Frozen-coefficient formula for $A = a x\partial_x$ at $y$: $A_y = (a y) \partial_x$. -/
theorem frozenCoeffOp_smul_eulerDeriv1 (a : ℝ) (y : Fin 1 → ℝ) :
    frozenCoeffOp (canonicalCoeffs (a • eulerDeriv1)) y =
      (a * y 0) • (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap := by
  have hcanon : canonicalCoeffs (a • eulerDeriv1) =
      a • Pi.single (Finsupp.single (0 : Fin 1) 1) (MvPolynomial.X (0 : Fin 1)) := by
    rw [eulerDeriv1_eq_diffOpOfCoeffs_single, ← diffOpOfCoeffs_smul,
      canonicalCoeffs_diffOpOfCoeffs]
  rw [hcanon]; refine LinearMap.ext fun p ↦ ?_
  rw [frozenCoeffOp_def, diffOpOfCoeffs_eq_sum_le _ p (le_max_left p.totalDegree 1),
    LinearMap.smul_apply, Finset.sum_eq_single (Finsupp.single (0 : Fin 1) 1)]
  · simp [Pi.single_eq_same, MvPolynomial.smul_eq_C_mul]
  · intro α _ hα; simp [Pi.single_eq_of_ne hα]
  · exact fun hn ↦ absurd (mem_multiIndexLe.mpr (by simp)) hn

/-- **Remark 136 (part 2)**: for $a = -1$ and $y = 1$, the frozen-coefficient
operator of $-x\partial_x$ at $y = 1$ equals $-\partial_x$. -/
theorem frozenCoeffOp_neg_eulerDeriv1_one :
    frozenCoeffOp (canonicalCoeffs (-eulerDeriv1)) (fun _ : Fin 1 ↦ (1 : ℝ)) =
      -(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap := by
  rw [← neg_one_smul ℝ eulerDeriv1, frozenCoeffOp_smul_eulerDeriv1, mul_one]
  exact neg_one_smul ℝ ((MvPolynomial.pderiv (R := ℝ) (0 : Fin 1)).toLinearMap)

private lemma fdExp_smul_pderiv_X (c t : ℝ) :
    fdExp (c • (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap) (smul_mem_fdSet c
      (preserves_totalDegree_mem_fdSet fun d p hp ↦ mem_mvPolyDegreeLE_iff.mp
        (pderiv_invariant_mvPolyDegreeLE d p (mem_mvPolyDegreeLE_iff.mpr hp)))) t
      (MvPolynomial.X (0 : Fin 1)) = MvPolynomial.X (0 : Fin 1) + MvPolynomial.C (t * c) := by
  let D : PolyEnd 1 := c • (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap
  have hD_fd : D ∈ fdSet 1 := smul_mem_fdSet c (preserves_totalDegree_mem_fdSet fun d p hp ↦
    mem_mvPolyDegreeLE_iff.mp (pderiv_invariant_mvPolyDegreeLE d p
      (mem_mvPolyDegreeLE_iff.mpr hp)))
  let u : ℝ → Poly 1 := fun s ↦ MvPolynomial.X (0 : Fin 1) + MvPolynomial.C (s * c)
  have hu : IsEvolutionSolution D (MvPolynomial.X (0 : Fin 1)) u := by
    rw [isEvolutionSolution_def]
    have hfun : ∀ α : Fin 1 →₀ ℕ, (fun r ↦ (u r).coeff α) = fun r ↦
        (MvPolynomial.X (0 : Fin 1) : Poly 1).coeff α + (if α = 0 then r * c else 0) :=
      fun α ↦ funext fun r ↦ by simp [u, MvPolynomial.coeff_C, eq_comm]
    refine ⟨by simp [u], fun α s _ ↦ ?_, fun α s ↦ ?_⟩
    · rw [hfun α]; by_cases hα : α = 0
      · simp only [hα, ↓reduceIte]
        exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
      · simp only [hα, ↓reduceIte]; exact analyticAt_const.add analyticAt_const
    · rw [hfun α, show D (u s) = MvPolynomial.C c by
        dsimp only [D, u]; simp [MvPolynomial.smul_eq_C_mul]]
      by_cases hα : α = 0
      · subst hα; simp only [↓reduceIte, MvPolynomial.coeff_C]
        simpa using (hasDerivAt_id s).mul_const c
      · simp only [hα, ↓reduceIte, MvPolynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hα))]
        simpa using hasDerivAt_const s ((MvPolynomial.X (0 : Fin 1) : Poly 1).coeff α)
  exact (eq_fdExp_of_isEvolutionSolution hD_fd hu t).symm

/-- For any negative scalar $c < 0$, $c \partial_x$ does not generate a
$[0, \infty)$-positivity preserving semigroup. -/
theorem smul_pderiv_notMem_kPosGeneratorSet_Ici {c : ℝ} (hc : c < 0) :
    c • (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∉
      kPosGeneratorSet {x : Fin 1 → ℝ | 0 ≤ x 0} := by
  rw [mem_kPosGeneratorSet_iff]; rintro ⟨hfd, hpres⟩
  have hx_mem : MvPolynomial.X (0 : Fin 1) ∈
      MvPolynomial.posCone {x : Fin 1 → ℝ | 0 ≤ x 0} := fun x hx ↦ by simpa using hx
  have hev := hpres 1 zero_le_one (MvPolynomial.X 0) hx_mem 0 (by simp)
  rw [fdExp_smul_pderiv_X c 1, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Pi.zero_apply, zero_add, one_mul] at hev; linarith

/-- **Remark 136 (part 3)**: $-\partial_x \notin \mathfrak{d}_{\mathrm{Pos}([0,
\infty))}$. -/
theorem neg_pderiv_notMem_kPosGeneratorSet_Ici :
    -(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∉
      kPosGeneratorSet {x : Fin 1 → ℝ | 0 ≤ x 0} := by
  rw [← neg_one_smul ℝ]; exact smul_pderiv_notMem_kPosGeneratorSet_Ici (by norm_num)

/-- **Remark 136 (general $a < 0$)**: for every $a < 0$ and $y > 0$, the frozen
operator $(a x \partial_x)_y = (a y)\partial_x$ does not lie in
$\mathfrak{d}_{\mathrm{Pos}([0, \infty))}$. -/
theorem frozenCoeffOp_smul_eulerDeriv1_notMem_kPosGeneratorSet_Ici {a : ℝ} (ha : a < 0)
    {y : Fin 1 → ℝ} (hy : 0 < y 0) : frozenCoeffOp (canonicalCoeffs (a • eulerDeriv1)) y ∉
      kPosGeneratorSet {x : Fin 1 → ℝ | 0 ≤ x 0} := by
  rw [frozenCoeffOp_smul_eulerDeriv1]
  exact smul_pderiv_notMem_kPosGeneratorSet_Ici (mul_neg_of_neg_of_pos ha hy)

/-- Failure of translation invariance of $[0, \infty)$ (Remark 136): the shift
$e^{-\partial_x}$ does not preserve $\mathrm{Pos}([0, \infty))$. -/
theorem translationOp_neg_notMem_conePreserverSet_Ici :
    translationOp (fun _ : Fin 1 ↦ (-1 : ℝ)) ∉
      conePreserverSet (MvPolynomial.posCone {x : Fin 1 → ℝ | 0 ≤ x 0}) := by
  rw [mem_conePreserverSet_iff]; intro hmem
  have hx : MvPolynomial.X (0 : Fin 1) ∈ MvPolynomial.posCone {x : Fin 1 → ℝ | 0 ≤ x 0} :=
    fun z hz ↦ by simpa using hz
  have h0 := hmem (MvPolynomial.X 0) hx 0 (by simp)
  rw [eval_translationOp] at h0; norm_num at h0

/-- **Chapter 10 Problem (part 1)**: on $K = [-1, 1]$, the operator $-x\partial_x$ generates a
$K$-positivity preserving semigroup because $0 < e^{-t} \le 1$ maps $[-1, 1]$ into itself for
all $t \ge 0$. -/
theorem neg_eulerDeriv1_mem_kPosGeneratorSet_Icc :
    -eulerDeriv1 ∈ kPosGeneratorSet {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1} := by
  rw [mem_kPosGeneratorSet_iff]
  refine ⟨neg_mem_fdSet eulerDeriv1_mem_fdSet, fun t ht p hp x hx ↦ ?_⟩
  rw [fdExp_neg_gen eulerDeriv1_mem_fdSet, eval_fdExp_eulerDeriv1]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  obtain ⟨hx1, hx2⟩ := hx; exact hp _ ⟨by nlinarith, by nlinarith⟩

/-- **Chapter 10 Problem (part 2)**: on $K = [-1, 1]$, $-\partial_x$ does not generate a
$K$-positivity preserving semigroup (tested on $f(x) = 1 + x \in \mathrm{Pos}([-1, 1])$ at
$t = 1$ and $x = -1$). -/
theorem neg_pderiv_notMem_kPosGeneratorSet_Icc :
    -(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∉
      kPosGeneratorSet {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1} := by
  rw [mem_kPosGeneratorSet_iff]; rintro ⟨hfd, hpres⟩
  let K : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1) 1}
  let f : Poly 1 := 1 + MvPolynomial.X (0 : Fin 1)
  have hf : f ∈ MvPolynomial.posCone K := fun x hx ↦ by
    change 0 ≤ MvPolynomial.eval x (1 + MvPolynomial.X 0)
    rw [map_add, map_one, MvPolynomial.eval_X]; linarith [hx.1]
  have hev := hpres 1 zero_le_one f hf (fun _ ↦ -1) ⟨le_rfl, by norm_num⟩
  have h1_sol :
      fdExp (-(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap) hfd 1 (1 : Poly 1) = 1 := by
    have hu : IsEvolutionSolution (-(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap) (1 : Poly 1)
        (fun _ ↦ 1) := by
      rw [isEvolutionSolution_def]; refine ⟨rfl, fun α _ _ ↦ analyticAt_const, fun α s ↦ ?_⟩
      simpa using hasDerivAt_const s ((1 : Poly 1).coeff α)
    exact (eq_fdExp_of_isEvolutionSolution hfd hu 1).symm
  have hX_sol : fdExp (-(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap) hfd 1
      (MvPolynomial.X (0 : Fin 1)) = MvPolynomial.X (0 : Fin 1) + MvPolynomial.C (-1) := by
    have hD : (-1 : ℝ) • (MvPolynomial.pderiv (R := ℝ) (0 : Fin 1)).toLinearMap =
        -(MvPolynomial.pderiv (R := ℝ) (0 : Fin 1)).toLinearMap :=
      neg_one_smul ℝ ((MvPolynomial.pderiv (R := ℝ) (0 : Fin 1)).toLinearMap)
    simpa only [hD, one_mul] using fdExp_smul_pderiv_X (-1 : ℝ) 1
  have hf_sol : fdExp (-(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap) hfd 1 f =
      MvPolynomial.X (0 : Fin 1) := by
    dsimp only [f]
    rw [map_add, h1_sol, hX_sol, add_left_comm, ← MvPolynomial.C_1, ← MvPolynomial.C_add]; simp
  rw [hf_sol, MvPolynomial.eval_X] at hev; linarith

/-- **Chapter 10 Problem**: on the compact interval $K = [-1, 1] \subseteq \mathbb{R}$,
$A = -x \partial_x \in \mathfrak{d}$ preserves total degree and generates a $K$-positivity
preserving semigroup, whereas at $y = 1 \in K$ its frozen-coefficient operator $A_1 = -\partial_x$
is not in $\mathfrak{d}_{\mathrm{Pos}(K)}$ (showing the frozen-coefficient characterization of
Theorem 135 and the converse of Theorem 134 fail on $[-1, 1]$). -/
theorem chapter10_problem_counterexample : let K : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1) 1}
    let y : Fin 1 → ℝ := fun _ ↦ 1
    IsClosed K ∧ (-eulerDeriv1 ∈ fdSet 1) ∧ (∀ (d : ℕ) (p : MvPolynomial (Fin 1) ℝ),
      p.totalDegree ≤ d → ((-eulerDeriv1) p).totalDegree ≤ d) ∧
      (-eulerDeriv1 ∈ kPosGeneratorSet K) ∧ y ∈ K ∧
      frozenCoeffOp (canonicalCoeffs (-eulerDeriv1)) y =
        -(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∧
      frozenCoeffOp (canonicalCoeffs (-eulerDeriv1)) y ∉ kPosGeneratorSet K := by
  refine ⟨isClosed_Icc.preimage (continuous_apply 0), neg_mem_fdSet eulerDeriv1_mem_fdSet,
    fun d p hp ↦ mem_mvPolyDegreeLE_iff.mp ((mvPolyDegreeLE 1 d).neg_mem
      (eulerDeriv1_invariant_mvPolyDegreeLE d p (mem_mvPolyDegreeLE_iff.mpr hp))),
    neg_eulerDeriv1_mem_kPosGeneratorSet_Icc, ⟨by norm_num, le_rfl⟩,
    frozenCoeffOp_neg_eulerDeriv1_one, ?_⟩
  rw [frozenCoeffOp_neg_eulerDeriv1_one]; exact neg_pderiv_notMem_kPosGeneratorSet_Icc

end RemarkAndProblem

end Papers.arxiv_2602_10926

end
