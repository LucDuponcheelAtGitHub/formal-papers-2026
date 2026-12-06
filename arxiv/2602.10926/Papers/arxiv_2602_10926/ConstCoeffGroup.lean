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

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Papers.arxiv_2602_10926.OperatorRepresentations
public import Papers.arxiv_2602_10926.SequenceFrechet
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The Group $\mathfrak{D}_c$ and Bounded-Degree Lie Groups $\mathfrak{D}_{c,d}$

Formalization of Chapter 7 (Sections 7.1–7.3, Theorem 102 (i)–(v), and coordinate
polynomiality and continuity in Corollary 103) of Philipp J. di Dio, *Linear Operators on
Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back*
(`arXiv:2602.10926v1`), under standard Lean axioms.

## Source correspondence
* Definition 93: `ConstCoeffSeries`, `constCoeffToPolyOp`, `constCoeffGroupSet`,
  `ConstCoeffGroup`, `constCoeffLieAlg`, `constCoeffNonUnitalSubalgebra`, `constCoeffLieSubalgebra`.
* Theorem 102 (i)–(v) & Corollary 103: `constCoeffLieAlg_mul_mem`,
  `instCommGroupConstCoeffGroup`, `constCoeffGroup_coeff_inv`, `constCoeffExp`, `constCoeffLog`,
  `constCoeffExpMulEquiv`, `hasDerivAt_coeff_constCoeffExp_zero`,
  `constCoeffGroup_{mul,inv,div}_exists_poly`, `constCoeff{Exp,Log}_exists_poly`,
  `instIsTopologicalGroupConstCoeffGroup`, `constCoeffExpHomeomorph`.
* Definition 94, Eq. (28), Lemma 98, Theorem 101:
  `mvPolyDegreeLE`, `restrictDegOp`, `ConstCoeffGroupDeg`, `constCoeffLieAlgDeg`, `iotaDeg`,
  `instCommGroupConstCoeffGroupDeg`, `instIsManifoldConstCoeffGroupDeg`,
  `instLieGroupConstCoeffGroupDeg`, `constCoeffLieAlgDeg_pow_succ_eq_zero`,
  `constCoeffGroupDeg_one_sub_pow_succ_eq_zero`, `expDeg`, `logDeg`, `contDiff_{exp,log}Deg_coord`,
  `hasDerivAt_expDeg_zero`.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter Function MvPolynomial Topology
open scoped ContDiff Manifold MvPowerSeries.WithPiTopology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Formal Constant-Coefficient Operators, $\mathfrak{D}_c$, and $\mathfrak{d}_c$ -/

section ConstCoeffSeriesSection

variable {n : ℕ}

/-- Formal constant-coefficient differential operators $\mathbb{R}[[\partial_1,\dots,\partial_n]]$,
realized canonically on `MvPowerSeries (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
abbrev ConstCoeffSeries (n : ℕ) := MvPowerSeries (Fin n) ℝ

/-- Multi-index degree coincides with `Finsupp.degree`. -/
theorem multiDeg_eq_finsupp_degree (α : Fin n →₀ ℕ) : multiDeg α = α.degree := by
  rw [multiDeg_eq_sum, Finsupp.degree_eq_sum]

/-- The $0$-th coefficient of a formal power series equals `MvPowerSeries.constantCoeff`. -/
theorem coeff_zero_eq_constantCoeff (q : ConstCoeffSeries n) :
    MvPowerSeries.coeff 0 q = MvPowerSeries.constantCoeff q := by rfl

/-- Cauchy product formula:
$(q_1 q_2)_\gamma = \sum_{\alpha \le \gamma} (q_1)_\alpha (q_2)_{\gamma - \alpha}$. -/
theorem constCoeffSeries_coeff_mul (q₁ q₂ : ConstCoeffSeries n) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (q₁ * q₂) =
      ∑ α ∈ Finset.Iic γ, MvPowerSeries.coeff α q₁ * MvPowerSeries.coeff (γ - α) q₂ := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ Finset.mem_Iic.mpr (by rw [← Finset.mem_antidiagonal.mp hp]; exact le_self_add))
    (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h (add_left_cancel (by
      rw [Finset.mem_antidiagonal.mp hp₁, ← Finset.mem_antidiagonal.mp hp₂, h])))
    (fun α hα ↦ ⟨(α, γ - α),
      Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (Finset.mem_Iic.mp hα)), rfl⟩)
    (fun p hp ↦ by rw [← Finset.mem_antidiagonal.mp hp, add_tsub_cancel_left])

/-- If `constantCoeff a = 0`, every coefficient of `a ^ k` with total degree `< k` vanishes. -/
theorem coeff_pow_eq_zero_of_multiDeg_lt {a : ConstCoeffSeries n}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    ∀ (k : ℕ) (γ : Fin n →₀ ℕ), multiDeg γ < k → MvPowerSeries.coeff γ (a ^ k) = 0 := by
  intro k; induction k with
  | zero => intro γ hγ; exact absurd hγ (Nat.not_lt_zero _)
  | succ k ih =>
    intro γ hγ; rw [pow_succ', constCoeffSeries_coeff_mul]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    by_cases hα0 : α = 0
    · subst hα0; rw [coeff_zero_eq_constantCoeff, ha, zero_mul]
    · have hle := multiDeg_le_of_le (Finset.mem_Iic.mp hα)
      have hpos : 0 < multiDeg α :=
        Nat.pos_of_ne_zero fun h ↦ hα0 ((multiDeg_eq_zero_iff α).mp h)
      have hsub := multiDeg_sub_of_le (Finset.mem_Iic.mp hα)
      rw [ih (γ - α) (by omega), mul_zero]

/-- Faithful algebra homomorphism $\mathbb{R}[[\partial_1,\dots,\partial_n]] \hookrightarrow
\mathrm{End}_{\mathbb{R}}(\mathbb{R}[x_1,\dots,x_n])$. -/
@[nolint defsWithUnderscore]
noncomputable def constCoeffToPolyOp (n : ℕ) :
    ConstCoeffSeries n →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun q := diffOpOfCoeffs (fun α ↦ C (MvPowerSeries.coeff α q))
  map_one' := LinearMap.ext fun p ↦ by
    rw [diffOpOfCoeffs_apply, one_apply_eq_self, Finset.sum_eq_single 0]
    · simp
    · intro α _ hα; rw [MvPowerSeries.coeff_one, ite_eq_right hα, map_zero, zero_mul]
    · intro h0; exact absurd (mem_multiIndexLe.mpr (by simp)) h0
  map_mul' q₁ q₂ := by
    change diffOpOfCoeffs _ = (diffOpOfCoeffs _).comp (diffOpOfCoeffs _)
    rw [diffOpOfCoeffs_const_comp]; congr 1; funext γ; rw [constCoeffSeries_coeff_mul]
  map_zero' := by
    change diffOpOfCoeffs (fun α ↦ C (MvPowerSeries.coeff α (0 : ConstCoeffSeries n))) = 0
    simp only [map_zero]; exact diffOpOfCoeffs_zero
  map_add' q₁ q₂ := by
    change diffOpOfCoeffs _ = diffOpOfCoeffs _ + diffOpOfCoeffs _
    rw [← diffOpOfCoeffs_add]; congr 1; funext α; simp [map_add]
  commutes' r := LinearMap.ext fun p ↦ by
    change diffOpOfCoeffs (fun α ↦ C (MvPowerSeries.coeff α (MvPowerSeries.C r))) p = r • p
    rw [diffOpOfCoeffs_apply, Finset.sum_eq_single 0]
    · simp [smul_eq_C_mul]
    · intro α _ hα; rw [MvPowerSeries.coeff_C, ite_eq_right hα, map_zero, zero_mul]
    · intro h0; exact absurd (mem_multiIndexLe.mpr (by simp)) h0

@[simp, grind =]
theorem constCoeffToPolyOp_apply (q : ConstCoeffSeries n) (p : MvPolynomial (Fin n) ℝ) :
    constCoeffToPolyOp n q p = diffOpOfCoeffs (fun α ↦ C (MvPowerSeries.coeff α q)) p := by rfl

/-- Constant-term extraction: $[x^0](q(\partial) x^\alpha) = \alpha!\, q_\alpha$. -/
theorem coeff_zero_constCoeffToPolyOp_monomial_one (q : ConstCoeffSeries n) (α : Fin n →₀ ℕ) :
    (constCoeffToPolyOp n q (monomial α 1)).coeff 0 =
      (multiFactorial α : ℝ) * MvPowerSeries.coeff α q := by
  rw [constCoeffToPolyOp_apply, diffOpOfCoeffs_monomial_one, MvPolynomial.coeff_sum,
    Finset.sum_eq_single α]
  · rw [iterPDeriv_monomial_one_self, ← map_mul, coeff_zero_C, mul_comm]
  · intro β hβ hβα
    have hle : β ≤ α := Finset.mem_Iic.mp hβ
    have hne : α - β ≠ 0 := fun h0 ↦ hβα (le_antisymm hle (tsub_eq_zero_iff_le.mp h0))
    rw [iterPDeriv_monomial, ite_eq_left hle, ← smul_eq_C_mul, coeff_smul, coeff_monomial,
      ite_eq_right hne, smul_zero]
  · intro hα; exact absurd (Finset.mem_Iic.mpr le_rfl) hα

/-- Injectivity of `constCoeffToPolyOp n`. -/
theorem constCoeffToPolyOp_injective (n : ℕ) : Function.Injective (constCoeffToPolyOp n) := by
  intro q₁ q₂ h; ext α
  have h0 := congrArg (fun T : Module.End ℝ (MvPolynomial (Fin n) ℝ) ↦
    (T (monomial α 1)).coeff 0) h
  rw [coeff_zero_constCoeffToPolyOp_monomial_one, coeff_zero_constCoeffToPolyOp_monomial_one] at h0
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)) h0

/-- Constant-coefficient operators preserve total-degree bounds. -/
theorem constCoeffToPolyOp_preserves_totalDegree (q : ConstCoeffSeries n) (d : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    (constCoeffToPolyOp n q p).totalDegree ≤ d := by
  rw [constCoeffToPolyOp_apply, diffOpOfCoeffs_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦ (totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact ((totalDegree_iterPDeriv_le α p).trans (Nat.sub_le _ _)).trans hp

/-- The subset $\mathfrak{D}_c = \{q \in \mathbb{R}[[\partial_1,\dots,\partial_n]] \mid
q_0 = 1\}$. -/
@[nolint defsWithUnderscore]
def constCoeffGroupSet (n : ℕ) : Set (ConstCoeffSeries n) :=
  {q | MvPowerSeries.constantCoeff q = 1}

@[simp, grind =]
theorem mem_constCoeffGroupSet_iff {q : ConstCoeffSeries n} :
    q ∈ constCoeffGroupSet n ↔ MvPowerSeries.constantCoeff q = 1 := by exact Iff.rfl

/-- `constCoeffGroupSet n` is closed in the Fréchet topology. -/
theorem isClosed_constCoeffGroupSet (n : ℕ) : IsClosed (constCoeffGroupSet n) :=
  isClosed_eq (MvPowerSeries.WithPiTopology.continuous_constantCoeff ℝ) continuous_const

/-- The group $\mathfrak{D}_c$ of formal constant-coefficient operators with constant term $1$. -/
@[ext]
structure ConstCoeffGroup (n : ℕ) where
  /-- Underlying formal power series in $\mathbb{R}[[\partial_1,\dots,\partial_n]]$. -/
  val : ConstCoeffSeries n
  /-- Normalization $q_0 = 1$. -/
  constantCoeff_eq_one : MvPowerSeries.constantCoeff val = 1

attribute [nolint defsWithUnderscore] ConstCoeffGroup.val

/-- The Lie algebra $\mathfrak{d}_c = \{a \mid a_0 = 0\}$ as a real submodule of
`ConstCoeffSeries n`. -/
@[expose, nolint defsWithUnderscore]
def constCoeffLieAlg (n : ℕ) : Submodule ℝ (ConstCoeffSeries n) where
  carrier := {a | MvPowerSeries.constantCoeff a = 0}
  add_mem' ha hb := by
    change MvPowerSeries.constantCoeff (_ + _) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := MvPowerSeries.constantCoeff_zero
  smul_mem' r a ha := by
    change MvPowerSeries.constantCoeff (r • a) = 0
    rw [MvPowerSeries.constantCoeff_smul, ha, smul_zero]

@[simp, grind =]
theorem mem_constCoeffLieAlg_iff {a : ConstCoeffSeries n} :
    a ∈ constCoeffLieAlg n ↔ MvPowerSeries.constantCoeff a = 0 := by exact Iff.rfl

/-- `constCoeffLieAlg n` is closed in the Fréchet topology. -/
theorem isClosed_constCoeffLieAlg (n : ℕ) :
    IsClosed (constCoeffLieAlg n : Set (ConstCoeffSeries n)) :=
  isClosed_eq (MvPowerSeries.WithPiTopology.continuous_constantCoeff ℝ) continuous_const

/-- `constCoeffLieAlg n` is closed under multiplication. -/
theorem constCoeffLieAlg_mul_mem {a b : ConstCoeffSeries n}
    (ha : a ∈ constCoeffLieAlg n) (hb : b ∈ constCoeffLieAlg n) :
    a * b ∈ constCoeffLieAlg n := by
  rw [mem_constCoeffLieAlg_iff, map_mul, mem_constCoeffLieAlg_iff.mp ha,
    mem_constCoeffLieAlg_iff.mp hb, mul_zero]

/-- `constCoeffLieAlg n` as a commutative non-unital subalgebra of `ConstCoeffSeries n`. -/
@[nolint defsWithUnderscore]
def constCoeffNonUnitalSubalgebra (n : ℕ) : NonUnitalSubalgebra ℝ (ConstCoeffSeries n) where
  toSubmodule := constCoeffLieAlg n
  mul_mem' ha hb := constCoeffLieAlg_mul_mem ha hb

/-- `constCoeffLieAlg n` as an abelian Lie subalgebra of `ConstCoeffSeries n`. -/
@[nolint defsWithUnderscore]
def constCoeffLieSubalgebra (n : ℕ) : LieSubalgebra ℝ (ConstCoeffSeries n) where
  toSubmodule := constCoeffLieAlg n
  lie_mem' {x y} hx hy := by
    rw [LieRing.of_associative_ring_bracket]
    exact sub_mem (constCoeffLieAlg_mul_mem hx hy) (constCoeffLieAlg_mul_mem hy hx)

/-- The Lie bracket on `constCoeffLieSubalgebra n` is identically zero. -/
instance instIsLieAbelianConstCoeffLieSubalgebra (n : ℕ) :
    IsLieAbelian (constCoeffLieSubalgebra n) :=
  ⟨fun x y ↦ Subtype.ext (by
    change ⁅x.1, y.1⁆ = 0; rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])⟩

/-- Commutative group structure on $\mathfrak{D}_c$. -/
@[nolint defsWithUnderscore]
noncomputable instance instCommGroupConstCoeffGroup (n : ℕ) :
    CommGroup (ConstCoeffGroup n) where
  one := ⟨1, MvPowerSeries.constantCoeff_one⟩
  mul S T := ⟨S.val * T.val, by
    rw [map_mul, S.constantCoeff_eq_one, T.constantCoeff_eq_one, mul_one]⟩
  inv T := ⟨T.val⁻¹, by rw [MvPowerSeries.constantCoeff_inv, T.constantCoeff_eq_one, inv_one]⟩
  mul_assoc S T U := ConstCoeffGroup.ext (mul_assoc S.val T.val U.val)
  one_mul T := ConstCoeffGroup.ext (one_mul T.val)
  mul_one T := ConstCoeffGroup.ext (mul_one T.val)
  inv_mul_cancel T := ConstCoeffGroup.ext (MvPowerSeries.inv_mul_cancel T.val
    (by rw [T.constantCoeff_eq_one]; exact one_ne_zero))
  mul_comm S T := ConstCoeffGroup.ext (mul_comm S.val T.val)

@[simp, grind =]
theorem constCoeffGroup_one_val : (1 : ConstCoeffGroup n).val = 1 := by rfl
@[simp, grind =]
theorem constCoeffGroup_mul_val (S T : ConstCoeffGroup n) : (S * T).val = S.val * T.val := by rfl
@[simp, grind =]
theorem constCoeffGroup_inv_val (T : ConstCoeffGroup n) : (T⁻¹).val = T.val⁻¹ := by rfl

/-- Triangular recursion for inversion in $\mathfrak{D}_c$: for $\gamma \ne 0$,
$(T^{-1})_\gamma = -\sum_{0 < \alpha \le \gamma} T_\alpha (T^{-1})_{\gamma - \alpha}$. -/
theorem constCoeffGroup_coeff_inv (T : ConstCoeffGroup n) {γ : Fin n →₀ ℕ} (hγ : γ ≠ 0) :
    MvPowerSeries.coeff γ (T⁻¹).val =
      - ∑ α ∈ (Finset.Iic γ).erase 0,
          MvPowerSeries.coeff α T.val * MvPowerSeries.coeff (γ - α) (T⁻¹).val := by
  have hmul : MvPowerSeries.coeff γ (T.val * (T⁻¹).val) = 0 := by
    have h1 : T.val * (T⁻¹).val = 1 := congrArg ConstCoeffGroup.val (mul_inv_cancel T)
    rw [h1, MvPowerSeries.coeff_one, ite_eq_right hγ]
  have h0 : (0 : Fin n →₀ ℕ) ∈ Finset.Iic γ := Finset.mem_Iic.mpr zero_le
  rw [constCoeffSeries_coeff_mul, ← Finset.add_sum_erase _ _ h0, coeff_zero_eq_constantCoeff,
    T.constantCoeff_eq_one, one_mul, tsub_zero] at hmul
  linarith

/-- Product (Fréchet) topology on `ConstCoeffGroup n`. -/
@[nolint defsWithUnderscore]
instance instTopologicalSpaceConstCoeffGroup (n : ℕ) : TopologicalSpace (ConstCoeffGroup n) :=
  TopologicalSpace.induced ConstCoeffGroup.val inferInstance

/-- Convergence in `ConstCoeffGroup n` is equivalent to coordinatewise convergence. -/
theorem constCoeffGroup_tendsto_iff {ι : Type*} {f : ι → ConstCoeffGroup n} {l : Filter ι}
    {T : ConstCoeffGroup n} :
    Tendsto f l (𝓝 T) ↔
      ∀ α : Fin n →₀ ℕ,
        Tendsto (fun i ↦ MvPowerSeries.coeff α (f i).val) l (𝓝 (MvPowerSeries.coeff α T.val)) := by
  rw [nhds_induced, tendsto_comap_iff, Function.comp_def,
    MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]

/-- Continuity into `ConstCoeffGroup n` is equivalent to continuity of all coordinates. -/
theorem continuous_to_constCoeffGroup_iff {X : Type*} [TopologicalSpace X]
    {f : X → ConstCoeffGroup n} :
    Continuous f ↔ ∀ α : Fin n →₀ ℕ, Continuous fun x ↦ MvPowerSeries.coeff α (f x).val := by
  rw [continuous_iff_continuousAt]
  exact ⟨fun hf α ↦ (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α).comp
      (continuous_induced_dom.comp (continuous_iff_continuousAt.mpr hf)),
    fun h x ↦ constCoeffGroup_tendsto_iff.mpr fun α ↦ (h α).continuousAt⟩

/-! ### 2. Exponential, Logarithm, Polynomial Coordinates, and Continuity on $\mathfrak{D}_c$ -/

/-- Coefficient formula for `MvPowerSeries.formalExp` when `constantCoeff a = 0`. -/
theorem coeff_formalExp_eq_sum {a : ConstCoeffSeries n}
    (ha : MvPowerSeries.constantCoeff a = 0) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (MvPowerSeries.formalExp a) =
      ∑ k ∈ Finset.range (multiDeg γ + 1), (k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ (a ^ k) := by
  rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero ha),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (multiDeg γ + 1))]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_exp]; simp [smul_eq_mul]
  · intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; push Not at hge
    exact hk (by simp [coeff_pow_eq_zero_of_multiDeg_lt ha k γ (Nat.lt_of_succ_le hge)])

/-- Coefficient formula for `MvPowerSeries.formalLog` when `constantCoeff u = 1`. -/
theorem coeff_formalLog_eq_sum {u : ConstCoeffSeries n}
    (hu : MvPowerSeries.constantCoeff u = 1) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (MvPowerSeries.formalLog u) =
      - ∑ k ∈ Finset.Icc 1 (multiDeg γ), (k : ℝ)⁻¹ * MvPowerSeries.coeff γ ((1 - u) ^ k) := by
  have hsub0 : MvPowerSeries.constantCoeff (u - 1) = 0 := by
    rw [map_sub, hu, MvPowerSeries.constantCoeff_one, sub_self]
  rw [MvPowerSeries.formalLog_def, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero hsub0),
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 (multiDeg γ))]
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    rw [PowerSeries.coeff_log, ite_eq_right hk0,
      show (u - 1) ^ k = (-1 : ℝ) ^ k • (1 - u) ^ k by
        rw [show u - 1 = (-1 : ℝ) • (1 - u) by simp [neg_sub], smul_pow],
      map_smul, smul_eq_mul, smul_eq_mul]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    calc ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) * ((-1 : ℝ) ^ k * MvPowerSeries.coeff γ ((1 - u) ^ k))
        = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) *
            ((k : ℝ)⁻¹ * MvPowerSeries.coeff γ ((1 - u) ^ k)) := by ring
      _ = -((k : ℝ)⁻¹ * MvPowerSeries.coeff γ ((1 - u) ^ k)) := by rw [hsign]; ring
  · intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨by by_contra h0; have hk0 : k = 0 := by omega
               subst hk0; exact hk (by simp [PowerSeries.coeff_log]),
      by by_contra hgt; push Not at hgt
         exact hk (by simp [coeff_pow_eq_zero_of_multiDeg_lt hsub0 k γ hgt])⟩

/-- The exponential map $\exp : \mathfrak{d}_c \to \mathfrak{D}_c$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def constCoeffExp (A : constCoeffLieAlg n) : ConstCoeffGroup n :=
  ⟨MvPowerSeries.formalExp A.1,
    MvPowerSeries.constantCoeff_formalExp (mem_constCoeffLieAlg_iff.mp A.2)⟩

theorem constCoeffExp_val (A : constCoeffLieAlg n) :
    (constCoeffExp A).val = MvPowerSeries.formalExp A.1 := by rfl

/-- The logarithm map $\log : \mathfrak{D}_c \to \mathfrak{d}_c$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def constCoeffLog (T : ConstCoeffGroup n) : constCoeffLieAlg n :=
  ⟨MvPowerSeries.formalLog T.val,
    mem_constCoeffLieAlg_iff.mpr (MvPowerSeries.constantCoeff_formalLog T.constantCoeff_eq_one)⟩

theorem constCoeffLog_val (T : ConstCoeffGroup n) :
    (constCoeffLog T).1 = MvPowerSeries.formalLog T.val := by rfl

/-- Coefficient formula for `constCoeffExp`. -/
theorem coeff_constCoeffExp (A : constCoeffLieAlg n) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (constCoeffExp A).val =
      ∑ k ∈ Finset.range (multiDeg γ + 1), (k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ (A.1 ^ k) :=
  coeff_formalExp_eq_sum (mem_constCoeffLieAlg_iff.mp A.2) γ

/-- Coefficient formula for `constCoeffLog`. -/
theorem coeff_constCoeffLog (T : ConstCoeffGroup n) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (constCoeffLog T).1 =
      - ∑ k ∈ Finset.Icc 1 (multiDeg γ), (k : ℝ)⁻¹ * MvPowerSeries.coeff γ ((1 - T.val) ^ k) :=
  coeff_formalLog_eq_sum T.constantCoeff_eq_one γ

/-- Fréchet-topology convergence of $\sum_{k=0}^\infty \frac{A^k}{k!} = \exp A$. -/
theorem hasSum_constCoeffExp (A : constCoeffLieAlg n) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • A.1 ^ k) (constCoeffExp A).val := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro γ; rw [coeff_constCoeffExp]
  have hsum : (∑ k ∈ Finset.range (multiDeg γ + 1),
      MvPowerSeries.coeff γ ((k.factorial : ℝ)⁻¹ • A.1 ^ k)) = _ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range (multiDeg γ + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; rw [map_smul, smul_eq_mul,
    coeff_pow_eq_zero_of_multiDeg_lt (mem_constCoeffLieAlg_iff.mp A.2) k γ (Nat.lt_of_succ_le hk),
    mul_zero]

/-- Fréchet-topology convergence of $-\sum_{k=1}^\infty \frac{(1 - T)^k}{k} = \log T$. -/
theorem hasSum_constCoeffLog (T : ConstCoeffGroup n) :
    HasSum (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℝ)⁻¹ • (1 - T.val) ^ (k + 1))) (constCoeffLog T).1 := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro γ
  have h1T : MvPowerSeries.constantCoeff (1 - T.val) = 0 := by
    rw [map_sub, MvPowerSeries.constantCoeff_one, T.constantCoeff_eq_one, sub_self]
  have hsum : (∑ k ∈ Finset.range (multiDeg γ),
      MvPowerSeries.coeff γ (-(((k + 1 : ℕ) : ℝ)⁻¹ • (1 - T.val) ^ (k + 1)))) =
      MvPowerSeries.coeff γ (constCoeffLog T).1 := by
    rw [coeff_constCoeffLog, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun k _ ↦ by simp [map_neg, map_smul, smul_eq_mul])
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero (s := Finset.range (multiDeg γ)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [map_neg, map_smul, smul_eq_mul,
    coeff_pow_eq_zero_of_multiDeg_lt h1T (k + 1) γ (Nat.lt_succ_of_le hk), mul_zero, neg_zero]

@[simp, grind =]
theorem constCoeffExp_constCoeffLog (T : ConstCoeffGroup n) :
    constCoeffExp (constCoeffLog T) = T :=
  ConstCoeffGroup.ext (MvPowerSeries.formalExp_formalLog T.constantCoeff_eq_one)

@[simp, grind =]
theorem constCoeffLog_constCoeffExp (A : constCoeffLieAlg n) :
    constCoeffLog (constCoeffExp A) = A :=
  Subtype.ext (MvPowerSeries.formalLog_formalExp (mem_constCoeffLieAlg_iff.mp A.2))

/-- Bijectivity of `constCoeffExp`. -/
theorem constCoeffExp_bijective (n : ℕ) : Function.Bijective (constCoeffExp (n := n)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨constCoeffLog, constCoeffLog_constCoeffExp, constCoeffExp_constCoeffLog⟩

/-- Bijectivity of `constCoeffLog`. -/
theorem constCoeffLog_bijective (n : ℕ) : Function.Bijective (constCoeffLog (n := n)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨constCoeffExp, constCoeffExp_constCoeffLog, constCoeffLog_constCoeffExp⟩

/-- Homomorphism law $\exp(A + B) = \exp(A)\exp(B)$ on $\mathfrak{d}_c$. -/
theorem constCoeffExp_add (A B : constCoeffLieAlg n) :
    constCoeffExp (A + B) = constCoeffExp A * constCoeffExp B :=
  ConstCoeffGroup.ext (MvPowerSeries.formalExp_add (mem_constCoeffLieAlg_iff.mp A.2)
    (mem_constCoeffLieAlg_iff.mp B.2))

/-- Homomorphism law $\log(ST) = \log(S) + \log(T)$ on $\mathfrak{D}_c$. -/
theorem constCoeffLog_mul (S T : ConstCoeffGroup n) :
    constCoeffLog (S * T) = constCoeffLog S + constCoeffLog T :=
  Subtype.ext (MvPowerSeries.formalLog_mul S.constantCoeff_eq_one T.constantCoeff_eq_one)

/-- Multiplicative group isomorphism `Multiplicative (constCoeffLieAlg n) ≃* ConstCoeffGroup n`.
-/
@[nolint defsWithUnderscore]
noncomputable def constCoeffExpMulEquiv (n : ℕ) :
    Multiplicative (constCoeffLieAlg n) ≃* ConstCoeffGroup n where
  toFun A := constCoeffExp (Multiplicative.toAdd A)
  invFun T := Multiplicative.ofAdd (constCoeffLog T)
  left_inv A := by
    change Multiplicative.ofAdd (constCoeffLog (constCoeffExp (Multiplicative.toAdd A))) = A
    rw [constCoeffLog_constCoeffExp, ofAdd_toAdd]
  right_inv := constCoeffExp_constCoeffLog
  map_mul' A B := constCoeffExp_add (Multiplicative.toAdd A) (Multiplicative.toAdd B)

/-- Coordinatewise derivative at $t = 0$:
$\left.\frac{d}{dt}\right|_{t=0} (\exp(t u))_\gamma = u_\gamma$. -/
theorem hasDerivAt_coeff_constCoeffExp_zero (u : constCoeffLieAlg n) (γ : Fin n →₀ ℕ) :
    HasDerivAt (fun t : ℝ ↦ MvPowerSeries.coeff γ (constCoeffExp (t • u)).val)
      (MvPowerSeries.coeff γ u.1) 0 := by
  have hfun : (fun t : ℝ ↦ MvPowerSeries.coeff γ (constCoeffExp (t • u)).val) =
      fun t ↦ ∑ k ∈ Finset.range (multiDeg γ + 1),
        ((k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ (u.1 ^ k)) * t ^ k := funext fun t ↦ by
    rw [coeff_constCoeffExp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ ((t • u.1) ^ k) = _
    rw [smul_pow, map_smul, smul_eq_mul]; ring
  rw [hfun]
  have hderiv := HasDerivAt.fun_sum (u := Finset.range (multiDeg γ + 1)) fun k _ ↦
    (hasDerivAt_pow k (0 : ℝ)).const_mul ((k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ (u.1 ^ k))
  have hval : (∑ k ∈ Finset.range (multiDeg γ + 1),
      ((k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ (u.1 ^ k)) * ((k : ℝ) * (0 : ℝ) ^ (k - 1))) =
      MvPowerSeries.coeff γ u.1 := by
    by_cases hγ0 : γ = 0
    · subst hγ0; have hu0 : MvPowerSeries.coeff 0 u.1 = 0 := mem_constCoeffLieAlg_iff.mp u.2
      simp [hu0]
    · have hpos : 1 ≤ multiDeg γ :=
        Nat.pos_of_ne_zero fun h ↦ hγ0 ((multiDeg_eq_zero_iff γ).mp h)
      rw [Finset.sum_eq_single 1]; · simp
      · intro k _ hk1; rcases k with _ | _ | k <;> simp_all
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  rwa [hval] at hderiv

private theorem coeff_pow_exists_poly (n d : ℕ) :
    ∀ (k : ℕ) (γ : Fin n →₀ ℕ), multiDeg γ ≤ d →
      ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ d} ℝ, ∀ q : ConstCoeffSeries n,
        MvPowerSeries.coeff γ (q ^ k) =
          MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 q) P := by
  intro k; induction k with
  | zero =>
    intro γ _; refine ⟨if γ = 0 then 1 else 0, fun q ↦ ?_⟩
    rw [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> simp
  | succ k ih =>
    intro γ hγle
    have hex : ∀ α ∈ Finset.Iic γ, ∃ P : MvPolynomial {β : Fin n →₀ ℕ // multiDeg β ≤ d} ℝ,
        ∀ q : ConstCoeffSeries n, MvPowerSeries.coeff (γ - α) (q ^ k) =
          MvPolynomial.eval (fun β ↦ MvPowerSeries.coeff β.1 q) P := fun α _ ↦
      ih (γ - α) ((multiDeg_le_of_le tsub_le_self).trans hγle)
    choose P hP using hex
    refine ⟨∑ α ∈ (Finset.Iic γ).attach,
      MvPolynomial.X ⟨α.1, (multiDeg_le_of_le (Finset.mem_Iic.mp α.2)).trans hγle⟩ *
        P α.1 α.2, fun q ↦ ?_⟩
    rw [pow_succ', constCoeffSeries_coeff_mul, map_sum, ← Finset.sum_attach (Finset.Iic γ)]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, eval_X, hP α.1 α.2 q]

/-- Polynomial coordinate formula for multiplication in `ConstCoeffGroup n`. -/
theorem constCoeffGroup_mul_exists_poly (γ : Fin n →₀ ℕ) :
    ∃ P : MvPolynomial ({α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ⊕
        {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ}) ℝ,
      ∀ S T : ConstCoeffGroup n, MvPowerSeries.coeff γ (S * T).val = MvPolynomial.eval
        (Sum.elim (fun α ↦ MvPowerSeries.coeff α.1 S.val)
          (fun α ↦ MvPowerSeries.coeff α.1 T.val)) P := by
  refine ⟨∑ α ∈ (Finset.Iic γ).attach,
    MvPolynomial.X (Sum.inl ⟨α.1, multiDeg_le_of_le (Finset.mem_Iic.mp α.2)⟩) *
      MvPolynomial.X (Sum.inr ⟨γ - α.1, multiDeg_le_of_le tsub_le_self⟩), fun S T ↦ ?_⟩
  rw [constCoeffGroup_mul_val, constCoeffSeries_coeff_mul, map_sum,
    ← Finset.sum_attach (Finset.Iic γ)]
  exact Finset.sum_congr rfl fun α _ ↦ by simp

/-- Polynomial coordinate formula for inversion in `ConstCoeffGroup n`. -/
theorem constCoeffGroup_inv_exists_poly (γ : Fin n →₀ ℕ) :
    ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ℝ,
      ∀ T : ConstCoeffGroup n, MvPowerSeries.coeff γ (T⁻¹).val =
        MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 T.val) P := by
  suffices h : ∀ (d k : ℕ) (β : Fin n →₀ ℕ), multiDeg β ≤ d → multiDeg β ≤ k →
      ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ d} ℝ, ∀ T : ConstCoeffGroup n,
        MvPowerSeries.coeff β (T⁻¹).val =
          MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 T.val) P from
    h (multiDeg γ) (multiDeg γ) γ le_rfl le_rfl
  intro d k; induction k with
  | zero =>
    intro β _ hβk; have h0 : β = 0 := (multiDeg_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβk)
    subst h0
    exact ⟨1, fun T ↦ by rw [map_one, coeff_zero_eq_constantCoeff, (T⁻¹).constantCoeff_eq_one]⟩
  | succ k ih =>
    intro β hβd hβk; by_cases hβ0 : β = 0
    · subst hβ0; exact ih 0 hβd (by simp)
    · have hex : ∀ α ∈ (Finset.Iic β).erase 0,
          ∃ P : MvPolynomial {δ : Fin n →₀ ℕ // multiDeg δ ≤ d} ℝ,
            ∀ T : ConstCoeffGroup n, MvPowerSeries.coeff (β - α) (T⁻¹).val =
              MvPolynomial.eval (fun δ ↦ MvPowerSeries.coeff δ.1 T.val) P := fun α hα ↦ by
        have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
        have hpos : 0 < multiDeg α :=
          Nat.pos_of_ne_zero fun h ↦ hα0 ((multiDeg_eq_zero_iff α).mp h)
        have hsub := multiDeg_sub_of_le (Finset.mem_Iic.mp (Finset.mem_erase.mp hα).2)
        exact ih (β - α) ((multiDeg_le_of_le tsub_le_self).trans hβd) (by omega)
      choose P hP using hex
      refine ⟨- ∑ α ∈ ((Finset.Iic β).erase 0).attach,
        MvPolynomial.X ⟨α.1, (multiDeg_le_of_le (Finset.mem_Iic.mp
          (Finset.mem_erase.mp α.2).2)).trans hβd⟩ * P α.1 α.2, fun T ↦ ?_⟩
      rw [constCoeffGroup_coeff_inv T hβ0, map_neg, map_sum,
        ← Finset.sum_attach ((Finset.Iic β).erase 0)]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, eval_X, hP α.1 α.2 T])

/-- Polynomial coordinate formula for division `(S * T⁻¹)_γ` in `ConstCoeffGroup n`. -/
theorem constCoeffGroup_div_exists_poly (γ : Fin n →₀ ℕ) :
    ∃ P : MvPolynomial ({α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ⊕
        {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ}) ℝ,
      ∀ S T : ConstCoeffGroup n, MvPowerSeries.coeff γ (S * T⁻¹).val = MvPolynomial.eval
        (Sum.elim (fun α ↦ MvPowerSeries.coeff α.1 S.val)
          (fun α ↦ MvPowerSeries.coeff α.1 T.val)) P := by
  have hex : ∀ α ∈ Finset.Iic γ, ∃ P : MvPolynomial {β : Fin n →₀ ℕ // multiDeg β ≤ multiDeg γ} ℝ,
      ∀ T : ConstCoeffGroup n, MvPowerSeries.coeff (γ - α) (T⁻¹).val =
        MvPolynomial.eval (fun β ↦ MvPowerSeries.coeff β.1 T.val) P := fun α _ ↦ by
    obtain ⟨Q, hQ⟩ := constCoeffGroup_inv_exists_poly (γ - α)
    let emb : {β : Fin n →₀ ℕ // multiDeg β ≤ multiDeg (γ - α)} →
        {β : Fin n →₀ ℕ // multiDeg β ≤ multiDeg γ} :=
      fun β ↦ ⟨β.1, β.2.trans (multiDeg_le_of_le tsub_le_self)⟩
    exact ⟨MvPolynomial.rename emb Q, fun T ↦ by rw [MvPolynomial.eval_rename, hQ T]; rfl⟩
  choose P hP using hex
  refine ⟨∑ α ∈ (Finset.Iic γ).attach,
    MvPolynomial.X (Sum.inl ⟨α.1, multiDeg_le_of_le (Finset.mem_Iic.mp α.2)⟩) *
      MvPolynomial.rename Sum.inr (P α.1 α.2), fun S T ↦ ?_⟩
  rw [constCoeffGroup_mul_val, constCoeffSeries_coeff_mul, map_sum,
    ← Finset.sum_attach (Finset.Iic γ)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, eval_X, MvPolynomial.eval_rename]
  exact congrArg (MvPowerSeries.coeff α.1 S.val * ·) (hP α.1 α.2 T)

/-- Polynomial coordinate formula for `constCoeffExp`. -/
theorem constCoeffExp_exists_poly (γ : Fin n →₀ ℕ) :
    ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ℝ,
      ∀ A : constCoeffLieAlg n, MvPowerSeries.coeff γ (constCoeffExp A).val =
        MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 A.1) P := by
  have hex : ∀ k ∈ Finset.range (multiDeg γ + 1),
      ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ℝ,
        ∀ q : ConstCoeffSeries n, MvPowerSeries.coeff γ (q ^ k) =
          MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 q) P := fun k _ ↦
    coeff_pow_exists_poly n (multiDeg γ) k γ le_rfl
  choose P hP using hex
  refine ⟨∑ k ∈ (Finset.range (multiDeg γ + 1)).attach,
    C ((k.1.factorial : ℝ)⁻¹) * P k.1 k.2, fun A ↦ ?_⟩
  rw [coeff_constCoeffExp, map_sum, ← Finset.sum_attach (Finset.range (multiDeg γ + 1))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, eval_C, hP k.1 k.2 A.1]

/-- Polynomial coordinate formula for `constCoeffLog`. -/
theorem constCoeffLog_exists_poly (γ : Fin n →₀ ℕ) :
    ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ℝ,
      ∀ T : ConstCoeffGroup n,
        MvPowerSeries.coeff γ (constCoeffLog T).1 =
          MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 T.val) P := by
  have hex : ∀ k ∈ Finset.Icc 1 (multiDeg γ),
      ∃ P : MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ℝ,
        ∀ q : ConstCoeffSeries n, MvPowerSeries.coeff γ (q ^ k) =
          MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 q) P := fun k _ ↦
    coeff_pow_exists_poly n (multiDeg γ) k γ le_rfl
  choose P hP using hex
  let shift : {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} →
      MvPolynomial {α : Fin n →₀ ℕ // multiDeg α ≤ multiDeg γ} ℝ :=
    fun α ↦ (if α.1 = 0 then 1 else 0) - MvPolynomial.X α
  refine ⟨- ∑ k ∈ (Finset.Icc 1 (multiDeg γ)).attach,
    C ((k.1 : ℝ)⁻¹) * MvPolynomial.aeval shift (P k.1 k.2), fun T ↦ ?_⟩
  rw [coeff_constCoeffLog, map_neg, map_sum, ← Finset.sum_attach (Finset.Icc 1 (multiDeg γ))]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_mul, eval_C, hP k.1 k.2 (1 - T.val)]
  congr 1
  induction P k.1 k.2 using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p α hp =>
    rw [map_mul, map_mul, map_mul, eval_X, MvPolynomial.aeval_X, hp]; congr 1
    simp only [shift, map_sub, eval_X, MvPowerSeries.coeff_one]
    by_cases h0 : α.1 = 0 <;> simp [h0]

private lemma contDiff_mvPoly_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) :
    ContDiff ℝ ∞ (fun x : ι → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [eval_C] using (contDiff_const : ContDiff ℝ ∞ fun _ : ι → ℝ ↦ a)
  | add p q hp hq =>
    exact (_root_.funext fun x : ι → ℝ ↦ (map_add (MvPolynomial.eval x) p q).symm) ▸ hp.add hq
  | mul_X p i hp =>
    exact (_root_.funext fun x : ι → ℝ ↦ (by simp :
      MvPolynomial.eval x p * x i = MvPolynomial.eval x (p * X i))) ▸
      hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff

private lemma continuous_mvPoly_eval {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [eval_C] using (continuous_const : Continuous fun _ : ι → ℝ ↦ a)
  | add p q hp hq => exact (hp.add hq).congr fun x ↦ (map_add _ _ _).symm
  | mul_X p i hp => exact (hp.mul (continuous_apply i)).congr fun x ↦ by simp

/-- `ConstCoeffGroup n` is a commutative topological group under the Fréchet topology. -/
instance instIsTopologicalGroupConstCoeffGroup (n : ℕ) :
    IsTopologicalGroup (ConstCoeffGroup n) where
  continuous_mul := by
    rw [continuous_to_constCoeffGroup_iff]; intro γ
    obtain ⟨P, hP⟩ := constCoeffGroup_mul_exists_poly (n := n) γ
    have hfun : (fun p : ConstCoeffGroup n × ConstCoeffGroup n ↦
        MvPowerSeries.coeff γ (p.1 * p.2).val) =
        (fun x ↦ MvPolynomial.eval x P) ∘ fun p ↦
          Sum.elim (fun α ↦ MvPowerSeries.coeff α.1 p.1.val)
            (fun α ↦ MvPowerSeries.coeff α.1 p.2.val) := funext fun p ↦ hP p.1 p.2
    rw [hfun]; refine (continuous_mvPoly_eval P).comp (continuous_pi fun s ↦ ?_)
    cases s with
    | inl α =>
      exact (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp
        (continuous_induced_dom.comp continuous_fst)
    | inr α =>
      exact (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp
        (continuous_induced_dom.comp continuous_snd)
  continuous_inv := by
    rw [continuous_to_constCoeffGroup_iff]; intro γ
    obtain ⟨P, hP⟩ := constCoeffGroup_inv_exists_poly (n := n) γ
    have hfun : (fun T : ConstCoeffGroup n ↦ MvPowerSeries.coeff γ (T⁻¹).val) =
        (fun x ↦ MvPolynomial.eval x P) ∘ fun T α ↦ MvPowerSeries.coeff α.1 T.val := funext hP
    rw [hfun]; exact (continuous_mvPoly_eval P).comp (continuous_pi fun α ↦
      (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp continuous_induced_dom)

/-- Continuity of `constCoeffExp`. -/
theorem continuous_constCoeffExp (n : ℕ) : Continuous (constCoeffExp (n := n)) := by
  rw [continuous_to_constCoeffGroup_iff]; intro γ
  obtain ⟨P, hP⟩ := constCoeffExp_exists_poly (n := n) γ
  have hfun : (fun A : constCoeffLieAlg n ↦ MvPowerSeries.coeff γ (constCoeffExp A).val) =
      (fun x ↦ MvPolynomial.eval x P) ∘ fun A α ↦ MvPowerSeries.coeff α.1 A.1 := funext hP
  rw [hfun]; exact (continuous_mvPoly_eval P).comp (continuous_pi fun α ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp continuous_subtype_val)

/-- Continuity of `constCoeffLog`. -/
theorem continuous_constCoeffLog (n : ℕ) : Continuous (constCoeffLog (n := n)) := by
  rw [continuous_induced_rng, continuous_iff_continuousAt]; intro T
  rw [ContinuousAt, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro γ
  obtain ⟨P, hP⟩ := constCoeffLog_exists_poly (n := n) γ
  have hcont : Continuous fun S : ConstCoeffGroup n ↦
      MvPowerSeries.coeff γ (constCoeffLog S).1 := by
    have hfun : (fun S : ConstCoeffGroup n ↦ MvPowerSeries.coeff γ (constCoeffLog S).1) =
        (fun x ↦ MvPolynomial.eval x P) ∘ fun S α ↦ MvPowerSeries.coeff α.1 S.val := funext hP
    rw [hfun]; exact (continuous_mvPoly_eval P).comp (continuous_pi fun α ↦
      (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp continuous_induced_dom)
  exact hcont.continuousAt

/-- Homeomorphism `constCoeffLieAlg n ≃ₜ ConstCoeffGroup n` via `constCoeffExp`/`constCoeffLog`. -/
@[expose, nolint defsWithUnderscore] noncomputable def constCoeffExpHomeomorph (n : ℕ) :
    constCoeffLieAlg n ≃ₜ ConstCoeffGroup n where
  toFun := constCoeffExp; invFun := constCoeffLog
  left_inv := constCoeffLog_constCoeffExp; right_inv := constCoeffExp_constCoeffLog
  continuous_toFun := continuous_constCoeffExp n; continuous_invFun := continuous_constCoeffLog n

end ConstCoeffSeriesSection

/-! ### 3. Bounded-Degree Lie Group $\mathfrak{D}_{c,d}$ and Lie Algebra $\mathfrak{d}_{c,d}$ -/

section BoundedDegreeGroup

variable {n d : ℕ}

/-- The finite-dimensional subspace $\mathbb{R}[x_1,\dots,x_n]_{\le d}$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev mvPolyDegreeLE (n d : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin n) ℝ d

@[simp, grind =]
theorem mem_mvPolyDegreeLE_iff {p : MvPolynomial (Fin n) ℝ} :
    p ∈ mvPolyDegreeLE n d ↔ p.totalDegree ≤ d :=
  MvPolynomial.mem_restrictTotalDegree (Fin n) d p

/-- Nonzero multi-indices of total degree at most $d$. -/
@[nolint defsWithUnderscore]
abbrev TruncIndex (n d : ℕ) := {α : Fin n →₀ ℕ // α ≠ 0 ∧ multiDeg α ≤ d}

/-- Local `Fintype` instance on multi-indices of total degree at most $d$. -/
@[nolint defsWithUnderscore]
noncomputable local instance instFintypeMultiIndexLeSub (n d : ℕ) :
    Fintype {α : Fin n →₀ ℕ // multiDeg α ≤ d} :=
  Fintype.ofEquiv (multiIndexLe n d)
    ⟨fun ⟨α, hα⟩ ↦ ⟨α, mem_multiIndexLe.mp hα⟩, fun ⟨α, hα⟩ ↦ ⟨α, mem_multiIndexLe.mpr hα⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Local `Fintype` instance on `TruncIndex n d`. -/
@[nolint defsWithUnderscore]
noncomputable local instance instFintypeTruncIndex (n d : ℕ) : Fintype (TruncIndex n d) :=
  Fintype.ofEquiv ((multiIndexLe n d).erase 0)
    ⟨fun ⟨α, hα⟩ ↦ ⟨α, (Finset.mem_erase.mp hα).1, mem_multiIndexLe.mp (Finset.mem_erase.mp hα).2⟩,
      fun ⟨α, h0, hle⟩ ↦ ⟨α, Finset.mem_erase.mpr ⟨h0, mem_multiIndexLe.mpr hle⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `mvPolyDegreeLE n d` is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_mvPolyDegreeLE (n d : ℕ) : FiniteDimensional ℝ (mvPolyDegreeLE n d) :=
  Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ d)

/-- Algebra homomorphism restricting constant-coefficient operators to `mvPolyDegreeLE n d`. -/
@[nolint defsWithUnderscore]
noncomputable def restrictDegOp (n d : ℕ) :
    ConstCoeffSeries n →ₐ[ℝ] Module.End ℝ (mvPolyDegreeLE n d) where
  toFun q := (constCoeffToPolyOp n q).restrict fun p hp ↦
    mem_mvPolyDegreeLE_iff.mpr (constCoeffToPolyOp_preserves_totalDegree q d p
      (mem_mvPolyDegreeLE_iff.mp hp))
  map_one' := by ext ⟨p, hp⟩; simp
  map_mul' _ _ := by ext ⟨p, hp⟩; simp
  map_zero' := by ext ⟨p, hp⟩; simp
  map_add' _ _ := by ext ⟨p, hp⟩; simp
  commutes' _ := by ext ⟨p, hp⟩; simp

@[simp, grind =]
theorem restrictDegOp_coe_apply (q : ConstCoeffSeries n) (p : mvPolyDegreeLE n d) :
    ((restrictDegOp n d q p : mvPolyDegreeLE n d) : MvPolynomial (Fin n) ℝ) =
      constCoeffToPolyOp n q p.1 := by rfl

/-- Constant-term extraction from a restricted constant-coefficient operator. -/
theorem coeff_zero_restrictDegOp_monomial_one (q : ConstCoeffSeries n) {α : Fin n →₀ ℕ}
    (hα : multiDeg α ≤ d) :
    ((restrictDegOp n d q ⟨monomial α 1, mem_mvPolyDegreeLE_iff.mpr
      ((totalDegree_monomial_le α 1).trans hα)⟩ : mvPolyDegreeLE n d) :
      MvPolynomial (Fin n) ℝ).coeff 0 = (multiFactorial α : ℝ) * MvPowerSeries.coeff α q :=
  coeff_zero_constCoeffToPolyOp_monomial_one q α

/-- Two series agree on `mvPolyDegreeLE n d` iff their coefficients of degree `≤ d` agree. -/
theorem restrictDegOp_eq_iff (q₁ q₂ : ConstCoeffSeries n) :
    restrictDegOp n d q₁ = restrictDegOp n d q₂ ↔
      ∀ α : Fin n →₀ ℕ, multiDeg α ≤ d → MvPowerSeries.coeff α q₁ = MvPowerSeries.coeff α q₂ := by
  constructor
  · intro h α hα
    have h0 := congrArg (fun T : Module.End ℝ (mvPolyDegreeLE n d) ↦
      ((T ⟨monomial α 1, mem_mvPolyDegreeLE_iff.mpr
        ((totalDegree_monomial_le α 1).trans hα)⟩ : mvPolyDegreeLE n d) :
        MvPolynomial (Fin n) ℝ).coeff 0) h
    rw [coeff_zero_restrictDegOp_monomial_one q₁ hα,
      coeff_zero_restrictDegOp_monomial_one q₂ hα] at h0
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)) h0
  · intro h; refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
    rw [restrictDegOp_coe_apply, restrictDegOp_coe_apply, constCoeffToPolyOp_apply,
      constCoeffToPolyOp_apply, diffOpOfCoeffs_eq_sum_le _ p (mem_mvPolyDegreeLE_iff.mp hp),
      diffOpOfCoeffs_eq_sum_le _ p (mem_mvPolyDegreeLE_iff.mp hp)]
    exact Finset.sum_congr rfl fun α hα ↦ by rw [h α (mem_multiIndexLe.mp hα)]

/-- The operator set $\mathfrak{D}_{c,d} = \mathfrak{D}_c|_{\mathbb{R}[x_1,\dots,x_n]_{\le d}}$. -/
@[nolint defsWithUnderscore]
noncomputable def constCoeffGroupDegSet (n d : ℕ) : Set (Module.End ℝ (mvPolyDegreeLE n d)) :=
  Set.range fun q : ConstCoeffGroup n ↦ restrictDegOp n d q.val

@[simp, grind =]
theorem mem_constCoeffGroupDegSet_iff {T : Module.End ℝ (mvPolyDegreeLE n d)} :
    T ∈ constCoeffGroupDegSet n d ↔ ∃ q : ConstCoeffGroup n, restrictDegOp n d q.val = T :=
      by exact Iff.rfl

/-- The bounded-degree group $\mathfrak{D}_{c,d}$. -/
@[ext]
structure ConstCoeffGroupDeg (n d : ℕ) where
  /-- Underlying endomorphism of `mvPolyDegreeLE n d`. -/
  toEnd : Module.End ℝ (mvPolyDegreeLE n d)
  /-- Witness that `toEnd` is the restriction of an element of $\mathfrak{D}_c$. -/
  mem : toEnd ∈ constCoeffGroupDegSet n d

attribute [nolint defsWithUnderscore] ConstCoeffGroupDeg.toEnd

/-- The bounded-degree Lie algebra $\mathfrak{d}_{c,d}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def constCoeffLieAlgDeg (n d : ℕ) :
    Submodule ℝ (Module.End ℝ (mvPolyDegreeLE n d)) :=
  (constCoeffLieAlg n).map (restrictDegOp n d).toLinearMap

@[simp, grind =]
theorem mem_constCoeffLieAlgDeg_iff {A : Module.End ℝ (mvPolyDegreeLE n d)} :
    A ∈ constCoeffLieAlgDeg n d ↔ ∃ a ∈ constCoeffLieAlg n, restrictDegOp n d a = A :=
      by exact Iff.rfl

/-- `constCoeffLieAlgDeg n d` is closed under operator multiplication. -/
theorem constCoeffLieAlgDeg_mul_mem {A B : Module.End ℝ (mvPolyDegreeLE n d)}
    (hA : A ∈ constCoeffLieAlgDeg n d) (hB : B ∈ constCoeffLieAlgDeg n d) :
    A * B ∈ constCoeffLieAlgDeg n d := by
  obtain ⟨a, ha, rfl⟩ := mem_constCoeffLieAlgDeg_iff.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_constCoeffLieAlgDeg_iff.mp hB
  exact ⟨a * b, constCoeffLieAlg_mul_mem ha hb, map_mul (restrictDegOp n d) a b⟩

/-- Elements of `constCoeffLieAlgDeg n d` commute. -/
theorem constCoeffLieAlgDeg_mul_comm {A B : Module.End ℝ (mvPolyDegreeLE n d)}
    (hA : A ∈ constCoeffLieAlgDeg n d) (hB : B ∈ constCoeffLieAlgDeg n d) : A * B = B * A := by
  obtain ⟨a, _, rfl⟩ := mem_constCoeffLieAlgDeg_iff.mp hA
  obtain ⟨b, _, rfl⟩ := mem_constCoeffLieAlgDeg_iff.mp hB
  rw [← map_mul, ← map_mul, mul_comm]

/-- `constCoeffLieAlgDeg n d` as an abelian Lie subalgebra. -/
@[nolint defsWithUnderscore]
noncomputable def constCoeffLieSubalgebraDeg (n d : ℕ) :
    LieSubalgebra ℝ (Module.End ℝ (mvPolyDegreeLE n d)) where
  toSubmodule := constCoeffLieAlgDeg n d
  lie_mem' {x y} hx hy := by
    rw [LieRing.of_associative_ring_bracket]
    exact sub_mem (constCoeffLieAlgDeg_mul_mem hx hy) (constCoeffLieAlgDeg_mul_mem hy hx)

instance instIsLieAbelianConstCoeffLieSubalgebraDeg (n d : ℕ) :
    IsLieAbelian (constCoeffLieSubalgebraDeg n d) :=
  ⟨fun x y ↦ Subtype.ext (by
    change ⁅x.1, y.1⁆ = 0
    rw [LieRing.of_associative_ring_bracket, constCoeffLieAlgDeg_mul_comm x.2 y.2, sub_self])⟩

/-- Restriction map from $\mathfrak{D}_c$ to $\mathfrak{D}_{c,d}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toConstCoeffGroupDeg (n d : ℕ) (q : ConstCoeffGroup n) :
    ConstCoeffGroupDeg n d :=
  ⟨restrictDegOp n d q.val, by exact ⟨q, rfl⟩⟩

/-- Lift `a : TruncIndex n d → ℝ` to a truncated series in `ConstCoeffGroup n`. -/
@[nolint defsWithUnderscore]
noncomputable def truncGroupSeries (n d : ℕ) (a : TruncIndex n d → ℝ) : ConstCoeffGroup n where
  val := fun α ↦ if h0 : α = 0 then 1 else if hle : multiDeg α ≤ d then a ⟨α, h0, hle⟩ else 0
  constantCoeff_eq_one := show (if h0 : (0 : Fin n →₀ ℕ) = 0 then (1 : ℝ) else
    if hle : multiDeg 0 ≤ d then a ⟨0, h0, hle⟩ else 0) = 1 from dite_eq_left rfl

theorem coeff_truncGroupSeries (n d : ℕ) (a : TruncIndex n d → ℝ) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (truncGroupSeries n d a).val =
      if h0 : α = 0 then 1 else if hle : multiDeg α ≤ d then a ⟨α, h0, hle⟩ else 0 := by rfl

/-- Coordinate extraction for an endomorphism of `mvPolyDegreeLE n d`. -/
@[nolint defsWithUnderscore]
noncomputable def degOpCoord (n d : ℕ) (T : Module.End ℝ (mvPolyDegreeLE n d))
    (α : Fin n →₀ ℕ) (hα : multiDeg α ≤ d) : ℝ :=
  (multiFactorial α : ℝ)⁻¹ *
    ((T ⟨monomial α 1, mem_mvPolyDegreeLE_iff.mpr
      ((totalDegree_monomial_le α 1).trans hα)⟩ : mvPolyDegreeLE n d) :
      MvPolynomial (Fin n) ℝ).coeff 0

@[simp, grind =]
theorem degOpCoord_restrictDegOp (q : ConstCoeffSeries n) {α : Fin n →₀ ℕ} (hα : multiDeg α ≤ d) :
    degOpCoord n d (restrictDegOp n d q) α hα = MvPowerSeries.coeff α q := by
  rw [degOpCoord, coeff_zero_restrictDegOp_monomial_one q hα,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]

/-- Global coordinate chart $\iota_d : \mathbb{R}^{\{\alpha \ne 0 : |\alpha| \le d\}} \simeq
\mathfrak{D}_{c,d}$. -/
@[nolint defsWithUnderscore]
noncomputable def iotaDeg (n d : ℕ) : (TruncIndex n d → ℝ) ≃ ConstCoeffGroupDeg n d where
  toFun a := toConstCoeffGroupDeg n d (truncGroupSeries n d a)
  invFun T α := degOpCoord n d T.toEnd α.1 α.2.2
  left_inv a := funext fun ⟨α, h0, hle⟩ ↦ by
    change degOpCoord n d (restrictDegOp n d (truncGroupSeries n d a).val) α hle = a ⟨α, h0, hle⟩
    rw [degOpCoord_restrictDegOp, coeff_truncGroupSeries, dite_eq_right h0, dite_eq_left hle]
  right_inv T := by
    obtain ⟨q, hq⟩ := mem_constCoeffGroupDegSet_iff.mp T.mem; apply ConstCoeffGroupDeg.ext
    change restrictDegOp n d (truncGroupSeries n d _).val = T.toEnd
    rw [← hq, restrictDegOp_eq_iff]; intro α hα; rw [coeff_truncGroupSeries]
    by_cases h0 : α = 0
    · subst h0; rw [dite_eq_left rfl, coeff_zero_eq_constantCoeff, q.constantCoeff_eq_one]
    · rw [dite_eq_right h0, dite_eq_left hα]
      change degOpCoord n d T.toEnd α hα = MvPowerSeries.coeff α q.val
      rw [← hq, degOpCoord_restrictDegOp]

theorem iotaDeg_apply (a : TruncIndex n d → ℝ) :
    iotaDeg n d a = toConstCoeffGroupDeg n d (truncGroupSeries n d a) := by rfl

theorem iotaDeg_symm_apply (T : ConstCoeffGroupDeg n d) (α : TruncIndex n d) :
    (iotaDeg n d).symm T α = degOpCoord n d T.toEnd α.1 α.2.2 := by rfl

@[simp, grind =]
theorem iotaDeg_symm_toConstCoeffGroupDeg (q : ConstCoeffGroup n) (α : TruncIndex n d) :
    (iotaDeg n d).symm (toConstCoeffGroupDeg n d q) α = MvPowerSeries.coeff α.1 q.val :=
  degOpCoord_restrictDegOp q.val α.2.2

/-- Commutative group structure on $\mathfrak{D}_{c,d}$. -/
@[nolint defsWithUnderscore]
noncomputable instance instCommGroupConstCoeffGroupDeg (n d : ℕ) :
    CommGroup (ConstCoeffGroupDeg n d) where
  one := toConstCoeffGroupDeg n d 1
  mul S T := ⟨S.toEnd * T.toEnd, by
    obtain ⟨s, hs⟩ := mem_constCoeffGroupDegSet_iff.mp S.mem
    obtain ⟨t, ht⟩ := mem_constCoeffGroupDegSet_iff.mp T.mem
    exact ⟨s * t, by dsimp only; rw [constCoeffGroup_mul_val, map_mul, hs, ht]⟩⟩
  inv T :=
    let q := (mem_constCoeffGroupDegSet_iff.mp T.mem).choose
    ⟨restrictDegOp n d (q⁻¹).val, by exact ⟨q⁻¹, rfl⟩⟩
  mul_assoc S T U := ConstCoeffGroupDeg.ext (mul_assoc S.toEnd T.toEnd U.toEnd)
  one_mul T := ConstCoeffGroupDeg.ext (by
    change restrictDegOp n d 1 * T.toEnd = T.toEnd; rw [map_one, one_mul])
  mul_one T := ConstCoeffGroupDeg.ext (by
    change T.toEnd * restrictDegOp n d 1 = T.toEnd; rw [map_one, mul_one])
  inv_mul_cancel T := ConstCoeffGroupDeg.ext (by
    let q := (mem_constCoeffGroupDegSet_iff.mp T.mem).choose
    have hq : restrictDegOp n d q.val = T.toEnd :=
      (mem_constCoeffGroupDegSet_iff.mp T.mem).choose_spec
    change restrictDegOp n d (q⁻¹).val * T.toEnd = restrictDegOp n d 1
    rw [← hq, ← map_mul, ← constCoeffGroup_mul_val, inv_mul_cancel, constCoeffGroup_one_val])
  mul_comm S T := ConstCoeffGroupDeg.ext (by
    obtain ⟨s, hs⟩ := mem_constCoeffGroupDegSet_iff.mp S.mem
    obtain ⟨t, ht⟩ := mem_constCoeffGroupDegSet_iff.mp T.mem
    change S.toEnd * T.toEnd = T.toEnd * S.toEnd; rw [← hs, ← ht, ← map_mul, ← map_mul, mul_comm])

@[simp, grind =]
theorem constCoeffGroupDeg_one_toEnd :
    (1 : _root_.Papers.arxiv_2602_10926.ConstCoeffGroupDeg n d).toEnd = 1 :=
  map_one (restrictDegOp n d)
@[simp, grind =]
theorem constCoeffGroupDeg_mul_toEnd (S T : ConstCoeffGroupDeg n d) :
    (S * T).toEnd = S.toEnd * T.toEnd := by rfl

/-- Restriction `toConstCoeffGroupDeg n d` as a group homomorphism. -/
@[nolint defsWithUnderscore]
noncomputable def toConstCoeffGroupDegHom (n d : ℕ) :
    ConstCoeffGroup n →* ConstCoeffGroupDeg n d where
  toFun := toConstCoeffGroupDeg n d
  map_one' := rfl
  map_mul' S T := ConstCoeffGroupDeg.ext (map_mul (restrictDegOp n d) S.val T.val)

@[simp, grind =]
theorem toConstCoeffGroupDeg_inv (q : ConstCoeffGroup n) :
    (toConstCoeffGroupDeg n d q)⁻¹ = toConstCoeffGroupDeg n d q⁻¹ :=
  (map_inv (toConstCoeffGroupDegHom n d) q).symm

/-- Topology on `ConstCoeffGroupDeg n d` induced by `iotaDeg`. -/
@[nolint defsWithUnderscore]
noncomputable instance instTopologicalSpaceConstCoeffGroupDeg (n d : ℕ) :
    TopologicalSpace (ConstCoeffGroupDeg n d) :=
  TopologicalSpace.induced (iotaDeg n d).symm inferInstance

/-- Global coordinate homeomorphism `iotaDegHomeomorph n d`. -/
@[nolint defsWithUnderscore]
noncomputable def iotaDegHomeomorph (n d : ℕ) : (TruncIndex n d → ℝ) ≃ₜ ConstCoeffGroupDeg n d where
  toEquiv := iotaDeg n d
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact continuous_id.congr fun a ↦ ((iotaDeg n d).symm_apply_apply a).symm
  continuous_invFun := continuous_induced_dom

/-- Single-chart smooth atlas on `ConstCoeffGroupDeg n d`. -/
@[nolint defsWithUnderscore]
noncomputable instance instChartedSpaceConstCoeffGroupDeg (n d : ℕ) :
    ChartedSpace (TruncIndex n d → ℝ) (ConstCoeffGroupDeg n d) where
  atlas := {(iotaDegHomeomorph n d).symm.toOpenPartialHomeomorph}
  chartAt _ := (iotaDegHomeomorph n d).symm.toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

/-- `ConstCoeffGroupDeg n d` is a smooth ($C^\infty$) manifold. -/
noncomputable instance instIsManifoldConstCoeffGroupDeg (n d : ℕ) :
    IsManifold 𝓘(ℝ, TruncIndex n d → ℝ) ∞ (ConstCoeffGroupDeg n d) := by
  refine { compatible := fun {e₁ e₂} he₁ he₂ ↦ ?_ }
  rw [Set.mem_singleton_iff.mp he₁, Set.mem_singleton_iff.mp he₂]
  exact StructureGroupoid.mem_of_eqOnSource _ (StructureGroupoid.id_mem _)
    ⟨by simp, fun _ _ ↦ by simp⟩

private lemma contDiff_truncGroupSeries_coord (n d : ℕ) (α : Fin n →₀ ℕ) (hα : multiDeg α ≤ d) :
    ContDiff ℝ ∞ (fun a : TruncIndex n d → ℝ ↦
      MvPowerSeries.coeff α (truncGroupSeries n d a).val) := by
  by_cases h0 : α = 0
  · subst h0
    exact (funext fun a ↦ (by rw [coeff_truncGroupSeries, dite_eq_left rfl] :
      MvPowerSeries.coeff 0 (truncGroupSeries n d a).val = 1)).symm ▸ contDiff_const
  · exact (funext fun a ↦ (by rw [coeff_truncGroupSeries, dite_eq_right h0, dite_eq_left hα] :
      MvPowerSeries.coeff α (truncGroupSeries n d a).val = a ⟨α, h0, hα⟩)).symm ▸
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TruncIndex n d ↦ ℝ) ⟨α, h0, hα⟩).contDiff

/-- Smoothness of multiplication in global coordinates on `ConstCoeffGroupDeg n d`. -/
theorem contDiff_iotaDeg_mul (n d : ℕ) :
    ContDiff ℝ ∞ (fun p : (TruncIndex n d → ℝ) × (TruncIndex n d → ℝ) ↦
      (iotaDeg n d).symm (iotaDeg n d p.1 * iotaDeg n d p.2)) := by
  rw [contDiff_pi]; intro ⟨γ, hγ0, hγle⟩
  obtain ⟨P, hP⟩ := constCoeffGroup_mul_exists_poly (n := n) γ
  have hfun : (fun p : (TruncIndex n d → ℝ) × (TruncIndex n d → ℝ) ↦
      (iotaDeg n d).symm (iotaDeg n d p.1 * iotaDeg n d p.2) ⟨γ, hγ0, hγle⟩) =
      (fun x ↦ MvPolynomial.eval x P) ∘ fun p ↦
        Sum.elim (fun α ↦ MvPowerSeries.coeff α.1 (truncGroupSeries n d p.1).val)
          (fun α ↦ MvPowerSeries.coeff α.1 (truncGroupSeries n d p.2).val) := funext fun p ↦ by
    have hprod : iotaDeg n d p.1 * iotaDeg n d p.2 =
        toConstCoeffGroupDeg n d (truncGroupSeries n d p.1 * truncGroupSeries n d p.2) :=
      (map_mul (toConstCoeffGroupDegHom n d) _ _).symm
    rw [hprod, iotaDeg_symm_toConstCoeffGroupDeg, hP]; rfl
  rw [hfun]; refine (contDiff_mvPoly_eval P).comp (contDiff_pi.mpr fun s ↦ ?_)
  cases s with
  | inl α => exact (contDiff_truncGroupSeries_coord n d α.1 (α.2.trans hγle)).comp contDiff_fst
  | inr α => exact (contDiff_truncGroupSeries_coord n d α.1 (α.2.trans hγle)).comp contDiff_snd

/-- Smoothness of inversion in global coordinates on `ConstCoeffGroupDeg n d`. -/
theorem contDiff_iotaDeg_inv (n d : ℕ) :
    ContDiff ℝ ∞ (fun a : TruncIndex n d → ℝ ↦ (iotaDeg n d).symm ((iotaDeg n d a)⁻¹)) := by
  rw [contDiff_pi]; intro ⟨γ, hγ0, hγle⟩
  obtain ⟨P, hP⟩ := constCoeffGroup_inv_exists_poly (n := n) γ
  have hfun : (fun a : TruncIndex n d → ℝ ↦
      (iotaDeg n d).symm ((iotaDeg n d a)⁻¹) ⟨γ, hγ0, hγle⟩) =
      (fun x ↦ MvPolynomial.eval x P) ∘ fun a α ↦
        MvPowerSeries.coeff α.1 (truncGroupSeries n d a).val := funext fun a ↦ by
    rw [iotaDeg_apply, toConstCoeffGroupDeg_inv, iotaDeg_symm_toConstCoeffGroupDeg, hP]; rfl
  rw [hfun]; exact (contDiff_mvPoly_eval P).comp (contDiff_pi.mpr fun α ↦
    contDiff_truncGroupSeries_coord n d α.1 (α.2.trans hγle))

/-- `ConstCoeffGroupDeg n d` is a smooth finite-dimensional commutative Lie group. -/
noncomputable instance instLieGroupConstCoeffGroupDeg (n d : ℕ) :
    LieGroup 𝓘(ℝ, TruncIndex n d → ℝ) ∞ (ConstCoeffGroupDeg n d) where
  contMDiff_mul := fun p ↦ by
    rw [contMDiffAt_iff]; let e := (iotaDegHomeomorph n d).symm
    have hcont : Continuous
        fun q : ConstCoeffGroupDeg n d × ConstCoeffGroupDeg n d ↦ q.1 * q.2 := by
      have hcomp : (fun q : ConstCoeffGroupDeg n d × ConstCoeffGroupDeg n d ↦ q.1 * q.2) =
          e.symm ∘ (fun x : (TruncIndex n d → ℝ) × (TruncIndex n d → ℝ) ↦
            (iotaDeg n d).symm (iotaDeg n d x.1 * iotaDeg n d x.2)) ∘
          fun q ↦ (e q.1, e q.2) := funext fun q ↦ by simp [e, iotaDegHomeomorph]
      rw [hcomp]; exact e.symm.continuous.comp ((contDiff_iotaDeg_mul n d).continuous.comp
        ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
    refine ⟨hcont.continuousAt, ?_⟩
    have heq : (extChartAt 𝓘(ℝ, TruncIndex n d → ℝ) (p.1 * p.2) ∘
        (fun q : ConstCoeffGroupDeg n d × ConstCoeffGroupDeg n d ↦ q.1 * q.2) ∘
        (extChartAt (𝓘(ℝ, TruncIndex n d → ℝ).prod 𝓘(ℝ, TruncIndex n d → ℝ)) p).symm) =
        fun x : (TruncIndex n d → ℝ) × (TruncIndex n d → ℝ) ↦
          (iotaDeg n d).symm (iotaDeg n d x.1 * iotaDeg n d x.2) := funext fun _ ↦ rfl
    rw [heq]; exact (contDiff_iotaDeg_mul n d).contDiffAt.contDiffWithinAt
  contMDiff_inv := fun a ↦ by
    rw [contMDiffAt_iff]; let e := (iotaDegHomeomorph n d).symm
    have hcont : Continuous fun x : ConstCoeffGroupDeg n d ↦ x⁻¹ := by
      have hcomp : (fun x : ConstCoeffGroupDeg n d ↦ x⁻¹) =
          e.symm ∘ (fun v : TruncIndex n d → ℝ ↦ (iotaDeg n d).symm ((iotaDeg n d v)⁻¹)) ∘ e :=
        funext fun x ↦ by simp [e, iotaDegHomeomorph]
      rw [hcomp]
      exact e.symm.continuous.comp ((contDiff_iotaDeg_inv n d).continuous.comp e.continuous)
    refine ⟨hcont.continuousAt, ?_⟩
    have heq : (extChartAt 𝓘(ℝ, TruncIndex n d → ℝ) a⁻¹ ∘ (Inv.inv : ConstCoeffGroupDeg n d → _) ∘
        (extChartAt 𝓘(ℝ, TruncIndex n d → ℝ) a).symm) =
        fun v : TruncIndex n d → ℝ ↦ (iotaDeg n d).symm ((iotaDeg n d v)⁻¹) := funext fun _ ↦ rfl
    rw [heq]; exact (contDiff_iotaDeg_inv n d).contDiffAt.contDiffWithinAt

/-! #### Truncated Exponential and Logarithm on $\mathfrak{d}_{c,d}$ and $\mathfrak{D}_{c,d}$ -/

/-- Nilpotency on $\mathfrak{d}_{c,d}$: $A^{d+1} = 0$. -/
theorem constCoeffLieAlgDeg_pow_succ_eq_zero {A : Module.End ℝ (mvPolyDegreeLE n d)}
    (hA : A ∈ constCoeffLieAlgDeg n d) : A ^ (d + 1) = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_constCoeffLieAlgDeg_iff.mp hA
  rw [← map_pow, ← map_zero (restrictDegOp n d), restrictDegOp_eq_iff]; intro α hα; rw [map_zero]
  exact coeff_pow_eq_zero_of_multiDeg_lt (mem_constCoeffLieAlg_iff.mp ha) (d + 1) α
    (Nat.lt_succ_of_le hα)

/-- Nilpotency on $\mathfrak{D}_{c,d}$: $(1 - T)^{d+1} = 0$. -/
theorem constCoeffGroupDeg_one_sub_pow_succ_eq_zero (T : ConstCoeffGroupDeg n d) :
    (1 - T.toEnd) ^ (d + 1) = 0 := by
  obtain ⟨q, hq⟩ := mem_constCoeffGroupDegSet_iff.mp T.mem
  refine constCoeffLieAlgDeg_pow_succ_eq_zero (mem_constCoeffLieAlgDeg_iff.mpr ⟨1 - q.val, ?_, ?_⟩)
  · rw [mem_constCoeffLieAlg_iff, map_sub, MvPowerSeries.constantCoeff_one,
      q.constantCoeff_eq_one, sub_self]
  · rw [map_sub, map_one, hq]

/-- Restricting `formalExp a` to degree `≤ d` equals $\sum_{k=0}^d \frac{1}{k!} a_d^k$. -/
theorem restrictDegOp_formalExp {a : ConstCoeffSeries n} (ha : MvPowerSeries.constantCoeff a = 0) :
    restrictDegOp n d (MvPowerSeries.formalExp a) =
      ∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ • (restrictDegOp n d a) ^ k := by
  have hrhs : (∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ • (restrictDegOp n d a) ^ k) =
      restrictDegOp n d (∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ • a ^ k) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_pow]
  rw [hrhs, restrictDegOp_eq_iff]; intro γ hγ; rw [coeff_formalExp_eq_sum ha γ, map_sum]; symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hγ))]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  · intro k _ hk; rw [Finset.mem_range, not_lt] at hk
    rw [map_smul, smul_eq_mul, coeff_pow_eq_zero_of_multiDeg_lt ha k γ (Nat.lt_of_succ_le hk),
      mul_zero]

/-- Restricting `formalLog u` to degree `≤ d` equals $-\sum_{k=1}^d \frac{1}{k} (1 - u_d)^k$. -/
theorem restrictDegOp_formalLog {u : ConstCoeffSeries n} (hu : MvPowerSeries.constantCoeff u = 1) :
    restrictDegOp n d (MvPowerSeries.formalLog u) =
      - ∑ k ∈ Finset.Icc 1 d, (k : ℝ)⁻¹ • (1 - restrictDegOp n d u) ^ k := by
  have h1u : MvPowerSeries.constantCoeff (1 - u) = 0 := by
    rw [map_sub, MvPowerSeries.constantCoeff_one, hu, sub_self]
  have hrhs : (- ∑ k ∈ Finset.Icc 1 d, (k : ℝ)⁻¹ • (1 - restrictDegOp n d u) ^ k) =
      restrictDegOp n d (- ∑ k ∈ Finset.Icc 1 d, (k : ℝ)⁻¹ • (1 - u) ^ k) := by
    rw [map_neg, map_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_pow, map_sub, map_one]
  rw [hrhs, restrictDegOp_eq_iff]; intro γ hγ; rw [coeff_formalLog_eq_sum hu γ, map_neg, map_sum]
  congr 1; symm; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hγ)]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  · intro k hk hnot; rw [Finset.mem_Icc] at hk hnot
    rw [map_smul, smul_eq_mul, coeff_pow_eq_zero_of_multiDeg_lt h1u k γ (by omega), mul_zero]

/-- Truncated exponential $\exp_d : \mathfrak{d}_{c,d} \to \mathfrak{D}_{c,d}$. -/
@[nolint defsWithUnderscore]
noncomputable def expDeg (n d : ℕ) (A : constCoeffLieAlgDeg n d) : ConstCoeffGroupDeg n d where
  toEnd := ∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ • A.1 ^ k
  mem := by
    obtain ⟨a, ha, hAa⟩ := mem_constCoeffLieAlgDeg_iff.mp A.2
    have ha0 := mem_constCoeffLieAlg_iff.mp ha
    exact ⟨⟨MvPowerSeries.formalExp a, MvPowerSeries.constantCoeff_formalExp ha0⟩,
      by dsimp only; rw [restrictDegOp_formalExp ha0, hAa]⟩

theorem expDeg_toEnd (A : constCoeffLieAlgDeg n d) :
    (expDeg n d A).toEnd = ∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ • A.1 ^ k := by rfl

/-- Truncated logarithm $\log_d : \mathfrak{D}_{c,d} \to \mathfrak{d}_{c,d}$. -/
@[nolint defsWithUnderscore]
noncomputable def logDeg (n d : ℕ) (T : ConstCoeffGroupDeg n d) : constCoeffLieAlgDeg n d where
  val := - ∑ k ∈ Finset.Icc 1 d, (k : ℝ)⁻¹ • (1 - T.toEnd) ^ k
  property := by
    obtain ⟨q, hq⟩ := mem_constCoeffGroupDegSet_iff.mp T.mem
    exact mem_constCoeffLieAlgDeg_iff.mpr ⟨MvPowerSeries.formalLog q.val,
      mem_constCoeffLieAlg_iff.mpr (MvPowerSeries.constantCoeff_formalLog q.constantCoeff_eq_one),
      by rw [restrictDegOp_formalLog q.constantCoeff_eq_one, hq]⟩

theorem logDeg_val (T : ConstCoeffGroupDeg n d) :
    (logDeg n d T).1 = - ∑ k ∈ Finset.Icc 1 d, (k : ℝ)⁻¹ • (1 - T.toEnd) ^ k := by rfl

@[simp, grind =]
theorem expDeg_logDeg (T : ConstCoeffGroupDeg n d) : expDeg n d (logDeg n d T) = T := by
  obtain ⟨q, hq⟩ := mem_constCoeffGroupDegSet_iff.mp T.mem; apply ConstCoeffGroupDeg.ext
  have hlog : (logDeg n d T).1 = restrictDegOp n d (MvPowerSeries.formalLog q.val) := by
    rw [logDeg_val, ← hq, restrictDegOp_formalLog q.constantCoeff_eq_one]
  rw [expDeg_toEnd, hlog,
    ← restrictDegOp_formalExp (MvPowerSeries.constantCoeff_formalLog q.constantCoeff_eq_one),
    MvPowerSeries.formalExp_formalLog q.constantCoeff_eq_one, hq]

@[simp, grind =]
theorem logDeg_expDeg (A : constCoeffLieAlgDeg n d) : logDeg n d (expDeg n d A) = A := by
  obtain ⟨a, ha, hAa⟩ := mem_constCoeffLieAlgDeg_iff.mp A.2
  have ha0 := mem_constCoeffLieAlg_iff.mp ha; apply Subtype.ext
  have hexp : (expDeg n d A).toEnd = restrictDegOp n d (MvPowerSeries.formalExp a) := by
    rw [expDeg_toEnd, ← hAa, restrictDegOp_formalExp ha0]
  rw [logDeg_val, hexp, ← restrictDegOp_formalLog (MvPowerSeries.constantCoeff_formalExp ha0),
    MvPowerSeries.formalLog_formalExp ha0, hAa]

/-- Bijectivity of `expDeg n d`. -/
theorem expDeg_bijective (n d : ℕ) : Function.Bijective (expDeg n d) :=
  Function.bijective_iff_has_inverse.mpr ⟨logDeg n d, logDeg_expDeg, expDeg_logDeg⟩

/-- Bijectivity of `logDeg n d`. -/
theorem logDeg_bijective (n d : ℕ) : Function.Bijective (logDeg n d) :=
  Function.bijective_iff_has_inverse.mpr ⟨expDeg n d, expDeg_logDeg, logDeg_expDeg⟩

/-- Homomorphism law $\exp_d(A + B) = \exp_d(A) \exp_d(B)$. -/
theorem expDeg_add (A B : constCoeffLieAlgDeg n d) :
    expDeg n d (A + B) = expDeg n d A * expDeg n d B := by
  obtain ⟨a, ha, hAa⟩ := mem_constCoeffLieAlgDeg_iff.mp A.2
  obtain ⟨b, hb, hBb⟩ := mem_constCoeffLieAlgDeg_iff.mp B.2
  have ha0 := mem_constCoeffLieAlg_iff.mp ha; have hb0 := mem_constCoeffLieAlg_iff.mp hb
  apply ConstCoeffGroupDeg.ext
  have hAB : (A + B).1 = restrictDegOp n d (a + b) := by
    change A.1 + B.1 = _; rw [map_add, hAa, hBb]
  have hab : MvPowerSeries.constantCoeff (a + b) = 0 := by rw [map_add, ha0, hb0, add_zero]
  rw [expDeg_toEnd, hAB, ← restrictDegOp_formalExp hab, MvPowerSeries.formalExp_add ha0 hb0,
    map_mul, constCoeffGroupDeg_mul_toEnd, expDeg_toEnd, expDeg_toEnd, ← hAa, ← hBb,
    restrictDegOp_formalExp ha0, restrictDegOp_formalExp hb0]

/-- Truncated Lie algebra series associated to coordinates `a : TruncIndex n d → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def truncLieSeries (n d : ℕ) (a : TruncIndex n d → ℝ) : constCoeffLieAlg n :=
  ⟨fun α ↦ if h0 : α = 0 then 0 else if hle : multiDeg α ≤ d then a ⟨α, h0, hle⟩ else 0,
    show (if h0 : (0 : Fin n →₀ ℕ) = 0 then (0 : ℝ) else
      if hle : multiDeg 0 ≤ d then a ⟨0, h0, hle⟩ else 0) = 0 from dite_eq_left rfl⟩

/-- Coordinate linear equivalence `(TruncIndex n d → ℝ) ≃ₗ[ℝ] constCoeffLieAlgDeg n d`. -/
@[nolint defsWithUnderscore]
noncomputable def lieAlgCoordEquiv (n d : ℕ) :
    (TruncIndex n d → ℝ) ≃ₗ[ℝ] constCoeffLieAlgDeg n d where
  toFun a := ⟨restrictDegOp n d (truncLieSeries n d a).1,
    ⟨(truncLieSeries n d a).1, (truncLieSeries n d a).2, rfl⟩⟩
  invFun A α := degOpCoord n d A.1 α.1 α.2.2
  map_add' a b := Subtype.ext (by
    change restrictDegOp n d _ = restrictDegOp n d _ + restrictDegOp n d _
    rw [← map_add, restrictDegOp_eq_iff]; intro α hα; rw [map_add]
    change (if h0 : α = 0 then (0 : ℝ) else _) =
      (if h0 : α = 0 then (0 : ℝ) else _) + (if h0 : α = 0 then (0 : ℝ) else _)
    by_cases h0 : α = 0 <;> simp [h0, hα])
  map_smul' r a := Subtype.ext (by
    change restrictDegOp n d _ = r • restrictDegOp n d _
    rw [← map_smul, restrictDegOp_eq_iff]; intro α hα; rw [map_smul]
    change (if h0 : α = 0 then (0 : ℝ) else _) = r • (if h0 : α = 0 then (0 : ℝ) else _)
    by_cases h0 : α = 0 <;> simp [h0, hα])
  left_inv a := funext fun ⟨α, h0, hle⟩ ↦ by
    change degOpCoord n d (restrictDegOp n d (truncLieSeries n d a).1) α hle = a ⟨α, h0, hle⟩
    rw [degOpCoord_restrictDegOp]
    change (if h : α = 0 then (0 : ℝ) else if h' : multiDeg α ≤ d then a ⟨α, h, h'⟩ else 0) = _
    rw [dite_eq_right h0, dite_eq_left hle]
  right_inv A := by
    obtain ⟨a, ha, hAa⟩ := mem_constCoeffLieAlgDeg_iff.mp A.2
    apply Subtype.ext; change restrictDegOp n d _ = A.1
    rw [← hAa, restrictDegOp_eq_iff]; intro α hα
    change (if h0 : α = 0 then (0 : ℝ) else if hle : multiDeg α ≤ d then _ else 0) = _
    by_cases h0 : α = 0
    · subst h0; rw [dite_eq_left rfl, coeff_zero_eq_constantCoeff, mem_constCoeffLieAlg_iff.mp ha]
    · rw [dite_eq_right h0, dite_eq_left hα]
      change degOpCoord n d A.1 α hα = MvPowerSeries.coeff α a
      rw [← hAa, degOpCoord_restrictDegOp]

private lemma contDiff_truncLieSeries_coord (n d : ℕ) (α : Fin n →₀ ℕ) (hα : multiDeg α ≤ d) :
    ContDiff ℝ ∞ (fun a : TruncIndex n d → ℝ ↦
      MvPowerSeries.coeff α (truncLieSeries n d a).1) := by
  by_cases h0 : α = 0
  · subst h0
    have hfun : (fun a : TruncIndex n d → ℝ ↦
        MvPowerSeries.coeff 0 (truncLieSeries n d a).1) = fun _ ↦ (0 : ℝ) :=
      funext fun a ↦ mem_constCoeffLieAlg_iff.mp (truncLieSeries n d a).2
    rw [hfun]; exact contDiff_const
  · have hfun : (fun a : TruncIndex n d → ℝ ↦
        MvPowerSeries.coeff α (truncLieSeries n d a).1) = fun a ↦ a ⟨α, h0, hα⟩ :=
      funext fun a ↦ by
        change (if h : α = 0 then (0 : ℝ) else if h' : multiDeg α ≤ d then a ⟨α, h, h'⟩ else 0) = _
        rw [dite_eq_right h0, dite_eq_left hα]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TruncIndex n d ↦ ℝ)
      ⟨α, h0, hα⟩).contDiff

/-- `expDeg n d` is smooth ($C^\infty$) in global Euclidean coordinates. -/
theorem contDiff_expDeg_coord (n d : ℕ) :
    ContDiff ℝ ∞ (fun a : TruncIndex n d → ℝ ↦
      (iotaDeg n d).symm (expDeg n d (lieAlgCoordEquiv n d a))) := by
  rw [contDiff_pi]; intro ⟨γ, hγ0, hγle⟩
  obtain ⟨P, hP⟩ := constCoeffExp_exists_poly (n := n) γ
  have hfun : (fun a : TruncIndex n d → ℝ ↦
      (iotaDeg n d).symm (expDeg n d (lieAlgCoordEquiv n d a)) ⟨γ, hγ0, hγle⟩) =
      (fun x ↦ MvPolynomial.eval x P) ∘ fun a α ↦
        MvPowerSeries.coeff α.1 (truncLieSeries n d a).1 := funext fun a ↦ by
    have hexp : (expDeg n d (lieAlgCoordEquiv n d a)).toEnd =
        restrictDegOp n d (constCoeffExp (truncLieSeries n d a)).val := by
      rw [expDeg_toEnd, constCoeffExp_val]
      exact (restrictDegOp_formalExp (mem_constCoeffLieAlg_iff.mp (truncLieSeries n d a).2)).symm
    rw [iotaDeg_symm_apply, hexp, degOpCoord_restrictDegOp, hP]; rfl
  rw [hfun]; exact (contDiff_mvPoly_eval P).comp (contDiff_pi.mpr fun α ↦
    contDiff_truncLieSeries_coord n d α.1 (α.2.trans hγle))

/-- `logDeg n d` is smooth ($C^\infty$) in global Euclidean coordinates. -/
theorem contDiff_logDeg_coord (n d : ℕ) :
    ContDiff ℝ ∞ (fun a : TruncIndex n d → ℝ ↦
      (lieAlgCoordEquiv n d).symm (logDeg n d (iotaDeg n d a))) := by
  rw [contDiff_pi]; intro ⟨γ, hγ0, hγle⟩
  obtain ⟨P, hP⟩ := constCoeffLog_exists_poly (n := n) γ
  have hfun : (fun a : TruncIndex n d → ℝ ↦
      (lieAlgCoordEquiv n d).symm (logDeg n d (iotaDeg n d a)) ⟨γ, hγ0, hγle⟩) =
      (fun x ↦ MvPolynomial.eval x P) ∘ fun a α ↦
        MvPowerSeries.coeff α.1 (truncGroupSeries n d a).val := funext fun a ↦ by
    have hlog : (logDeg n d (iotaDeg n d a)).1 =
        restrictDegOp n d (constCoeffLog (truncGroupSeries n d a)).1 := by
      rw [logDeg_val, iotaDeg_apply, constCoeffLog_val]
      exact (restrictDegOp_formalLog (truncGroupSeries n d a).constantCoeff_eq_one).symm
    change degOpCoord n d (logDeg n d (iotaDeg n d a)).1 γ hγle = _
    rw [hlog, degOpCoord_restrictDegOp, hP]; rfl
  rw [hfun]; exact (contDiff_mvPoly_eval P).comp (contDiff_pi.mpr fun α ↦
    contDiff_truncGroupSeries_coord n d α.1 (α.2.trans hγle))

/-- Tangent derivative at $0$ of `expDeg`: $\left.\frac{d}{dt}\right|_{t=0} \exp_d(t A) = A$. -/
theorem hasDerivAt_expDeg_zero (A : constCoeffLieAlgDeg n d) :
    HasDerivAt (fun t : ℝ ↦ (iotaDeg n d).symm (expDeg n d (t • A)))
      ((lieAlgCoordEquiv n d).symm A) 0 := by
  rw [hasDerivAt_pi]; intro ⟨γ, hγ0, hγle⟩
  obtain ⟨a, ha, hAa⟩ := mem_constCoeffLieAlgDeg_iff.mp A.2
  let u : constCoeffLieAlg n := ⟨a, ha⟩
  have hfun : (fun t : ℝ ↦ (iotaDeg n d).symm (expDeg n d (t • A)) ⟨γ, hγ0, hγle⟩) =
      fun t ↦ MvPowerSeries.coeff γ (constCoeffExp (t • u)).val := funext fun t ↦ by
    have htA : (t • A).1 = restrictDegOp n d (t • u).1 := by
      change t • A.1 = restrictDegOp n d (t • a); rw [map_smul, hAa]
    rw [iotaDeg_symm_apply, expDeg_toEnd, htA,
      ← restrictDegOp_formalExp (mem_constCoeffLieAlg_iff.mp (t • u).2),
      degOpCoord_restrictDegOp, constCoeffExp_val]
  have hval : MvPowerSeries.coeff γ u.1 = ((lieAlgCoordEquiv n d).symm A) ⟨γ, hγ0, hγle⟩ := by
    change MvPowerSeries.coeff γ a = degOpCoord n d A.1 γ hγle
    rw [← hAa, degOpCoord_restrictDegOp]
  rw [hfun, ← hval]; exact hasDerivAt_coeff_constCoeffExp_zero u γ

end BoundedDegreeGroup

end Papers.arxiv_2602_10926
