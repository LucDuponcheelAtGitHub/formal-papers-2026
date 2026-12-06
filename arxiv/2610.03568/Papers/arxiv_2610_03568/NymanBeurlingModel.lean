module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog
public import TauCeti.Analysis.Fourier.Hardy.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Unit-Interval $L^2$ Isometric Model and Nyman–Beurling Step Functions

This module builds the isometric embedding `hardyToUnitL2ₗᵢ` from `TauCeti.HardySpace` into
$L^2((0, 1])$ sending the monomial basis $e_j$ to the orthonormal step-function basis
`stepBasis j`, and identifies the inner products of the Nyman–Beurling fractional-part functions
`nbElem k` ($k \ge 2$) with `PaperLib.HardySpace.noorLog k`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2610_03568

/-! ### 1. Step-Function Isometric Embedding `TauCeti.HardySpace →ₗᵢ[ℂ] L²((0, 1])` -/

/-- Lebesgue measure restricted to `(0, 1]`. -/
abbrev unitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Finiteness of `unitMeasure` on `(0, 1]`. -/
scoped instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

/-- Complex $L^2((0, 1])$ Hilbert space. -/
abbrev UnitL2 : Type := Lp ℂ 2 unitMeasure

/-- Piecewise-constant step functions corresponding to the monomial basis $(e_j)_{j \ge 0}$. -/
def stepBasisFn : ℕ → ℝ → ℂ
  | 0 => Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ))
  | m + 1 => fun t ↦
      Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ))) (fun _ ↦ ((m + 1 : ℕ) : ℂ)) t -
        Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ))) (fun _ ↦ ((m + 2 : ℕ) : ℂ)) t

/-- Evaluation of `stepBasisFn 0` on `(0, 1]`. -/
@[simp]
theorem stepBasisFn_zero_apply {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    stepBasisFn 0 t = -1 := by
  simp [stepBasisFn, ht]

/-- Evaluation of `stepBasisFn (m + 1)`. -/
@[simp]
theorem stepBasisFn_succ_apply (m : ℕ) (t : ℝ) :
    stepBasisFn (m + 1) t =
      Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ))) (fun _ ↦ ((m + 1 : ℕ) : ℂ)) t -
        Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ))) (fun _ ↦ ((m + 2 : ℕ) : ℂ)) t := by
  simp [stepBasisFn]

/-- Constant function on `(0, b]` belongs to $L^2((0, 1])$. -/
theorem memLp_indicator_Ioc_const (b : ℝ) (c : ℂ) :
    MemLp (Set.indicator (Set.Ioc (0 : ℝ) b) (fun _ ↦ c)) 2 unitMeasure :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet c (Or.inr (measure_ne_top _ _))

/-- Each `stepBasisFn j` lies in $L^2((0, 1])$. -/
theorem memLp_stepBasisFn (j : ℕ) : MemLp (stepBasisFn j) 2 unitMeasure := by
  cases j with
  | zero => exact memLp_indicator_Ioc_const 1 (-1)
  | succ m =>
    exact (memLp_indicator_Ioc_const (1 / ((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℂ)).sub
      (memLp_indicator_Ioc_const (1 / ((m + 2 : ℕ) : ℝ)) ((m + 2 : ℕ) : ℂ))

/-- The $j$-th orthonormal step basis element in $L^2((0, 1])$. -/
def stepBasis (j : ℕ) : UnitL2 := (memLp_stepBasisFn j).toLp (stepBasisFn j)

/-- A.e. equality between `stepBasis j` and `stepBasisFn j` on `(0, 1]`. -/
theorem coeFn_stepBasis (j : ℕ) :
    (stepBasis j : ℝ → ℂ) =ᵐ[unitMeasure] stepBasisFn j :=
  (memLp_stepBasisFn j).coeFn_toLp

private lemma inner_indicator_Ioc_eq_of_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (c₁ c₂ : ℂ) :
    ⟪(memLp_indicator_Ioc_const a c₁).toLp _, (memLp_indicator_Ioc_const b c₂).toLp _⟫_ℂ =
      (a : ℂ) * starRingEnd ℂ c₁ * c₂ := by
  rw [L2.inner_def]
  have hae := (memLp_indicator_Ioc_const a c₁).coeFn_toLp.and
    (memLp_indicator_Ioc_const b c₂).coeFn_toLp
  rw [integral_congr_ae (hae.mono fun t ⟨h1, h2⟩ ↦ by rw [h1, h2, RCLike.inner_apply, mul_comm])]
  have hind : ∀ t : ℝ, starRingEnd ℂ (Set.indicator (Set.Ioc 0 a) (fun _ ↦ c₁) t) *
      Set.indicator (Set.Ioc 0 b) (fun _ ↦ c₂) t =
      Set.indicator (Set.Ioc 0 a) (fun _ ↦ starRingEnd ℂ c₁ * c₂) t := fun t ↦ by
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) a
    · simp [ht, Set.Ioc_subset_Ioc_right hab ht]
    · simp [ht]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (hab.trans hb1)), integral_const,
    Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ha0, Complex.real_smul]
  ring

private lemma inner_stepIndicator {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⟪(memLp_indicator_Ioc_const (1 / (a : ℝ)) (a : ℂ)).toLp _,
      (memLp_indicator_Ioc_const (1 / (b : ℝ)) (b : ℂ)).toLp _⟫_ℂ = ((min a b : ℕ) : ℂ) := by
  wlog hab : a ≤ b generalizing a b
  · rw [← inner_conj_symm, this hb ha (le_of_not_ge hab), Nat.min_comm, map_natCast]
  have h := inner_indicator_Ioc_eq_of_le (by positivity)
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab))
    (div_le_one_of_le₀ (Nat.one_le_cast.mpr ha) (by positivity)) (b : ℂ) (a : ℂ)
  rw [← inner_conj_symm, h, Nat.min_eq_left hab]
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [map_mul, map_div₀, map_one, map_natCast, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast]
  field_simp [hb_ne]

private lemma stepBasis_succ_eq (m : ℕ) :
    stepBasis (m + 1) =
      (memLp_indicator_Ioc_const (1 / ((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℂ)).toLp _ -
        (memLp_indicator_Ioc_const (1 / ((m + 2 : ℕ) : ℝ)) ((m + 2 : ℕ) : ℂ)).toLp _ :=
  MemLp.toLp_sub _ _

/-- `stepBasis 0` equals `-1_{(0, 1]}` in `UnitL2`. -/
theorem stepBasis_zero_eq :
    stepBasis 0 = -(memLp_indicator_Ioc_const (1 : ℝ) (1 : ℂ)).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_stepBasisFn 0).coeFn_toLp,
    (memLp_indicator_Ioc_const (1 : ℝ) (1 : ℂ)).coeFn_toLp,
    Lp.coeFn_neg ((memLp_indicator_Ioc_const (1 : ℝ) (1 : ℂ)).toLp _)]
    with t ht1 ht2 ht3
  change ((memLp_stepBasisFn 0).toLp (stepBasisFn 0) : ℝ → ℂ) t = _
  dsimp only [Pi.neg_apply] at ht3; rw [ht1, ht3, ht2]
  simp only [stepBasisFn]; by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]

private lemma inner_stepBasis_zero_succ (m : ℕ) : ⟪stepBasis 0, stepBasis (m + 1)⟫_ℂ = 0 := by
  have h1 : (memLp_indicator_Ioc_const (1 : ℝ) (1 : ℂ)).toLp _ =
      (memLp_indicator_Ioc_const (1 / ((1 : ℕ) : ℝ)) ((1 : ℕ) : ℂ)).toLp _ := by simp
  rw [stepBasis_zero_eq, h1, stepBasis_succ_eq, inner_neg_left, inner_sub_right,
    inner_stepIndicator le_rfl (Nat.succ_pos m), inner_stepIndicator le_rfl (Nat.succ_pos (m + 1))]
  simp

private lemma orthonormal_stepBasis : Orthonormal ℂ stepBasis := by
  rw [orthonormal_iff_ite]; intro i j
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [↓reduceIte, stepBasis, stepBasisFn]
      simpa using inner_indicator_Ioc_eq_of_le zero_le_one le_rfl le_rfl (-1 : ℂ) (-1 : ℂ)
    | succ m => simpa using inner_stepBasis_zero_succ m
  | succ m =>
    cases j with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [← inner_conj_symm, inner_stepBasis_zero_succ m, map_zero]
    | succ n =>
      wlog hmn : m ≤ n generalizing m n
      · rw [← inner_conj_symm, this n m (le_of_not_ge hmn)]
        simp only [Nat.add_right_cancel_iff, eq_comm]; split_ifs <;> simp
      rw [stepBasis_succ_eq m, stepBasis_succ_eq n, inner_sub_left, inner_sub_right,
        inner_sub_right, inner_stepIndicator (Nat.succ_pos m) (Nat.succ_pos n),
        inner_stepIndicator (Nat.succ_pos m) (Nat.succ_pos (n + 1)),
        inner_stepIndicator (Nat.succ_pos (m + 1)) (Nat.succ_pos n),
        inner_stepIndicator (Nat.succ_pos (m + 1)) (Nat.succ_pos (n + 1))]
      rcases lt_or_eq_of_le hmn with hlt | rfl
      · simp only [Nat.add_right_cancel_iff, hlt.ne, ↓reduceIte,
          Nat.min_eq_left (by omega : m + 1 ≤ n + 1), Nat.min_eq_left (by omega : m + 1 ≤ n + 2),
          Nat.min_eq_left (by omega : m + 2 ≤ n + 1), Nat.min_eq_left (by omega : m + 2 ≤ n + 2)]
        ring
      · simp only [↓reduceIte, min_self, Nat.min_eq_left (by omega : m + 1 ≤ m + 2),
          Nat.min_eq_right (by omega : m + 1 ≤ m + 2)]
        push_cast; ring

private def stepSubmodule : Submodule ℂ UnitL2 :=
  (Submodule.span ℂ (Set.range stepBasis)).topologicalClosure

private instance : CompleteSpace stepSubmodule :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private def stepMode (j : ℕ) : stepSubmodule :=
  ⟨stepBasis j, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)⟩

private def stepHilbertBasis : HilbertBasis ℕ ℂ stepSubmodule :=
  HilbertBasis.mkOfOrthogonalEqBot
    ((stepSubmodule.subtypeₗᵢ.orthonormal_comp_iff (v := stepMode)).mp orthonormal_stepBasis) (by
    refine le_antisymm (fun x hx ↦ Subtype.ext ?_) bot_le
    let f : UnitL2 →L[ℂ] ℂ := innerSL ℂ (x : UnitL2)
    have hle : stepSubmodule ≤ f.ker := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; simpa [f, stepMode] using
        (Submodule.mem_orthogonal' _ _).mp hx (stepMode j) (Submodule.subset_span ⟨j, rfl⟩)))
      f.isClosed_ker
    exact inner_self_eq_zero.mp (hle x.2))

private lemma stepHilbertBasis_apply (j : ℕ) : stepHilbertBasis j = stepMode j :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) j

/-- Isometric embedding `TauCeti.HardySpace →ₗᵢ[ℂ] UnitL2` mapping `hardyBasis j` to
`stepBasis j`. -/
def hardyToUnitL2ₗᵢ : TauCeti.HardySpace →ₗᵢ[ℂ] UnitL2 :=
  stepSubmodule.subtypeₗᵢ.comp
    (TauCeti.hardyBasis.repr.trans stepHilbertBasis.repr.symm).toLinearIsometry

/-- `hardyToUnitL2ₗᵢ` maps the $j$-th monomial basis element to `stepBasis j`. -/
theorem hardyToUnitL2ₗᵢ_basis (j : ℕ) :
    hardyToUnitL2ₗᵢ (TauCeti.hardyBasis j) = stepBasis j := by
  simp [hardyToUnitL2ₗᵢ, TauCeti.hardyBasis.repr_self, stepHilbertBasis.repr_symm_single,
    stepHilbertBasis_apply, stepMode]

/-! ### 2. Nyman–Beurling Functions in `L²((0, 1])` and Basis Inner Products -/

/-- The classical Nyman–Beurling fractional-part function
$t \mapsto \{1 / (k t)\} - k^{-1} \{1 / t\}$ for $k \ge 1$ ($0$ for $k = 0$). -/
def nbFn (k : ℕ) (t : ℝ) : ℂ :=
  if k = 0 then 0 else
    (((Int.fract (1 / ((k : ℝ) * t)) - (1 / (k : ℝ)) * Int.fract (1 / t) : ℝ) : ℂ))

/-- Evaluation of `nbFn k t` for `k ≠ 0`. -/
@[simp]
theorem nbFn_apply {k : ℕ} (hk : k ≠ 0) (t : ℝ) :
    nbFn k t =
      (((Int.fract (1 / ((k : ℝ) * t)) - (1 / (k : ℝ)) * Int.fract (1 / t) : ℝ) : ℂ)) := by
  simp [nbFn, hk]

/-- Pointwise bound `‖nbFn k t‖ ≤ 2`. -/
theorem norm_nbFn_le (k : ℕ) (t : ℝ) : ‖nbFn k t‖ ≤ 2 := by
  by_cases hk : k = 0
  · simp [nbFn, hk]
  · simp only [nbFn, hk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hinv_le : 1 / (k : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)) (by positivity)
    have hprod_le : (1 / (k : ℝ)) * Int.fract (1 / t) ≤ 1 := by
      nlinarith [Int.fract_nonneg (1 / t), (Int.fract_lt_one (1 / t)).le]
    constructor <;>
      linarith [Int.fract_nonneg (1 / ((k : ℝ) * t)), (Int.fract_lt_one (1 / ((k : ℝ) * t))).le,
        Int.fract_nonneg (1 / t), show 0 ≤ (1 / (k : ℝ)) * Int.fract (1 / t) by positivity]

/-- `nbFn k` is measurable on `ℝ`. -/
theorem measurable_nbFn (k : ℕ) : Measurable (nbFn k) := by
  unfold nbFn
  split_ifs with hk
  · exact measurable_const
  · exact Complex.measurable_ofReal.comp
      ((measurable_fract.comp (measurable_const.div (measurable_const.mul measurable_id))).sub
        (measurable_const.mul (measurable_fract.comp (measurable_const.div measurable_id))))

/-- `nbFn k` belongs to $L^2((0, 1])$. -/
theorem memLp_nbFn (k : ℕ) : MemLp (nbFn k) 2 unitMeasure :=
  MemLp.of_bound (measurable_nbFn k).aestronglyMeasurable 2 (ae_of_all _ (norm_nbFn_le k))

/-- `nbFn k` as an element of `UnitL2`. -/
def nbElem (k : ℕ) : UnitL2 := (memLp_nbFn k).toLp (nbFn k)

/-- A.e. equality between `nbElem k` and `nbFn k` on `(0, 1]`. -/
theorem coeFn_nbElem (k : ℕ) :
    (nbElem k : ℝ → ℂ) =ᵐ[unitMeasure] nbFn k :=
  (memLp_nbFn k).coeFn_toLp

private lemma nbFn_eq_mod_of_mem_Ioo {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {t : ℝ}
    (ht1 : 1 / ((r + 1 : ℕ) : ℝ) < t) (ht2 : t < 1 / (r : ℝ)) :
    (k : ℂ) * nbFn k t = (((r % k : ℕ) : ℝ) : ℂ) := by
  have hk0 : k ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr hr1_pos) ht1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1t_gt : (r : ℝ) < 1 / t :=
    (lt_div_iff₀ ht0).mpr (by have := (lt_div_iff₀ hr_pos).mp ht2; linarith)
  have h1t_lt : 1 / t < ((r + 1 : ℕ) : ℝ) :=
    (div_lt_iff₀ ht0).mpr (by have := (div_lt_iff₀ hr1_pos).mp ht1; linarith)
  have hfl1 : ⌊1 / t⌋ = (r : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1t_gt.le, by exact_mod_cast h1t_lt⟩
  have hcast : (r : ℝ) = (k : ℝ) * ((r / k : ℕ) : ℝ) + ((r % k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod r k).symm
  have hq_le : ((r / k : ℕ) : ℝ) ≤ (r : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; nlinarith [(Nat.cast_nonneg (α := ℝ) (r % k))]
  have hq1_gt : ((r + 1 : ℕ) : ℝ) / (k : ℝ) ≤ ((r / k + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    have hmod_le : ((r % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.mod_lt r (by omega)
    push_cast; nlinarith
  have h1kt_eq : 1 / ((k : ℝ) * t) = (1 / t) / (k : ℝ) := by ring
  have hfl2 : ⌊1 / ((k : ℝ) * t)⌋ = ((r / k : ℕ) : ℤ) := Int.floor_eq_iff.mpr ⟨
    by exact_mod_cast h1kt_eq ▸ hq_le.trans ((div_lt_div_iff_of_pos_right hk_pos).mpr h1t_gt).le,
    by exact_mod_cast h1kt_eq ▸ ((div_lt_div_iff_of_pos_right hk_pos).mpr h1t_lt).trans_le hq1_gt⟩
  simp only [nbFn, hk0, ↓reduceIte, Int.fract, hfl1, hfl2, Int.cast_natCast]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
  have hmod_real : ((r % k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) := by linarith
  rw [hmod_real]; field_simp [hk_pos.ne', ht0.ne']; ring

private lemma integral_Ioc_nbFn_eq {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∫ t in Set.Ioc (1 / ((r + 1 : ℕ) : ℝ)) (1 / (r : ℝ)), (k : ℂ) * nbFn k t =
      ((((r % k : ℕ) : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ nbFn_eq_mod_of_mem_Ioo hk hr ht.1 ht.2,
    setIntegral_const, Measure.real_def, Real.volume_Ioo]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (one_div_le_one_div_of_le hr_pos
    (by exact_mod_cast Nat.le_succ r))), Complex.real_smul, ← Complex.ofReal_mul]
  congr 1; field_simp [hr_pos.ne', hr1_pos.ne']; push_cast; ring

private lemma Ioc_zero_one_div_eq_iUnion {m : ℕ} (hm : 1 ≤ m) :
    Set.Ioc (0 : ℝ) (1 / (m : ℝ)) =
      ⋃ n : ℕ, Set.Ioc (1 / ((m + n + 1 : ℕ) : ℝ)) (1 / ((m + n : ℕ) : ℝ)) := by
  ext t; simp only [Set.mem_Ioc, Set.mem_iUnion]
  refine ⟨fun ⟨ht0, htm⟩ ↦ ?_, fun ⟨n, ht1, ht2⟩ ↦ ⟨lt_trans (one_div_pos.mpr (by positivity)) ht1,
    ht2.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm)
      (Nat.cast_le.mpr (Nat.le_add_right m n)))⟩⟩
  have hm_le : (m : ℝ) ≤ 1 / t :=
    (le_div_iff₀ ht0).mpr (by have := (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp htm; linarith)
  have hmn : m + (⌊1 / t⌋₊ - m) = ⌊1 / t⌋₊ := Nat.add_sub_of_le (Nat.le_floor hm_le)
  exact ⟨⌊1 / t⌋₊ - m,
    by rw [hmn]
       exact (one_div_lt (by positivity) ht0).mpr (by push_cast; exact Nat.lt_floor_add_one _),
    by rw [hmn]
       exact (le_one_div ht0 (Nat.cast_pos.mpr (by omega))).mpr (Nat.floor_le (by positivity))⟩

private lemma integral_Ioc_zero_one_div_nbFn {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∫ t in Set.Ioc (0 : ℝ) (1 / (m : ℝ)), (k : ℂ) * nbFn k t =
      ∑' n : ℕ, (((((m + n) % k : ℕ) : ℝ) /
        (((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (k : ℂ) * nbFn k t)
      (⋃ n : ℕ, Set.Ioc (1 / ((m + n + 1 : ℕ) : ℝ)) (1 / ((m + n : ℕ) : ℝ))) volume := by
    rw [← Ioc_zero_one_div_eq_iUnion hm]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_const.mul (measurable_nbFn k)).aestronglyMeasurable) (2 * (k : ℝ))
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Complex.norm_natCast]; nlinarith [norm_nbFn_le k t, (Nat.cast_nonneg (α := ℝ) k)]
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (Set.Ioc (1 / ((m + i + 1 : ℕ) : ℝ)) (1 / ((m + i : ℕ) : ℝ)))
        (Set.Ioc (1 / ((m + j + 1 : ℕ) : ℝ)) (1 / ((m + j : ℕ) : ℝ))) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m + i + 1 : ℕ) : ℝ))
      (Nat.cast_le.mpr (by omega : m + i + 1 ≤ m + j))
    linarith [hti.1, htj.2]
  rw [Ioc_zero_one_div_eq_iUnion hm,
    MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hint]
  congr 1 with n; exact integral_Ioc_nbFn_eq hk (by omega)

private lemma sum_mod_div_mul_succ_eq {k : ℕ} (hk : 2 ≤ k) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ r ∈ Finset.Ico 1 N, (((r % k : ℕ) : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) =
        (∑ n ∈ Finset.Icc 1 N, (if k ∣ n then (1 - (k : ℝ)) / (n : ℝ) else 1 / (n : ℝ))) -
          ((N % k : ℕ) : ℝ) / (N : ℝ) := by
  intro N hN; induction N, hN using Nat.le_induction with
  | base => simp [Nat.not_dvd_of_pos_of_lt zero_lt_one hk, Nat.mod_eq_of_lt hk]
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih,
      show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) from
        Finset.ext fun x ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hdvd : k ∣ N + 1
    · have hmod0 : N % k = k - 1 := by
        obtain ⟨q, hq⟩ := hdvd; have hq_pos : 1 ≤ q := by nlinarith
        have hN_eq : N = k * (q - 1) + (k - 1) := by
          have : k * q = k * (q - 1) + k := by calc k * q = k * ((q - 1) + 1) := by congr 1; omega
            _ = k * (q - 1) + k := by ring
          omega
        rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      simp only [hdvd, ↓reduceIte, Nat.mod_eq_zero_of_dvd hdvd, Nat.cast_zero, zero_div, sub_zero,
        hmod0, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      field_simp [hN_ne, hN1_ne]; push_cast; ring
    · have hmod1 : (N + 1) % k = N % k + 1 := by
        have h1 := Nat.mod_lt N (by omega : 0 < k)
        have hne : N % k + 1 ≠ k := fun heq ↦ hdvd ⟨N / k + 1, by
          have := Nat.div_add_mod N k; linarith⟩
        rw [Nat.add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : N % k + 1 < k)]
      simp only [hdvd, ↓reduceIte, hmod1, Nat.cast_add, Nat.cast_one]
      field_simp [hN_ne, hN1_ne]; ring

private lemma summable_mod_div_mul_succ (k : ℕ) (hk : 2 ≤ k) :
    Summable fun r : ℕ ↦ ((r % k : ℕ) : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left (k : ℝ))
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hmod_le : ((r % k : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.mod_lt _ (by omega)).le
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hsq : ((r : ℕ) : ℝ) ^ (2 : ℝ) ≤ (r : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ r) hr_pos.le
    calc ((r % k : ℕ) : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))
        ≤ (k : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ (k : ℝ) / (((r : ℕ) : ℝ) ^ (2 : ℝ)) := by gcongr
      _ = (k : ℝ) * (((r : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := div_eq_mul_inv _ _

private lemma sum_Icc_one_div_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) = (harmonic N : ℝ) := by
  have hbij : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) =
      ∑ i ∈ Finset.range N, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) :=
    Finset.sum_bij (fun n _ ↦ n - 1)
      (fun _ hn ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hn; omega))
      (fun _ ha _ hb h ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by
        simp only [Finset.mem_range] at hi; omega⟩, by omega⟩)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; rw [Nat.sub_add_cancel hn.1])
  rw [hbij, harmonic, Rat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [one_div]

private lemma tsum_mod_div_mul_succ_eq_log {k : ℕ} (hk : 2 ≤ k) :
    ∑' n : ℕ, ((((1 + n) % k : ℕ) : ℝ) / (((1 + n : ℕ) : ℝ) * ((1 + n + 1 : ℕ) : ℝ))) =
      Real.log (k : ℝ) := by
  let f : ℕ → ℝ := fun n ↦
    (((1 + n) % k : ℕ) : ℝ) / (((1 + n : ℕ) : ℝ) * ((1 + n + 1 : ℕ) : ℝ))
  have hsumm : Summable f := (summable_mod_div_mul_succ k hk).comp_injective (fun _ _ h ↦ by omega)
  have hlim_tsum : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (k * (M + 1) - 1), f n) atTop
      (𝓝 (∑' n : ℕ, f n)) :=
    hsumm.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun M hM ↦ by have := Nat.mul_le_mul_right (M + 1) hk; omega⟩)
  have hlim_log : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (k * (M + 1) - 1), f n) atTop
      (𝓝 (Real.log (k : ℝ))) := by
    have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range (k * (M + 1) - 1), f n =
        (harmonic (k * (M + 1)) : ℝ) - (harmonic (M + 1) : ℝ) := by
      intro M; set N := k * (M + 1)
      have hshift : ∑ n ∈ Finset.range (N - 1), f n =
          ∑ r ∈ Finset.Ico 1 N, (((r % k : ℕ) : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) :=
        Finset.sum_bij (fun n _ ↦ n + 1)
          (fun _ hn ↦ by simp only [Finset.mem_range] at hn; simp only [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun r hr ↦ by simp only [Finset.mem_Ico] at hr
                         exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ ↦ by dsimp only [f]; congr 3 <;> ring)
      rw [hshift, sum_mod_div_mul_succ_eq hk N (Nat.mul_pos (by omega) (Nat.succ_pos M)),
        Nat.mul_mod_right, Nat.cast_zero, zero_div, sub_zero]
      have hsplit : ∑ n ∈ Finset.Icc 1 N,
            (if k ∣ n then (1 - (k : ℝ)) / (n : ℝ) else 1 / (n : ℝ)) =
          (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)) -
            ∑ n ∈ Finset.Icc 1 N, (if k ∣ n then (k : ℝ) / (n : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hsplit, sum_Icc_one_div_eq_harmonic, ← sum_Icc_one_div_eq_harmonic (M + 1)]; congr 1
      refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n / k)
        (fun n hn hne ↦ by
          simp only [Finset.mem_Icc] at hn
          have hdvd : k ∣ n := by by_contra hnd; simp [hnd] at hne
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) (by omega),
            Nat.div_le_of_le_mul (by omega)⟩)
        (fun n₁ _ hne₁ n₂ _ hne₂ heq ↦ by
          have hd1 : k ∣ n₁ := by by_contra hnd; simp [hnd] at hne₁
          have hd2 : k ∣ n₂ := by by_contra hnd; simp [hnd] at hne₂
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])
        (fun m hm _ ↦ by
          simp only [Finset.mem_Icc] at hm
          refine ⟨k * m, Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hm.1,
            Nat.mul_le_mul_left k hm.2⟩, ?_, Nat.mul_div_cancel_left m (by omega)⟩
          simp only [dvd_mul_right, ↓reduceIte, Nat.cast_mul, ne_eq]
          field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
            Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]; norm_num)
        (fun n _ hne ↦ by
          have hdvd : k ∣ n := by by_contra hnd; simp [hnd] at hne
          have hcast : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
          simp only [hdvd, ↓reduceIte, hcast]; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)])
    simp_rw [hpart]
    have hk_tend : Tendsto (fun n : ℕ ↦ k * (n + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun n hn ↦ by have := Nat.mul_le_mul_right (n + 1) hk; omega⟩
    have h1 := Real.tendsto_harmonic_sub_log.comp hk_tend
    have hsub := (h1.sub (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1))).add_const
      (Real.log (k : ℝ))
    rw [sub_self, zero_add] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]; ring
  exact tendsto_nhds_unique hlim_tsum hlim_log

private lemma inner_indicator_Ioc_one_div_nbElem {k m : ℕ} (hm : 1 ≤ m) :
    ⟪(memLp_indicator_Ioc_const (1 / (m : ℝ)) (m : ℂ)).toLp _, (k : ℂ) • nbElem k⟫_ℂ =
      (m : ℂ) * ∫ t in Set.Ioc (0 : ℝ) (1 / (m : ℝ)), (k : ℂ) * nbFn k t := by
  rw [inner_smul_right, L2.inner_def]
  have hm_le1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hm) (Nat.cast_nonneg m)
  have hae := (memLp_indicator_Ioc_const (1 / (m : ℝ)) (m : ℂ)).coeFn_toLp.and
    (memLp_nbFn k).coeFn_toLp
  have hint_eq : (∫ t : ℝ, ⟪((memLp_indicator_Ioc_const (1 / (m : ℝ)) (m : ℂ)).toLp _ : ℝ → ℂ) t,
      (nbElem k : ℝ → ℂ) t⟫_ℂ ∂unitMeasure) =
      (m : ℂ) * ∫ t in Set.Ioc (0 : ℝ) (1 / (m : ℝ)), nbFn k t := by
    rw [integral_congr_ae (hae.mono fun t ⟨h1, h2⟩ ↦ by
      change ⟪((memLp_indicator_Ioc_const (1 / (m : ℝ)) (m : ℂ)).toLp _ : ℝ → ℂ) t,
        ((memLp_nbFn k).toLp (nbFn k) : ℝ → ℂ) t⟫_ℂ = _; rw [h1, h2, RCLike.inner_apply, mul_comm])]
    have hind : ∀ t : ℝ,
        starRingEnd ℂ (Set.indicator (Set.Ioc 0 (1 / (m : ℝ))) (fun _ ↦ (m : ℂ)) t) * nbFn k t =
        Set.indicator (Set.Ioc 0 (1 / (m : ℝ))) (fun s ↦ (m : ℂ) * nbFn k s) t := fun t ↦ by
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) (1 / (m : ℝ))
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, map_natCast]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, map_zero, zero_mul]
    simp_rw [hind]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hm_le1), integral_const_mul]
  rw [hint_eq, integral_const_mul]; ring

private lemma inner_stepBasis_nbElem {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    ⟪stepBasis j, (k : ℂ) • nbElem k⟫_ℂ =
      TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j := by
  have hk0 : k ≠ 0 := by omega
  rw [PaperLib.HardySpace.hardyBasis_repr_noorLog k j,
    PaperLib.HardySpace.noorLogCoeff_of_ne_zero hk0 j]
  cases j with
  | zero =>
    have h1 : (memLp_indicator_Ioc_const (1 : ℝ) (1 : ℂ)).toLp _ =
        (memLp_indicator_Ioc_const (1 / ((1 : ℕ) : ℝ)) ((1 : ℕ) : ℂ)).toLp _ := by simp
    rw [stepBasis_zero_eq, h1, inner_neg_left, inner_indicator_Ioc_one_div_nbElem le_rfl,
      integral_Ioc_zero_one_div_nbFn hk le_rfl]
    simp only [Nat.cast_one, one_mul, Nat.zero_div,
      Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, sub_zero, zero_sub]
    rw [← Complex.ofReal_tsum, tsum_mod_div_mul_succ_eq_log hk, Complex.ofReal_neg]
  | succ m =>
    rw [stepBasis_succ_eq, inner_sub_left, inner_indicator_Ioc_one_div_nbElem (Nat.succ_pos m),
      inner_indicator_Ioc_one_div_nbElem (Nat.succ_pos (m + 1)),
      integral_Ioc_zero_one_div_nbFn hk (Nat.succ_pos m),
      integral_Ioc_zero_one_div_nbFn hk (Nat.succ_pos (m + 1))]
    let g : ℕ → ℝ := fun r ↦ ((r % k : ℕ) : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))
    have hsumm_g : Summable g := summable_mod_div_mul_succ k hk
    have hs1 : Summable fun n : ℕ ↦ g (m + 1 + n) := hsumm_g.comp_injective (fun _ _ h ↦ by omega)
    have hs0 : Summable fun n : ℕ ↦ g (1 + n) := hsumm_g.comp_injective (fun _ _ h ↦ by omega)
    have hsplit_m1 : ∑' n : ℕ, g (m + 1 + n) = g (m + 1) + ∑' n : ℕ, g (m + 2 + n) := by
      rw [hs1.tsum_eq_zero_add, add_zero]; congr 1; exact tsum_congr fun n ↦ congrArg g (by omega)
    have htail : (∑' n : ℕ, g (1 + n)) =
        (∑ r ∈ Finset.Ico 1 (m + 2), g r) + ∑' n : ℕ, g (m + 2 + n) := by
      have hsum_eq : ∑ i ∈ Finset.range (m + 1), g (1 + i) = ∑ r ∈ Finset.Ico 1 (m + 2), g r :=
        Finset.sum_bij (fun i _ ↦ 1 + i)
          (fun _ hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun r hr ↦ by simp only [Finset.mem_Ico] at hr
                         exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ ↦ rfl)
      rw [← hs0.sum_add_tsum_nat_add (m + 1), hsum_eq]
      congr 1; exact tsum_congr fun n ↦ congrArg g (by omega)
    have hlog_eq : ∑' n : ℕ, g (1 + n) = Real.log (k : ℝ) := tsum_mod_div_mul_succ_eq_log hk
    have hfin_eq : ∑ r ∈ Finset.Ico 1 (m + 2), g r =
        (∑ n ∈ Finset.Icc 1 (m + 1), (if k ∣ n then (1 - (k : ℝ)) / (n : ℝ) else 1 / (n : ℝ))) -
          (((m + 1) % k : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      rw [Finset.sum_Ico_succ_top (Nat.succ_pos m),
        sum_mod_div_mul_succ_eq hk (m + 1) (Nat.succ_pos m)]
      dsimp only [g]
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
      rw [show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) from rfl]
      field_simp [hm1_ne, hm2_ne]; push_cast; ring
    have hharm_sub :
        (∑ n ∈ Finset.Icc 1 (m + 1), (if k ∣ n then (1 - (k : ℝ)) / (n : ℝ) else 1 / (n : ℝ))) =
          (∑ x ∈ Finset.Icc 1 (m + 1), (x : ℝ)⁻¹) -
            ∑ j ∈ Finset.Icc 1 ((m + 1) / k), (j : ℝ)⁻¹ := by
      clear hsplit_m1 htail hlog_eq hfin_eq hs1
      induction m with
      | zero =>
        have hdiv : 1 / k = 0 := Nat.div_eq_of_lt hk
        have hndvd : ¬ k ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hk
        simp [hdiv, hndvd]
      | succ m ihm =>
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ihm]
        by_cases hdvd : k ∣ (m + 2)
        · simp only [hdvd, ↓reduceIte]
          have hdiv : (m + 2) / k = (m + 1) / k + 1 := Nat.succ_div_of_dvd hdvd
          have hIcc2 : Finset.Icc 1 ((m + 2) / k) =
              insert ((m + 2) / k) (Finset.Icc 1 ((m + 1) / k)) := by
            ext x; rw [hdiv]; simp only [Finset.mem_Icc, Finset.mem_insert]
            generalize (m + 1) / k = q; omega
          rcases hdvd with ⟨q, hq⟩
          have hq_eq : (m + 2) / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
          have hcast : (((m + 2) / k : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) / (k : ℝ) := by
            rw [hq_eq, hq, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk0)]
          rw [hIcc2, Finset.sum_insert (by rw [hdiv]; simp), hcast, inv_div]
          have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hm2_ne]; ring
        · simp only [hdvd, ↓reduceIte]
          rw [Nat.succ_div_of_not_dvd hdvd, one_div]; ring
    have hm1_g : ((m + 1 : ℕ) : ℝ) * g (m + 1) =
        (((m + 1) % k : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      dsimp only [g]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
    have hdiff1 : ((m + 1 : ℕ) : ℝ) * ∑' n : ℕ, g (m + 1 + n) -
        ((m + 2 : ℕ) : ℝ) * ∑' n : ℕ, g (m + 2 + n) =
        ((m + 1 : ℕ) : ℝ) * g (m + 1) - ∑' n : ℕ, g (m + 2 + n) := by
      rw [hsplit_m1, show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]; ring
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by linarith)

/-- The inner product of `k • nbElem k` with `hardyToUnitL2ₗᵢ g` equals
`⟪PaperLib.HardySpace.noorLog k, g⟫_ℂ`. -/
theorem inner_nbElem_hardyToUnitL2ₗᵢ {k : ℕ} (hk : 2 ≤ k) (g : TauCeti.HardySpace) :
    ⟪(k : ℂ) • nbElem k, hardyToUnitL2ₗᵢ g⟫_ℂ = ⟪PaperLib.HardySpace.noorLog k, g⟫_ℂ := by
  let S : ℕ → TauCeti.HardySpace := fun N ↦
    ∑ j ∈ Finset.range N, TauCeti.hardyBasis.repr g j • TauCeti.hardyBasis j
  have h1 : Tendsto (fun N ↦ ⟪(k : ℂ) • nbElem k, hardyToUnitL2ₗᵢ (S N)⟫_ℂ) atTop
      (𝓝 ⟪(k : ℂ) • nbElem k, hardyToUnitL2ₗᵢ g⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds
      (hardyToUnitL2ₗᵢ.continuous.tendsto g |>.comp
        (TauCeti.hardyBasis.hasSum_repr g).tendsto_sum_nat)
  have h2 : Tendsto (fun N ↦ ⟪PaperLib.HardySpace.noorLog k, S N⟫_ℂ) atTop
      (𝓝 ⟪PaperLib.HardySpace.noorLog k, g⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds
      (TauCeti.hardyBasis.hasSum_repr g).tendsto_sum_nat
  have heq : ∀ N : ℕ, ⟪(k : ℂ) • nbElem k, hardyToUnitL2ₗᵢ (S N)⟫_ℂ =
      ⟪PaperLib.HardySpace.noorLog k, S N⟫_ℂ := fun N ↦ by
    dsimp only [S]; rw [map_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, hardyToUnitL2ₗᵢ_basis, ← inner_conj_symm,
      inner_stepBasis_nbElem hk j,
      TauCeti.hardyBasis.repr_apply_apply (PaperLib.HardySpace.noorLog k) j,
      inner_conj_symm]
    exact (inner_smul_right (PaperLib.HardySpace.noorLog k) (TauCeti.hardyBasis j)
      (TauCeti.hardyBasis.repr g j)).symm
  simp_rw [heq] at h1; exact tendsto_nhds_unique h1 h2

end Papers.arxiv_2610_03568

end
