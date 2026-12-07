module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Two-Level Data-Driven Spatial Branch-and-Bound

Defines the canonical Euclidean box domains, partially separable block decomposition
$f(x) = \sum_{k=1}^K f_k(s_k, x_k)$, separable convex quadratic underestimators $m_{k,r}$,
lower-bounding Formulations 1 and 2, fill-distance residual corrections, and finite-sample
neighbor geometry for `arXiv:2610.20539`.

## Main declarations

* `Papers.arxiv_2610_20539.boxSet`, `Papers.arxiv_2610_20539.unitBox`: coordinate box and
  normalized unit hypercube in `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2610_20539.pairSum`, `Papers.arxiv_2610_20539.fstSum`,
  `Papers.arxiv_2610_20539.sndSum`: isometric Euclidean product splitting on `ι ⊕ κ`.
* `Papers.arxiv_2610_20539.PartiallySeparableObj`: partially separable objective with coupling
  variables and per-block private variables.
* `Papers.arxiv_2610_20539.SeparableQuadModel`, `Papers.arxiv_2610_20539.ddcuResidualSum`,
  `Papers.arxiv_2610_20539.ddcuResidualSum_nonneg`,
  `Papers.arxiv_2610_20539.exists_underestimatesOn_separableQuadModel`: separable convex
  quadratic model with diagonal Hessian norm, exact gradient formula, and DDCU LP objective
  and feasibility.
* `Papers.arxiv_2610_20539.formulationOneLB`, `Papers.arxiv_2610_20539.formulationTwoLB`,
  `Papers.arxiv_2610_20539.residual`, `Papers.arxiv_2610_20539.safetyFactor`: Formulations 1
  and 2 using `Metric.fillDistance`.
* `Papers.arxiv_2610_20539.neighborDir`, `Papers.arxiv_2610_20539.rawResidualSlope`,
  `Papers.arxiv_2610_20539.maxNeighborDist`, `Papers.arxiv_2610_20539.dirAlignment`,
  `Papers.arxiv_2610_20539.dirAmplification`, `Papers.arxiv_2610_20539.maxDirAmplification`,
  `Papers.arxiv_2610_20539.GeomAccepted`: sample-geometry quantities and acceptance condition.

## Source correspondence

* `main.tex` (`arXiv:2610.20539`):
  - Eq. `(1)–(3)`: `boxSet`, `PartiallySeparableObj`.
  - Section 2.2, Eq. `(5)–(6)`, and Eq. `(13)`:
    `SeparableQuadModel`, `UnderestimatesOn`, `ddcuResidualSum`, `ddcuResidualSum_nonneg`,
    `exists_underestimatesOn_separableQuadModel`.
  - Formulation 1 (Eq. `(14)`): `formulationOneLB`.
  - Formulation 2 (Eq. `(17)–(19)`): `residual`, `safetyFactor`, `formulationTwoLB`.
  - Eq. `(21)–(22)` and Eq. `(35)–(37)`:
    `rawResidualSlope`, `GeomAccepted`, `neighborDir`, `dirAlignment`, `dirAmplification`,
    `maxDirAmplification`, `maxNeighborDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2610_20539

/-! ### 1. Euclidean Coordinate Boxes and Isometric Sum Splitting -/

section BoxDomains

/-- Closed coordinate box `∏ i, [l i, u i]` in `EuclideanSpace ℝ ι`. -/
def boxSet {ι : Type*} (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i : ι, x i ∈ Icc (l i) (u i)}

theorem boxSet_def {ι : Type*} (l u : ι → ℝ) :
    boxSet l u = {x : EuclideanSpace ℝ ι | ∀ i : ι, x i ∈ Icc (l i) (u i)} := by
  rfl

@[simp]
theorem mem_boxSet {ι : Type*} {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxSet l u ↔ ∀ i : ι, x i ∈ Icc (l i) (u i) := by
  rfl

/-- Normalized closed unit hypercube `[0, 1]^ι` in `EuclideanSpace ℝ ι`. -/
def unitBox (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  boxSet (fun _ : ι ↦ 0) (fun _ : ι ↦ 1)

theorem unitBox_def (ι : Type*) :
    unitBox ι = boxSet (fun _ : ι ↦ 0) (fun _ : ι ↦ 1) := by
  rfl

@[simp]
theorem mem_unitBox {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ unitBox ι ↔ ∀ i : ι, x i ∈ Icc (0 : ℝ) 1 := by
  rfl

theorem boxSet_nonempty_iff {ι : Type*} (l u : ι → ℝ) :
    (boxSet l u).Nonempty ↔ ∀ i : ι, l i ≤ u i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (hx i).1.trans (hx i).2
  · intro hlu
    refine ⟨WithLp.toLp 2 l, fun i ↦ ?_⟩
    simp [hlu i]

theorem unitBox_nonempty (ι : Type*) : (unitBox ι).Nonempty :=
  (boxSet_nonempty_iff _ _).mpr fun _ ↦ zero_le_one

theorem convex_boxSet {ι : Type*} (l u : ι → ℝ) : Convex ℝ (boxSet l u) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (l i) (u i) (hx i) (hy i) ha hb hab

theorem convex_unitBox {ι : Type*} : Convex ℝ (unitBox ι) :=
  convex_boxSet _ _

theorem isCompact_boxSet {ι : Type*} (l u : ι → ℝ) : IsCompact (boxSet l u) := by
  let e : EuclideanSpace ℝ ι ≃ₜ (ι → ℝ) := PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)
  have hpre : boxSet l u = e ⁻¹' (Set.pi univ fun i : ι ↦ Icc (l i) (u i)) := by
    ext x
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem isClosed_boxSet {ι : Type*} (l u : ι → ℝ) : IsClosed (boxSet l u) :=
  (isCompact_boxSet l u).isClosed

theorem isBounded_boxSet {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    Bornology.IsBounded (boxSet l u) := by
  let _ := Fintype.ofFinite ι
  exact (isCompact_boxSet l u).isBounded

theorem isCompact_unitBox {ι : Type*} : IsCompact (unitBox ι) :=
  isCompact_boxSet _ _

theorem isBounded_unitBox {ι : Type*} [Finite ι] : Bornology.IsBounded (unitBox ι) :=
  isBounded_boxSet _ _

theorem diam_boxSet_le {ι : Type*} [Fintype ι] {l u : ι → ℝ} :
    Metric.diam (boxSet l u) ≤ Real.sqrt (∑ i : ι, (u i - l i) ^ 2) := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi : x i ∈ Icc (l i) (u i) := mem_boxSet.mp hx i
  have hyi : y i ∈ Icc (l i) (u i) := mem_boxSet.mp hy i
  have hlu : l i ≤ u i := hxi.1.trans hxi.2
  have hdiff : |x i - y i| ≤ u i - l i := abs_sub_le_iff.mpr ⟨by linarith [hxi.2, hyi.1],
    by linarith [hxi.1, hyi.2]⟩
  calc
    ‖x i - y i‖ ^ 2 = |x i - y i| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ (u i - l i) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (x i - y i), hlu]) hdiff

theorem diam_unitBox_le {ι : Type*} [Fintype ι] :
    Metric.diam (unitBox ι) ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  rw [unitBox_def]
  have h := diam_boxSet_le (ι := ι) (l := fun _ ↦ 0) (u := fun _ ↦ 1)
  simpa using h

end BoxDomains

section SumSplitting

/-- Combine vectors on `ι` and `κ` into `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def pairSum {ι κ : Type*} (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim s x)

/-- First coordinate projection from `EuclideanSpace ℝ (ι ⊕ κ)` onto `EuclideanSpace ℝ ι`. -/
def fstSum {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ z (Sum.inl i))

/-- Second coordinate projection from `EuclideanSpace ℝ (ι ⊕ κ)` onto `EuclideanSpace ℝ κ`. -/
def sndSum {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun j ↦ z (Sum.inr j))

theorem pairSum_def {ι κ : Type*} (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    pairSum s x = WithLp.toLp 2 (Sum.elim s x) := by
  rfl

theorem fstSum_def {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    fstSum z = WithLp.toLp 2 (fun i ↦ z (Sum.inl i)) := by
  rfl

theorem sndSum_def {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    sndSum z = WithLp.toLp 2 (fun j ↦ z (Sum.inr j)) := by
  rfl

@[simp]
theorem pairSum_inl {ι κ : Type*} (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) (i : ι) :
    pairSum s x (Sum.inl i) = s i := by
  rfl

@[simp]
theorem pairSum_inr {ι κ : Type*} (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) (j : κ) :
    pairSum s x (Sum.inr j) = x j := by
  rfl

@[simp]
theorem fstSum_apply {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    fstSum z i = z (Sum.inl i) := by
  rfl

@[simp]
theorem sndSum_apply {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    sndSum z j = z (Sum.inr j) := by
  rfl

@[simp]
theorem fstSum_pairSum {ι κ : Type*} (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    fstSum (pairSum s x) = s := by
  ext i
  simp

@[simp]
theorem sndSum_pairSum {ι κ : Type*} (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    sndSum (pairSum s x) = x := by
  ext j
  simp

@[simp]
theorem pairSum_fst_snd {ι κ : Type*} (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    pairSum (fstSum z) (sndSum z) = z := by
  ext c
  cases c <;> simp

theorem norm_sq_pairSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    ‖pairSum s x‖ ^ 2 = ‖s‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_sum_type]
  simp

theorem dist_sq_pairSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s₁ s₂ : EuclideanSpace ℝ ι) (x₁ x₂ : EuclideanSpace ℝ κ) :
    dist (pairSum s₁ x₁) (pairSum s₂ x₂) ^ 2 = dist s₁ s₂ ^ 2 + dist x₁ x₂ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsub : pairSum s₁ x₁ - pairSum s₂ x₂ = pairSum (s₁ - s₂) (x₁ - x₂) := by
    ext c
    cases c <;> simp
  rw [hsub, norm_sq_pairSum]

theorem norm_fstSum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖fstSum z‖ ≤ ‖z‖ := by
  have h := norm_sq_pairSum (fstSum z) (sndSum z)
  rw [pairSum_fst_snd] at h
  have hsq : ‖fstSum z‖ ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg ‖sndSum z‖]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

theorem norm_sndSum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖sndSum z‖ ≤ ‖z‖ := by
  have h := norm_sq_pairSum (fstSum z) (sndSum z)
  rw [pairSum_fst_snd] at h
  have hsq : ‖sndSum z‖ ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg ‖fstSum z‖]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

/-- Product of two boxes `S` and `X` inside `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def boxProd {ι κ : Type*}
    (S : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ κ)) :
    Set (EuclideanSpace ℝ (ι ⊕ κ)) :=
  {z | fstSum z ∈ S ∧ sndSum z ∈ X}

theorem boxProd_def {ι κ : Type*}
    (S : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ κ)) :
    boxProd S X = {z | fstSum z ∈ S ∧ sndSum z ∈ X} := by
  rfl

@[simp]
theorem mem_boxProd {ι κ : Type*}
    {S : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ κ)}
    {z : EuclideanSpace ℝ (ι ⊕ κ)} :
    z ∈ boxProd S X ↔ fstSum z ∈ S ∧ sndSum z ∈ X := by
  rfl

theorem pairSum_mem_boxProd {ι κ : Type*}
    {S : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ κ)}
    {s : EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ κ} :
    pairSum s x ∈ boxProd S X ↔ s ∈ S ∧ x ∈ X := by
  simp

theorem boxProd_boxSet {ι κ : Type*} (ls us : ι → ℝ) (lx ux : κ → ℝ) :
    boxProd (boxSet ls us) (boxSet lx ux) = boxSet (Sum.elim ls lx) (Sum.elim us ux) := by
  ext z
  simp only [mem_boxProd, mem_boxSet]
  constructor
  · rintro ⟨hs, hx⟩ (i | j)
    · exact hs i
    · exact hx j
  · intro hz
    exact ⟨fun i ↦ hz (Sum.inl i), fun j ↦ hz (Sum.inr j)⟩

theorem boxProd_unitBox {ι κ : Type*} :
    boxProd (unitBox ι) (unitBox κ) = unitBox (ι ⊕ κ) := by
  rw [unitBox_def, unitBox_def, unitBox_def, boxProd_boxSet]
  congr 1 <;> ext c <;> cases c <;> rfl

end SumSplitting

/-! ### 2. Partially Separable Objectives and Block Decomposition -/

section PartiallySeparable

/-- A partially separable black-box objective `f(s, x₁, ..., x_K) = ∑ k, f_k(s_k, x_k)` with
coupling variables indexed by `Fin ds` and private variables for block `k` indexed by
`Fin (dk k)`. Each block depends on a subvector `s_k` specified by `couplingIdx k`. -/
structure PartiallySeparableObj (ds K : ℕ) where
  /-- Number of coupling variables appearing in block `k`. -/
  dsk : Fin K → ℕ
  /-- Embedding selecting the coupling coordinates appearing in block `k`. -/
  couplingIdx : (k : Fin K) → Fin (dsk k) ↪ Fin ds
  /-- Number of private variables associated with block `k`. -/
  dk : Fin K → ℕ
  /-- Block component objective function `f_k(s_k, x_k)`. -/
  blockFun : (k : Fin K) → EuclideanSpace ℝ (Fin (dsk k) ⊕ Fin (dk k)) → ℝ

/-- Restriction of the full coupling vector `s` onto the coupling variables of block `k`. -/
def PartiallySeparableObj.couplingProj {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (s : EuclideanSpace ℝ (Fin ds)) : EuclideanSpace ℝ (Fin (P.dsk k)) :=
  WithLp.toLp 2 (fun l ↦ s (P.couplingIdx k l))

theorem PartiallySeparableObj.couplingProj_def {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (s : EuclideanSpace ℝ (Fin ds)) :
    P.couplingProj k s = WithLp.toLp 2 (fun l ↦ s (P.couplingIdx k l)) := by rfl

@[simp]
theorem PartiallySeparableObj.couplingProj_apply {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (s : EuclideanSpace ℝ (Fin ds)) (l : Fin (P.dsk k)) :
    P.couplingProj k s l = s (P.couplingIdx k l) := by rfl

theorem PartiallySeparableObj.continuous_couplingProj {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) : Continuous (P.couplingProj k) := by
  let L : EuclideanSpace ℝ (Fin ds) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P.dsk k)) :=
    { toFun := P.couplingProj k
      map_add' := fun s₁ s₂ ↦ by ext l; simp
      map_smul' := fun c s ↦ by ext l; simp }
  exact L.continuous_of_finiteDimensional

theorem PartiallySeparableObj.dist_couplingProj_le {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (s₁ s₂ : EuclideanSpace ℝ (Fin ds)) :
    dist (P.couplingProj k s₁) (P.couplingProj k s₂) ≤ dist s₁ s₂ := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hinj : Function.Injective (P.couplingIdx k) := (P.couplingIdx k).injective
  calc
    ∑ l : Fin (P.dsk k), ‖P.couplingProj k s₁ l - P.couplingProj k s₂ l‖ ^ 2
      = ∑ l : Fin (P.dsk k), ‖(s₁ - s₂) (P.couplingIdx k l)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun l _ ↦ by simp
    _ = ∑ m ∈ Finset.univ.image (P.couplingIdx k), ‖(s₁ - s₂) m‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    _ ≤ ∑ m : Fin ds, ‖(s₁ - s₂) m‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = ∑ m : Fin ds, ‖s₁ m - s₂ m‖ ^ 2 := by simp

/-- Image of a coupling box `[ls, us]` under the block-`k` coupling coordinate selection. -/
def PartiallySeparableObj.blockCouplingBox {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (ls us : Fin ds → ℝ) : Set (EuclideanSpace ℝ (Fin (P.dsk k))) :=
  boxSet (fun l ↦ ls (P.couplingIdx k l)) (fun l ↦ us (P.couplingIdx k l))

theorem PartiallySeparableObj.blockCouplingBox_def {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) (ls us : Fin ds → ℝ) :
    P.blockCouplingBox k ls us =
      boxSet (fun l ↦ ls (P.couplingIdx k l)) (fun l ↦ us (P.couplingIdx k l)) := by rfl

@[simp]
theorem PartiallySeparableObj.mem_blockCouplingBox {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (k : Fin K) {ls us : Fin ds → ℝ} {sk : EuclideanSpace ℝ (Fin (P.dsk k))} :
    sk ∈ P.blockCouplingBox k ls us ↔
      ∀ l : Fin (P.dsk k), sk l ∈ Icc (ls (P.couplingIdx k l)) (us (P.couplingIdx k l)) := by rfl

theorem PartiallySeparableObj.couplingProj_mem_blockCouplingBox {ds K : ℕ}
    (P : PartiallySeparableObj ds K) (k : Fin K) {ls us : Fin ds → ℝ}
    {s : EuclideanSpace ℝ (Fin ds)} (hs : s ∈ boxSet ls us) :
    P.couplingProj k s ∈ P.blockCouplingBox k ls us :=
  fun l ↦ hs (P.couplingIdx k l)

/-- Total decomposed objective `f(s, x) = ∑ k, f_k(s_k, x_k)`. -/
def PartiallySeparableObj.eval {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (s : EuclideanSpace ℝ (Fin ds)) (x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) : ℝ :=
  ∑ k : Fin K, P.blockFun k (pairSum (P.couplingProj k s) (x k))

theorem PartiallySeparableObj.eval_def {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (s : EuclideanSpace ℝ (Fin ds)) (x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) :
    P.eval s x = ∑ k : Fin K, P.blockFun k (pairSum (P.couplingProj k s) (x k)) := by rfl

end PartiallySeparable

/-! ### 3. Separable Convex Quadratic Model and Formulations 1 & 2 -/

section QuadModel

/-- Separable convex quadratic model `m(z) = ∑ i, (a i * (z i)^2 + b i * z i) + c` with
nonnegative quadratic coefficients `0 ≤ a i` ensuring convexity. -/
structure SeparableQuadModel (σ : Type*) where
  /-- Nonnegative diagonal quadratic coefficients. -/
  a : σ → ℝ
  /-- Linear coefficients. -/
  b : σ → ℝ
  /-- Constant intercept. -/
  c : ℝ
  /-- Nonnegativity of quadratic coefficients. -/
  ha : ∀ i, 0 ≤ a i

/-- Evaluation of a separable convex quadratic model on `EuclideanSpace ℝ σ`. -/
def SeparableQuadModel.eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) : ℝ :=
  (∑ i : σ, (m.a i * (z i) ^ 2 + m.b i * z i)) + m.c

theorem SeparableQuadModel.eval_def {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    m.eval z = (∑ i : σ, (m.a i * (z i) ^ 2 + m.b i * z i)) + m.c := by
  rfl

theorem SeparableQuadModel.eval_pairSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : SeparableQuadModel (ι ⊕ κ))
    (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    m.eval (pairSum s x) =
      (∑ l : ι, (m.a (Sum.inl l) * (s l) ^ 2 + m.b (Sum.inl l) * s l)) +
      (∑ j : κ, (m.a (Sum.inr j) * (x j) ^ 2 + m.b (Sum.inr j) * x j)) + m.c := by
  rw [SeparableQuadModel.eval_def, Fintype.sum_sum_type]
  simp [pairSum, add_assoc]

/-- Diagonal Hessian spectral norm `‖∇² m‖₂ = max_i (2 * a_i)`. -/
def SeparableQuadModel.hessianOpNorm {σ : Type*} [Fintype σ] (m : SeparableQuadModel σ) : ℝ :=
  if h : (Finset.univ : Finset σ).Nonempty then
    Finset.sup' Finset.univ h (fun i ↦ 2 * m.a i)
  else
    0

theorem SeparableQuadModel.hessianOpNorm_nonneg {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) : 0 ≤ m.hessianOpNorm := by
  unfold SeparableQuadModel.hessianOpNorm
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (mul_nonneg zero_le_two (m.ha i))
      (Finset.le_sup' (fun j : σ ↦ 2 * m.a j) hi)
  · exact le_rfl

theorem SeparableQuadModel.two_mul_a_le_hessianOpNorm {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (i : σ) : 2 * m.a i ≤ m.hessianOpNorm := by
  unfold SeparableQuadModel.hessianOpNorm
  split_ifs with h
  · exact Finset.le_sup' (fun j : σ ↦ 2 * m.a j) (Finset.mem_univ i)
  · exact absurd ⟨i, Finset.mem_univ i⟩ h

/-- Explicit gradient vector `∇ m(z)` with components `2 * a_i * z_i + b_i`. -/
def SeparableQuadModel.grad {σ : Type*}
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) : EuclideanSpace ℝ σ :=
  WithLp.toLp 2 (fun i ↦ 2 * m.a i * z i + m.b i)

theorem SeparableQuadModel.grad_def {σ : Type*}
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    m.grad z = WithLp.toLp 2 (fun i ↦ 2 * m.a i * z i + m.b i) := by
  rfl

@[simp]
theorem SeparableQuadModel.grad_apply {σ : Type*}
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) (i : σ) :
    m.grad z i = 2 * m.a i * z i + m.b i := by
  rfl

/-- Diagonal Hessian continuous linear map `v ↦ (2 * a_i * v_i)_i`. -/
def SeparableQuadModel.hessianCLM {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) : EuclideanSpace ℝ σ →L[ℝ] EuclideanSpace ℝ σ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ 2 * m.a i * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp; ring }

@[simp]
theorem SeparableQuadModel.hessianCLM_apply {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (v : EuclideanSpace ℝ σ) (i : σ) :
    m.hessianCLM v i = 2 * m.a i * v i := by
  rfl

theorem SeparableQuadModel.opNorm_hessianCLM {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) : ‖m.hessianCLM‖ = m.hessianOpNorm := by
  classical
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ m.hessianOpNorm_nonneg fun v ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsq : ∑ i : σ, ‖m.hessianCLM v i‖ ^ 2 ≤
        ∑ i : σ, (m.hessianOpNorm * ‖v i‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hessianCLM_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg zero_le_two (m.ha i))]
      have hle : 2 * m.a i * |v i| ≤ m.hessianOpNorm * |v i| :=
        mul_le_mul_of_nonneg_right (m.two_mul_a_le_hessianOpNorm i) (abs_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two (m.ha i)) (abs_nonneg _)) hle 2
    calc
      Real.sqrt (∑ i : σ, ‖m.hessianCLM v i‖ ^ 2)
        ≤ Real.sqrt (∑ i : σ, (m.hessianOpNorm * ‖v i‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (m.hessianOpNorm ^ 2 * ∑ i : σ, ‖v i‖ ^ 2) := by
          congr 1
          simp [mul_pow, Finset.mul_sum]
      _ = m.hessianOpNorm * Real.sqrt (∑ i : σ, ‖v i‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq m.hessianOpNorm_nonneg]
  · unfold SeparableQuadModel.hessianOpNorm
    split_ifs with hne
    · obtain ⟨i₀, _, hmax⟩ :=
        Finset.exists_mem_eq_sup' hne (fun i : σ ↦ 2 * m.a i)
      rw [hmax]
      let e : EuclideanSpace ℝ σ := EuclideanSpace.single i₀ 1
      have he_norm : ‖e‖ = 1 := by simp [e]
      have hle := m.hessianCLM.le_opNorm e
      rw [he_norm, mul_one] at hle
      have hnorm : ‖m.hessianCLM e‖ = 2 * m.a i₀ := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ i : σ, ‖m.hessianCLM e i‖ ^ 2 = (2 * m.a i₀) ^ 2 := by
          rw [Finset.sum_eq_single i₀]
          · simp [e, Real.norm_eq_abs, abs_of_nonneg (m.ha i₀)]
          · intro j _ hj
            simp [e, hj]
          · intro hmem
            exact absurd (Finset.mem_univ i₀) hmem
        rw [hsum, Real.sqrt_sq (mul_nonneg zero_le_two (m.ha i₀))]
      linarith
    · exact norm_nonneg _

theorem SeparableQuadModel.hasFDerivAt_eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    HasFDerivAt m.eval (innerSL ℝ (m.grad z)) z := by
  have hterm : ∀ i : σ, HasFDerivAt (fun w : EuclideanSpace ℝ σ ↦
      m.a i * (w i) ^ 2 + m.b i * w i)
      ((2 * m.a i * z i + m.b i) • (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ)) z := by
    intro i
    have hp : HasFDerivAt (fun w : EuclideanSpace ℝ σ ↦ w i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ).hasFDerivAt
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ σ ↦ (w i) ^ 2)
        ((2 * z i) • (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ)) z := by
      simpa [mul_comm] using hp.pow 2
    have ha := hsq.const_mul (m.a i)
    have hb := hp.const_mul (m.b i)
    convert ha.add hb using 1
    ext v
    simp
    ring
  have hsum : HasFDerivAt m.eval
      (∑ i : σ, ((2 * m.a i * z i + m.b i) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ))) z := by
    change HasFDerivAt (fun w ↦ (∑ i : σ, (m.a i * (w i) ^ 2 + m.b i * w i)) + m.c) _ z
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).add_const m.c
  convert hsum using 1
  ext v
  change ⟪m.grad z, v⟫ = _
  rw [PiLp.inner_apply]
  simp [grad_apply, mul_comm]

theorem SeparableQuadModel.hasGradientAt_eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    HasGradientAt m.eval (m.grad z) z :=
  m.hasFDerivAt_eval z

theorem SeparableQuadModel.gradient_eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    gradient m.eval z = m.grad z :=
  (m.hasGradientAt_eval z).gradient

theorem SeparableQuadModel.hasFDerivAt_grad {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    HasFDerivAt m.grad m.hessianCLM z := by
  have hsub : ∀ w : EuclideanSpace ℝ σ, m.grad w - m.grad z - m.hessianCLM (w - z) = 0 := by
    intro w
    ext i
    simp
  refine HasFDerivAt.of_isLittleO ?_
  simp only [hsub, Asymptotics.isLittleO_zero]

theorem SeparableQuadModel.norm_grad_sub_le {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z y : EuclideanSpace ℝ σ) :
    ‖m.grad z - m.grad y‖ ≤ m.hessianOpNorm * ‖z - y‖ := by
  have hdiff : m.grad z - m.grad y = m.hessianCLM (z - y) := by
    ext i
    simp
  rw [hdiff, ← m.opNorm_hessianCLM]
  exact m.hessianCLM.le_opNorm (z - y)

theorem SeparableQuadModel.convexOn_eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) : ConvexOn ℝ Set.univ m.eval := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hterm : ∀ i : σ,
      m.a i * (a * x i + b * y i) ^ 2 + m.b i * (a * x i + b * y i) ≤
        a * (m.a i * (x i) ^ 2 + m.b i * x i) + b * (m.a i * (y i) ^ 2 + m.b i * y i) := by
    intro i
    have hsq : (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
      have hid : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        calc
          a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2
            = (a + b) * (a * (x i) ^ 2 + b * (y i) ^ 2) - (a * x i + b * y i) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (x i - y i) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (x i - y i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hm : m.a i * (a * x i + b * y i) ^ 2 ≤ m.a i * (a * (x i) ^ 2 + b * (y i) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (m.ha i)
    linarith
  simp only [SeparableQuadModel.eval, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hsum : ∑ i : σ, (m.a i * (a * x i + b * y i) ^ 2 + m.b i * (a * x i + b * y i)) ≤
      ∑ i : σ, (a * (m.a i * (x i) ^ 2 + m.b i * x i) +
        b * (m.a i * (y i) ^ 2 + m.b i * y i)) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hc : a * m.c + b * m.c = m.c := by linear_combination m.c * hab
  have hrhs :
      (∑ i : σ, (a * (m.a i * (x i) ^ 2 + m.b i * x i) +
        b * (m.a i * (y i) ^ 2 + m.b i * y i))) + (a * m.c + b * m.c) =
      a * ((∑ i : σ, (m.a i * (x i) ^ 2 + m.b i * x i)) + m.c) +
        b * ((∑ i : σ, (m.a i * (y i) ^ 2 + m.b i * y i)) + m.c) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    ring
  linarith

/-- Sampled underestimation condition `m(z^i) ≤ f_k(z^i)` on a fitting point set `Zfit`. -/
def UnderestimatesOn {E : Type*} (m f : E → ℝ) (Zfit : Set E) : Prop :=
  ∀ z ∈ Zfit, m z ≤ f z

theorem underestimatesOn_def {E : Type*} (m f : E → ℝ) (Zfit : Set E) :
    UnderestimatesOn m f Zfit = (∀ z ∈ Zfit, m z ≤ f z) := by
  rfl

@[simp]
theorem underestimatesOn_iff {E : Type*} (m f : E → ℝ) (Zfit : Set E) :
    UnderestimatesOn m f Zfit ↔ ∀ z ∈ Zfit, m z ≤ f z := by
  rfl

/-- Total fitting residual objective `∑_{z ∈ Zfit} (f z - m.eval z)` of the DDCU linear
program. -/
def ddcuResidualSum {σ : Type*} [Fintype σ] (f : EuclideanSpace ℝ σ → ℝ)
    (m : SeparableQuadModel σ) (Zfit : Finset (EuclideanSpace ℝ σ)) : ℝ :=
  ∑ z ∈ Zfit, (f z - m.eval z)

theorem ddcuResidualSum_def {σ : Type*} [Fintype σ] (f : EuclideanSpace ℝ σ → ℝ)
    (m : SeparableQuadModel σ) (Zfit : Finset (EuclideanSpace ℝ σ)) :
    ddcuResidualSum f m Zfit = ∑ z ∈ Zfit, (f z - m.eval z) := by
  rfl

theorem ddcuResidualSum_nonneg {σ : Type*} [Fintype σ]
    {f : EuclideanSpace ℝ σ → ℝ} {m : SeparableQuadModel σ}
    {Zfit : Finset (EuclideanSpace ℝ σ)}
    (hunder : UnderestimatesOn m.eval f (Zfit : Set (EuclideanSpace ℝ σ))) :
    0 ≤ ddcuResidualSum f m Zfit := by
  rw [ddcuResidualSum_def]
  exact Finset.sum_nonneg fun z hz ↦ sub_nonneg.mpr (hunder z hz)

theorem exists_underestimatesOn_separableQuadModel {σ : Type*} [Fintype σ]
    (f : EuclideanSpace ℝ σ → ℝ) (Zfit : Finset (EuclideanSpace ℝ σ)) :
    ∃ m : SeparableQuadModel σ, UnderestimatesOn m.eval f (Zfit : Set (EuclideanSpace ℝ σ)) := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, if h : Zfit.Nonempty then Zfit.inf' h f else 0,
    fun _ ↦ le_rfl⟩, ?_⟩
  rw [underestimatesOn_iff]
  intro z hz
  rw [SeparableQuadModel.eval_def]
  simp only [zero_mul, add_zero, Finset.sum_const_zero]
  split_ifs with h
  · exact (zero_add _).trans_le (Finset.inf'_le f hz)
  · exact absurd ⟨z, hz⟩ h

/-- Formulation 1 lower-bounding model: direct separable convex quadratic `m(z)`. -/
def formulationOneLB {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) : ℝ :=
  m.eval z

theorem formulationOneLB_def {σ : Type*} [Fintype σ] (m : SeparableQuadModel σ) :
    formulationOneLB m = m.eval := by
  rfl

@[simp]
theorem formulationOneLB_apply {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (z : EuclideanSpace ℝ σ) :
    formulationOneLB m z = m.eval z := by
  rfl

/-- Residual function `e(z) = f_k(z) - m(z)`. -/
def residual {E : Type*} (f m : E → ℝ) (z : E) : ℝ :=
  f z - m z

theorem residual_def {E : Type*} (f m : E → ℝ) :
    residual f m = fun z ↦ f z - m z := by
  rfl

@[simp]
theorem residual_apply {E : Type*} (f m : E → ℝ) (z : E) :
    residual f m z = f z - m z := by
  rfl

theorem ddcuResidualSum_eq_sum_residual {σ : Type*} [Fintype σ]
    (f : EuclideanSpace ℝ σ → ℝ) (m : SeparableQuadModel σ)
    (Zfit : Finset (EuclideanSpace ℝ σ)) :
    ddcuResidualSum f m Zfit = ∑ z ∈ Zfit, residual f m.eval z := by
  rfl

/-- Safety-corrected slope bound `B = ρ * B_raw + ω`. -/
def safetyFactor (ρ B_raw ω : ℝ) : ℝ :=
  ρ * B_raw + ω

theorem safetyFactor_def (ρ B_raw ω : ℝ) :
    safetyFactor ρ B_raw ω = ρ * B_raw + ω := by
  rfl

/-- Formulation 2 residual-corrected lower-bounding model `m(z) - B * h`. -/
def formulationTwoLB {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (B : ℝ) (Zfit Z : Set (EuclideanSpace ℝ σ))
    (z : EuclideanSpace ℝ σ) : ℝ :=
  m.eval z - B * Metric.fillDistance Zfit Z

theorem formulationTwoLB_def {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (B : ℝ) (Zfit Z : Set (EuclideanSpace ℝ σ)) :
    formulationTwoLB m B Zfit Z = fun z ↦ m.eval z - B * Metric.fillDistance Zfit Z := by
  rfl

@[simp]
theorem formulationTwoLB_apply {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (B : ℝ) (Zfit Z : Set (EuclideanSpace ℝ σ))
    (z : EuclideanSpace ℝ σ) :
    formulationTwoLB m B Zfit Z z = m.eval z - B * Metric.fillDistance Zfit Z := by
  rfl

end QuadModel

/-! ### 4. Sampled Residual Slopes and Geometric Quality -/

section SampleGeometry

/-- Unit neighbor direction `u_{ij} = (z_j - z_i) / ‖z_j - z_i‖`. -/
def neighborDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (zi zj : E) : E :=
  (‖zj - zi‖)⁻¹ • (zj - zi)

theorem neighborDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (zi zj : E) :
    neighborDir zi zj = (‖zj - zi‖)⁻¹ • (zj - zi) := by
  rfl

theorem norm_neighborDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {zi zj : E} (hne : zj ≠ zi) :
    ‖neighborDir zi zj‖ = 1 := by
  rw [neighborDir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

/-- Raw sampled residual slope `B^{raw} = max_{i ∈ Zfit} max_{j ∈ N(i)} |e(i) - e(j)| / ‖i - j‖`. -/
def rawResidualSlope {E : Type*} [NormedAddCommGroup E]
    (e : E → ℝ) (Zfit : Finset E) (neighbors : E → Finset E) : ℝ :=
  if hZ : Zfit.Nonempty then
    Zfit.sup' hZ fun zi ↦
      if hN : (neighbors zi).Nonempty then
        (neighbors zi).sup' hN fun zj ↦ |e zi - e zj| / ‖zi - zj‖
      else 0
  else 0

theorem rawResidualSlope_nonneg {E : Type*} [NormedAddCommGroup E]
    (e : E → ℝ) (Zfit : Finset E) (neighbors : E → Finset E) :
    0 ≤ rawResidualSlope e Zfit neighbors := by
  unfold rawResidualSlope
  split_ifs with hZ
  · obtain ⟨zi, hzi⟩ := hZ
    refine le_trans ?_ (Finset.le_sup' (fun zi : E ↦
      if hN : (neighbors zi).Nonempty then
        (neighbors zi).sup' hN fun zj ↦ |e zi - e zj| / ‖zi - zj‖
      else 0) hzi)
    split_ifs with hN
    · obtain ⟨zj, hzj⟩ := hN
      exact le_trans (div_nonneg (abs_nonneg _) (norm_nonneg _))
        (Finset.le_sup' (fun zj : E ↦ |e zi - e zj| / ‖zi - zj‖) hzj)
    · exact le_rfl
  · exact le_rfl

theorem div_norm_le_rawResidualSlope {E : Type*} [NormedAddCommGroup E]
    {e : E → ℝ} {Zfit : Finset E} {neighbors : E → Finset E}
    {zi zj : E} (hi : zi ∈ Zfit) (hj : zj ∈ neighbors zi) :
    |e zi - e zj| / ‖zi - zj‖ ≤ rawResidualSlope e Zfit neighbors := by
  unfold rawResidualSlope
  split_ifs with hZ
  · refine le_trans ?_ (Finset.le_sup' (fun zi : E ↦
      if hN : (neighbors zi).Nonempty then
        (neighbors zi).sup' hN fun zj ↦ |e zi - e zj| / ‖zi - zj‖
      else 0) hi)
    split_ifs with hN
    · exact Finset.le_sup' (fun zj : E ↦ |e zi - e zj| / ‖zi - zj‖) hj
    · exact absurd ⟨zj, hj⟩ hN
  · exact absurd ⟨zi, hi⟩ hZ

/-- Maximum selected-neighbor distance `d_N = max_{i ∈ Zfit} max_{j ∈ N(i)} ‖j - i‖`. -/
def maxNeighborDist {E : Type*} [NormedAddCommGroup E]
    (Zfit : Finset E) (neighbors : E → Finset E) : ℝ :=
  if hZ : Zfit.Nonempty then
    Zfit.sup' hZ fun zi ↦
      if hN : (neighbors zi).Nonempty then
        (neighbors zi).sup' hN fun zj ↦ ‖zj - zi‖
      else 0
  else 0

theorem maxNeighborDist_def {E : Type*} [NormedAddCommGroup E]
    (Zfit : Finset E) (neighbors : E → Finset E) :
    maxNeighborDist Zfit neighbors =
      if hZ : Zfit.Nonempty then
        Zfit.sup' hZ fun zi ↦
          if hN : (neighbors zi).Nonempty then
            (neighbors zi).sup' hN fun zj ↦ ‖zj - zi‖
          else 0
      else 0 := by
  rfl

theorem maxNeighborDist_le {E : Type*} [NormedAddCommGroup E]
    {Zfit : Finset E} {neighbors : E → Finset E} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, ‖zj - zi‖ ≤ c) :
    maxNeighborDist Zfit neighbors ≤ c := by
  rw [maxNeighborDist_def]
  split_ifs with hZ
  · refine Finset.sup'_le hZ _ fun zi hzi ↦ ?_
    split_ifs with hN
    · exact Finset.sup'_le hN _ fun zj hzj ↦ hle zi hzi zj hzj
    · exact hc
  · exact hc

theorem maxNeighborDist_nonneg {E : Type*} [NormedAddCommGroup E]
    (Zfit : Finset E) (neighbors : E → Finset E) :
    0 ≤ maxNeighborDist Zfit neighbors := by
  unfold maxNeighborDist
  split_ifs with hZ
  · obtain ⟨zi, hzi⟩ := hZ
    refine le_trans ?_ (Finset.le_sup' (fun zi : E ↦
      if hN : (neighbors zi).Nonempty then
        (neighbors zi).sup' hN fun zj ↦ ‖zj - zi‖
      else 0) hzi)
    split_ifs with hN
    · obtain ⟨zj, hzj⟩ := hN
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun zj : E ↦ ‖zj - zi‖) hzj)
    · exact le_rfl
  · exact le_rfl

theorem norm_sub_le_maxNeighborDist {E : Type*} [NormedAddCommGroup E]
    {Zfit : Finset E} {neighbors : E → Finset E}
    {zi zj : E} (hi : zi ∈ Zfit) (hj : zj ∈ neighbors zi) :
    ‖zj - zi‖ ≤ maxNeighborDist Zfit neighbors := by
  unfold maxNeighborDist
  split_ifs with hZ
  · refine le_trans ?_ (Finset.le_sup' (fun zi : E ↦
      if hN : (neighbors zi).Nonempty then
        (neighbors zi).sup' hN fun zj ↦ ‖zj - zi‖
      else 0) hi)
    split_ifs with hN
    · exact Finset.le_sup' (fun zj : E ↦ ‖zj - zi‖) hj
    · exact absurd ⟨zj, hj⟩ hN
  · exact absurd ⟨zi, hi⟩ hZ

/-- Directional alignment quantity `α_i = min_{‖v‖ = 1} max_{j ∈ N(i)} |⟪v, u_{ij}⟫|`. -/
def dirAlignment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) : ℝ :=
  if hN : N_i.Nonempty then
    sInf ((fun v : E ↦ N_i.sup' hN fun zj ↦ |⟪v, neighborDir zi zj⟫|) '' Metric.sphere (0 : E) 1)
  else 0

theorem dirAlignment_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) :
    dirAlignment zi N_i =
      if hN : N_i.Nonempty then
        sInf ((fun v : E ↦ N_i.sup' hN fun zj ↦ |⟪v, neighborDir zi zj⟫|) ''
          Metric.sphere (0 : E) 1)
      else 0 := by
  rfl

theorem exists_neighbor_dirAlignment_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) {N_i : Finset E} (hN : N_i.Nonempty) {v : E} (hv : ‖v‖ = 1) :
    ∃ zj ∈ N_i, dirAlignment zi N_i ≤ |⟪v, neighborDir zi zj⟫| := by
  unfold dirAlignment
  rw [dite_eq_left_of_eq_true (eq_true hN)]
  have hv_mem : v ∈ Metric.sphere (0 : E) 1 := by simp [hv]
  have hbdd : BddBelow ((fun u : E ↦ N_i.sup' hN fun zj ↦ |⟪u, neighborDir zi zj⟫|) ''
      Metric.sphere (0 : E) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    obtain ⟨zj, hzj⟩ := hN
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun zj : E ↦ |⟪u, neighborDir zi zj⟫|) hzj)
  have hle : sInf ((fun u : E ↦ N_i.sup' hN fun zj ↦ |⟪u, neighborDir zi zj⟫|) ''
      Metric.sphere (0 : E) 1) ≤ N_i.sup' hN fun zj ↦ |⟪v, neighborDir zi zj⟫| :=
    csInf_le hbdd (Set.mem_image_of_mem _ hv_mem)
  obtain ⟨zj, hzj, hmax⟩ :=
    Finset.exists_mem_eq_sup' hN (fun zj : E ↦ |⟪v, neighborDir zi zj⟫|)
  exact ⟨zj, hzj, hle.trans_eq hmax⟩

theorem dirAlignment_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) : 0 ≤ dirAlignment zi N_i := by
  unfold dirAlignment
  split_ifs with hN
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨v, -, rfl⟩
    obtain ⟨zj, hzj⟩ := hN
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun zj : E ↦ |⟪v, neighborDir zi zj⟫|) hzj)
  · exact le_rfl

theorem dirAlignment_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (zi : E) (N_i : Finset E) (hne : ∀ zj ∈ N_i, zj ≠ zi) :
    dirAlignment zi N_i ≤ 1 := by
  unfold dirAlignment
  split_ifs with hN
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let v : E := (‖w‖)⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hv_mem : v ∈ Metric.sphere (0 : E) 1 := by simp [hv_norm]
    have hbdd : BddBelow ((fun u : E ↦ N_i.sup' hN fun zj ↦ |⟪u, neighborDir zi zj⟫|) ''
        Metric.sphere (0 : E) 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, -, rfl⟩
      obtain ⟨zj, hzj⟩ := hN
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun zj : E ↦ |⟪u, neighborDir zi zj⟫|) hzj)
    have hsup_le : (N_i.sup' hN fun zj ↦ |⟪v, neighborDir zi zj⟫|) ≤ 1 := by
      refine Finset.sup'_le hN _ fun zj hzj ↦ ?_
      have hle := abs_real_inner_le_norm v (neighborDir zi zj)
      rw [hv_norm, norm_neighborDir (hne zj hzj), mul_one] at hle
      exact hle
    exact (csInf_le hbdd (Set.mem_image_of_mem _ hv_mem)).trans hsup_le
  · exact zero_le_one

/-- Geometric amplification factor `κ_i = 1 / α_i`. -/
def dirAmplification {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) : ℝ :=
  (dirAlignment zi N_i)⁻¹

theorem dirAmplification_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) :
    dirAmplification zi N_i = (dirAlignment zi N_i)⁻¹ := by
  rfl

/-- Maximum directional amplification factor `κ = max_{i ∈ Zfit} κ_i`. -/
def maxDirAmplification {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Zfit : Finset E) (neighbors : E → Finset E) : ℝ :=
  if hZ : Zfit.Nonempty then
    Zfit.sup' hZ fun zi ↦ dirAmplification zi (neighbors zi)
  else 0

theorem maxDirAmplification_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Zfit : Finset E) (neighbors : E → Finset E) :
    maxDirAmplification Zfit neighbors =
      if hZ : Zfit.Nonempty then
        Zfit.sup' hZ fun zi ↦ dirAmplification zi (neighbors zi)
      else 0 := by
  rfl

theorem maxDirAmplification_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Zfit : Finset E} {neighbors : E → Finset E} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ zi ∈ Zfit, dirAmplification zi (neighbors zi) ≤ c) :
    maxDirAmplification Zfit neighbors ≤ c := by
  rw [maxDirAmplification_def]
  split_ifs with hZ
  · exact Finset.sup'_le hZ _ hle
  · exact hc

theorem dirAmplification_le_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Zfit : Finset E} {neighbors : E → Finset E} {zi : E} (hi : zi ∈ Zfit) :
    dirAmplification zi (neighbors zi) ≤ maxDirAmplification Zfit neighbors := by
  unfold maxDirAmplification
  split_ifs with hZ
  · exact Finset.le_sup' (fun zi : E ↦ dirAmplification zi (neighbors zi)) hi
  · exact absurd ⟨zi, hi⟩ hZ

/-- Selected neighbor directions at `zi` span the ambient space. -/
def NeighborSpanning {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) : Prop :=
  Submodule.span ℝ ((fun zj ↦ neighborDir zi zj) '' (N_i : Set E)) = ⊤

theorem neighborSpanning_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zi : E) (N_i : Finset E) :
    NeighborSpanning zi N_i =
      (Submodule.span ℝ ((fun zj ↦ neighborDir zi zj) '' (N_i : Set E)) = ⊤) := by
  rfl

/-- Geometric acceptance condition `G = {κ ≤ Γ₀, d_N ≤ Γ₀ * h}` together with spanning
neighbors ensuring `α_i > 0` (`κ_i = 1 / α_i` well-defined). -/
structure GeomAccepted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ₀ h : ℝ) (Zfit : Finset E) (neighbors : E → Finset E) : Prop where
  /-- Threshold constant satisfies `Γ₀ ≥ 1`. -/
  hΓ₀ : 1 ≤ Γ₀
  /-- Every fitting point has nonempty neighbors distinct from itself. -/
  hN_nonempty : ∀ zi ∈ Zfit, (neighbors zi).Nonempty
  /-- Every neighbor is distinct from its base fitting point. -/
  hN_ne : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, zj ≠ zi
  /-- Selected neighbor directions span the local joint space at every fitting point. -/
  hspan : ∀ zi ∈ Zfit, NeighborSpanning zi (neighbors zi)
  /-- Directional amplification bound `κ ≤ Γ₀`. -/
  hkappa : maxDirAmplification Zfit neighbors ≤ Γ₀
  /-- Neighbor locality bound `d_N ≤ Γ₀ * h`. -/
  hdN : maxNeighborDist Zfit neighbors ≤ Γ₀ * h

end SampleGeometry

end Papers.arxiv_2610_20539

end
