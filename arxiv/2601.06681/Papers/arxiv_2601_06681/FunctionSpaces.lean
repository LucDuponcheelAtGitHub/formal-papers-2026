module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Vegetation Space $C_{0,\Omega}(\mathbb{R}^n)$ & `DirichletC0Space` (`arXiv:2601.06681v2`)

This module defines the supremum-normed vegetation Banach space `CZeroOmega Ω` on a flat open
domain $\Omega \subset \mathbb{R}^n$ and connects it to the canonical Dirichlet boundary space
`TauCeti.PDE.DirichletC0Space` for Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`),
proved under standard Lean axioms:

- `CZeroOmega Ω`: models $C_{0,\Omega}(\mathbb{R}^n)$, bounded real-valued functions continuous
  on $\Omega$ and vanishing identically outside $\Omega$, with pointwise multiplication
  `CZeroOmega.mul`, constant indicators `CZeroOmega.constIndicator`, and continuous embeddings
  `CZeroOmega.toLp` into $L^p(\Omega)$ ($1 \le p \le \infty$) for bounded $\Omega$.
- `dirichletC0ToCZeroOmega`: canonical isometric linear embedding of
  `TauCeti.PDE.DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))` ($C_0(\Omega)$, bounded
  continuous functions on $\overline{\Omega}$ vanishing on $\partial\Omega$) into `CZeroOmega Ω`
  via zero-extension `DirichletC0Space.extendZero`, compatible with `TauCeti.PDE.dirichletC0ToLp`.

## Main declarations

- `CZeroOmega`, `CZeroOmega.mul`, `CZeroOmega.constIndicator`, `CZeroOmega.toLp`
- `dirichletC0ToCZeroOmega`, `dirichletC0ToCZeroOmega_apply`, `dirichletC0ToCZeroOmega_apply_mem`,
  `dirichletC0ToCZeroOmega_apply_notMem`, `dirichletC0_norm_le_iff_mem`,
  `dirichletC0_nonneg_iff_extendZero`, `dirichletC0_nonneg_iff_mem`,
  `dirichletC0_le_iff_extendZero`, `dirichletC0_le_iff_mem`, `toLp_dirichletC0ToCZeroOmega`

## Source correspondence

- `main.tex` Section 2.1 (`\label{EQ:C_0_OMEGA}` and $C_0(\Omega)$,
  `main.tex:224-228, 254`): `CZeroOmega`, `TauCeti.PDE.DirichletC0Space`,
  `dirichletC0ToCZeroOmega`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real Topology UniformConvergence

namespace Papers.arxiv_2601_06681

open TauCeti.PDE

/-! ### Private measure-theoretic and supremum-norm helpers -/

section PrivateHelpers

private theorem isFiniteMeasure_restrict_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).1 hΩb
  exact isFiniteMeasure_restrict.2
    ((measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne

private theorem measure_lt_top_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ∞ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩb
  simpa using MeasureTheory.measure_lt_top (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    univ

private theorem supAbsRange_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : BddAbove (Set.range fun x : Ω ↦ |f x.1|)) :
    0 ≤ sSup (insert 0 (Set.range fun x : Ω ↦ |f x.1|)) :=
  le_csSup (hf.insert 0) (Set.mem_insert 0 _)

private theorem abs_apply_le_supAbsRange {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : BddAbove (Set.range fun x : Ω ↦ |f x.1|))
    (hf0 : ∀ x, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) → f x = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    |f x| ≤ sSup (insert 0 (Set.range fun x : Ω ↦ |f x.1|)) := by
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · exact le_csSup (hf.insert 0) (Set.mem_insert_of_mem 0 ⟨⟨x, hx⟩, rfl⟩)
  · rw [hf0 x hx, abs_zero]; exact supAbsRange_nonneg Ω hf

private theorem supAbsRange_le_iff {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : BddAbove (Set.range fun x : Ω ↦ |f x.1|))
    (hf0 : ∀ x, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) → f x = 0) {C : ℝ} :
    sSup (insert 0 (Set.range fun x : Ω ↦ |f x.1|)) ≤ C ↔ 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  refine ⟨fun h ↦ ⟨(supAbsRange_nonneg Ω hf).trans h,
      fun x ↦ (abs_apply_le_supAbsRange Ω hf hf0 x).trans h⟩, fun ⟨hC0, hCx⟩ ↦ ?_⟩
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro y (rfl | ⟨x, rfl⟩)
  · exact hC0
  · exact hCx x.1

private theorem supAbsRange_le_iff_mem {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : BddAbove (Set.range fun x : Ω ↦ |f x.1|))
    {C : ℝ} :
    sSup (insert 0 (Set.range fun x : Ω ↦ |f x.1|)) ≤ C ↔
      0 ≤ C ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |f x| ≤ C := by
  refine ⟨fun h ↦ ⟨(supAbsRange_nonneg Ω hf).trans h, fun x hx ↦
      le_trans (le_csSup (hf.insert 0) (Set.mem_insert_of_mem 0 ⟨⟨x, hx⟩, rfl⟩)) h⟩,
    fun ⟨hC0, hCx⟩ ↦ csSup_le (Set.insert_nonempty 0 _) ?_⟩
  rintro y (rfl | ⟨x, rfl⟩)
  · exact hC0
  · exact hCx x.1 x.2

private theorem bddAbove_abs_add {α : Type*} {f g : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    BddAbove (Set.range fun x ↦ |f x + g x|) := by
  obtain ⟨Cf, hCf⟩ := hf; obtain ⟨Cg, hCg⟩ := hg
  refine ⟨Cf + Cg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_add_le _ _).trans (add_le_add (hCf ⟨x, rfl⟩) (hCg ⟨x, rfl⟩))

private theorem bddAbove_abs_sub {α : Type*} {f g : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    BddAbove (Set.range fun x ↦ |f x - g x|) := by
  obtain ⟨Cf, hCf⟩ := hf; obtain ⟨Cg, hCg⟩ := hg
  refine ⟨Cf + Cg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hCf ⟨x, rfl⟩) (hCg ⟨x, rfl⟩))

private theorem bddAbove_abs_smul {α : Type*} (c : ℝ) {f : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) :
    BddAbove (Set.range fun x ↦ |c * f x|) := by
  obtain ⟨Cf, hCf⟩ := hf
  refine ⟨|c| * Cf, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCf ⟨x, rfl⟩) (abs_nonneg c)

private theorem tendstoUniformly_of_cauchy_sup {α : Type*} (u : ℕ → α → ℝ)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, ∀ x, |u m x - u k x| < ε) :
    ∃ g : α → ℝ, TendstoUniformly u g atTop ∧ ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (g x)) := by
  have hpt : ∀ x, CauchySeq (fun k ↦ u k x) := fun x ↦ Metric.cauchySeq_iff.2 fun ε hε ↦
    let ⟨N, hN⟩ := hcauchy ε hε
    ⟨N, fun m hm k hk ↦ by simpa only [Real.dist_eq] using hN m hm k hk x⟩
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  refine ⟨g, Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_, hg⟩
  obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
  refine eventually_atTop.2 ⟨N, fun k hk x ↦ ?_⟩
  have hlim : Tendsto (fun m ↦ dist (g x) (u m x) + ε / 2) atTop (𝓝 (ε / 2)) := by
    have h0 := ((tendsto_iff_dist_tendsto_zero.1 (hg x)).congr fun m ↦ dist_comm _ _).add
      (tendsto_const_nhds (x := ε / 2))
    rwa [zero_add] at h0
  have hle : dist (g x) (u k x) ≤ ε / 2 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    dsimp only
    refine (dist_triangle (g x) (u m x) (u k x)).trans ?_
    gcongr
    rw [Real.dist_eq]; exact le_of_lt (hN m hm k hk x)
  exact hle.trans_lt (half_lt_self hε)

private theorem bddAbove_of_tendstoUniformly {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunif : TendstoUniformly u g atTop)
    (hbound : ∀ k, BddAbove (Set.range fun x : Ω ↦ |u k x.1|)) :
    BddAbove (Set.range fun x : Ω ↦ |g x.1|) := by
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.1 hunif 1 one_pos).exists_forall_of_atTop
  refine ⟨sSup (insert 0 (Set.range fun x : Ω ↦ |u N x.1|)) + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx1 : |g x.1 - u N x.1| < 1 := by simpa only [Real.dist_eq] using hN N le_rfl x.1
  have hle : |u N x.1| ≤ sSup (insert 0 (Set.range fun x : Ω ↦ |u N x.1|)) :=
    le_csSup ((hbound N).insert 0) (Set.mem_insert_of_mem 0 ⟨x, rfl⟩)
  dsimp only
  linarith [(abs_sub_abs_le_abs_sub (g x.1) (u N x.1)).trans hx1.le]

end PrivateHelpers

/-! ### `CZeroOmega`: $C_{0,\Omega}(\mathbb{R}^n)$ -/

section CZeroOmega

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The Banach space $C_{0,\Omega}(\mathbb{R}^n)$ of bounded real-valued functions continuous on
$\Omega$ and vanishing identically outside $\Omega$, equipped with the supremum norm. -/
structure CZeroOmega {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) where
  /-- The underlying function $\mathbb{R}^n \to \mathbb{R}$. -/
  toFun : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Continuity on $\Omega$. -/
  continuousOn' : ContinuousOn toFun (Ω : Set (EuclideanSpace ℝ (Fin n)))
  /-- Boundedness of $|v|$ on $\Omega$. -/
  bddAbove' : BddAbove (Set.range fun x : Ω ↦ |toFun x.1|)
  /-- Vanishing on $\mathbb{R}^n \setminus \Omega$. -/
  zero_outside' : ∀ x, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) → toFun x = 0

namespace CZeroOmega

/-- Pointwise coercion of elements of `CZeroOmega Ω` to functions `ℝⁿ → ℝ`. -/
instance : FunLike (CZeroOmega Ω) (EuclideanSpace ℝ (Fin n)) ℝ where
  coe v := v.toFun
  coe_injective u v h := by cases u; cases v; congr

/-- Extensionality for `CZeroOmega Ω`. -/
@[ext] theorem ext {u v : CZeroOmega Ω} (h : ∀ x, u x = v x) : u = v := DFunLike.ext u v h

/-- Continuity of `v ∈ CZeroOmega Ω` on `Ω`. -/
theorem continuousOn (v : CZeroOmega Ω) : ContinuousOn v (Ω : Set _) := v.continuousOn'

/-- Boundedness above of `|v|` on `Ω` for `v ∈ CZeroOmega Ω`. -/
theorem bddAbove (v : CZeroOmega Ω) : BddAbove (Set.range fun x : Ω ↦ |v x.1|) := v.bddAbove'

/-- Elements of `CZeroOmega Ω` vanish identically outside `Ω`. -/
theorem zero_of_notMem (v : CZeroOmega Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ (Ω : Set _)) : v x = 0 := v.zero_outside' x hx

/-- Evaluation of a constructed element of `CZeroOmega Ω`. -/
@[simp] theorem coe_mk (f : EuclideanSpace ℝ (Fin n) → ℝ) (hc hb hz) :
    ((⟨f, hc, hb, hz⟩ : CZeroOmega Ω) : EuclideanSpace ℝ (Fin n) → ℝ) = f := rfl

/-- Zero element of `CZeroOmega Ω`. -/
instance : Zero (CZeroOmega Ω) :=
  ⟨⟨0, continuousOn_const, by exact ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, fun _ _ ↦ rfl⟩⟩

/-- Pointwise evaluation of `0 : CZeroOmega Ω`. -/
@[simp] theorem zero_apply (x : EuclideanSpace ℝ (Fin n)) : (0 : CZeroOmega Ω) x = 0 := rfl

/-- Pointwise addition on `CZeroOmega Ω`. -/
instance : Add (CZeroOmega Ω) :=
  ⟨fun u v ↦ ⟨u + v, by exact u.continuousOn.add v.continuousOn,
    by exact bddAbove_abs_add u.bddAbove v.bddAbove,
    by intro x hx; simp [u.zero_of_notMem hx, v.zero_of_notMem hx]⟩⟩

/-- Pointwise evaluation of addition on `CZeroOmega Ω`. -/
@[simp] theorem add_apply (u v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (u + v) x = u x + v x := rfl

/-- Pointwise negation on `CZeroOmega Ω`. -/
instance : Neg (CZeroOmega Ω) :=
  ⟨fun u ↦ ⟨-u, by exact u.continuousOn.neg,
    by simpa only [Pi.neg_apply, abs_neg] using u.bddAbove,
    by intro x hx; simp [u.zero_of_notMem hx]⟩⟩

/-- Pointwise evaluation of negation on `CZeroOmega Ω`. -/
@[simp] theorem neg_apply (u : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) : (-u) x = -u x := rfl

/-- Pointwise subtraction on `CZeroOmega Ω`. -/
instance : Sub (CZeroOmega Ω) :=
  ⟨fun u v ↦ ⟨u - v, by exact u.continuousOn.sub v.continuousOn,
    by exact bddAbove_abs_sub u.bddAbove v.bddAbove,
    by intro x hx; simp [u.zero_of_notMem hx, v.zero_of_notMem hx]⟩⟩

/-- Pointwise evaluation of subtraction on `CZeroOmega Ω`. -/
@[simp] theorem sub_apply (u v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (u - v) x = u x - v x := rfl

/-- Scalar multiplication by `ℝ` on `CZeroOmega Ω`. -/
instance : SMul ℝ (CZeroOmega Ω) :=
  ⟨fun c u ↦ ⟨fun x ↦ c * u x, by exact continuousOn_const.mul u.continuousOn,
    by exact bddAbove_abs_smul c u.bddAbove, by intro x hx; simp [u.zero_of_notMem hx]⟩⟩

/-- Pointwise evaluation of scalar multiplication on `CZeroOmega Ω`. -/
@[simp] theorem smul_apply (c : ℝ) (u : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (c • u) x = c * u x := rfl

/-- Additive commutative group structure on `CZeroOmega Ω`. -/
instance : AddCommGroup (CZeroOmega Ω) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]

/-- Real vector space structure on `CZeroOmega Ω`. -/
instance : Module ℝ (CZeroOmega Ω) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

/-- Supremum norm `sup_{x ∈ Ω} |v(x)|` (with `0` on empty `Ω`) on `CZeroOmega Ω`. -/
instance : Norm (CZeroOmega Ω) := ⟨fun v ↦ sSup (insert 0 (Set.range fun x : Ω ↦ |v x.1|))⟩

/-- Definitional formula for the supremum norm on `CZeroOmega Ω`. -/
theorem norm_def (v : CZeroOmega Ω) :
    ‖v‖ = sSup (insert 0 (Set.range fun x : Ω ↦ |v x.1|)) := rfl

/-- Pointwise bound `|v x| ≤ ‖v‖` for all `x ∈ ℝⁿ`. -/
theorem norm_apply_le (v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) : |v x| ≤ ‖v‖ :=
  abs_apply_le_supAbsRange Ω v.bddAbove v.zero_outside' x

/-- Characterization of `‖v‖ ≤ C` by `0 ≤ C` and `|v x| ≤ C` on `ℝⁿ`. -/
theorem norm_le_iff {v : CZeroOmega Ω} {C : ℝ} : ‖v‖ ≤ C ↔ 0 ≤ C ∧ ∀ x, |v x| ≤ C :=
  supAbsRange_le_iff Ω v.bddAbove v.zero_outside'

/-- Characterization of `‖v‖ ≤ C` by `0 ≤ C` and `|v x| ≤ C` on `Ω`. -/
theorem norm_le_iff_mem {v : CZeroOmega Ω} {C : ℝ} :
    ‖v‖ ≤ C ↔ 0 ≤ C ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |v x| ≤ C :=
  supAbsRange_le_iff_mem Ω v.bddAbove

/-- Normed additive group structure on `CZeroOmega Ω`. -/
instance : NormedAddCommGroup (CZeroOmega Ω) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        exact le_antisymm (norm_le_iff.2 ⟨le_rfl, fun _ ↦ by simp⟩)
          (supAbsRange_nonneg Ω (0 : CZeroOmega Ω).bddAbove)
      add_le' u v := by
        exact norm_le_iff.2
          ⟨add_nonneg (supAbsRange_nonneg Ω u.bddAbove) (supAbsRange_nonneg Ω v.bddAbove),
            fun x ↦ (abs_add_le _ _).trans (add_le_add (u.norm_apply_le x) (v.norm_apply_le x))⟩
      neg' u := by
        exact le_antisymm
          (norm_le_iff.2 ⟨supAbsRange_nonneg Ω u.bddAbove, fun x ↦ by
            simpa only [neg_apply, abs_neg] using u.norm_apply_le x⟩)
          (norm_le_iff.2 ⟨supAbsRange_nonneg Ω (-u).bddAbove, fun x ↦ by
            simpa only [neg_apply, abs_neg] using (-u).norm_apply_le x⟩)
      eq_zero_of_map_eq_zero' u hu := by ext x; exact abs_nonpos_iff.1 (hu ▸ u.norm_apply_le x) }

/-- Normed real vector space structure on `CZeroOmega Ω`. -/
instance : NormedSpace ℝ (CZeroOmega Ω) where
  norm_smul_le c u := norm_le_iff.2 ⟨mul_nonneg (norm_nonneg c) (norm_nonneg u), fun x ↦ by
    rw [smul_apply, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (u.norm_apply_le x) (abs_nonneg c)⟩

/-- Completeness of `CZeroOmega Ω` under uniform convergence. -/
instance : CompleteSpace (CZeroOmega Ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g, hunif, hpt⟩ := tendstoUniformly_of_cauchy_sup (fun k x ↦ u k x) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm k hk x ↦ (u m - u k).norm_apply_le x |>.trans_lt
      (by simpa only [dist_eq_norm] using hN m hm k hk)⟩
  refine ⟨⟨g, (hunif.tendstoUniformlyOn (s := (Ω : Set _))).continuousOn
      ((Eventually.of_forall fun k ↦ (u k).continuousOn).frequently),
      bddAbove_of_tendstoUniformly hunif fun k ↦ (u k).bddAbove,
      fun x hx ↦ tendsto_nhds_unique (hpt x) (by simp [(u _).zero_of_notMem hx])⟩,
    Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (half_pos hε)).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_iff.2 ⟨(half_pos hε).le, fun x ↦ ?_⟩).trans_lt (half_lt_self hε)
  change |u k x - g x| ≤ ε / 2
  rw [abs_sub_comm]
  exact le_of_lt (by simpa only [Real.dist_eq] using hN k hk x)

/-- Pointwise multiplication on `CZeroOmega Ω`. -/
@[expose]
def mul (u v : CZeroOmega Ω) : CZeroOmega Ω where
  toFun x := u x * v x
  continuousOn' := by exact u.continuousOn.mul v.continuousOn
  bddAbove' := by
    refine ⟨‖u‖ * ‖v‖, ?_⟩
    rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_mul]
    exact mul_le_mul (u.norm_apply_le x.1) (v.norm_apply_le x.1) (abs_nonneg _) (norm_nonneg u)
  zero_outside' x hx := by simp [u.zero_of_notMem hx]

/-- Pointwise evaluation of multiplication on `CZeroOmega Ω`. -/
@[simp] theorem mul_apply (u v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (u.mul v) x = u x * v x := rfl

/-- Submultiplicativity of the supremum norm on `CZeroOmega Ω`. -/
theorem norm_mul_le (u v : CZeroOmega Ω) : ‖u.mul v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_le_iff.2 ⟨mul_nonneg (norm_nonneg u) (norm_nonneg v), fun x ↦ by
    rw [mul_apply, abs_mul]
    exact mul_le_mul (u.norm_apply_le x) (v.norm_apply_le x) (abs_nonneg _) (norm_nonneg u)⟩

/-- Constant function $c$ on $\Omega$, extended by $0$ outside ($c \mathbf{1}_\Omega$). -/
@[expose]
def constIndicator (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ) : CZeroOmega Ω where
  toFun := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ c)
  continuousOn' := by exact continuousOn_const.congr fun _ hx ↦ Set.indicator_of_mem hx _
  bddAbove' := by refine ⟨|c|, ?_⟩; rintro _ ⟨x, rfl⟩; simp
  zero_outside' x hx := by simp [hx]

/-- Evaluation of `constIndicator Ω c` at points inside `Ω`. -/
@[simp] theorem constIndicator_apply_mem (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _)) : constIndicator Ω c x = c := by
  simp [constIndicator, hx]

/-- Evaluation of `constIndicator Ω c` at points outside `Ω`. -/
@[simp] theorem constIndicator_apply_notMem (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set _)) : constIndicator Ω c x = 0 := by
  simp [constIndicator, hx]

/-- Supremum-norm bound `‖constIndicator Ω c‖ ≤ |c|`. -/
theorem norm_constIndicator_le (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    ‖constIndicator Ω c‖ ≤ |c| :=
  norm_le_iff_mem.2 ⟨abs_nonneg c, fun x hx ↦ by simp [hx]⟩

/-- Exact supremum norm `‖constIndicator Ω c‖ = |c|` on any nonempty open domain `Ω`. -/
theorem norm_constIndicator_of_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (c : ℝ) :
    ‖constIndicator Ω c‖ = |c| := by
  obtain ⟨x, hx⟩ := hΩne
  exact le_antisymm (norm_constIndicator_le Ω c)
    (by simpa [constIndicator_apply_mem Ω c hx] using (constIndicator Ω c).norm_apply_le x)

private theorem memLp_of_isBounded (v : CZeroOmega Ω)
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (p : ℝ≥0∞) :
    MemLp (v : EuclideanSpace ℝ (Fin n) → ℝ) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hmeas := v.continuousOn.aestronglyMeasurable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) Ω.isOpen.measurableSet
  have hle : eLpNorm (v : EuclideanSpace ℝ (Fin n) → ℝ) p (volume.restrict (Ω : Set _)) ≤
      (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ p.toReal⁻¹ * ENNReal.ofReal ‖v‖ := by
    refine (eLpNorm_le_of_ae_bound hmeas (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using v.norm_apply_le x)).trans_eq ?_
    rw [Measure.restrict_apply_univ]
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_lt_top_of_isBounded hΩb).ne)
    ENNReal.ofReal_lt_top)

/-- Continuous embedding of `CZeroOmega Ω` into $L^p(\Omega)$ ($1 \le p \le \infty$) on a bounded
domain $\Omega$. -/
def toLp (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    CZeroOmega Ω →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun v := (v.memLp_of_isBounded hΩb p).toLp v
      map_add' u v := by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
      map_smul' c v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl) }
    ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ p.toReal⁻¹) fun v ↦ by
      change ‖(v.memLp_of_isBounded hΩb p).toLp v‖ ≤ _
      rw [Lp.norm_toLp]
      have hmeas := v.continuousOn.aestronglyMeasurable
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) Ω.isOpen.measurableSet
      have hle : eLpNorm (v : EuclideanSpace ℝ (Fin n) → ℝ) p (volume.restrict (Ω : Set _)) ≤
          (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ p.toReal⁻¹ * ENNReal.ofReal ‖v‖ := by
        refine (eLpNorm_le_of_ae_bound hmeas (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using v.norm_apply_le x)).trans_eq ?_
        rw [Measure.restrict_apply_univ]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_lt_top_of_isBounded hΩb).ne).ne
        ENNReal.ofReal_ne_top) hle).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg v)]

/-- Almost-everywhere evaluation of `CZeroOmega.toLp` on `Ω`. -/
theorem coeFn_toLp (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    (toLp Ω p hΩb v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] v :=
  MemLp.coeFn_toLp (v.memLp_of_isBounded hΩb p)

/-- Norm bound `‖toLp Ω p hΩb v‖ ≤ |Ω|^{1/p} ‖v‖` for `v ∈ CZeroOmega Ω`. -/
theorem norm_toLp_le (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    ‖toLp Ω p hΩb v‖ ≤ (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ p.toReal⁻¹ * ‖v‖ :=
  ((toLp Ω p hΩb).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _)
      (norm_nonneg v))

/-- Essential-supremum bound `‖toLp Ω ∞ hΩb v‖ ≤ ‖v‖` for `v ∈ CZeroOmega Ω`. -/
theorem norm_toLp_top_le (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    ‖toLp Ω ∞ hΩb v‖ ≤ ‖v‖ := by
  simpa using norm_toLp_le Ω ∞ hΩb v

end CZeroOmega

end CZeroOmega

/-! ### Isometric inclusion of `TauCeti.PDE.DirichletC0Space` into `CZeroOmega` -/

section DirichletC0Inclusion

variable {n : ℕ}

/-- Canonical isometric linear embedding of `TauCeti.PDE.DirichletC0Space (Ω : Set ℝⁿ)`
($C_0(\Omega)$) into `CZeroOmega Ω` ($C_{0,\Omega}(\mathbb{R}^n)$) via zero-extension outside
$\Omega$. -/
@[expose]
def dirichletC0ToCZeroOmega (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) →ₗᵢ[ℝ] CZeroOmega Ω where
  toFun w :=
    { toFun := w.extendZero
      continuousOn' := by exact w.continuous_extendZero.continuousOn
      bddAbove' := by exact ⟨‖w‖, by rintro _ ⟨x, rfl⟩; exact w.abs_extendZero_le x.1⟩
      zero_outside' := fun x hx ↦
        by exact w.extendZero_of_notMem_interior (by rwa [Ω.isOpen.interior_eq]) }
  map_add' u v := by
    ext x; dsimp only [CZeroOmega.coe_mk, CZeroOmega.add_apply]
    by_cases hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [(u + v).extendZero_of_mem_closure hx, u.extendZero_of_mem_closure hx,
        v.extendZero_of_mem_closure hx, DirichletC0Space.add_apply]
    · rw [(u + v).extendZero_of_notMem_closure hx, u.extendZero_of_notMem_closure hx,
        v.extendZero_of_notMem_closure hx, add_zero]
  map_smul' c u := by
    ext x; dsimp only [CZeroOmega.coe_mk, RingHom.id_apply, CZeroOmega.smul_apply]
    by_cases hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [(c • u).extendZero_of_mem_closure hx, u.extendZero_of_mem_closure hx,
        DirichletC0Space.smul_apply]
    · rw [(c • u).extendZero_of_notMem_closure hx, u.extendZero_of_notMem_closure hx, mul_zero]
  norm_map' w := by
    refine le_antisymm ?_ ?_
    · exact CZeroOmega.norm_le_iff.2 ⟨norm_nonneg w, fun x ↦ w.abs_extendZero_le x⟩
    · refine (DirichletC0Space.norm_le_iff w (norm_nonneg _)).2 fun x ↦ ?_
      by_cases hxΩ : x.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · rw [(w.extendZero_of_mem_closure x.2).symm]
        exact le_csSup ((CZeroOmega.bddAbove _).insert 0)
          (Set.mem_insert_of_mem 0 ⟨⟨x.1, hxΩ⟩, rfl⟩)
      · have hfr : x.1 ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
          ⟨x.2, by rwa [Ω.isOpen.interior_eq]⟩
        rw [show x = ⟨x.1, frontier_subset_closure hfr⟩ from Subtype.ext rfl,
          w.eq_zero_of_mem_frontier hfr, abs_zero]
        exact norm_nonneg _

/-- Pointwise evaluation of `dirichletC0ToCZeroOmega Ω w` equals `w.extendZero`. -/
@[simp] theorem dirichletC0ToCZeroOmega_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x : EuclideanSpace ℝ (Fin n)) :
    dirichletC0ToCZeroOmega Ω w x = w.extendZero x := rfl

/-- On `x ∈ Ω`, `dirichletC0ToCZeroOmega Ω w x` agrees with `w ⟨x, subset_closure hx⟩`. -/
theorem dirichletC0ToCZeroOmega_apply_mem (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    dirichletC0ToCZeroOmega Ω w x = w ⟨x, subset_closure hx⟩ :=
  w.extendZero_of_mem_closure (subset_closure hx)

/-- Outside `Ω`, `dirichletC0ToCZeroOmega Ω w x = 0`. -/
theorem dirichletC0ToCZeroOmega_apply_notMem (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    dirichletC0ToCZeroOmega Ω w x = 0 :=
  (dirichletC0ToCZeroOmega Ω w).zero_of_notMem hx

/-- Characterization of `‖w‖ ≤ C` on an open set `Ω` via interior bounds on `w.extendZero`. -/
theorem dirichletC0_norm_le_iff_mem (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))} {C : ℝ} :
    ‖w‖ ≤ C ↔ 0 ≤ C ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |w.extendZero x| ≤ C := by
  rw [← (dirichletC0ToCZeroOmega Ω).norm_map w, CZeroOmega.norm_le_iff_mem]
  rfl

/-- Nonnegativity of `w ∈ DirichletC0Space Ω` on `closure Ω` is equivalent to global nonnegativity
of `w.extendZero`. -/
theorem dirichletC0_nonneg_iff_extendZero (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w x) ↔ ∀ x, 0 ≤ w.extendZero x := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ by simpa [w.extendZero_of_mem_closure x.2] using h x.1⟩
  by_cases hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [w.extendZero_of_mem_closure hx]; exact h ⟨x, hx⟩
  · rw [w.extendZero_of_notMem_closure hx]

/-- Nonnegativity of `w ∈ DirichletC0Space Ω` on `closure Ω` is equivalent to nonnegativity of
`w.extendZero` on the open set `Ω`. -/
theorem dirichletC0_nonneg_iff_mem (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w x) ↔
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w.extendZero x := by
  refine ⟨fun h x hx ↦ by
      simpa [w.extendZero_of_mem_closure (subset_closure hx)] using
        h (⟨x, subset_closure hx⟩ : closure (Ω : Set (EuclideanSpace ℝ (Fin n)))),
    fun h x ↦ ?_⟩
  by_cases hxΩ : x.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · simpa [w.extendZero_of_mem_closure x.2] using h x.1 hxΩ
  · have hfr : x.1 ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨x.2, by rwa [Ω.isOpen.interior_eq]⟩
    rw [show x = ⟨x.1, frontier_subset_closure hfr⟩ from Subtype.ext rfl,
      w.eq_zero_of_mem_frontier hfr]

/-- Upper bound `w ≤ C` (`0 ≤ C`) on `closure Ω` is equivalent to the global upper bound
`w.extendZero ≤ C`. -/
theorem dirichletC0_le_iff_extendZero (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) {C : ℝ} (hC : 0 ≤ C) :
    (∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), w x ≤ C) ↔ ∀ x, w.extendZero x ≤ C := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ by simpa [w.extendZero_of_mem_closure x.2] using h x.1⟩
  by_cases hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [w.extendZero_of_mem_closure hx]; exact h ⟨x, hx⟩
  · rw [w.extendZero_of_notMem_closure hx]; exact hC

/-- Upper bound `w ≤ C` (`0 ≤ C`) on `closure Ω` is equivalent to `w.extendZero ≤ C` on the open
set `Ω`. -/
theorem dirichletC0_le_iff_mem (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) {C : ℝ} (hC : 0 ≤ C) :
    (∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), w x ≤ C) ↔
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), w.extendZero x ≤ C := by
  refine ⟨fun h x hx ↦ by
      simpa [w.extendZero_of_mem_closure (subset_closure hx)] using
        h (⟨x, subset_closure hx⟩ : closure (Ω : Set (EuclideanSpace ℝ (Fin n)))),
    fun h x ↦ ?_⟩
  by_cases hxΩ : x.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · simpa [w.extendZero_of_mem_closure x.2] using h x.1 hxΩ
  · have hfr : x.1 ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨x.2, by rwa [Ω.isOpen.interior_eq]⟩
    rw [show x = ⟨x.1, frontier_subset_closure hfr⟩ from Subtype.ext rfl,
      w.eq_zero_of_mem_frontier hfr]
    exact hC

/-- Compatibility between `CZeroOmega.toLp` and `TauCeti.PDE.dirichletC0ToLp`. -/
@[simp] theorem toLp_dirichletC0ToCZeroOmega (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    CZeroOmega.toLp Ω p hΩb (dirichletC0ToCZeroOmega Ω w) = dirichletC0ToLp hΩb p w := by
  refine Lp.ext ?_
  filter_upwards [CZeroOmega.coeFn_toLp Ω p hΩb (dirichletC0ToCZeroOmega Ω w),
    coeFn_dirichletC0ToLp hΩb p w] with x hx1 hx2
  rw [hx1, hx2]; rfl

end DirichletC0Inclusion

end Papers.arxiv_2601_06681
