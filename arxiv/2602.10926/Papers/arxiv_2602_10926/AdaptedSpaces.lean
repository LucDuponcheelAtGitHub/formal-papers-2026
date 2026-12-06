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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.List.TFAE
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Algebra.MvPolynomial

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.UrysohnsLemma

/-!
# Adapted Spaces and Choquet's Basic Representation Theorem

Formalization of Sections 2.1 and 2.2 of Chapter 2 ("Adapted Spaces and Choquet Theory") of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».nonnegCone`, `Papers.«arxiv-2602.10926».continuousNonnegCone`,
  `Papers.«arxiv-2602.10926».Dominates`, `Papers.«arxiv-2602.10926».dominates_iff_exists_compact`,
  `Papers.«arxiv-2602.10926».dominates_iff_exists_cutoff`,
  `Papers.«arxiv-2602.10926».dominates_tfae`
* `Papers.«arxiv-2602.10926».IsAdaptedSpace`,
  `Papers.«arxiv-2602.10926».exists_mem_continuousNonnegCone_ge_of_compactSupport`
* `Papers.«arxiv-2602.10926».evalContinuousMap`, `Papers.«arxiv-2602.10926».evalSubmodule`,
  `Papers.«arxiv-2602.10926».isAdaptedSpace_evalSubmodule`
* `Papers.«arxiv-2602.10926».basicRepresentation_iff`: Choquet's Basic Representation Theorem.

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 2, §§2.1–2.2, lines 900–1050):
  Definition 15, Definition 16, Lemma 17, Definition 18,
  Lemma 19, polynomial adapted space example (Ch. 2, Problem 3,
  lines 993–1001), Basic Representation Theorem 21.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal

section PositiveConesAndAdaptedSpaces

/-- The positive cone $\mathcal{V}_+ := \{f \in \mathcal{V} \mid f \ge 0\}$ of a real vector
subspace $\mathcal{V}$ of real-valued functions on $X$. -/
@[nolint defsWithUnderscore]
def nonnegCone {X : Type*} (V : Submodule ℝ (X → ℝ)) : PointedCone ℝ (X → ℝ) where
  carrier := {f | f ∈ V ∧ 0 ≤ f}
  zero_mem' := ⟨V.zero_mem, le_rfl⟩
  add_mem' hf hg := ⟨V.add_mem hf.1 hg.1, fun x ↦ add_nonneg (hf.2 x) (hg.2 x)⟩
  smul_mem' c _ hf := ⟨V.smul_mem c hf.1, fun x ↦ mul_nonneg c.2 (hf.2 x)⟩

@[simp, grind =]
theorem mem_nonnegCone_iff {X : Type*} {V : Submodule ℝ (X → ℝ)} {f : X → ℝ} :
    f ∈ nonnegCone V ↔ f ∈ V ∧ ∀ x : X, 0 ≤ f x := by exact Iff.rfl

/-- The positive cone $E_+ := \{f \in E \mid f \ge 0\}$ of a real subspace
$E \subseteq C(X, \mathbb{R})$ of continuous functions. -/
@[expose, nolint defsWithUnderscore]
def continuousNonnegCone {X : Type*} [TopologicalSpace X] (E : Submodule ℝ C(X, ℝ)) :
    PointedCone ℝ C(X, ℝ) where
  carrier := {f | f ∈ E ∧ 0 ≤ f}
  zero_mem' := ⟨E.zero_mem, le_rfl⟩
  add_mem' hf hg := ⟨E.add_mem hf.1 hg.1, fun x ↦ add_nonneg (hf.2 x) (hg.2 x)⟩
  smul_mem' c _ hf := ⟨E.smul_mem c hf.1, fun x ↦ mul_nonneg c.2 (hf.2 x)⟩

@[simp, grind =]
theorem mem_continuousNonnegCone_iff {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ C(X, ℝ)} {f : C(X, ℝ)} :
    f ∈ continuousNonnegCone E ↔ f ∈ E ∧ ∀ x : X, 0 ≤ f x := by exact Iff.rfl

/-- Domination relation on nonnegative continuous functions: $f$ dominates $g$ if $f, g \ge 0$ and
for every $\varepsilon > 0$ there exists $h_\varepsilon \in C_c(X, \mathbb{R})$ with
$g \le \varepsilon f + h_\varepsilon$. -/
@[expose, nolint defsWithUnderscore]
def Dominates {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) : Prop :=
  0 ≤ f ∧ 0 ≤ g ∧ ∀ ε : ℝ, 0 < ε → ∃ h : C_c(X, ℝ), g ≤ ε • f + h.toContinuousMap

theorem dominates_def {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) :
    Dominates f g =
      (0 ≤ f ∧ 0 ≤ g ∧ ∀ ε : ℝ, 0 < ε → ∃ h : C_c(X, ℝ), g ≤ ε • f + h.toContinuousMap) := by rfl

@[simp, grind =]
theorem dominates_iff {X : Type*} [TopologicalSpace X] {f g : C(X, ℝ)} :
    Dominates f g ↔
      0 ≤ f ∧ 0 ≤ g ∧ ∀ ε : ℝ, 0 < ε → ∃ h : C_c(X, ℝ), g ≤ ε • f + h.toContinuousMap :=
        by exact Iff.rfl

/-- Domination by a compactly supported additive error is equivalent to pointwise control
$g(x) \le \varepsilon f(x)$ outside a compact set $K_\varepsilon \subseteq X$. -/
theorem dominates_iff_exists_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {f g : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    Dominates f g ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, g x ≤ ε * f x := by
  refine ⟨fun hdom ε hε ↦ ?_, fun hcomp ↦ ⟨hf, hg, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨h, hh⟩ := hdom.2.2 ε hε
    exact ⟨tsupport h, h.hasCompactSupport, fun x hx ↦ by
      simpa [image_eq_zero_of_notMem_tsupport hx] using hh x⟩
  · obtain ⟨K, hK, hKx⟩ := hcomp ε hε
    obtain ⟨η, hηK, _, hη_supp, hη_icc⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    refine ⟨g • (⟨η, hη_supp⟩ : C_c(X, ℝ)), fun x ↦ ?_⟩
    change g x ≤ ε * f x + g x * η x
    by_cases hxK : x ∈ K
    · rw [hηK hxK, Pi.one_apply, mul_one]
      linarith [mul_nonneg hε.le (ContinuousMap.le_def.mp hf x)]
    · linarith [hKx x hxK, mul_nonneg (ContinuousMap.le_def.mp hg x) (hη_icc x).1]

/-- Domination is equivalent to the cutoff domination condition $g \le \varepsilon f + \eta g$
with $\eta \in C_c(X, \mathbb{R})$ taking values in $[0, 1]$. -/
theorem dominates_iff_exists_cutoff {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {f g : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    Dominates f g ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ η : C_c(X, ℝ), (∀ x : X, 0 ≤ η x ∧ η x ≤ 1) ∧ ∀ x : X, g x ≤ ε * f x + η x * g x := by
  refine ⟨fun hdom ε hε ↦ ?_, fun hcut ↦ ⟨hf, hg, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨K, hK, hKx⟩ := (dominates_iff_exists_compact hf hg).mp hdom ε hε
    obtain ⟨η, hηK, _, hη_supp, hη_icc⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    refine ⟨⟨η, hη_supp⟩, fun x ↦ hη_icc x, fun x ↦ ?_⟩
    change g x ≤ ε * f x + η x * g x
    by_cases hxK : x ∈ K
    · rw [hηK hxK, Pi.one_apply, one_mul]
      linarith [mul_nonneg hε.le (ContinuousMap.le_def.mp hf x)]
    · linarith [hKx x hxK, mul_nonneg (hη_icc x).1 (ContinuousMap.le_def.mp hg x)]
  · obtain ⟨η, _, hηg⟩ := hcut ε hε
    exact ⟨g • η, fun x ↦ by simpa [mul_comm (g x) (η x)] using hηg x⟩

/-- Three-way equivalence characterizing domination between nonnegative continuous functions
on a locally compact Hausdorff space. -/
theorem dominates_tfae {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {f g : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    List.TFAE
      [∀ ε : ℝ, 0 < ε → ∃ h : C_c(X, ℝ), g ≤ ε • f + h.toContinuousMap,
       ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, g x ≤ ε * f x,
       ∀ ε : ℝ, 0 < ε →
         ∃ η : C_c(X, ℝ), (∀ x : X, 0 ≤ η x ∧ η x ≤ 1) ∧ ∀ x : X, g x ≤ ε * f x + η x * g x] := by
  have h10 : (∀ ε : ℝ, 0 < ε → ∃ h : C_c(X, ℝ), g ≤ ε • f + h.toContinuousMap) ↔ Dominates f g :=
    ⟨fun h ↦ ⟨hf, hg, h⟩, fun h ↦ h.2.2⟩
  tfae_have 1 ↔ 2 := h10.trans (dominates_iff_exists_compact hf hg)
  tfae_have 1 ↔ 3 := h10.trans (dominates_iff_exists_cutoff hf hg)
  tfae_finish

/-- A subspace $E \subseteq C(X, \mathbb{R})$ is an *adapted space* if $E = E_+ - E_+$,
at every point $x \in X$ some $f \in E_+$ is strictly positive, and every $g \in E_+$ is dominated
by some $f \in E_+$. -/
class IsAdaptedSpace {X : Type*} [TopologicalSpace X] (E : Submodule ℝ C(X, ℝ)) : Prop where
  /-- Every $f \in E$ is a difference $f_1 - f_2$ of elements of $E_+$. -/
  sub_nonneg : ∀ f ∈ E, ∃ f₁ ∈ continuousNonnegCone E, ∃ f₂ ∈ continuousNonnegCone E, f = f₁ - f₂
  /-- For every point $x \in X$, there exists $f \in E_+$ with $f(x) > 0$. -/
  exists_pos : ∀ x : X, ∃ f ∈ continuousNonnegCone E, 0 < f x
  /-- Every $g \in E_+$ is dominated by some $f \in E_+$. -/
  exists_dominates : ∀ g ∈ continuousNonnegCone E, ∃ f ∈ continuousNonnegCone E, Dominates f g

/-- Every nonnegative compactly supported continuous function $g \in C_c(X, \mathbb{R})_+$ is
bounded above pointwise by some $f \in E_+$ for any adapted space $E \subseteq C(X, \mathbb{R})$. -/
theorem exists_mem_continuousNonnegCone_ge_of_compactSupport {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℝ)) [IsAdaptedSpace E] (g : C_c(X, ℝ)) (hg : 0 ≤ g) :
    ∃ f ∈ continuousNonnegCone E, ∀ x : X, g x ≤ f x := by
  let K : Set X := tsupport g
  rcases eq_empty_or_nonempty K with hK_empty | hK_ne
  · refine ⟨0, (continuousNonnegCone E).zero_mem, fun x ↦ ?_⟩
    have hx : x ∉ tsupport g := by rw [show tsupport g = ∅ from hK_empty]; simp
    rw [image_eq_zero_of_notMem_tsupport hx]; exact le_rfl
  · choose fx hfx_mem hfx_pos using fun x : X ↦ IsAdaptedSpace.exists_pos (E := E) x
    obtain ⟨s, hs_cov⟩ := g.hasCompactSupport.elim_finite_subcover (fun x : X ↦ {y | 0 < fx x y})
      (fun x ↦ isOpen_lt continuous_const (fx x).continuous) fun x _ ↦ mem_iUnion.mpr ⟨x, hfx_pos x⟩
    let f₀ : C(X, ℝ) := ∑ x ∈ s, fx x
    have hf₀_mem : f₀ ∈ continuousNonnegCone E :=
      (continuousNonnegCone E).sum_mem fun x _ ↦ hfx_mem x
    have hf₀_pos : ∀ y ∈ K, 0 < f₀ y := fun y hy ↦ by
      obtain ⟨x, hx_s, hx_pos⟩ := by simpa using hs_cov hy
      have hle := Finset.single_le_sum (fun z _ ↦ (mem_continuousNonnegCone_iff.mp (hfx_mem z)).2 y)
        hx_s
      have hsum : f₀ y = ∑ z ∈ s, fx z y := by simp [f₀, ContinuousMap.coe_sum, Finset.sum_apply]
      linarith
    obtain ⟨y₀, hy₀_K, hy₀_min⟩ :=
      g.hasCompactSupport.exists_isMinOn hK_ne f₀.continuous.continuousOn
    obtain ⟨y₁, hy₁_K, hy₁_max⟩ :=
      g.hasCompactSupport.exists_isMaxOn hK_ne g.continuous.continuousOn
    have hm_pos : 0 < f₀ y₀ := hf₀_pos y₀ hy₀_K
    have hc_nonneg : 0 ≤ g y₁ / f₀ y₀ := div_nonneg (hg y₁) hm_pos.le
    refine ⟨(g y₁ / f₀ y₀) • f₀, (continuousNonnegCone E).smul_mem hc_nonneg hf₀_mem, fun x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · change g x ≤ (g y₁ / f₀ y₀) * f₀ x
      exact (hy₁_max hxK).trans <| (div_mul_cancel₀ (g y₁) hm_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (hy₀_min hxK) hc_nonneg)
    · rw [image_eq_zero_of_notMem_tsupport hxK]
      exact mul_nonneg hc_nonneg ((mem_continuousNonnegCone_iff.mp hf₀_mem).2 x)

end PositiveConesAndAdaptedSpaces

section PolynomialAdaptedExamples

variable {ι : Type*}

/-- The $\mathbb{R}$-linear evaluation map sending multivariate polynomials in
$\mathbb{R}[X_i : i \in \iota]$ to continuous functions on $K \subseteq \mathbb{R}^\iota$. -/
@[expose, nolint defsWithUnderscore] noncomputable def evalContinuousMap (K : Set (ι → ℝ)) :
    MvPolynomial ι ℝ →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x : K ↦ MvPolynomial.eval x.1 p, p.continuous_eval.comp continuous_subtype_val⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by rw [RingHom.id_apply]; ext x; simp

@[simp, grind =]
theorem evalContinuousMap_apply (K : Set (ι → ℝ)) (p : MvPolynomial ι ℝ) (x : K) :
    evalContinuousMap K p x = MvPolynomial.eval x.1 p := by rfl

/-- The subspace of polynomial functions on $K \subseteq \mathbb{R}^\iota$ inside
$C(K, \mathbb{R})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def evalSubmodule (K : Set (ι → ℝ)) : Submodule ℝ C(K, ℝ) :=
  LinearMap.range (evalContinuousMap K)

theorem evalSubmodule_def (K : Set (ι → ℝ)) :
    evalSubmodule K = LinearMap.range (evalContinuousMap K) := by rfl

@[simp, grind =]
theorem mem_evalSubmodule_iff {K : Set (ι → ℝ)} {f : C(K, ℝ)} :
    f ∈ evalSubmodule K ↔ ∃ p : MvPolynomial ι ℝ, evalContinuousMap K p = f := by exact Iff.rfl

private noncomputable def radialWeightPoly (ι : Type*) [Fintype ι] : MvPolynomial ι ℝ :=
  1 + ∑ i : ι, (MvPolynomial.X i) ^ 2

private lemma one_le_eval_radialWeightPoly [Fintype ι] (x : ι → ℝ) :
    1 ≤ MvPolynomial.eval x (radialWeightPoly ι) := by
  simp only [radialWeightPoly, map_add, map_one, map_sum, map_pow, MvPolynomial.eval_X]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i)]

private lemma abs_le_eval_radialWeightPoly [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ MvPolynomial.eval x (radialWeightPoly ι) := by
  have hsq : |x i| ^ 2 ≤ MvPolynomial.eval x (radialWeightPoly ι) := by
    rw [sq_abs]
    simp only [radialWeightPoly, map_add, map_one, map_sum, map_pow, MvPolynomial.eval_X]
    linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)]
  rcases le_or_gt |x i| 1 with h1 | h1
  · exact h1.trans (one_le_eval_radialWeightPoly x)
  · exact (by nlinarith : |x i| ≤ |x i| ^ 2).trans hsq

private lemma exists_radialWeight_bound [Fintype ι] (p : MvPolynomial ι ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x : ι → ℝ,
        |MvPolynomial.eval x p| ≤ C * (MvPolynomial.eval x (radialWeightPoly ι)) ^ d := by
  refine ⟨p.totalDegree, ∑ m ∈ p.support, |p.coeff m|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hprod_eq : ∏ i : ι, x i ^ m i = ∏ i ∈ m.support, x i ^ m i :=
    (Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
  have hprod : |∏ i ∈ m.support, (x i) ^ (m i)| ≤
      (MvPolynomial.eval x (radialWeightPoly ι)) ^ (∑ i ∈ m.support, m i) := by
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]; gcongr with i _; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_eval_radialWeightPoly x i) (m i)
  exact hprod_eq ▸ hprod.trans (pow_le_pow_right₀ (one_le_eval_radialWeightPoly x)
    (Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))

/-- On any closed subset $K \subseteq \mathbb{R}^\iota$ with $\iota$ finite, the space of
polynomial functions on $K$ is an adapted space. -/
theorem isAdaptedSpace_evalSubmodule [Finite ι] {K : Set (ι → ℝ)} (hK : IsClosed K) :
    IsAdaptedSpace (evalSubmodule K) := by
  cases nonempty_fintype ι
  refine ⟨?_, fun _ ↦ ⟨evalContinuousMap K 1, ⟨⟨1, rfl⟩, fun _ ↦ by simp⟩, by simp⟩, ?_⟩
  · intro f hf; obtain ⟨p, rfl⟩ := mem_evalSubmodule_iff.mp hf
    obtain ⟨d, C, hC, hb⟩ := exists_radialWeight_bound p
    let q : MvPolynomial ι ℝ := MvPolynomial.C C * (radialWeightPoly ι) ^ d
    have hq : ∀ x : K, 0 ≤ evalContinuousMap K q x := fun x ↦ by
      simp only [evalContinuousMap_apply, q, map_mul, map_pow, MvPolynomial.eval_C]
      exact mul_nonneg hC (pow_nonneg (zero_le_one.trans (one_le_eval_radialWeightPoly x.1)) d)
    have hqp : ∀ x : K, 0 ≤ evalContinuousMap K (q + p) x := fun x ↦ by
      have h1 := (abs_le.mp (hb x.1)).1
      change 0 ≤ MvPolynomial.eval x.1 (q + p)
      simp only [map_add, q, map_mul, map_pow, MvPolynomial.eval_C]; linarith
    exact ⟨evalContinuousMap K (q + p), ⟨⟨q + p, rfl⟩, hqp⟩,
      evalContinuousMap K q, ⟨⟨q, rfl⟩, hq⟩, by ext x; simp⟩
  · intro g hg; obtain ⟨⟨p, rfl⟩, hp_nonneg⟩ := mem_continuousNonnegCone_iff.mp hg
    obtain ⟨d, C, _, hb⟩ := exists_radialWeight_bound p
    let q : MvPolynomial ι ℝ := (radialWeightPoly ι) ^ (d + 1)
    have hq : ∀ x : K, 0 ≤ evalContinuousMap K q x := fun x ↦ by
      simp only [evalContinuousMap_apply, q, map_pow]
      exact pow_nonneg (zero_le_one.trans (one_le_eval_radialWeightPoly x.1)) (d + 1)
    have hloc : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
    refine ⟨evalContinuousMap K q, ⟨⟨q, rfl⟩, hq⟩,
      (dominates_iff_exists_compact hq hp_nonneg).mpr fun ε hε ↦ ?_⟩
    have hB : IsCompact {y : ι → ℝ | MvPolynomial.eval y (radialWeightPoly ι) ≤ C / ε} :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        (isClosed_le (radialWeightPoly ι).continuous_eval continuous_const) fun y hy i _ ↦
        abs_le.mp ((abs_le_eval_radialWeightPoly y i).trans (hy.trans (le_abs_self (C / ε))))
    refine ⟨Subtype.val ⁻¹' {y : ι → ℝ | MvPolynomial.eval y (radialWeightPoly ι) ≤ C / ε},
      hK.isClosedEmbedding_subtypeVal.isCompact_preimage hB, fun x hx ↦ ?_⟩
    have hC_le : C ≤ ε * MvPolynomial.eval x.1 (radialWeightPoly ι) :=
      ((div_lt_iff₀' hε).mp (by simpa using hx)).le
    calc evalContinuousMap K p x ≤ |MvPolynomial.eval x.1 p| := le_abs_self _
      _ ≤ C * (MvPolynomial.eval x.1 (radialWeightPoly ι)) ^ d := hb x.1
      _ ≤ (ε * MvPolynomial.eval x.1 (radialWeightPoly ι)) *
            (MvPolynomial.eval x.1 (radialWeightPoly ι)) ^ d := mul_le_mul_of_nonneg_right hC_le
          (pow_nonneg (zero_le_one.trans (one_le_eval_radialWeightPoly x.1)) d)
      _ = ε * evalContinuousMap K q x := by
          simp only [evalContinuousMap_apply, q, map_pow]; rw [pow_succ']; ring

end PolynomialAdaptedExamples

section BasicRepresentationTheorem

private def dominatedSubmodule {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℝ)) : Submodule ℝ C(X, ℝ) where
  carrier := {h : C(X, ℝ) | ∃ f ∈ continuousNonnegCone E, ∀ x : X, |h x| ≤ f x}
  zero_mem' := ⟨0, (continuousNonnegCone E).zero_mem, fun _ ↦ by simp⟩
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    rcases hh₁ with ⟨f₁, hf₁, hb₁⟩; rcases hh₂ with ⟨f₂, hf₂, hb₂⟩
    exact ⟨f₁ + f₂, (continuousNonnegCone E).add_mem hf₁ hf₂,
      fun x ↦ (abs_add_le (h₁ x) (h₂ x)).trans (add_le_add (hb₁ x) (hb₂ x))⟩
  smul_mem' c {h} hh := by
    rcases hh with ⟨f, hf, hb⟩
    exact ⟨|c| • f, (continuousNonnegCone E).smul_mem (abs_nonneg c) hf,
      fun x ↦ by simpa [abs_mul] using mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)⟩

private lemma mem_dominatedSubmodule_of_mem {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℝ)) [IsAdaptedSpace E] {h : C(X, ℝ)} (hh : h ∈ E) :
    h ∈ dominatedSubmodule E := by
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := IsAdaptedSpace.sub_nonneg h hh
  refine ⟨f₁ + f₂, (continuousNonnegCone E).add_mem hf₁ hf₂, fun x ↦ ?_⟩
  exact (abs_sub (f₁ x) (f₂ x)).trans_eq (by
    rw [abs_of_nonneg ((mem_continuousNonnegCone_iff.mp hf₁).2 x),
      abs_of_nonneg ((mem_continuousNonnegCone_iff.mp hf₂).2 x)]; rfl)

private lemma compactSupport_mem_dominatedSubmodule {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℝ)) [IsAdaptedSpace E] (φ : C_c(X, ℝ)) :
    φ.toContinuousMap ∈ dominatedSubmodule E :=
  exists_mem_continuousNonnegCone_ge_of_compactSupport E
    ⟨⟨fun x ↦ |φ x|, φ.continuous.abs⟩, φ.hasCompactSupport.comp_left abs_zero⟩
    fun _ ↦ abs_nonneg _

private lemma exists_positive_extension_dominatedSubmodule {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℝ)) [IsAdaptedSpace E] (L : E →ₗ[ℝ] ℝ)
    (hL : ∀ f : E, (∀ x : X, 0 ≤ f.1 x) → 0 ≤ L f) :
    ∃ Λ : dominatedSubmodule E →ₗ[ℝ] ℝ,
      (∀ f : E, Λ ⟨f.1, mem_dominatedSubmodule_of_mem E f.2⟩ = L f) ∧
        ∀ {h₁ h₂ : dominatedSubmodule E}, (∀ x : X, h₁.1 x ≤ h₂.1 x) → Λ h₁ ≤ Λ h₂ := by
  let P : PointedCone ℝ (dominatedSubmodule E) :=
    { carrier := {h | ∀ x : X, 0 ≤ h.1 x}, zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun h₁ h₂ x ↦ add_nonneg (h₁ x) (h₂ x)
      smul_mem' := fun c _ h x ↦ mul_nonneg c.2 (h x) }
  let ι : E →ₗ[ℝ] dominatedSubmodule E :=
    Submodule.inclusion (fun _ hf ↦ mem_dominatedSubmodule_of_mem E hf)
  let e : E ≃ₗ[ℝ] LinearMap.range ι := LinearEquiv.ofInjective ι (Submodule.inclusion_injective _)
  let f_pmap : dominatedSubmodule E →ₗ.[ℝ] ℝ := ⟨LinearMap.range ι, L.comp e.symm.toLinearMap⟩
  have hf_nonneg : ∀ x : f_pmap.domain, (x : dominatedSubmodule E) ∈ P → 0 ≤ f_pmap x := fun x hx ↦
    hL (e.symm x) fun u ↦ by
      have hu := hx u; rwa [← congrArg Subtype.val (e.apply_symm_apply x)] at hu
  have hf_dense : ∀ y : dominatedSubmodule E,
      ∃ x : f_pmap.domain, (x : dominatedSubmodule E) + y ∈ P := fun y ↦ by
    obtain ⟨f, hf_cone, hb⟩ := y.2; have hfE : f ∈ E := (mem_continuousNonnegCone_iff.mp hf_cone).1
    refine ⟨⟨ι ⟨f, hfE⟩, LinearMap.mem_range_self ι ⟨f, hfE⟩⟩, fun u ↦ ?_⟩
    change 0 ≤ f u + y.1 u; linarith [(abs_le.mp (hb u)).1]
  obtain ⟨Λ, hΛ_eq, hΛ_pos⟩ := riesz_extension P f_pmap hf_nonneg hf_dense
  refine ⟨Λ, fun f ↦ ?_, fun {h₁ h₂} hle ↦ ?_⟩
  · have h1 := hΛ_eq ⟨ι f, LinearMap.mem_range_self ι f⟩
    dsimp only [f_pmap, LinearPMap.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    change Λ ⟨f.1, mem_dominatedSubmodule_of_mem E f.2⟩ = L f
    exact h1.trans (congrArg L (e.symm_apply_apply f))
  · rw [← sub_nonneg, ← map_sub]; exact hΛ_pos (h₂ - h₁) fun x ↦ sub_nonneg.mpr (hle x)

private lemma integrable_and_eq_integral_of_nonneg {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] (E : Submodule ℝ C(X, ℝ))
    [IsAdaptedSpace E] (L : E →ₗ[ℝ] ℝ) (Λ : dominatedSubmodule E →ₗ[ℝ] ℝ)
    (hΛ_eq : ∀ f : E, Λ ⟨f.1, mem_dominatedSubmodule_of_mem E f.2⟩ = L f)
    (hΛ_mono : ∀ {h₁ h₂ : dominatedSubmodule E}, (∀ x : X, h₁.1 x ≤ h₂.1 x) → Λ h₁ ≤ Λ h₂)
    (Λ_cc : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hΛ_cc : ∀ φ : C_c(X, ℝ),
      Λ_cc φ = Λ ⟨φ.toContinuousMap, compactSupport_mem_dominatedSubmodule E φ⟩)
    (g : E) (hg : ∀ x : X, 0 ≤ g.1 x) :
    Integrable g.1 (RealRMK.rieszMeasure Λ_cc) ∧
      L g = ∫ x : X, g.1 x ∂(RealRMK.rieszMeasure Λ_cc) := by
  let μ : Measure X := RealRMK.rieszMeasure Λ_cc
  obtain ⟨f_dom, hf_cone, hdom⟩ := IsAdaptedSpace.exists_dominates g.1 ⟨g.2, hg⟩
  let f : E := ⟨f_dom, (mem_continuousNonnegCone_iff.mp hf_cone).1⟩
  have hf_nonneg : ∀ x : X, 0 ≤ f.1 x := (mem_continuousNonnegCone_iff.mp hf_cone).2
  have hcut := (dominates_iff_exists_cutoff hf_nonneg hg).mp hdom
  choose η hη_icc hη_bound using fun n : ℕ ↦ hcut (1 / ((n : ℝ) + 1)) (by positivity)
  let φ : ℕ → C_c(X, ℝ) := fun n ↦ g.1 • η n
  have hφ_lint_le : ∀ n : ℕ, ∫⁻ x : X, ENNReal.ofReal (φ n x) ∂μ ≤ ENNReal.ofReal (L g) :=
    fun n ↦ by
      have hint : Integrable (fun x : X ↦ (φ n x : ℝ)) μ :=
        (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ mul_nonneg (hg x) (hη_icc n x).1),
        RealRMK.integral_rieszMeasure Λ_cc (φ n), hΛ_cc (φ n), ← hΛ_eq g]
      exact ENNReal.ofReal_le_ofReal (hΛ_mono fun x ↦ mul_le_of_le_one_right (hg x) (hη_icc n x).2)
  have hφ_tendsto : ∀ x : X, Tendsto (fun n : ℕ ↦ φ n x) atTop (𝓝 (g.1 x)) := fun x ↦ by
    have hdiff : Tendsto (fun n : ℕ ↦ g.1 x - φ n x) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (f.1 x))
        (fun n ↦ sub_nonneg.mpr (mul_le_of_le_one_right (hg x) (hη_icc n x).2))
        (fun n ↦ by
          have hb := hη_bound n x
          rw [one_div] at hb
          change g.1 x - g.1 x * η n x ≤ ((n : ℝ) + 1)⁻¹ * f.1 x
          linarith)
    simpa using (tendsto_const_nhds (x := g.1 x)).sub hdiff
  have hlint_g : ∫⁻ x : X, ENNReal.ofReal (g.1 x) ∂μ ≤ ENNReal.ofReal (L g) :=
    (lintegral_congr fun x ↦ (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hφ_tendsto x)).liminf_eq.symm).trans_le
      ((lintegral_liminf_le fun n ↦ (φ n).continuous.measurable.ennreal_ofReal).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hφ_lint_le)))
  have hg_int : Integrable g.1 μ := ⟨g.1.continuous.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, show (fun x : X ↦ ‖g.1 x‖ₑ) = fun x ↦ ENNReal.ofReal (g.1 x)
      from funext fun x ↦ Real.eNorm_eq_ofReal (hg x)]
    exact hlint_g.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hg_int, le_antisymm ?_ ?_⟩
  · have hLf_nonneg : 0 ≤ L f := by
      rw [← hΛ_eq f, ← map_zero Λ]; exact hΛ_mono (h₁ := 0) (fun x ↦ hf_nonneg x)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (L f + 1)
    obtain ⟨ηε, hηε_icc, hηε_bound⟩ := hcut ε (div_pos hδ (by linarith))
    let ψ : C_c(X, ℝ) := g.1 • ηε
    have hsub_le : Λ (⟨g.1, mem_dominatedSubmodule_of_mem E g.2⟩ -
        ⟨ψ.toContinuousMap, compactSupport_mem_dominatedSubmodule E ψ⟩) ≤
        Λ (ε • ⟨f.1, mem_dominatedSubmodule_of_mem E f.2⟩) :=
      hΛ_mono fun x ↦ by change g.1 x - g.1 x * ηε x ≤ ε * f.1 x; linarith [hηε_bound x]
    rw [map_sub, map_smul, smul_eq_mul, hΛ_eq g, hΛ_eq f, ← hΛ_cc ψ,
      ← RealRMK.integral_rieszMeasure Λ_cc ψ] at hsub_le
    have hint_mono : ∫ x : X, ψ x ∂μ ≤ ∫ x : X, g.1 x ∂μ :=
      integral_mono (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) hg_int
        fun x ↦ mul_le_of_le_one_right (hg x) (hηε_icc x).2
    have hεf_le : ε * L f ≤ δ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    dsimp only [μ] at hint_mono; linarith
  · have hLg_nonneg : 0 ≤ L g := by
      rw [← hΛ_eq g, ← map_zero Λ]; exact hΛ_mono (h₁ := 0) (fun x ↦ hg x)
    exact (ENNReal.ofReal_le_ofReal_iff hLg_nonneg).mp
      ((ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg)).symm ▸ hlint_g)

/-- **Choquet's Basic Representation Theorem**: for any locally compact Hausdorff Borel space $X$,
adapted subspace $E \subseteq C(X, \mathbb{R})$, and linear functional $L : E \to \mathbb{R}$,
$L$ is nonnegative on $E_+$ if and only if $L$ is represented by integration against a regular Borel
measure $\mu$ on $X$. -/
theorem basicRepresentation_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Submodule ℝ C(X, ℝ)) [IsAdaptedSpace E] (L : E →ₗ[ℝ] ℝ) :
    (∀ f : E, (∀ x : X, 0 ≤ f.1 x) → 0 ≤ L f) ↔
      ∃ μ : Measure X, μ.Regular ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ x : X, f.1 x ∂μ := by
  refine ⟨fun hL ↦ ?_, fun ⟨μ, _, hrep⟩ f hf ↦ (hrep f).2 ▸ integral_nonneg hf⟩
  obtain ⟨Λ, hΛ_eq, hΛ_mono⟩ := exists_positive_extension_dominatedSubmodule E L hL
  let Λ_cc : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun φ := Λ ⟨φ.toContinuousMap, compactSupport_mem_dominatedSubmodule E φ⟩
      map_add' _ _ := by rw [← map_add]; congr 1
      map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; congr 1
      monotone' _ _ hle := hΛ_mono hle }
  refine ⟨RealRMK.rieszMeasure Λ_cc, RealRMK.regular_rieszMeasure Λ_cc, fun f ↦ ?_⟩
  obtain ⟨f₁, hf₁, f₂, hf₂, hf_eq⟩ := IsAdaptedSpace.sub_nonneg f.1 f.2
  let g₁ : E := ⟨f₁, (mem_continuousNonnegCone_iff.mp hf₁).1⟩
  let g₂ : E := ⟨f₂, (mem_continuousNonnegCone_iff.mp hf₂).1⟩
  have hg₁ := integrable_and_eq_integral_of_nonneg E L Λ hΛ_eq hΛ_mono Λ_cc (fun _ ↦ rfl) g₁
    (mem_continuousNonnegCone_iff.mp hf₁).2
  have hg₂ := integrable_and_eq_integral_of_nonneg E L Λ hΛ_eq hΛ_mono Λ_cc (fun _ ↦ rfl) g₂
    (mem_continuousNonnegCone_iff.mp hf₂).2
  have hf_sub : f = g₁ - g₂ := Subtype.ext hf_eq
  refine ⟨(hg₁.1.sub hg₂.1).congr (ae_of_all _ fun x ↦ by simp [hf_sub]), ?_⟩
  rw [hf_sub, map_sub, hg₁.2, hg₂.2, ← integral_sub hg₁.1 hg₂.1]; rfl

end BasicRepresentationTheorem

end Papers.arxiv_2602_10926
