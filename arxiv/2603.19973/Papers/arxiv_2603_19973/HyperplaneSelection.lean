module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico,
   "Borel selection of dominating hyperplanes", arXiv:2603.19973 (v2),
   https://arxiv.org/abs/2603.19973. Original paper copyright (c) 2026
   Eugenio Clerico, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.NovikovSeparation
import Papers.arxiv_2603_19973.AnalyticSandwich

/-!
# Borel Selection of Dominating Hyperplanes

This module formalizes Section 1 and Section 4 of Eugenio Clerico, *Borel selection of dominating
hyperplanes* (`arXiv:2603.19973v2`), under standard Lean axioms over
`PaperLib.MeasureTheory.Semianalytic` and
`PaperLib.MeasureTheory.Constructions.MeasurableSelection`.

Given a standard Borel space $X$, a Borel (or analytic) subset $Y \subseteq \mathbb{R}^n$, and an
upper semi-analytic function $f : X \times Y \to \mathbb{R}$, we consider the set-valued mapping
$$S(x) = \bigl\{(b, c) \in \mathbb{R}^n \times \mathbb{R} :
  \forall y \in Y,\; f(x, y) \le \langle b, y \rangle + c\bigr\}$$
assigning to each parameter $x \in X$ all affine hyperplanes dominating $y \mapsto f(x, y)$ on $Y$.
Although the graph of $S$ is defined by a universal quantifier and is therefore generally only
coanalytic ($\boldsymbol{\Pi}^1_1$), and its fibers can be meager in
$\mathbb{R}^n \times \mathbb{R}$ (for instance $S(x) = \{\alpha\} \times [0, \infty)$ when
$f(x, y) = \langle \alpha, y \rangle$ and $n \ge 1$), finite-dimensional linear structure makes it
possible to select a Borel measurable dominating hyperplane $(B(x), C(x)) \in S(x)$ whenever $S(x)$
is nonempty for every $x \in X$.

The proof proceeds first on $Y = \mathbb{R}^n$ by induction on the dimension $n \in \mathbb{N}$:
- For $n = 0$, Novikov's Borel majorant lemma provides a Borel measurable upper bound $C : X \to
  \mathbb{R}$ for $x \mapsto f(x, 0)$.
- For the inductive step $n \to n + 1$, splitting $\mathbb{R}^{n + 1}$ according to the sign of the
  last coordinate $y_{n + 1}$ and taking the parametric supremum of convex combinations across the
  open half-spaces $\{y_{n + 1} > 0\}$ and $\{y'_{n + 1} < 0\}$ produces an auxiliary upper
  semi-analytic function $F : X \times \mathbb{R}^n \to \mathbb{R}$ on the hyperplane
  $\{y_{n + 1} = 0\}$. Applying the $n$-dimensional induction hypothesis to $F$ chooses Borel
  measurable components $B_1, \dots, B_n$ and $C$, after which the analytic sandwich lemma inserts a
  Borel measurable last coordinate $B_{n + 1}$ between the resulting upper semi-analytic supremum on
  $\{y_{n + 1} > 0\}$ and lower semi-analytic infimum on $\{y'_{n + 1} < 0\}$.

Extending $f$ outside $Y$ via the concave quadratic barrier $-\lVert y \rVert^2$ reduces both the
Borel-domain theorem and its analytic-subdomain extension to the whole-space case
$Y = \mathbb{R}^n$.

## Main declarations

- `Papers.arxiv_2603_19973.dominatingHyperplanes`,
  `Papers.arxiv_2603_19973.dominatingHyperplanes_def`,
  `Papers.arxiv_2603_19973.mem_dominatingHyperplanes_iff`,
  `Papers.arxiv_2603_19973.nonempty_dominatingHyperplanes_iff_exists_affine_dom`: the
  dominating-hyperplane multifunction $S : X \to \mathcal{P}(\mathbb{R}^n \times \mathbb{R})$ and
  its fiberwise nonemptiness equivalence.
- `Papers.arxiv_2603_19973.dominatingHyperplanes_inner_univ`,
  `Papers.arxiv_2603_19973.isMeagre_dominatingHyperplanes_inner_univ`: exact evaluation
  $S(x) = \{\alpha\} \times [0, \infty)$ for $f(x, y) = \langle \alpha, y \rangle$ on
  $Y = \mathbb{R}^n$, and meagerness of its fibers in $\mathbb{R}^n \times \mathbb{R}$ when
  $n \ne 0$.
- `Papers.arxiv_2603_19973.exists_measurable_affine_dom_univ_of_upperSemianalytic`:
  whole-space Borel hyperplane selection on $X \times \mathbb{R}^n$ proved by induction on $n$.
- `Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalytic`: Borel
  hyperplane selection for upper semi-analytic $f : X \times Y \to \mathbb{R}$ over any
  measurable subset $Y \subseteq \mathbb{R}^n$.
- `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes`,
  `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes_iff`:
  equivalent Borel selector formulation for `Papers.arxiv_2603_19973.dominatingHyperplanes` via
  `MeasureTheory.IsEverywhereMeasurableSelection`.
- `Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalyticSubdomain`,
`Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes_of_subdomain`:
  extended Borel hyperplane selection for extended upper semi-analytic functions on arbitrary
  subdomains $Y \subseteq \mathbb{R}^n$.
- `Papers.arxiv_2603_19973.exists_measurable_affine_dom_paraboloid_closedBall`,
  `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_paraboloid_closedBall`,
  `Papers.arxiv_2603_19973.exists_measurable_affine_dom_paraboloid_ball`: concrete
  two-dimensional non-vacuity witnesses on $\mathbb{R} \times \overline{B}(0, 1) \subseteq
  \mathbb{R} \times \mathbb{R}^2$ and $\mathbb{R} \times B(0, 1) \subseteq
  \mathbb{R} \times \mathbb{R}^2$.

## Source correspondence

Source file: `papero.tex` (`arXiv:2603.19973v2`)

- Section 1 (`Introduction`, lines 55–68):
  - Dominating-hyperplane multifunction (`\label{eq:S(x)}`, line 56):
    `Papers.arxiv_2603_19973.dominatingHyperplanes`,
    `Papers.arxiv_2603_19973.dominatingHyperplanes_def`,
    `Papers.arxiv_2603_19973.mem_dominatingHyperplanes_iff`,
    `Papers.arxiv_2603_19973.nonempty_dominatingHyperplanes_iff_exists_affine_dom`.
  - Linear benchmark $f(x, y) = \alpha \cdot y$ with $S(x) = \{\alpha\} \times [0, \infty)$ and
    meager sections (line 67):
    `Papers.arxiv_2603_19973.dominatingHyperplanes_inner_univ`,
    `Papers.arxiv_2603_19973.isMeagre_dominatingHyperplanes_inner_univ`.
  - Equivalent Borel selector formulation (`\begin{refthm}{thm:main}`, lines 59–63):
    `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes`,
    `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes_iff`.
- Section 4 (`Hyperplane selection`, lines 120–162):
  - Whole-space dimension induction (`Y = \mathbb{R}^n`, lines 128–155):
    `Papers.arxiv_2603_19973.exists_measurable_affine_dom_univ_of_upperSemianalytic`.
  - Hyperplane selection theorem (`\label{thm:main}`, lines 121–127;
    `\begin{refthm}{thm:main}`, lines 59–63):
    `Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalytic`.
  - Extended hyperplane selection on analytic subdomains (`\label{cor:analytic}`, lines
    158–161):
    `Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalyticSubdomain`,
`Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes_of_subdomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19973

open MeasureTheory PaperLib.MeasureTheory

section DominatingHyperplanes

/-- Given a subset $Y \subseteq \mathbb{R}^n$ and a function $f : X \times Y \to \mathbb{R}$, the
*dominating-hyperplane multifunction* assigns to each $x \in X$ the set of affine coefficients
$(b, c) \in \mathbb{R}^n \times \mathbb{R}$ satisfying $f(x, y) \le \langle b, y \rangle + c$ for
every $y \in Y$. -/
@[expose] def dominatingHyperplanes {X : Type*} {n : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (f : X × Y → ℝ) (x : X) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | ∀ y : Y, f (x, y) ≤ inner ℝ p.1 y.1 + p.2}

/-- Definitional formula for `Papers.arxiv_2603_19973.dominatingHyperplanes`. -/
lemma dominatingHyperplanes_def {X : Type*} {n : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (f : X × Y → ℝ) (x : X) :
    dominatingHyperplanes Y f x = {p | ∀ y : Y, f (x, y) ≤ inner ℝ p.1 y.1 + p.2} :=
  rfl

/-- Membership criterion for `Papers.arxiv_2603_19973.dominatingHyperplanes`. -/
@[simp, grind =]
lemma mem_dominatingHyperplanes_iff {X : Type*} {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {f : X × Y → ℝ} {x : X}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ dominatingHyperplanes Y f x ↔ ∀ y : Y, f (x, y) ≤ inner ℝ p.1 y.1 + p.2 :=
  Iff.rfl

/-- Fiberwise nonemptiness of `Papers.arxiv_2603_19973.dominatingHyperplanes` is equivalent
to the existence of a pointwise dominating affine functional
$(x, y) \mapsto \langle b(x), y \rangle + c(x)$ on $X \times Y$. -/
theorem nonempty_dominatingHyperplanes_iff_exists_affine_dom
    {X : Type*} {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} {f : X × Y → ℝ} :
    (∀ x : X, (dominatingHyperplanes Y f x).Nonempty) ↔
      ∃ (b : X → EuclideanSpace ℝ (Fin n)) (c : X → ℝ),
        ∀ (x : X) (y : Y), f (x, y) ≤ inner ℝ (b x) y.1 + c x := by
  refine ⟨fun hne ↦ ?_,
    fun ⟨b, c, hbc⟩ x ↦ ⟨(b x, c x), mem_dominatingHyperplanes_iff.mpr (hbc x)⟩⟩
  choose p hp using hne
  exact ⟨fun x ↦ (p x).1, fun x ↦ (p x).2, fun x ↦ mem_dominatingHyperplanes_iff.mp (hp x)⟩

/-- For the linear functional $f(x, y) = \langle \alpha, y \rangle$ on $Y = \mathbb{R}^n$, the
dominating-hyperplane fiber is $\{\alpha\} \times [0, \infty)$ for every $x \in X$ and every
dimension $n \in \mathbb{N}$. -/
theorem dominatingHyperplanes_inner_univ {X : Type*} {n : ℕ}
    (α : EuclideanSpace ℝ (Fin n)) (x : X) :
    dominatingHyperplanes (X := X) Set.univ
      (fun p : X × (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ↦ inner ℝ α p.2.1) x =
      {α} ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨b, c⟩
  simp only [mem_dominatingHyperplanes_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici]
  refine ⟨fun h ↦ ?_, fun ⟨hb, hc⟩ y ↦ by subst hb; linarith⟩
  have hc : 0 ≤ c := by
    have h0 := h ⟨0, trivial⟩
    simpa using h0
  refine ⟨?_, hc⟩
  by_contra hb
  let v : EuclideanSpace ℝ (Fin n) := α - b
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let t : ℝ := (|c| + 1) / ‖v‖ ^ 2
  have ht := h ⟨t • v, trivial⟩
  have hdiff : inner ℝ α (t • v) - inner ℝ b (t • v) ≤ c := by linarith
  rw [← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq] at hdiff
  have hmul : t * ‖v‖ ^ 2 = |c| + 1 := div_mul_cancel₀ (|c| + 1) hv_pos.ne'
  have habs : c ≤ |c| := le_abs_self c
  linarith

/-- In positive dimension ($n \ne 0$), the dominating-hyperplane fiber of the linear functional
$f(x, y) = \langle \alpha, y \rangle$ on $Y = \mathbb{R}^n$ is meager in
$\mathbb{R}^n \times \mathbb{R}$ for every $x \in X$. -/
theorem isMeagre_dominatingHyperplanes_inner_univ {X : Type*} {n : ℕ} (hn : n ≠ 0)
    (α : EuclideanSpace ℝ (Fin n)) (x : X) :
    IsMeagre (dominatingHyperplanes (X := X) Set.univ
      (fun p : X × (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ↦ inner ℝ α p.2.1) x) := by
  rw [dominatingHyperplanes_inner_univ]
  refine IsNowhereDense.isMeagre ?_
  rw [(isClosed_singleton.prod isClosed_Ici).isNowhereDense_iff, interior_prod_eq]
  suffices hint : interior ({α} : Set (EuclideanSpace ℝ (Fin n))) = ∅ by
    rw [hint, Set.empty_prod]
  refine Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_
  have hb_eq : b = α := interior_subset hb
  subst hb_eq
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hmem : b + (ε / 2) • e ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
      abs_of_pos (half_pos hε_pos)]
    linarith
  have heq : b + (ε / 2) • e = b := hball hmem
  have hzero : (ε / 2) • e = 0 := by
    simpa using congr_arg (fun z ↦ -b + z) heq
  have hnorm_zero : ‖(ε / 2) • e‖ = 0 := by rw [hzero, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one, abs_of_pos (half_pos hε_pos)] at hnorm_zero
  linarith

end DominatingHyperplanes

section CoordinateHelpers

/-- Projection of $y \in \mathbb{R}^{n + 1}$ onto its first $n$ coordinates in $\mathbb{R}^n$. -/
private noncomputable def headVec {n : ℕ}
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ y.ofLp i.castSucc)

/-- Last coordinate $y_{n + 1} \in \mathbb{R}$ of $y \in \mathbb{R}^{n + 1}$. -/
private def lastCoord {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  y.ofLp (Fin.last n)

/-- Embedding $(w, t) \in \mathbb{R}^n \times \mathbb{R}$ into $\mathbb{R}^{n + 1}$ by appending
$t$ as the last coordinate. -/
private noncomputable def snocVec {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc w.ofLp t)

private lemma continuous_headVec {n : ℕ} :
    Continuous (headVec (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i.castSucc)

private lemma continuous_lastCoord {n : ℕ} :
    Continuous (lastCoord (n := n)) :=
  PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)

private lemma continuous_snocVec {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ snocVec p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp <|
    continuous_pi fun i ↦
      i.lastCases
        (continuous_snd.congr fun p ↦ by simp [Fin.snoc_last])
        (fun j ↦ ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_fst).congr
          fun p ↦ by simp [Fin.snoc_castSucc])

private lemma headVec_snocVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    headVec (snocVec w t) = w := by
  ext i
  simp [headVec, snocVec]

private lemma lastCoord_snocVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lastCoord (snocVec w t) = t := by
  simp [lastCoord, snocVec]

private lemma snocVec_headVec_lastCoord {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    snocVec (headVec y) (lastCoord y) = y := by
  ext i
  refine i.lastCases ?_ fun j ↦ ?_
  · simp [snocVec, lastCoord]
  · simp [snocVec, headVec]

private lemma lastCoord_smul {n : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    lastCoord (r • y) = r * lastCoord y :=
  rfl

private lemma lastCoord_sub {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    lastCoord (y₁ - y₂) = lastCoord y₁ - lastCoord y₂ :=
  rfl

private lemma inner_eq_headVec_add_lastCoord {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ u v = inner ℝ (headVec u) (headVec v) + lastCoord u * lastCoord v := by
  have h1 : (∑ i : Fin n, inner ℝ (u.ofLp i.castSucc) (v.ofLp i.castSucc)) =
      inner ℝ (headVec u) (headVec v) := by
    rw [PiLp.inner_apply]
    rfl
  have h2 : inner ℝ (u.ofLp (Fin.last n)) (v.ofLp (Fin.last n)) =
      lastCoord u * lastCoord v := by
    simp [lastCoord, mul_comm]
  rw [PiLp.inner_apply u v, Fin.sum_univ_castSucc, h1, h2]

/-- Zero-last-coordinate combination $(y_{n + 1} - y'_{n + 1})^{-1} (y_{n + 1} y' - y'_{n + 1} y)$
for $y, y' \in \mathbb{R}^{n + 1}$. -/
private noncomputable def combVec {n : ℕ}
    (y y' : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (lastCoord y - lastCoord y')⁻¹ • (lastCoord y • y' - lastCoord y' • y)

private lemma measurable_combVec {n : ℕ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      combVec z.1 z.2) := by
  have hy : Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦ lastCoord z.1) :=
    continuous_lastCoord.measurable.comp measurable_fst
  have hy' : Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦ lastCoord z.2) :=
    continuous_lastCoord.measurable.comp measurable_snd
  exact (hy.sub hy').inv.smul ((hy.smul measurable_snd).sub (hy'.smul measurable_fst))

private lemma lastCoord_combVec {n : ℕ} (y y' : EuclideanSpace ℝ (Fin (n + 1))) :
    lastCoord (combVec y y') = 0 := by
  simp only [combVec, lastCoord_smul, lastCoord_sub]
  ring

private lemma combVec_eq_snocVec_headVec {n : ℕ} (y y' : EuclideanSpace ℝ (Fin (n + 1))) :
    combVec y y' = snocVec (headVec (combVec y y')) 0 := by
  simpa [lastCoord_combVec] using (snocVec_headVec_lastCoord (combVec y y')).symm

private lemma comb_affine_eq {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) (c₀ : ℝ)
    {y y' : EuclideanSpace ℝ (Fin (n + 1))} (hne : lastCoord y - lastCoord y' ≠ 0) :
    (lastCoord y * (inner ℝ v y' + c₀) - lastCoord y' * (inner ℝ v y + c₀)) /
        (lastCoord y - lastCoord y') =
      inner ℝ v (combVec y y') + c₀ := by
  have hinner : inner ℝ v (combVec y y') =
      (lastCoord y * inner ℝ v y' - lastCoord y' * inner ℝ v y) /
        (lastCoord y - lastCoord y') := by
    rw [combVec, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
      div_eq_inv_mul]
  rw [hinner]
  field_simp [hne]
  ring

private lemma neg_norm_sq_le_inner_add_norm_sq_div_four {n : ℕ}
    (v y : EuclideanSpace ℝ (Fin n)) :
    -‖y‖ ^ 2 ≤ inner ℝ v y + ‖v‖ ^ 2 / 4 := by
  have h0 : 0 ≤ ‖y + (1 / 2 : ℝ) • v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h0
  linarith

end CoordinateHelpers

section HyperplaneSelection

/-- First half of the inductive step $n \to n + 1$: eliminates the last coordinate by taking the
supremum of convex combinations across $\{y_{n + 1} > 0\}$ and $\{y'_{n + 1} < 0\}$ and returning
an upper semi-analytic majorant $F : X \times \mathbb{R}^n \to \mathbb{R}$ on
$\{y_{n + 1} = 0\}$. -/
private lemma exists_upperSemianalytic_zeroHyperplane_majorant
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {f : X × EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : UpperSemianalytic f)
    {b : X → EuclideanSpace ℝ (Fin (n + 1))} {c : X → ℝ}
    (hbc : ∀ (x : X) (y : EuclideanSpace ℝ (Fin (n + 1))), f (x, y) ≤ inner ℝ (b x) y + c x) :
    ∃ F : X × EuclideanSpace ℝ (Fin n) → ℝ,
      UpperSemianalytic F ∧
      (∀ (x : X) (w : EuclideanSpace ℝ (Fin n)), F (x, w) ≤ inner ℝ (headVec (b x)) w + c x) ∧
      (∀ (x : X) (w : EuclideanSpace ℝ (Fin n)), f (x, snocVec w 0) ≤ F (x, w)) ∧
      ∀ (x : X) {y y' : EuclideanSpace ℝ (Fin (n + 1))},
        0 < lastCoord y → lastCoord y' < 0 →
        (lastCoord y * f (x, y') - lastCoord y' * f (x, y)) / (lastCoord y - lastCoord y') ≤
          F (x, headVec (combVec y y')) := by
  classical
  let P := X × EuclideanSpace ℝ (Fin n)
  let Z := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))
  have h_y1_meas : Measurable (fun q : P × Z ↦ lastCoord q.2.1) :=
    continuous_lastCoord.measurable.comp (measurable_fst.comp measurable_snd)
  have h_y2_meas : Measurable (fun q : P × Z ↦ lastCoord q.2.2) :=
    continuous_lastCoord.measurable.comp (measurable_snd.comp measurable_snd)
  let S_sign : Set (P × Z) := {q : P × Z | 0 < lastCoord q.2.1 ∧ lastCoord q.2.2 < 0}
  have hS_sign_meas : MeasurableSet S_sign :=
    (h_y1_meas measurableSet_Ioi).inter (h_y2_meas measurableSet_Iio)
  let Γ : Set (P × Z) := {q : P × Z | q ∈ S_sign ∧ combVec q.2.1 q.2.2 = snocVec q.1.2 0}
  have hΓ_meas : MeasurableSet Γ :=
    hS_sign_meas.inter <|
      measurableSet_eq_fun (measurable_combVec.comp measurable_snd)
        (continuous_snocVec.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_const))
  let α₁ : P × Z → ℝ := fun q ↦
    if q ∈ S_sign then lastCoord q.2.1 / (lastCoord q.2.1 - lastCoord q.2.2) else 1
  let α₂ : P × Z → ℝ := fun q ↦
    if q ∈ S_sign then (-lastCoord q.2.2) / (lastCoord q.2.1 - lastCoord q.2.2) else 1
  have hα₁_meas : Measurable α₁ :=
    Measurable.ite hS_sign_meas (h_y1_meas.div (h_y1_meas.sub h_y2_meas)) measurable_const
  have hα₂_meas : Measurable α₂ :=
    Measurable.ite hS_sign_meas (h_y2_meas.neg.div (h_y1_meas.sub h_y2_meas)) measurable_const
  have hα₁_pos : ∀ q : P × Z, 0 < α₁ q := fun q ↦ by
    dsimp only [α₁]; split_ifs with hq
    exacts [div_pos hq.1 (by linarith [hq.1, hq.2]), zero_lt_one]
  have hα₂_pos : ∀ q : P × Z, 0 < α₂ q := fun q ↦ by
    dsimp only [α₂]; split_ifs with hq
    exacts [div_pos (neg_pos.mpr hq.2) (by linarith [hq.1, hq.2]), zero_lt_one]
  have hf_y2 : UpperSemianalytic (fun q : P × Z ↦ f (q.1.1, q.2.2)) :=
    hf.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hf_y1 : UpperSemianalytic (fun q : P × Z ↦ f (q.1.1, q.2.1)) :=
    hf.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  let u_raw : P × Z → ℝ := fun q ↦ α₁ q * f (q.1.1, q.2.2) + α₂ q * f (q.1.1, q.2.1)
  have hu_raw : UpperSemianalytic u_raw :=
    (hf_y2.mul_pos_of_measurable hα₁_meas hα₁_pos).add
      (hf_y1.mul_pos_of_measurable hα₂_meas hα₂_pos)
  let g : P × Z → EReal := fun q ↦
    if q ∈ Γ then
      (((lastCoord q.2.1 * f (q.1.1, q.2.2) - lastCoord q.2.2 * f (q.1.1, q.2.1)) /
        (lastCoord q.2.1 - lastCoord q.2.2) : ℝ) : EReal)
    else ⊥
  have hg_eq : g = fun q ↦ if q ∈ Γ then (u_raw q : EReal) else ⊥ := by
    ext q; by_cases hq : q ∈ Γ
    · simp only [g, hq, ↓reduceIte, u_raw, α₁, α₂, hq.1, EReal.coe_eq_coe_iff]; ring
    · simp [g, hq]
  have hg : UpperSemianalytic g := hg_eq ▸ hu_raw.ite_coe_bot_of_measurableSet hΓ_meas
  let h : P → EReal := fun p ↦ ⨆ z : Z, g (p, z)
  have hh_le : ∀ (x : X) (w : EuclideanSpace ℝ (Fin n)),
      h (x, w) ≤ ((inner ℝ (headVec (b x)) w + c x : ℝ) : EReal) := fun x w ↦ by
    refine iSup_le fun ⟨y, y'⟩ ↦ ?_
    by_cases hq : ((x, w), (y, y')) ∈ Γ
    · simp only [g, hq, ↓reduceIte]
      obtain ⟨⟨hy_pos, hy'_neg⟩, hcomb⟩ := hq
      have hdiff_pos : 0 < lastCoord y - lastCoord y' := by linarith
      have h1 := mul_le_mul_of_nonneg_left (hbc x y') hy_pos.le
      have h2 := mul_le_mul_of_nonneg_left (hbc x y) (neg_pos.mpr hy'_neg).le
      have hdiv_le := div_le_div_of_nonneg_right (by linarith :
        lastCoord y * f (x, y') - lastCoord y' * f (x, y) ≤
          lastCoord y * (inner ℝ (b x) y' + c x) - lastCoord y' * (inner ℝ (b x) y + c x))
        hdiff_pos.le
      rw [comb_affine_eq (b x) (c x) hdiff_pos.ne', hcomb, inner_eq_headVec_add_lastCoord,
        headVec_snocVec, lastCoord_snocVec, mul_zero, add_zero] at hdiv_le
      exact EReal.coe_le_coe_iff.mpr hdiv_le
    · simp [g, hq]
  let f₀ : P → ℝ := fun p ↦ f (p.1, snocVec p.2 0)
  have hf₀ : UpperSemianalytic f₀ :=
    hf.comp_measurable (measurable_fst.prodMk
      (continuous_snocVec.measurable.comp (measurable_snd.prodMk measurable_const)))
  let F_ereal : P → EReal := fun p ↦ max (h p) (f₀ p : EReal)
  have hF_ereal : UpperSemianalytic F_ereal :=
    hg.iSup_prod_ereal.max (upperSemianalytic_coe_real_iff.mpr hf₀)
  have hF_bot : ∀ p : P, F_ereal p ≠ ⊥ := fun p ↦
    ((EReal.bot_lt_coe (f₀ p)).trans_le (le_max_right _ _)).ne'
  have hF_le : ∀ p : P,
      F_ereal p ≤ ((inner ℝ (headVec (b p.1)) p.2 + c p.1 : ℝ) : EReal) := fun ⟨x, w⟩ ↦ by
    refine max_le (hh_le x w) (EReal.coe_le_coe_iff.mpr ?_)
    simpa [f₀, inner_eq_headVec_add_lastCoord, headVec_snocVec, lastCoord_snocVec] using
      hbc x (snocVec w 0)
  have hF_top : ∀ p : P, F_ereal p ≠ ⊤ := fun p ↦ ((hF_le p).trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨fun p ↦ (F_ereal p).toReal, hF_ereal.toReal hF_bot hF_top,
    fun x w ↦ ?_, fun x w ↦ ?_, fun x {y y'} hy_pos hy'_neg ↦ ?_⟩
  · have hle := EReal.toReal_le_toReal (hF_le (x, w)) (hF_bot (x, w)) (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at hle
  · simpa [f₀] using
      EReal.toReal_le_toReal (le_max_right _ _) (EReal.coe_ne_bot _) (hF_top (x, w))
  · let w : EuclideanSpace ℝ (Fin n) := headVec (combVec y y')
    have hqΓ : ((x, w), (y, y')) ∈ Γ := ⟨⟨hy_pos, hy'_neg⟩, combVec_eq_snocVec_headVec y y'⟩
    have h1 : (((lastCoord y * f (x, y') - lastCoord y' * f (x, y)) /
        (lastCoord y - lastCoord y') : ℝ) : EReal) ≤ F_ereal (x, w) := by
      have hg_val : (((lastCoord y * f (x, y') - lastCoord y' * f (x, y)) /
          (lastCoord y - lastCoord y') : ℝ) : EReal) = g ((x, w), (y, y')) := by simp [g, hqΓ]
      exact hg_val ▸ (le_iSup (fun z : Z ↦ g ((x, w), z)) (y, y')).trans (le_max_left _ _)
    simpa using EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) (hF_top (x, w))

/-- Second half of the inductive step $n \to n + 1$: given Borel coefficients $(B_0, C)$ on the
zero hyperplane dominating convex combinations across $\{y_{n + 1} > 0\}$ and $\{y'_{n + 1} < 0\}$,
the analytic sandwich lemma selects a Borel last coordinate $B_{\mathrm{last}} : X \to
\mathbb{R}$. -/
private lemma exists_measurable_lastCoord_interpolator
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {f : X × EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : UpperSemianalytic f)
    {B₀ : X → EuclideanSpace ℝ (Fin n)} {C : X → ℝ}
    (hB₀_meas : Measurable B₀) (hC_meas : Measurable C)
    (hzero : ∀ (x : X) (w : EuclideanSpace ℝ (Fin n)),
      f (x, snocVec w 0) ≤ inner ℝ (B₀ x) w + C x)
    (hcomb : ∀ (x : X) {y y' : EuclideanSpace ℝ (Fin (n + 1))},
      0 < lastCoord y → lastCoord y' < 0 →
      (lastCoord y * f (x, y') - lastCoord y' * f (x, y)) / (lastCoord y - lastCoord y') ≤
        inner ℝ (B₀ x) (headVec (combVec y y')) + C x) :
    ∃ B_last : X → ℝ, Measurable B_last ∧
      ∀ (x : X) (y : EuclideanSpace ℝ (Fin (n + 1))),
        f (x, y) ≤ inner ℝ (snocVec (B₀ x) (B_last x)) y + C x := by
  classical
  let H_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | 0 < lastCoord y}
  let H_neg : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y' | lastCoord y' < 0}
  have hH_pos_meas : MeasurableSet H_pos :=
    (isOpen_lt continuous_const continuous_lastCoord).measurableSet
  have hH_neg_meas : MeasurableSet H_neg :=
    (isOpen_lt continuous_lastCoord continuous_const).measurableSet
  let num : X × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun p ↦ f p - (inner ℝ (B₀ p.1) (headVec p.2) + C p.1)
  have h_aff_meas : Measurable (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) ↦
      inner ℝ (B₀ p.1) (headVec p.2) + C p.1) :=
    (continuous_inner.measurable.comp
      ((hB₀_meas.comp measurable_fst).prodMk
        (continuous_headVec.measurable.comp measurable_snd))).add
      (hC_meas.comp measurable_fst)
  have hnum_usa : UpperSemianalytic num := hf.sub h_aff_meas.lowerSemianalytic
  have hlast_snd_meas :
      Measurable (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) ↦ lastCoord p.2) :=
    continuous_lastCoord.measurable.comp measurable_snd
  let d_pos : X × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun p ↦ if 0 < lastCoord p.2 then lastCoord p.2 else 1
  have hd_pos_meas : Measurable d_pos :=
    Measurable.ite (hlast_snd_meas measurableSet_Ioi) hlast_snd_meas measurable_const
  have hd_pos_pos : ∀ p, 0 < d_pos p := fun p ↦ by
    dsimp only [d_pos]; split_ifs with hp; exacts [hp, zero_lt_one]
  let d_neg : X × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun p ↦ if lastCoord p.2 < 0 then lastCoord p.2 else -1
  have hd_neg_meas : Measurable d_neg :=
    Measurable.ite (hlast_snd_meas measurableSet_Iio) hlast_snd_meas measurable_const
  have hd_neg_neg : ∀ p, d_neg p < 0 := fun p ↦ by
    dsimp only [d_neg]; split_ifs with hp; exacts [hp, neg_one_lt_zero]
  let U_ereal : X → EReal := fun x ↦ ⨆ y ∈ H_pos, ((num (x, y) / lastCoord y : ℝ) : EReal)
  let L_ereal : X → EReal := fun x ↦ ⨅ y' ∈ H_neg, ((num (x, y') / lastCoord y' : ℝ) : EReal)
  have hU_eq : U_ereal = fun x ↦ ⨆ y ∈ H_pos, ((num (x, y) / d_pos (x, y) : ℝ) : EReal) := by
    ext x; refine iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
    have hy' : 0 < lastCoord y := hy; simp [d_pos, hy']
  have hL_eq : L_ereal = fun x ↦ ⨅ y' ∈ H_neg, ((num (x, y') / d_neg (x, y') : ℝ) : EReal) := by
    ext x; refine iInf_congr fun y' ↦ iInf_congr fun hy' ↦ ?_
    have hy'' : lastCoord y' < 0 := hy'; simp [d_neg, hy'']
  have hU_usa : UpperSemianalytic U_ereal := hU_eq ▸
    (upperSemianalytic_coe_real_iff.mpr
      (hnum_usa.div_pos_of_measurable hd_pos_meas hd_pos_pos)).biSup_ereal
      hH_pos_meas.isBorelAnalytic
  have hL_lsa : LowerSemianalytic L_ereal := hL_eq ▸
    (lowerSemianalytic_coe_real_iff.mpr
      (hnum_usa.div_neg_of_measurable hd_neg_meas hd_neg_neg)).biInf_ereal
      hH_neg_meas.isBorelAnalytic
  have hUL_ereal : ∀ x : X, U_ereal x ≤ L_ereal x := fun x ↦
    iSup₂_le fun y hy ↦ le_iInf₂ fun y' hy' ↦ EReal.coe_le_coe_iff.mpr <| by
      have hy_pos : 0 < lastCoord y := hy
      have hy'_neg : lastCoord y' < 0 := hy'
      have hdiff_pos : 0 < lastCoord y - lastCoord y' := by linarith
      have hw_aff : inner ℝ (B₀ x) (headVec (combVec y y')) + C x =
          (lastCoord y * (inner ℝ (B₀ x) (headVec y') + C x) -
            lastCoord y' * (inner ℝ (B₀ x) (headVec y) + C x)) /
            (lastCoord y - lastCoord y') := by
        have hsnoc := comb_affine_eq (snocVec (B₀ x) 0) (C x) hdiff_pos.ne'
        simp only [inner_eq_headVec_add_lastCoord, headVec_snocVec, lastCoord_snocVec,
          zero_mul, add_zero] at hsnoc
        exact hsnoc.symm
      have hmul_le := (div_le_div_iff_of_pos_right hdiff_pos).mp
        ((hcomb x hy_pos hy'_neg).trans_eq hw_aff)
      rw [← neg_div_neg_eq (num (x, y')) (lastCoord y')]
      exact (div_le_div_iff₀ hy_pos (neg_pos.mpr hy'_neg)).mpr (by dsimp only [num]; linarith)
  have hy_pos0 : snocVec (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ H_pos := by
    simp [H_pos, lastCoord_snocVec]
  have hy_neg0 : snocVec (0 : EuclideanSpace ℝ (Fin n)) (-1) ∈ H_neg := by
    simp [H_neg, lastCoord_snocVec]
  have hU_bot : ∀ x : X, U_ereal x ≠ ⊥ := fun x ↦
    ((EReal.bot_lt_coe _).trans_le (le_iSup₂_of_le (snocVec 0 1) hy_pos0 le_rfl)).ne'
  have hL_top : ∀ x : X, L_ereal x ≠ ⊤ := fun x ↦
    ((iInf₂_le (snocVec 0 (-1)) hy_neg0).trans_lt (EReal.coe_lt_top _)).ne
  have hU_top : ∀ x : X, U_ereal x ≠ ⊤ := fun x ↦
    ((hUL_ereal x).trans_lt (lt_top_iff_ne_top.mpr (hL_top x))).ne
  have hL_bot : ∀ x : X, L_ereal x ≠ ⊥ := fun x ↦
    ((bot_lt_iff_ne_bot.mpr (hU_bot x)).trans_le (hUL_ereal x)).ne'
  obtain ⟨B_last, hB_last_meas, hU_le_B, hB_le_L⟩ :=
    exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic
      (hU_usa.toReal hU_bot hU_top) (hL_lsa.toReal hL_bot hL_top)
      fun x ↦ EReal.toReal_le_toReal (hUL_ereal x) (hU_bot x) (hL_top x)
  refine ⟨B_last, hB_last_meas, fun x y ↦ ?_⟩
  rw [inner_eq_headVec_add_lastCoord, headVec_snocVec, lastCoord_snocVec]
  rcases lt_trichotomy (lastCoord y) 0 with hy_neg | hy_zero | hy_pos
  · have hBL : (B_last x : EReal) ≤ L_ereal x :=
      EReal.coe_toReal (hL_top x) (hL_bot x) ▸ EReal.coe_le_coe_iff.mpr (hB_le_L x)
    have hle_quot : B_last x ≤ num (x, y) / lastCoord y :=
      EReal.coe_le_coe_iff.mp (hBL.trans (iInf₂_le y hy_neg))
    rw [← neg_div_neg_eq (num (x, y)) (lastCoord y),
      le_div_iff₀ (neg_pos.mpr hy_neg)] at hle_quot
    dsimp only [num] at hle_quot; linarith
  · have hy_eq : y = snocVec (headVec y) 0 := by
      simpa [hy_zero] using (snocVec_headVec_lastCoord y).symm
    rw [hy_zero, mul_zero, add_zero]
    conv_lhs => rw [hy_eq]
    exact hzero x (headVec y)
  · have hUB : U_ereal x ≤ (B_last x : EReal) :=
      EReal.coe_toReal (hU_top x) (hU_bot x) ▸ EReal.coe_le_coe_iff.mpr (hU_le_B x)
    have hle_quot : num (x, y) / lastCoord y ≤ B_last x :=
      EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le y hy_pos le_rfl).trans hUB)
    rw [div_le_iff₀ hy_pos] at hle_quot
    dsimp only [num] at hle_quot; linarith

/-- **Whole-space hyperplane selection**: if $X$ is a standard Borel space and
$f : X \times \mathbb{R}^n \to \mathbb{R}$ is upper semi-analytic and pointwise dominated by an
affine functional $(x, y) \mapsto \langle b(x), y \rangle + c(x)$, then there exist Borel
measurable maps $B : X \to \mathbb{R}^n$ and $C : X \to \mathbb{R}$ such that
$f(x, y) \le \langle B(x), y \rangle + C(x)$ for every $x \in X$ and $y \in \mathbb{R}^n$. -/
theorem exists_measurable_affine_dom_univ_of_upperSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {f : X × EuclideanSpace ℝ (Fin n) → ℝ} (hf : UpperSemianalytic f)
    (hdom : ∃ (b : X → EuclideanSpace ℝ (Fin n)) (c : X → ℝ),
      ∀ (x : X) (y : EuclideanSpace ℝ (Fin n)), f (x, y) ≤ inner ℝ (b x) y + c x) :
    ∃ (B : X → EuclideanSpace ℝ (Fin n)) (C : X → ℝ),
      Measurable B ∧ Measurable C ∧
        ∀ (x : X) (y : EuclideanSpace ℝ (Fin n)), f (x, y) ≤ inner ℝ (B x) y + C x := by
  induction n with
  | zero =>
    have hu : UpperSemianalytic (fun x : X ↦ f (x, 0)) :=
      hf.comp_measurable (measurable_id.prodMk measurable_const)
    obtain ⟨C, hC_meas, hC_ge⟩ := exists_measurable_ge_of_upperSemianalytic hu
    refine ⟨fun _ ↦ 0, C, measurable_const, hC_meas, fun x y ↦ ?_⟩
    rw [Subsingleton.elim y 0, inner_zero_left, zero_add]
    exact hC_ge x
  | succ n ih =>
    obtain ⟨b, c, hbc⟩ := hdom
    obtain ⟨F, hF_usa, hF_dom, hF_zero, hF_comb⟩ :=
      exists_upperSemianalytic_zeroHyperplane_majorant hf hbc
    obtain ⟨B₀, C, hB₀_meas, hC_meas, hFB₀C⟩ :=
      ih hF_usa ⟨fun x ↦ headVec (b x), c, hF_dom⟩
    obtain ⟨B_last, hB_last_meas, hB_dom⟩ :=
      exists_measurable_lastCoord_interpolator hf hB₀_meas hC_meas
        (fun x w ↦ (hF_zero x w).trans (hFB₀C x w))
        (fun x {_ _} hy hy' ↦ (hF_comb x hy hy').trans (hFB₀C x _))
    exact ⟨fun x ↦ snocVec (B₀ x) (B_last x), C,
      continuous_snocVec.measurable.comp (hB₀_meas.prodMk hB_last_meas), hC_meas, hB_dom⟩

/-- **Hyperplane selection**: if $X$ is a standard Borel space, $Y \subseteq \mathbb{R}^n$ is Borel
measurable, and $f : X \times Y \to \mathbb{R}$ is upper semi-analytic and pointwise dominated by
an affine functional $(x, y) \mapsto \langle b(x), y \rangle + c(x)$, then there exist Borel
measurable maps $B : X \to \mathbb{R}^n$ and $C : X \to \mathbb{R}$ such that
$f(x, y) \le \langle B(x), y \rangle + C(x)$ for every $x \in X$ and $y \in Y$. -/
theorem exists_measurable_affine_dom_of_upperSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : MeasurableSet Y)
    {f : X × Y → ℝ} (hf : UpperSemianalytic f)
    (hdom : ∃ (b : X → EuclideanSpace ℝ (Fin n)) (c : X → ℝ),
      ∀ (x : X) (y : Y), f (x, y) ≤ inner ℝ (b x) y.1 + c x) :
    ∃ (B : X → EuclideanSpace ℝ (Fin n)) (C : X → ℝ),
      Measurable B ∧ Measurable C ∧
        ∀ (x : X) (y : Y), f (x, y) ≤ inner ℝ (B x) y.1 + C x := by
  obtain ⟨b, c, hbc⟩ := hdom
  classical
  let f_ext : X × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ if hy : p.2 ∈ Y then f (p.1, ⟨p.2, hy⟩) else -‖p.2‖ ^ 2
  have hq_usa : UpperSemianalytic (fun p : X × EuclideanSpace ℝ (Fin n) ↦ -‖p.2‖ ^ 2) :=
    (((continuous_norm.pow 2).neg : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2)
      |>.measurable.comp measurable_snd).upperSemianalytic
  have hf_ext : UpperSemianalytic f_ext :=
    hf.dite_real_of_measurableSet hY hq_usa
  have hf_ext_dom : ∀ (x : X) (y : EuclideanSpace ℝ (Fin n)),
      f_ext (x, y) ≤ inner ℝ (b x) y + max (c x) (‖b x‖ ^ 2 / 4) := fun x y ↦ by
    dsimp only [f_ext]
    split_ifs with hy
    · have h1 := hbc x ⟨y, hy⟩
      have h2 : c x ≤ max (c x) (‖b x‖ ^ 2 / 4) := le_max_left _ _
      linarith
    · have h1 := neg_norm_sq_le_inner_add_norm_sq_div_four (b x) y
      have h2 : ‖b x‖ ^ 2 / 4 ≤ max (c x) (‖b x‖ ^ 2 / 4) := le_max_right _ _
      linarith
  obtain ⟨B, C, hB_meas, hC_meas, hBC⟩ :=
    exists_measurable_affine_dom_univ_of_upperSemianalytic hf_ext
      ⟨b, fun x ↦ max (c x) (‖b x‖ ^ 2 / 4), hf_ext_dom⟩
  refine ⟨B, C, hB_meas, hC_meas, fun x y ↦ ?_⟩
  simpa [f_ext, y.2] using hBC x y.1

/-- Equivalence between the existence of an everywhere Borel measurable selector of
`Papers.arxiv_2603_19973.dominatingHyperplanes` and the existence of Borel measurable affine
coefficient maps $(B, C)$ dominating $f$ on $X \times Y$. -/
theorem exists_everywhereMeasurableSelection_dominatingHyperplanes_iff
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {f : X × Y → ℝ} :
    (∃ s : X → EuclideanSpace ℝ (Fin n) × ℝ,
        IsEverywhereMeasurableSelection (dominatingHyperplanes Y f) s) ↔
      ∃ (B : X → EuclideanSpace ℝ (Fin n)) (C : X → ℝ),
        Measurable B ∧ Measurable C ∧
          ∀ (x : X) (y : Y), f (x, y) ≤ inner ℝ (B x) y.1 + C x := by
  refine ⟨fun ⟨s, hs_meas, hs_mem⟩ ↦
    ⟨fun x ↦ (s x).1, fun x ↦ (s x).2, hs_meas.fst, hs_meas.snd, fun x y ↦ hs_mem x y⟩,
    fun ⟨B, C, hB, hC, hBC⟩ ↦ ⟨fun x ↦ (B x, C x), hB.prodMk hC, fun x y ↦ hBC x y⟩⟩

/-- **Dominating-hyperplane Borel selector**: if $X$ is a standard Borel space,
$Y \subseteq \mathbb{R}^n$ is Borel measurable, $f : X \times Y \to \mathbb{R}$ is upper
semi-analytic, and `dominatingHyperplanes Y f x` is nonempty for every $x \in X$, then
`dominatingHyperplanes Y f` admits an everywhere Borel measurable selector. -/
theorem exists_everywhereMeasurableSelection_dominatingHyperplanes
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : MeasurableSet Y)
    {f : X × Y → ℝ} (hf : UpperSemianalytic f)
    (hne : ∀ x : X, (dominatingHyperplanes Y f x).Nonempty) :
    ∃ s : X → EuclideanSpace ℝ (Fin n) × ℝ,
      IsEverywhereMeasurableSelection (dominatingHyperplanes Y f) s :=
  exists_everywhereMeasurableSelection_dominatingHyperplanes_iff.mpr <|
    exists_measurable_affine_dom_of_upperSemianalytic hY hf
      (nonempty_dominatingHyperplanes_iff_exists_affine_dom.mp hne)

/-- **Extended hyperplane selection on subdomains**: if $X$ is a standard Borel space,
$Y \subseteq \mathbb{R}^n$ is any subset, and $f : X \times Y \to \mathbb{R}$ is extended upper
semi-analytic (`MeasureTheory.UpperSemianalyticSubdomain`) and pointwise dominated by an affine
functional $(x, y) \mapsto \langle b(x), y \rangle + c(x)$, then there exist Borel measurable maps
$B : X \to \mathbb{R}^n$ and $C : X \to \mathbb{R}$ such that
$f(x, y) \le \langle B(x), y \rangle + C(x)$ for every $x \in X$ and $y \in Y$.
(When $X$ is nonempty, `MeasureTheory.UpperSemianalyticSubdomain.analyticSet` already implies that
$Y$ is analytic in $\mathbb{R}^n$, so no separate analyticity assumption on $Y$ is required.) -/
theorem exists_measurable_affine_dom_of_upperSemianalyticSubdomain
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : X × Y → ℝ} (hf : UpperSemianalyticSubdomain Y f)
    (hdom : ∃ (b : X → EuclideanSpace ℝ (Fin n)) (c : X → ℝ),
      ∀ (x : X) (y : Y), f (x, y) ≤ inner ℝ (b x) y.1 + c x) :
    ∃ (B : X → EuclideanSpace ℝ (Fin n)) (C : X → ℝ),
      Measurable B ∧ Measurable C ∧
        ∀ (x : X) (y : Y), f (x, y) ≤ inner ℝ (B x) y.1 + C x := by
  obtain ⟨b, c, hbc⟩ := hdom
  classical
  let g : X × EuclideanSpace ℝ (Fin n) → EReal :=
    fun p ↦ if hy : p.2 ∈ Y then (f (p.1, ⟨p.2, hy⟩) : EReal) else ⊥
  have hg : UpperSemianalytic g := hf.dite_bot
  let q : X × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ -‖p.2‖ ^ 2
  have hq_usa : UpperSemianalytic q :=
    (((continuous_norm.pow 2).neg : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2)
      |>.measurable.comp measurable_snd).upperSemianalytic
  let f_ereal : X × EuclideanSpace ℝ (Fin n) → EReal := fun p ↦ max (g p) (q p : EReal)
  have hf_ereal : UpperSemianalytic f_ereal :=
    hg.max (upperSemianalytic_coe_real_iff.mpr hq_usa)
  let c_tilde : X → ℝ := fun x ↦ max (c x) (‖b x‖ ^ 2 / 4)
  have hf_le : ∀ p : X × EuclideanSpace ℝ (Fin n),
      f_ereal p ≤ ((inner ℝ (b p.1) p.2 + c_tilde p.1 : ℝ) : EReal) := fun ⟨x, y⟩ ↦ by
    refine max_le ?_ (EReal.coe_le_coe_iff.mpr ?_)
    · dsimp only [g]
      split_ifs with hy
      · refine EReal.coe_le_coe_iff.mpr ?_
        have h1 := hbc x ⟨y, hy⟩
        have h2 : c x ≤ c_tilde x := le_max_left _ _
        linarith
      · exact bot_le
    · have h1 := neg_norm_sq_le_inner_add_norm_sq_div_four (b x) y
      have h2 : ‖b x‖ ^ 2 / 4 ≤ c_tilde x := le_max_right _ _
      linarith
  have hf_bot : ∀ p : X × EuclideanSpace ℝ (Fin n), f_ereal p ≠ ⊥ := fun p ↦
    ((EReal.bot_lt_coe (q p)).trans_le (le_max_right _ _)).ne'
  have hf_top : ∀ p : X × EuclideanSpace ℝ (Fin n), f_ereal p ≠ ⊤ := fun p ↦
    ((hf_le p).trans_lt (EReal.coe_lt_top _)).ne
  let f_tilde : X × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ (f_ereal p).toReal
  have hf_tilde : UpperSemianalytic f_tilde := hf_ereal.toReal hf_bot hf_top
  have hf_tilde_dom : ∀ (x : X) (y : EuclideanSpace ℝ (Fin n)),
      f_tilde (x, y) ≤ inner ℝ (b x) y + c_tilde x := fun x y ↦ by
    have hle := EReal.toReal_le_toReal (hf_le (x, y)) (hf_bot (x, y)) (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at hle
  obtain ⟨B, C, hB_meas, hC_meas, hBC⟩ :=
    exists_measurable_affine_dom_univ_of_upperSemianalytic hf_tilde ⟨b, c_tilde, hf_tilde_dom⟩
  refine ⟨B, C, hB_meas, hC_meas, fun x y ↦ ?_⟩
  have hle_tilde : f (x, y) ≤ f_tilde (x, y.1) := by
    have h1 : (f (x, y) : EReal) ≤ f_ereal (x, y.1) := by
      have hg_eq : (f (x, y) : EReal) = g (x, y.1) := by simp [g, y.2]
      rw [hg_eq]
      exact le_max_left _ _
    simpa [f_tilde] using EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) (hf_top (x, y.1))
  exact hle_tilde.trans (hBC x y.1)

/-- Extended Borel selector formulation of
`Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalyticSubdomain` for
`Papers.arxiv_2603_19973.dominatingHyperplanes`. -/
theorem exists_everywhereMeasurableSelection_dominatingHyperplanes_of_subdomain
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : X × Y → ℝ} (hf : UpperSemianalyticSubdomain Y f)
    (hne : ∀ x : X, (dominatingHyperplanes Y f x).Nonempty) :
    ∃ s : X → EuclideanSpace ℝ (Fin n) × ℝ,
      IsEverywhereMeasurableSelection (dominatingHyperplanes Y f) s :=
  exists_everywhereMeasurableSelection_dominatingHyperplanes_iff.mpr <|
    exists_measurable_affine_dom_of_upperSemianalyticSubdomain hf
      (nonempty_dominatingHyperplanes_iff_exists_affine_dom.mp hne)

end HyperplaneSelection

section ConcreteWitnesses

/-- Concrete two-dimensional non-vacuity witness on $\mathbb{R} \times \overline{B}(0, 1) \subseteq
\mathbb{R} \times \mathbb{R}^2$ for
`Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalytic` applied to the
parameter-dependent concave quadratic family $f(x, y) = -\lVert y \rVert^2 + x y_0 - x^2$. -/
theorem exists_measurable_affine_dom_paraboloid_closedBall :
    ∃ (B : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ),
      Measurable B ∧ Measurable C ∧
        ∀ (x : ℝ) (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
          -‖y.1‖ ^ 2 + x * y.1 0 - x ^ 2 ≤ inner ℝ (B x) y.1 + C x := by
  have hY : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hf_cont :
      Continuous (fun p : ℝ × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        -‖p.2.1‖ ^ 2 + p.1 * p.2.1 0 - p.1 ^ 2) := by
    have hy : Continuous (fun p : ℝ × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.2.1) := continuous_subtype_val.comp continuous_snd
    have hy0 : Continuous (fun p : ℝ × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.2.1 0) := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hy
    exact (((continuous_norm.comp hy).pow 2).neg.add (continuous_fst.mul hy0)).sub
      (continuous_fst.pow 2)
  refine exists_measurable_affine_dom_of_upperSemianalytic hY hf_cont.measurable.upperSemianalytic
    ⟨fun x ↦ WithLp.toLp 2 ![x, 0], fun _ ↦ 0, fun x y ↦ ?_⟩
  have hinner : inner ℝ (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) y.1 = x * y.1 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [hinner, add_zero]
  nlinarith [sq_nonneg ‖y.1‖, sq_nonneg x]

/-- Concrete two-dimensional non-vacuity witness for
`Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes` on
$\mathbb{R} \times \overline{B}(0, 1) \subseteq \mathbb{R} \times \mathbb{R}^2$. -/
theorem exists_everywhereMeasurableSelection_paraboloid_closedBall :
    ∃ s : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsEverywhereMeasurableSelection
        (dominatingHyperplanes (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (fun p : ℝ × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            -‖p.2.1‖ ^ 2 + p.1 * p.2.1 0 - p.1 ^ 2)) s :=
  exists_everywhereMeasurableSelection_dominatingHyperplanes_iff.mpr
    exists_measurable_affine_dom_paraboloid_closedBall

/-- Concrete two-dimensional non-vacuity witness on $\mathbb{R} \times B(0, 1) \subseteq
\mathbb{R} \times \mathbb{R}^2$ for
`Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalyticSubdomain` applied to
the parameter-dependent concave quadratic family $f(x, y) = -\lVert y \rVert^2 + x y_0 - x^2$. -/
theorem exists_measurable_affine_dom_paraboloid_ball :
    ∃ (B : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ),
      Measurable B ∧ Measurable C ∧
        ∀ (x : ℝ) (y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
          -‖y.1‖ ^ 2 + x * y.1 0 - x ^ 2 ≤ inner ℝ (B x) y.1 + C x := by
  have hY : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.isOpen_ball.measurableSet
  have hf_cont :
      Continuous (fun p : ℝ × Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        -‖p.2.1‖ ^ 2 + p.1 * p.2.1 0 - p.1 ^ 2) := by
    have hy : Continuous (fun p : ℝ × Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.2.1) := continuous_subtype_val.comp continuous_snd
    have hy0 : Continuous (fun p : ℝ × Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.2.1 0) := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hy
    exact (((continuous_norm.comp hy).pow 2).neg.add (continuous_fst.mul hy0)).sub
      (continuous_fst.pow 2)
  have hf_sub :
      UpperSemianalyticSubdomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun p : ℝ × Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          -‖p.2.1‖ ^ 2 + p.1 * p.2.1 0 - p.1 ^ 2) :=
    (upperSemianalyticSubdomain_iff_upperSemianalytic hY).mpr
      hf_cont.measurable.upperSemianalytic
  refine exists_measurable_affine_dom_of_upperSemianalyticSubdomain hf_sub
    ⟨fun x ↦ WithLp.toLp 2 ![x, 0], fun _ ↦ 0, fun x y ↦ ?_⟩
  have hinner : inner ℝ (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) y.1 = x * y.1 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [hinner, add_zero]
  nlinarith [sq_nonneg ‖y.1‖, sq_nonneg x]

end ConcreteWitnesses

end Papers.arxiv_2603_19973
