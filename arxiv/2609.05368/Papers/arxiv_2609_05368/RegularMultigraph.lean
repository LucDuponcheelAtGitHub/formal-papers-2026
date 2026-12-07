module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Finite Regular Multigraphs, Sparsest Cut, and Goemans–Linial SDP

This module develops the general spectral, cut-sparsity, and semidefinite relaxation framework for
finite regular multigraphs underlying `arXiv:2609.05368v1` under standard Lean axioms:

1. **Finite regular multigraphs and normalized spectral operators**: `RegularMultigraph`, real and
   complex normalized adjacency and Laplacian operators (`adjOp`, `lapOp`, `adjOpComplex`,
   `lapOpComplex`), walk connectivity (`IsConnected`), normalized quadratic variations
   (`edgeSqVariation`, `pairSqVariation`), second-smallest normalized Laplacian eigenvalue
   `lambda2` with Rayleigh characterization and attainment, complex orthogonal eigenbasis
   diagonalization criterion, and spectral connectivity characterization.
2. **Uniform sparsest cut**: nontrivial cuts (`IsNontrivialCut`), cut indicator, density, and cut
   metric (`cutInd`, `cutDensity`, `cutMetric`), edge-crossing and separation ratios
   (`metricNumerator`, `metricDenominator`, `cutNumerator`, `cutDenominator`, `cutSparsity`), and
   `sparsestCut` with attainment on nontrivial vertex sets.
3. **Goemans–Linial SDP relaxation and fundamental chain**: semimetrics (`IsSemimetric`), squared
   Euclidean metrics (`IsSquaredEuclidean`) with inner-product space and positive semidefinite
   Gram-matrix equivalences, Goemans–Linial feasibility (`IsGLFeasible`), cut-metric feasibility,
   relaxation values (`glSDP`, `metricRelaxation`), and `lambda2 ≤ glSDP ≤ sparsestCut`.

Cartesian box-power tensorization (`boxPower`, `lambda2_boxPower`, `sparsestCut_boxPower`) lives
in `Papers.arxiv_2609_05368.RegularMultigraphTensor`.

## Main declarations

- `Papers.arxiv_2609_05368.RegularMultigraph`,
  `Papers.arxiv_2609_05368.RegularMultigraph.adjOp`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lapOp`,
  `Papers.arxiv_2609_05368.RegularMultigraph.adjOpComplex`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lapOpComplex`,
  `Papers.arxiv_2609_05368.RegularMultigraph.IsConnected`,
  `Papers.arxiv_2609_05368.RegularMultigraph.edgeSqVariation`,
  `Papers.arxiv_2609_05368.pairSqVariation`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lambda2`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lambda2_eq_sInf_rayleigh`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lambda2_eq_sInf_of_complex_eigenbasis`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lambda2_pos_iff_isConnected`
- `Papers.arxiv_2609_05368.IsNontrivialCut`, `Papers.arxiv_2609_05368.cutInd`,
  `Papers.arxiv_2609_05368.cutDensity`, `Papers.arxiv_2609_05368.cutMetric`,
  `Papers.arxiv_2609_05368.RegularMultigraph.cutNumerator`,
  `Papers.arxiv_2609_05368.cutDenominator`,
  `Papers.arxiv_2609_05368.RegularMultigraph.cutSparsity`,
  `Papers.arxiv_2609_05368.RegularMultigraph.sparsestCut`
- `Papers.arxiv_2609_05368.IsSemimetric`, `Papers.arxiv_2609_05368.IsSquaredEuclidean`,
  `Papers.arxiv_2609_05368.isSquaredEuclidean_iff_innerProductSpace`,
  `Papers.arxiv_2609_05368.isSquaredEuclidean_iff_posSemidef_gram`,
  `Papers.arxiv_2609_05368.IsGLFeasible`, `Papers.arxiv_2609_05368.isGLFeasible_cutMetric`,
  `Papers.arxiv_2609_05368.RegularMultigraph.glSDP`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lambda2_le_glSDP`,
  `Papers.arxiv_2609_05368.RegularMultigraph.glSDP_le_sparsestCut`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 2.3 (Eq. (7)): `RegularMultigraph`, `adjOp`, `lapOp`,
  `adjOpComplex`, `lapOpComplex`, `lambda2`, `lambda2_eq_sInf_rayleigh`,
  `lambda2_eq_sInf_of_complex_eigenbasis`, `exists_ne_lambda2_eq_of_complex_eigenbasis`.
- Section 2.4 (Eqs. (8)–(11)): `IsNontrivialCut`,
  `cutInd`, `cutDensity`, `cutMetric`, `cutNumerator`, `cutDenominator`,
  `cutDenominator_eq_two_mul_cutDensity`, `cutSparsity`, `cutSparsity_eq_metric_ratio`,
  `sparsestCut`.
- Section 2.5 (Lemma 2.4, Eq. (12), Eq. (13), Eq. (14)): `IsSemimetric`, `IsSquaredEuclidean`,
  `isSquaredEuclidean_iff_innerProductSpace`, `isSquaredEuclidean_iff_posSemidef_gram`,
  `IsGLFeasible`, `isGLFeasible_cutMetric`, `glSDP`, `metricRelaxation`, `lambda2_le_glSDP`,
  `glSDP_le_sparsestCut`.

## Formalization Notes

None.
-/

public section

open Module (Basis)
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2609_05368

/-! ### 1. Finite Regular Multigraphs, Operators, and Spectral Gap -/

/-- A finite symmetric regular multigraph on a finite vertex set `V` of positive degree `degree`,
allowing parallel edges and self-loops. -/
@[ext]
structure RegularMultigraph (V : Type*) [Fintype V] where
  /-- Directed transition multiplicity between vertices `x` and `y` (including self-loops). -/
  edgeMult : V → V → ℕ
  /-- Regularity degree (total outgoing multiplicity at each vertex). -/
  degree : ℕ
  /-- Positivity of the regularity degree. -/
  degree_pos : 0 < degree
  /-- Symmetry of transition multiplicities. -/
  symm : ∀ x y, edgeMult x y = edgeMult y x
  /-- Constant row sum equal to `degree` at every vertex. -/
  sum_edgeMult : ∀ x, ∑ y : V, edgeMult x y = degree

/-- Pairwise squared variation $\frac{1}{|V|^2} \sum_{x, y \in V} (f(x) - f(y))^2$ of a real-valued
function `f` on a finite vertex set `V`. -/
@[expose] noncomputable def pairSqVariation {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ x : V, ∑ y : V, (f x - f y) ^ 2

/-- Definitional unfolding of `pairSqVariation`. -/
lemma pairSqVariation_def {V : Type*} [Fintype V] (f : V → ℝ) : pairSqVariation f =
    (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ x : V, ∑ y : V, (f x - f y) ^ 2 := by rfl

/-- The pairwise squared variation of any real-valued function is nonnegative. -/
theorem pairSqVariation_nonneg {V : Type*} [Fintype V] (f : V → ℝ) : 0 ≤ pairSqVariation f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The pairwise squared variation of `f` is strictly positive if and only if `f` is nonconstant. -/
theorem pairSqVariation_pos_iff {V : Type*} [Fintype V] {f : V → ℝ} :
    0 < pairSqVariation f ↔ ∃ x y : V, f x ≠ f y := by
  constructor
  · intro hpos; by_contra! hconst
    have hsub : ∀ x y : V, f x - f y = 0 := fun x y ↦ sub_eq_zero.mpr (hconst x y)
    linarith [show pairSqVariation f = 0 by simp [pairSqVariation_def, hsub]]
  · rintro ⟨x₀, y₀, hne⟩
    have : Nonempty V := ⟨x₀⟩
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [pairSqVariation_def]
    exact mul_pos (by positivity) (Finset.sum_pos'
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨y₀, Finset.mem_univ y₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩⟩)

lemma sum_pair_sq_eq {V : Type*} [Fintype V] (f : V → ℝ) :
    ∑ x : V, ∑ y : V, (f x - f y) ^ 2 =
      2 * (Fintype.card V : ℝ) * (∑ x : V, f x ^ 2) - 2 * (∑ x : V, f x) ^ 2 := by
  have h1 : ∀ x y : V, (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * (f x * f y) := fun _ _ ↦ by ring
  have h2 : ∑ x : V, ∑ y : V, 2 * (f x * f y) = 2 * (∑ x : V, f x) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h3 : ∑ x : V, ∑ y : V, f x ^ 2 = (Fintype.card V : ℝ) * ∑ x : V, f x ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h4 : ∑ x : V, ∑ y : V, f y ^ 2 = (Fintype.card V : ℝ) * ∑ y : V, f y ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, h3, h4]; ring

lemma pairSqVariation_eq_mean {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ) :
    let mean : ℝ := (∑ x : V, f x) / (Fintype.card V : ℝ)
    pairSqVariation f = (2 / (Fintype.card V : ℝ)) * ∑ x : V, (f x - mean) ^ 2 := by
  intro mean
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar : ∑ x : V, (f x - mean) ^ 2 =
      (∑ x : V, f x ^ 2) - (∑ x : V, f x) ^ 2 / (Fintype.card V : ℝ) := by
    have hexp : ∀ x : V, (f x - mean) ^ 2 = f x ^ 2 - 2 * mean * f x + mean ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]; field_simp; ring
  rw [pairSqVariation_def, sum_pair_sq_eq, hvar]; field_simp

namespace RegularMultigraph

section OperatorsAndSpectrum

variable {V : Type*} [Fintype V]

/-- Column-sum regularity: total incoming multiplicity at every vertex equals `H.degree`. -/
theorem sum_edgeMult_left (H : RegularMultigraph V) (y : V) :
    ∑ x : V, H.edgeMult x y = H.degree := by simp_rw [H.symm _ y]; exact H.sum_edgeMult y

private lemma sum_cast_edgeMult {R : Type*} [Semiring R] (H : RegularMultigraph V) (x : V) :
    ∑ y : V, (H.edgeMult x y : R) = (H.degree : R) := by rw [← Nat.cast_sum, H.sum_edgeMult]

private lemma sum_cast_edgeMult_left {R : Type*} [Semiring R] (H : RegularMultigraph V) (y : V) :
    ∑ x : V, (H.edgeMult x y : R) = (H.degree : R) := by rw [← Nat.cast_sum, H.sum_edgeMult_left]

/-- Normalized random-walk adjacency operator $(A_H f)(x) = \frac{1}{d} \sum_{y \in V} m(x,y) f(y)$
on real-valued vertex functions. -/
noncomputable def adjOp (H : RegularMultigraph V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := (1 / (H.degree : ℝ)) * ∑ y : V, (H.edgeMult x y : ℝ) * f y
  map_add' f g := by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ y : V, (H.edgeMult x y : ℝ) * (c * f y) =
        c * ∑ y : V, (H.edgeMult x y : ℝ) * f y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]; ring

/-- Definitional unfolding of `RegularMultigraph.adjOp`. -/
lemma adjOp_def (H : RegularMultigraph V) : (H.adjOp : (V → ℝ) → (V → ℝ)) =
    fun f x ↦ (1 / (H.degree : ℝ)) * ∑ y : V, (H.edgeMult x y : ℝ) * f y := by rfl

/-- Pointwise evaluation of `RegularMultigraph.adjOp`. -/
@[simp, grind =]
lemma adjOp_apply (H : RegularMultigraph V) (f : V → ℝ) (x : V) :
    H.adjOp f x = (1 / (H.degree : ℝ)) * ∑ y : V, (H.edgeMult x y : ℝ) * f y := by rfl

/-- Normalized Laplacian operator $L_H = I - A_H$ on real-valued vertex functions. -/
noncomputable def lapOp (H : RegularMultigraph V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.id - H.adjOp

/-- Definitional unfolding of `RegularMultigraph.lapOp`. -/
lemma lapOp_def (H : RegularMultigraph V) : H.lapOp = LinearMap.id - H.adjOp := by rfl

/-- Pointwise evaluation of `RegularMultigraph.lapOp`. -/
@[simp, grind =]
lemma lapOp_apply (H : RegularMultigraph V) (f : V → ℝ) (x : V) :
    H.lapOp f x = f x - H.adjOp f x := by rfl

/-- Normalized random-walk adjacency operator on complex-valued vertex functions. -/
noncomputable def adjOpComplex (H : RegularMultigraph V) : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f x := (1 / (H.degree : ℂ)) * ∑ y : V, (H.edgeMult x y : ℂ) * f y
  map_add' f g := by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ y : V, (H.edgeMult x y : ℂ) * (c * f y) =
        c * ∑ y : V, (H.edgeMult x y : ℂ) * f y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]; ring

/-- Definitional unfolding of `RegularMultigraph.adjOpComplex`. -/
lemma adjOpComplex_def (H : RegularMultigraph V) : (H.adjOpComplex : (V → ℂ) → (V → ℂ)) =
    fun f x ↦ (1 / (H.degree : ℂ)) * ∑ y : V, (H.edgeMult x y : ℂ) * f y := by rfl

/-- Pointwise evaluation of `RegularMultigraph.adjOpComplex`. -/
@[simp, grind =]
lemma adjOpComplex_apply (H : RegularMultigraph V) (f : V → ℂ) (x : V) :
    H.adjOpComplex f x = (1 / (H.degree : ℂ)) * ∑ y : V, (H.edgeMult x y : ℂ) * f y := by rfl

/-- Normalized Laplacian operator $L_H = I - A_H$ on complex-valued vertex functions. -/
noncomputable def lapOpComplex (H : RegularMultigraph V) : (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
  LinearMap.id - H.adjOpComplex

/-- Definitional unfolding of `RegularMultigraph.lapOpComplex`. -/
lemma lapOpComplex_def (H : RegularMultigraph V) : H.lapOpComplex = LinearMap.id - H.adjOpComplex :=
  by rfl

/-- Pointwise evaluation of `RegularMultigraph.lapOpComplex`. -/
@[simp, grind =]
lemma lapOpComplex_apply (H : RegularMultigraph V) (f : V → ℂ) (x : V) :
    H.lapOpComplex f x = f x - H.adjOpComplex f x := by rfl

private lemma lapOp_const (H : RegularMultigraph V) (c : ℝ) : H.lapOp (fun _ ↦ c) = 0 := by
  ext x; have hd : (H.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.degree_pos.ne'
  simp only [lapOp_apply, adjOp_apply, Pi.zero_apply, ← Finset.sum_mul, H.sum_cast_edgeMult]
  field_simp; ring

private lemma re_lapOpComplex (H : RegularMultigraph V) (f : V → ℂ) (x : V) :
    (H.lapOpComplex f x).re = H.lapOp (fun y ↦ (f y).re) x := by
  simp only [lapOpComplex_apply, adjOpComplex_apply, lapOp_apply, adjOp_apply, Complex.sub_re,
    one_div]; congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

private lemma im_lapOpComplex (H : RegularMultigraph V) (f : V → ℂ) (x : V) :
    (H.lapOpComplex f x).im = H.lapOp (fun y ↦ (f y).im) x := by
  simp only [lapOpComplex_apply, adjOpComplex_apply, lapOp_apply, adjOp_apply, Complex.sub_im,
    one_div]; congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]

/-- Walk connectivity of a regular multigraph `H`: every pair of vertices is connected by a finite
sequence of transitions of positive multiplicity. -/
@[expose] def IsConnected (H : RegularMultigraph V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x y

/-- Definitional unfolding of `RegularMultigraph.IsConnected`. -/
lemma isConnected_def (H : RegularMultigraph V) :
    H.IsConnected = ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x y := by rfl

/-- Characterization of `RegularMultigraph.IsConnected` in terms of positive-multiplicity paths. -/
lemma isConnected_iff (H : RegularMultigraph V) :
    H.IsConnected ↔ ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x y := by rfl

/-- Normalized edge squared variation
$\frac{1}{|V| d} \sum_{x, y \in V} m(x, y) (f(x) - f(y))^2$ of `f` along `H`. -/
@[expose] noncomputable def edgeSqVariation (H : RegularMultigraph V) (f : V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
    ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2

/-- Definitional unfolding of `RegularMultigraph.edgeSqVariation`. -/
lemma edgeSqVariation_def (H : RegularMultigraph V) (f : V → ℝ) : H.edgeSqVariation f =
    (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
      ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 := by rfl

/-- The normalized edge squared variation is always nonnegative. -/
theorem edgeSqVariation_nonneg (H : RegularMultigraph V) (f : V → ℝ) : 0 ≤ H.edgeSqVariation f := by
  rw [H.edgeSqVariation_def]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma sum_edge_sq_eq (H : RegularMultigraph V) (f : V → ℝ) :
    ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 =
      2 * (H.degree : ℝ) * ∑ x : V, f x * H.lapOp f x := by
  have hd : (H.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.degree_pos.ne'
  have hexp : ∀ x y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 =
      (H.edgeMult x y : ℝ) * f x ^ 2 + (H.edgeMult x y : ℝ) * f y ^ 2 -
        2 * ((H.edgeMult x y : ℝ) * (f x * f y)) := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * f x ^ 2 = (H.degree : ℝ) * ∑ x : V, f x ^ 2 :=
    by simp_rw [← Finset.sum_mul, H.sum_cast_edgeMult, Finset.mul_sum]
  have h2 : ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * f y ^ 2 = (H.degree : ℝ) * ∑ y : V, f y ^ 2 :=
    by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, H.sum_cast_edgeMult_left, Finset.mul_sum]
  have h3 : ∑ x : V, f x * H.lapOp f x = (∑ x : V, f x ^ 2) -
      (1 / (H.degree : ℝ)) * ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x * f y) := by
    simp_rw [lapOp_apply, adjOp_apply, mul_sub, Finset.sum_sub_distrib, ← sq]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : ∑ y : V, f x * ((H.edgeMult x y : ℝ) * f y) =
        ∑ y : V, (H.edgeMult x y : ℝ) * (f x * f y) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← mul_assoc, mul_comm (f x), mul_assoc, Finset.mul_sum, hx]
  rw [h1, h2, h3]; field_simp; ring

private lemma edgeSqVariation_eq_lapOp [Nonempty V] (H : RegularMultigraph V) (f : V → ℝ) :
    H.edgeSqVariation f = (2 / (Fintype.card V : ℝ)) * ∑ x : V, f x * H.lapOp f x := by
  have hd : (H.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.degree_pos.ne'
  rw [edgeSqVariation_def, sum_edge_sq_eq]; field_simp

/-- Real symmetric normalized Laplacian matrix of `H` indexed by `V`. -/
noncomputable def normLapMatrix (H : RegularMultigraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.of fun x y ↦ (if x = y then (1 : ℝ) else 0) - (H.edgeMult x y : ℝ) / (H.degree : ℝ)

private lemma normLapMatrix_apply [DecidableEq V] (H : RegularMultigraph V) (x y : V) :
    H.normLapMatrix x y =
      (if x = y then (1 : ℝ) else 0) - (H.edgeMult x y : ℝ) / (H.degree : ℝ) := by
  unfold normLapMatrix; simp only [Matrix.of_apply]; congr!

/-- The normalized Laplacian matrix `H.normLapMatrix` is Hermitian (symmetric). -/
theorem isHermitian_normLapMatrix (H : RegularMultigraph V) : H.normLapMatrix.IsHermitian := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply, star_trivial, normLapMatrix_apply, normLapMatrix_apply,
    H.symm y x]
  by_cases h : x = y
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

private lemma normLapMatrix_mulVec (H : RegularMultigraph V) (f : V → ℝ) :
    H.normLapMatrix *ᵥ f = H.lapOp f := by
  classical
  ext x
  simp only [Matrix.mulVec, dotProduct, lapOp_apply, adjOp_apply]
  have h1 : ∀ y : V, H.normLapMatrix x y * f y =
      (if x = y then f y else 0) - (H.edgeMult x y : ℝ) / (H.degree : ℝ) * f y := fun y ↦ by
    rw [normLapMatrix_apply]; split_ifs <;> ring
  simp_rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_normLapMatrix_bounds (H : RegularMultigraph V) (f : V → ℝ) :
    0 ≤ f ⬝ᵥ (H.normLapMatrix *ᵥ f) ∧ f ⬝ᵥ (H.normLapMatrix *ᵥ f) ≤ 2 * (f ⬝ᵥ f) := by
  have hd : (0 : ℝ) < (H.degree : ℝ) := Nat.cast_pos.mpr H.degree_pos
  have hdot : f ⬝ᵥ (H.normLapMatrix *ᵥ f) =
      (1 / (2 * (H.degree : ℝ))) * ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 := by
    rw [normLapMatrix_mulVec, dotProduct, sum_edge_sq_eq]; field_simp
  refine ⟨hdot ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)), ?_⟩
  rw [hdot]
  have hle : ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 ≤
      4 * (H.degree : ℝ) * (f ⬝ᵥ f) := by
    calc
      ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2
          ≤ ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (2 * (f x ^ 2 + f y ^ 2)) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x + f y)]) (Nat.cast_nonneg _)
      _ = 2 * (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * f x ^ 2) +
            2 * (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * f y ^ 2) := by
            have hsplit : ∀ x y : V, (H.edgeMult x y : ℝ) * (2 * (f x ^ 2 + f y ^ 2)) =
                2 * ((H.edgeMult x y : ℝ) * f x ^ 2) + 2 * ((H.edgeMult x y : ℝ) * f y ^ 2) :=
              fun _ _ ↦ by ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * (H.degree : ℝ) * (f ⬝ᵥ f) := by
            have h1 : ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * f x ^ 2 =
                (H.degree : ℝ) * (f ⬝ᵥ f) := by
              simp_rw [← Finset.sum_mul, H.sum_cast_edgeMult, ← Finset.mul_sum, dotProduct, sq]
            have h2 : ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * f y ^ 2 =
                (H.degree : ℝ) * (f ⬝ᵥ f) := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.sum_mul, H.sum_cast_edgeMult_left, ← Finset.mul_sum,
                dotProduct, sq]
            rw [h1, h2]; ring
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * (H.degree : ℝ)))
  have h4 : (1 / (2 * (H.degree : ℝ))) * (4 * (H.degree : ℝ) * (f ⬝ᵥ f)) = 2 * (f ⬝ᵥ f) := by
    field_simp; ring
  linarith

/-- Second-smallest eigenvalue $\lambda_2(H)$ of the normalized Laplacian of `H`, counted with
multiplicity (defined as `0` when `Fintype.card V < 2`). -/
noncomputable def lambda2 (H : RegularMultigraph V) : ℝ :=
  let _ := Classical.decEq V
  if h : 2 ≤ Fintype.card V then
    H.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

/-- Definitional unfolding of `RegularMultigraph.lambda2`. -/
lemma lambda2_def [DecidableEq V] (H : RegularMultigraph V) : H.lambda2 =
    if h : 2 ≤ Fintype.card V then
      H.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
    else 0 := by
  rw [RegularMultigraph.lambda2.eq_1 (H := H)]
  congr!

private lemma eigenvalues₀_normLapMatrix_mem_Icc [DecidableEq V] (H : RegularMultigraph V)
    (k : Fin (Fintype.card V)) :
    0 ≤ H.isHermitian_normLapMatrix.eigenvalues₀ k ∧
      H.isHermitian_normLapMatrix.eigenvalues₀ k ≤ 2 := by
  let hH := H.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i : V := e k; let u : V → ℝ := ⇑(hH.eigenvectorBasis i)
  have hu1 : u ⬝ᵥ u = 1 := by
    have hnorm : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
  have heig_val : hH.eigenvalues₀ k = u ⬝ᵥ (H.normLapMatrix *ᵥ u) := by
    have hi : hH.eigenvalues i = hH.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, i, e]
    rw [← hi, hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hu1, mul_one]
  have hbds := H.dotProduct_normLapMatrix_bounds u
  exact heig_val ▸ ⟨hbds.1, hbds.2.trans_eq (by rw [hu1, mul_one])⟩

/-- The second normalized Laplacian eigenvalue `H.lambda2` is nonnegative. -/
theorem lambda2_nonneg (H : RegularMultigraph V) : 0 ≤ H.lambda2 := by
  classical
  rw [lambda2_def]; split_ifs with h
  · exact (H.eigenvalues₀_normLapMatrix_mem_Icc ⟨Fintype.card V - 2, by omega⟩).1
  · exact le_rfl

/-- The second normalized Laplacian eigenvalue `H.lambda2` is at most `2`. -/
theorem lambda2_le_two (H : RegularMultigraph V) : H.lambda2 ≤ 2 := by
  classical
  rw [lambda2_def]; split_ifs with h
  · exact (H.eigenvalues₀_normLapMatrix_mem_Icc ⟨Fintype.card V - 2, by omega⟩).2
  · norm_num

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e; let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]; exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    rw [show A.charpoly = T.charpoly by rw [← hT_std, LinearMap.charpoly_toMatrix],
      show T.charpoly = (Matrix.diagonal (lam ∘ e.symm)).charpoly by
        rw [← hT_B', LinearMap.charpoly_toMatrix], Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hlam.sortedGE_ofFn)
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma spectral_meanZero_lambda2 [Nontrivial V] (H : RegularMultigraph V) :
    (∀ g : V → ℝ, ∑ x : V, g x = 0 →
      H.lambda2 * (∑ x : V, g x ^ 2) ≤ ∑ x : V, g x * H.lapOp g x) ∧
    ∃ u₀ : V → ℝ, (∑ x : V, u₀ x ^ 2) = 1 ∧ (∑ x : V, u₀ x) = 0 ∧
      H.lapOp u₀ = H.lambda2 • u₀ := by
  classical
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]; simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin H.normLapMatrix
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr H.isHermitian_normLapMatrix
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    change (H.normLapMatrix *ᵥ fun _ ↦ (1 : ℝ)) x = 0
    rw [H.normLapMatrix_mulVec, H.lapOp_const]; rfl
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; rw [Real.sq_sqrt hn_pos.le]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, H.normLapMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]; by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hnn := (H.dotProduct_normLapMatrix_bounds u).1
    have heig : H.normLapMatrix *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    simpa only [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hnn
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]; exact hLW_symm.eigenvalues_antitone hm hij
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : H.isHermitian_normLapMatrix.eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone H.isHermitian_normLapMatrix B lam hlam_anti hBeig
  let kmin : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hlam2_eq : H.lambda2 = lamW kmin := by
    simp only [lambda2_def, hn2, ↓reduceDIte]
    change H.isHermitian_normLapMatrix.eigenvalues₀ ⟨n - 2, by omega⟩ = lamW kmin
    rw [heig0]; have hk : (⟨n - 2, by omega⟩ : Fin n).val < n - 1 := by simp; omega
    simp [lam, hk, kmin]
  have hmin : ∀ i : Fin (n - 1), H.lambda2 ≤ lamW i := fun i ↦ by
    rw [hlam2_eq]; exact hLW_symm.eigenvalues_antitone hm (by simp only [kmin, Fin.le_def]; omega)
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · let v : EuclideanSpace ℝ V := WithLp.toLp 2 g
    let w : W := ⟨v, (hmem_W v).mpr hg⟩
    have hw_norm : ∑ i : Fin (n - 1), ⟪bW i, w⟫_ℝ ^ 2 = ∑ x : V, g x ^ 2 := by
      have hparseval := bW.sum_sq_norm_inner_right w
      simp only [Real.norm_eq_abs, sq_abs] at hparseval
      rw [hparseval]; change ‖v‖ ^ 2 = ∑ x : V, g x ^ 2
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
    have hw_quad : ∑ x : V, g x * H.lapOp g x = ∑ i : Fin (n - 1), lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
      have hrepr : w = ∑ i : Fin (n - 1), ⟪bW i, w⟫_ℝ • bW i := (bW.sum_repr' w).symm
      have hLWw : LW w = ∑ i : Fin (n - 1), (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
        conv_lhs => rw [hrepr]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heig_i : LW (bW i) = lamW i • bW i := hLW_symm.apply_eigenvectorBasis hm i
        rw [map_smul, heig_i, smul_smul, mul_comm]
      calc
        ∑ x : V, g x * H.lapOp g x = g ⬝ᵥ (H.normLapMatrix *ᵥ g) := by
              rw [H.normLapMatrix_mulVec]; rfl
        _ = ⟪w, LW w⟫_ℝ := by
              change g ⬝ᵥ (H.normLapMatrix *ᵥ g) = ⟪v, L v⟫_ℝ
              rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, conj_trivial,
                mul_comm, L, Matrix.toLpLin_apply, v, WithLp.ofLp_toLp]
        _ = ⟪w, ∑ i : Fin (n - 1), (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := by rw [hLWw]
        _ = ∑ i : Fin (n - 1), lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
              rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_smul_right, real_inner_comm w (bW i)]; ring
    rw [← hw_norm, hw_quad, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  · let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
    have hu₀_sq : ∑ x : V, u₀ x ^ 2 = 1 := by
      have hnorm : ‖(bW kmin : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW kmin : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 kmin, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm; simpa [u₀, Real.norm_eq_abs, sq_abs] using hnorm
    have hu₀_sum : ∑ x : V, u₀ x = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).2
    have hu₀_eig : H.lapOp u₀ = H.lambda2 • u₀ := by
      rw [← H.normLapMatrix_mulVec, hlam2_eq]
      exact congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm kmin))
    exact ⟨u₀, hu₀_sq, hu₀_sum, hu₀_eig⟩

/-- Cleared-denominator Rayleigh inequality: for every real-valued function `f` on a nontrivial
finite vertex set `V`, `H.lambda2 * pairSqVariation f ≤ H.edgeSqVariation f`. -/
theorem lambda2_mul_pairSqVariation_le [Nontrivial V] (H : RegularMultigraph V) (f : V → ℝ) :
    H.lambda2 * pairSqVariation f ≤ H.edgeSqVariation f := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let mean : ℝ := (∑ x : V, f x) / (Fintype.card V : ℝ)
  let g : V → ℝ := fun x ↦ f x - mean
  have hg_sum : ∑ x : V, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
    field_simp; ring
  have heg : H.edgeSqVariation f = H.edgeSqVariation g := by
    rw [edgeSqVariation_def, edgeSqVariation_def]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp only [g]; ring
  rw [pairSqVariation_eq_mean f, heg, H.edgeSqVariation_eq_lapOp g]
  have hspec := (H.spectral_meanZero_lambda2).1 g hg_sum
  linarith [mul_le_mul_of_nonneg_left hspec (by positivity : (0 : ℝ) ≤ 2 / (Fintype.card V : ℝ))]

/-- Attainment of the Rayleigh quotient for `H.lambda2`: on a nontrivial finite vertex set `V`,
there exists a nonconstant function `f : V → ℝ` achieving
`H.edgeSqVariation f / pairSqVariation f = H.lambda2`. -/
theorem exists_ne_const_rayleigh_eq_lambda2 [Nontrivial V] (H : RegularMultigraph V) :
    ∃ f : V → ℝ, (∃ x y : V, f x ≠ f y) ∧ H.edgeSqVariation f / pairSqVariation f = H.lambda2 := by
  obtain ⟨u₀, hu₀_sq, hu₀_sum, hu₀_eig⟩ := (H.spectral_meanZero_lambda2).2
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_eq : pairSqVariation u₀ = 2 / (Fintype.card V : ℝ) := by
    rw [pairSqVariation_eq_mean u₀]; simp [hu₀_sum, hu₀_sq]
  have hp_pos : 0 < pairSqVariation u₀ := by rw [hp_eq]; positivity
  have he_eq : H.edgeSqVariation u₀ = (2 / (Fintype.card V : ℝ)) * H.lambda2 := by
    rw [H.edgeSqVariation_eq_lapOp u₀]; congr 1
    have hpt : ∀ x : V, u₀ x * H.lapOp u₀ x = H.lambda2 * u₀ x ^ 2 := fun x ↦ by
      have hx := congr_fun hu₀_eig x
      simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring
    simp_rw [hpt, ← Finset.mul_sum, hu₀_sq, mul_one]
  refine ⟨u₀, pairSqVariation_pos_iff.mp hp_pos, ?_⟩
  rw [he_eq, hp_eq, mul_div_cancel_left₀ _ (by positivity)]

/-- Variational Rayleigh characterization of `H.lambda2` over all nonconstant real-valued vertex
functions. -/
theorem lambda2_eq_sInf_rayleigh [Nontrivial V] (H : RegularMultigraph V) :
    H.lambda2 = sInf {r : ℝ | ∃ f : V → ℝ, (∃ x y : V, f x ≠ f y) ∧
      r = H.edgeSqVariation f / pairSqVariation f} := by
  obtain ⟨u₀, hne, hu₀_eq⟩ := H.exists_ne_const_rayleigh_eq_lambda2
  refine le_antisymm (le_csInf ⟨H.lambda2, u₀, hne, hu₀_eq.symm⟩ ?_)
    (csInf_le ⟨0, fun r ⟨f, _, hr⟩ ↦ hr ▸ div_nonneg (H.edgeSqVariation_nonneg f)
      (pairSqVariation_nonneg f)⟩ ⟨u₀, hne, hu₀_eq.symm⟩)
  rintro r ⟨f, hf_ne, rfl⟩
  exact (le_div_iff₀ (pairSqVariation_pos_iff.mpr hf_ne)).mpr (H.lambda2_mul_pairSqVariation_le f)

private lemma complex_eigenbasis_min [Nontrivial V] {ι : Type*}
    (H : RegularMultigraph V) (i₀ : ι) (b : Basis ι ℂ (V → ℂ)) (lam : ι → ℝ)
    (hb₀ : b i₀ = 1) (hsum : ∀ i, i ≠ i₀ → ∑ x : V, b i x = 0)
    (horth : ∀ i j, i ≠ j → ∑ x : V, b i x * starRingEnd ℂ (b j x) = 0)
    (heig : ∀ i, H.lapOpComplex (b i) = (lam i : ℂ) • b i) :
    ∃ i₁ : ι, i₁ ≠ i₀ ∧ H.lambda2 = lam i₁ ∧ ∀ i, i ≠ i₀ → H.lambda2 ≤ lam i := by
  classical
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hle_all : ∀ i, i ≠ i₀ → H.lambda2 ≤ lam i := fun i hi ↦ by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp (b.ne_zero i)
    have hre_im : (b i x₀).re ≠ 0 ∨ (b i x₀).im ≠ 0 := by
      by_contra! h0; exact hx₀ (Complex.ext h0.1 h0.2)
    have hstep : ∀ g : V → ℝ, g ≠ 0 → ∑ x : V, g x = 0 → H.lapOp g = lam i • g →
        H.lambda2 ≤ lam i := fun g hg_ne hg_sum hg_eig ↦ by
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hg_ne
      have hg_sq_pos : 0 < ∑ x : V, g x ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨z, Finset.mem_univ z, sq_pos_of_ne_zero hz⟩
      have hp_eq : pairSqVariation g = (2 / (Fintype.card V : ℝ)) * ∑ x : V, g x ^ 2 := by
        rw [pairSqVariation_eq_mean g]; simp [hg_sum]
      have he_eq : H.edgeSqVariation g = lam i * pairSqVariation g := by
        rw [H.edgeSqVariation_eq_lapOp g, hp_eq]
        have hpt : ∀ x : V, g x * H.lapOp g x = lam i * g x ^ 2 := fun x ↦ by
          have hx := congr_fun hg_eig x; simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring
        simp_rw [hpt, ← Finset.mul_sum]; ring
      exact le_of_mul_le_mul_right (he_eq ▸ H.lambda2_mul_pairSqVariation_le g)
        (by rw [hp_eq]; positivity)
    rcases hre_im with hre | him
    · refine hstep (fun x ↦ (b i x).re) (fun h0 ↦ hre (congr_fun h0 x₀))
        (by simpa [Complex.re_sum] using congrArg Complex.re (hsum i hi)) ?_
      ext x; rw [← H.re_lapOpComplex, congr_fun (heig i) x]; simp [Complex.mul_re]
    · refine hstep (fun x ↦ (b i x).im) (fun h0 ↦ him (congr_fun h0 x₀))
        (by simpa [Complex.im_sum] using congrArg Complex.im (hsum i hi)) ?_
      ext x; rw [← H.im_lapOpComplex, congr_fun (heig i) x]; simp [Complex.mul_im]
  obtain ⟨u₀, hu₀_sq, hu₀_sum, hu₀_eig⟩ := (H.spectral_meanZero_lambda2).2
  let f : V → ℂ := fun x ↦ (u₀ x : ℂ)
  let c : ι → ℂ := b.repr f
  have hf_eq : f = ∑ i : ι, c i • b i := (b.sum_repr f).symm
  have hci₀ : c i₀ = 0 := by
    have h1 : ∑ x : V, f x * starRingEnd ℂ (b i₀ x) = 0 := by
      rw [hb₀]; simp [f, ← Complex.ofReal_sum, hu₀_sum]
    have h2 : ∑ x : V, f x * starRingEnd ℂ (b i₀ x) = c i₀ * (Fintype.card V : ℂ) := by
      conv_lhs => rw [hf_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i : ι, ∑ x : V, c i * b i x * starRingEnd ℂ (b i₀ x) =
          c i * ∑ x : V, b i x * starRingEnd ℂ (b i₀ x) := fun i ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]; rw [Finset.sum_eq_single i₀]
      · rw [hb₀]; simp
      · intro i _ hi; rw [horth i i₀ hi, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
    exact (mul_eq_zero.mp (h1 ▸ h2).symm).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h0' : ∀ x : V, u₀ x = 0 := fun x ↦ by simpa [f] using congr_fun h0 x
    simp [h0'] at hu₀_sq
  have hc_ne : b.repr f ≠ 0 := fun h0 ↦ hf_ne (b.repr.injective (by simp [h0]))
  obtain ⟨i₁, hi₁_c⟩ : ∃ i₁ : ι, c i₁ ≠ 0 := by by_contra! hall; exact hc_ne (Finsupp.ext hall)
  have hi₁_ne : i₁ ≠ i₀ := fun h ↦ hi₁_c (h ▸ hci₀)
  have hLf : H.lapOpComplex f = (H.lambda2 : ℂ) • f := by
    ext x; apply Complex.ext
    · rw [H.re_lapOpComplex]; simpa [f, Complex.mul_re] using congr_fun hu₀_eig x
    · rw [H.im_lapOpComplex]
      have him0 : (fun y : V ↦ (f y).im) = fun _ ↦ 0 := rfl
      rw [him0, H.lapOp_const]; simp [f, Complex.mul_im]
  have hrepr_eq : c i₁ * (lam i₁ : ℂ) = (H.lambda2 : ℂ) * c i₁ := by
    have hmap : H.lapOpComplex f = ∑ i : ι, (c i * (lam i : ℂ)) • b i := by
      conv_lhs => rw [hf_eq]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, heig i, smul_smul]
    have h1 := congr_fun (b.repr_sum_self fun i ↦ c i * (lam i : ℂ)) i₁
    rw [← hmap, hLf, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1.symm
  have hlam_eq : H.lambda2 = lam i₁ := Complex.ofReal_injective
    (mul_left_cancel₀ hi₁_c (by linear_combination hrepr_eq)).symm
  exact ⟨i₁, hi₁_ne, hlam_eq, hle_all⟩

/-- Complex orthogonal eigenbasis diagonalization formula for `H.lambda2`: if `b` is an orthogonal
complex basis of `V → ℂ` with `b i₀ = 1`, zero vertex sums for `i ≠ i₀`, and real `H.lapOpComplex`
eigenvalues `lam`, then `H.lambda2` is the infimum of `lam i` over `i ≠ i₀`. -/
theorem lambda2_eq_sInf_of_complex_eigenbasis [Nontrivial V] {ι : Type*}
    (H : RegularMultigraph V) (i₀ : ι) (b : Basis ι ℂ (V → ℂ)) (lam : ι → ℝ)
    (hb₀ : b i₀ = 1) (hsum : ∀ i, i ≠ i₀ → ∑ x : V, b i x = 0)
    (horth : ∀ i j, i ≠ j → ∑ x : V, b i x * starRingEnd ℂ (b j x) = 0)
    (heig : ∀ i, H.lapOpComplex (b i) = (lam i : ℂ) • b i) :
    H.lambda2 = sInf {r : ℝ | ∃ i : ι, i ≠ i₀ ∧ r = lam i} := by
  obtain ⟨i₁, hi₁_ne, hi₁_eq, hle⟩ := H.complex_eigenbasis_min i₀ b lam hb₀ hsum horth heig
  refine le_antisymm (le_csInf ⟨lam i₁, i₁, hi₁_ne, rfl⟩ fun r ⟨i, hi, hr⟩ ↦ hr ▸ hle i hi)
    (csInf_le ⟨H.lambda2, fun r ⟨i, hi, hr⟩ ↦ hr ▸ hle i hi⟩ ⟨i₁, hi₁_ne, hi₁_eq⟩)

/-- Attainment in the complex orthogonal eigenbasis diagonalization criterion: `H.lambda2` is
achieved as `lam i` for some nonconstant eigenbasis index `i ≠ i₀`. -/
theorem exists_ne_lambda2_eq_of_complex_eigenbasis [Nontrivial V] {ι : Type*}
    (H : RegularMultigraph V) (i₀ : ι) (b : Basis ι ℂ (V → ℂ)) (lam : ι → ℝ)
    (hb₀ : b i₀ = 1) (hsum : ∀ i, i ≠ i₀ → ∑ x : V, b i x = 0)
    (horth : ∀ i j, i ≠ j → ∑ x : V, b i x * starRingEnd ℂ (b j x) = 0)
    (heig : ∀ i, H.lapOpComplex (b i) = (lam i : ℂ) • b i) :
    ∃ i : ι, i ≠ i₀ ∧ H.lambda2 = lam i := by
  obtain ⟨i₁, hi₁_ne, hi₁_eq, _⟩ := H.complex_eigenbasis_min i₀ b lam hb₀ hsum horth heig
  exact ⟨i₁, hi₁_ne, hi₁_eq⟩

/-- On a nontrivial finite vertex set, `H.lambda2` is strictly positive if and only if `H` is
connected. -/
theorem lambda2_pos_iff_isConnected [Nontrivial V] (H : RegularMultigraph V) :
    0 < H.lambda2 ↔ H.IsConnected := by
  classical
  constructor
  · intro hpos x₀ y₀; by_contra hnot
    let f : V → ℝ := fun z ↦
      if Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x₀ z then 1 else 0
    have hp_pos : 0 < pairSqVariation f := pairSqVariation_pos_iff.mpr
      ⟨x₀, y₀, by simp [f, Relation.ReflTransGen.refl, hnot]⟩
    have hedge_zero : H.edgeSqVariation f = 0 := by
      rw [edgeSqVariation_def]
      suffices ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hm : H.edgeMult x y = 0
      · simp [hm]
      · have hm_pos : 0 < H.edgeMult x y := Nat.pos_of_ne_zero hm
        have hiff : Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x₀ x ↔
            Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x₀ y :=
          ⟨fun hx ↦ hx.tail hm_pos, fun hy ↦ hy.tail (H.symm x y ▸ hm_pos)⟩
        simp [show f x = f y by simp [f, hiff]]
    have hle := H.lambda2_mul_pairSqVariation_le f
    rw [hedge_zero] at hle; nlinarith [mul_pos hpos hp_pos]
  · intro hconn; by_contra hnot_pos
    have hlam0 : H.lambda2 = 0 := le_antisymm (not_lt.mp hnot_pos) H.lambda2_nonneg
    obtain ⟨f, ⟨x₀, y₀, hne⟩, hray⟩ := H.exists_ne_const_rayleigh_eq_lambda2
    have hp_pos : 0 < pairSqVariation f := pairSqVariation_pos_iff.mpr ⟨x₀, y₀, hne⟩
    have he0 : H.edgeSqVariation f = 0 := by
      rw [hlam0, div_eq_zero_iff] at hray; exact hray.resolve_right hp_pos.ne'
    have hsum0 : ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 = 0 := by
      have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hd : (0 : ℝ) < (H.degree : ℝ) := Nat.cast_pos.mpr H.degree_pos
      rw [edgeSqVariation_def, mul_eq_zero] at he0; exact he0.resolve_left (by positivity)
    have hstep : ∀ u v : V, 0 < H.edgeMult u v → f u = f v := fun u v huv ↦ by
      have hux : ∑ y : V, (H.edgeMult u y : ℝ) * (f u - f y) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp
          hsum0 u (Finset.mem_univ u)
      have huv0 : (H.edgeMult u v : ℝ) * (f u - f v) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp hux v (Finset.mem_univ v)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp huv0).resolve_left (Nat.cast_ne_zero.mpr huv.ne')))
    have hwalk : ∀ z : V,
        Relation.ReflTransGen (fun u v ↦ 0 < H.edgeMult u v) x₀ z → f x₀ = f z := by
      intro z hz; induction hz with
      | refl => rfl
      | tail _ hlast ih => exact ih.trans (hstep _ _ hlast)
    exact hne (hwalk y₀ (hconn x₀ y₀))

/-- On a nontrivial finite vertex set, `H.lambda2` equals `0` if and only if `H` is disconnected. -/
theorem lambda2_eq_zero_iff_not_isConnected [Nontrivial V] (H : RegularMultigraph V) :
    H.lambda2 = 0 ↔ ¬ H.IsConnected := by
  rw [← H.lambda2_pos_iff_isConnected]
  have hnn := H.lambda2_nonneg
  constructor <;> intro h <;> linarith

end OperatorsAndSpectrum

end RegularMultigraph

/-! ### 2. Uniform Sparsest Cut -/

/-- A subset `A` of `V` is a nontrivial cut if it is both nonempty and proper (`A ≠ Set.univ`). -/
@[expose] def IsNontrivialCut {V : Type*} (A : Set V) : Prop := A.Nonempty ∧ A ≠ Set.univ

/-- Definitional unfolding of `IsNontrivialCut`. -/
lemma isNontrivialCut_def {V : Type*} (A : Set V) :
    IsNontrivialCut A = (A.Nonempty ∧ A ≠ Set.univ) := by rfl

/-- Characterization of `IsNontrivialCut` as nonemptiness together with properness. -/
lemma isNontrivialCut_iff {V : Type*} {A : Set V} :
    IsNontrivialCut A ↔ A.Nonempty ∧ A ≠ Set.univ := by rfl

/-- The complement of a nontrivial cut is again a nontrivial cut. -/
theorem IsNontrivialCut.compl {V : Type*} {A : Set V} (hA : IsNontrivialCut A) :
    IsNontrivialCut Aᶜ := by
  obtain ⟨x, hx⟩ := hA.1
  exact ⟨Set.nonempty_compl.mpr hA.2, fun h ↦ by
    have hmem : x ∈ Aᶜ := h.symm ▸ Set.mem_univ x; exact hmem hx⟩

/-- Real `{0, 1}`-valued indicator function of a subset `A : Set V`. -/
@[expose] noncomputable def cutInd {V : Type*} (A : Set V) (x : V) : ℝ :=
  let _ := Classical.propDecidable (x ∈ A)
  if x ∈ A then 1 else 0

/-- Definitional unfolding of `cutInd`. -/
lemma cutInd_def {V : Type*} (A : Set V) [DecidablePred (· ∈ A)] (x : V) :
    cutInd A x = if x ∈ A then 1 else 0 := by unfold cutInd; congr!

/-- `cutInd A x` evaluates to `1` when `x ∈ A`. -/
@[simp, grind =]
theorem cutInd_of_mem {V : Type*} {A : Set V} {x : V} (hx : x ∈ A) : cutInd A x = 1 := by
  classical
  simp only [cutInd_def, hx, ↓reduceIte]

/-- `cutInd A x` evaluates to `0` when `x ∉ A`. -/
@[simp, grind =]
theorem cutInd_of_notMem {V : Type*} {A : Set V} {x : V} (hx : x ∉ A) : cutInd A x = 0 := by
  classical
  simp only [cutInd_def, hx, ↓reduceIte]

/-- Complement identity `cutInd Aᶜ x = 1 - cutInd A x`. -/
theorem cutInd_compl {V : Type*} (A : Set V) (x : V) : cutInd Aᶜ x = 1 - cutInd A x := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Uniform vertex density $\mu(A) = |A| / |V|$ of a subset `A` of a finite vertex set `V`. -/
@[expose] noncomputable def cutDensity {V : Type*} [Fintype V] (A : Set V) : ℝ :=
  (Nat.card A : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `cutDensity`. -/
lemma cutDensity_def {V : Type*} [Fintype V] (A : Set V) :
    cutDensity A = (Nat.card A : ℝ) / (Fintype.card V : ℝ) := by rfl

lemma sum_cutInd {V : Type*} [Fintype V] (A : Set V) :
    ∑ x : V, cutInd A x = (Nat.card A : ℝ) := by
  classical
  have h1 : (∑ x : V, cutInd A x) = ∑ x : V, if x ∈ A then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [h1, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Cut semimetric $d_A(x, y) = |\mathbf{1}_A(x) - \mathbf{1}_A(y)|$ associated with `A : Set V`. -/
@[expose]
noncomputable def cutMetric {V : Type*} (A : Set V) (x y : V) : ℝ := |cutInd A x - cutInd A y|

/-- Definitional unfolding of `cutMetric`. -/
lemma cutMetric_def {V : Type*} (A : Set V) : cutMetric A = fun x y ↦ |cutInd A x - cutInd A y| :=
  by rfl

/-- Pointwise evaluation of `cutMetric`. -/
@[simp, grind =]
lemma cutMetric_apply {V : Type*} (A : Set V) (x y : V) :
    cutMetric A x y = |cutInd A x - cutInd A y| := by rfl

private lemma cutMetric_eq_sq {V : Type*} (A : Set V) (x y : V) :
    cutMetric A x y = (cutInd A x - cutInd A y) ^ 2 := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [cutMetric, hx, hy]

/-- Normalized edge expectation $\mathbb{E}_{x, s} d(x, x + s)$ of a pairwise function `d` along
`H`. -/
@[expose] noncomputable def RegularMultigraph.metricNumerator {V : Type*} [Fintype V]
    (H : RegularMultigraph V) (d : V → V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
    ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * d x y

/-- Definitional unfolding of `RegularMultigraph.metricNumerator`. -/
lemma RegularMultigraph.metricNumerator_def {V : Type*} [Fintype V] (H : RegularMultigraph V)
    (d : V → V → ℝ) : H.metricNumerator d =
      (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
        ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * d x y := by rfl

/-- Uniform all-pairs expectation $\mathbb{E}_{x, y} d(x, y)$ of a pairwise function `d` on `V`. -/
@[expose] noncomputable def metricDenominator {V : Type*} [Fintype V] (d : V → V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ x : V, ∑ y : V, d x y

/-- Definitional unfolding of `metricDenominator`. -/
lemma metricDenominator_def {V : Type*} [Fintype V] (d : V → V → ℝ) :
    metricDenominator d = (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ x : V, ∑ y : V, d x y := by rfl

/-- Fraction $N_H(A)$ of oriented random-walk transitions in `H` that cross the cut `A`. -/
noncomputable def RegularMultigraph.cutNumerator {V : Type*} [Fintype V]
    (H : RegularMultigraph V) (A : Set V) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
    ∑ x : V, ∑ y : V,
      @ite ℝ (cutInd A x ≠ cutInd A y) (Classical.propDecidable _) (H.edgeMult x y : ℝ) 0

/-- Definitional unfolding of `RegularMultigraph.cutNumerator`. -/
lemma RegularMultigraph.cutNumerator_def {V : Type*} [Fintype V] (H : RegularMultigraph V)
    (A : Set V) : H.cutNumerator A = (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
      ∑ x : V, ∑ y : V,
        @ite ℝ (cutInd A x ≠ cutInd A y) (Classical.propDecidable _) (H.edgeMult x y : ℝ) 0 :=
  by rfl
/-- The edge-crossing probability `H.cutNumerator A` equals `H.metricNumerator (cutMetric A)`. -/
theorem RegularMultigraph.cutNumerator_eq_metricNumerator_cutMetric {V : Type*} [Fintype V]
    (H : RegularMultigraph V) (A : Set V) :
    H.cutNumerator A = H.metricNumerator (cutMetric A) := by
  rw [H.cutNumerator_def, H.metricNumerator_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [cutMetric, hx, hy]

/-- Uniform all-pairs separation probability
$D(A) = \Pr_{x, y}[\mathbf{1}_A(x) \ne \mathbf{1}_A(y)]$ of a subset `A : Set V`. -/
noncomputable def cutDenominator {V : Type*} [Fintype V] (A : Set V) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) *
    ∑ x : V, ∑ y : V, @ite ℝ (cutInd A x ≠ cutInd A y) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `cutDenominator`. -/
lemma cutDenominator_def {V : Type*} [Fintype V] (A : Set V) :
    cutDenominator A = (1 / ((Fintype.card V : ℝ) ^ 2)) *
      ∑ x : V, ∑ y : V, @ite ℝ (cutInd A x ≠ cutInd A y) (Classical.propDecidable _) 1 0 := by rfl

/-- The cut all-pairs separation probability `cutDenominator A` equals
`metricDenominator (cutMetric A)`. -/
theorem cutDenominator_eq_metricDenominator_cutMetric {V : Type*} [Fintype V] (A : Set V) :
    cutDenominator A = metricDenominator (cutMetric A) := by
  rw [cutDenominator_def, metricDenominator_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [cutMetric, hx, hy]

private lemma cutDenominator_eq_pairSqVariation {V : Type*} [Fintype V] (A : Set V) :
    cutDenominator A = pairSqVariation (cutInd A) := by
  rw [cutDenominator_eq_metricDenominator_cutMetric, metricDenominator_def, pairSqVariation_def]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ cutMetric_eq_sq A x y

/-- Density identity $D(A) = 2 \mu(A) (1 - \mu(A))$ for the uniform all-pairs separation
probability. -/
theorem cutDenominator_eq_two_mul_cutDensity {V : Type*} [Fintype V] (A : Set V) :
    cutDenominator A = 2 * cutDensity A * (1 - cutDensity A) := by
  by_cases hne : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsq : ∀ x : V, (cutInd A x) ^ 2 = cutInd A x := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    rw [cutDenominator_eq_pairSqVariation, pairSqVariation_def, sum_pair_sq_eq]
    simp_rw [hsq, sum_cutInd, cutDensity_def]; field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [cutDenominator_def, cutDensity_def, Fintype.card_eq_zero]

/-- On a finite vertex set, `0 < cutDenominator A` holds if and only if `A` is a nontrivial cut. -/
theorem cutDenominator_pos_iff {V : Type*} [Fintype V] {A : Set V} :
    0 < cutDenominator A ↔ IsNontrivialCut A := by
  rw [cutDenominator_eq_pairSqVariation, pairSqVariation_pos_iff, isNontrivialCut_iff]
  constructor
  · rintro ⟨x, y, hxy⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp [hx, hy] at hxy
    · exact ⟨⟨x, hx⟩, fun hu ↦ hy (hu ▸ Set.mem_univ y)⟩
    · exact ⟨⟨y, hy⟩, fun hu ↦ hx (hu ▸ Set.mem_univ x)⟩
    · simp [hx, hy] at hxy
  · rintro ⟨⟨x, hx⟩, hproper⟩
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ A := by
      by_contra! hall; exact hproper (Set.eq_univ_of_forall hall)
    exact ⟨x, y, by simp [hx, hy]⟩

namespace RegularMultigraph

section SparsestCut

variable {V : Type*} [Fintype V]

/-- Uniform cut sparsity $\psi_H(A) = N_H(A) / D(A)$ of a subset `A : Set V` in `H`. -/
noncomputable def cutSparsity (H : RegularMultigraph V) (A : Set V) : ℝ :=
  H.cutNumerator A / cutDenominator A

/-- Definitional unfolding of `RegularMultigraph.cutSparsity`. -/
lemma cutSparsity_def (H : RegularMultigraph V) (A : Set V) :
    H.cutSparsity A = H.cutNumerator A / cutDenominator A := by rfl

/-- Cut-metric ratio representation $\psi_H(A) = N_H(d_A) / D(d_A)$ of `H.cutSparsity A`. -/
theorem cutSparsity_eq_metric_ratio (H : RegularMultigraph V) (A : Set V) :
    H.cutSparsity A = H.metricNumerator (cutMetric A) / metricDenominator (cutMetric A) := by
  rw [cutSparsity_def, H.cutNumerator_eq_metricNumerator_cutMetric,
    cutDenominator_eq_metricDenominator_cutMetric]

/-- Complement invariance $\psi_H(A^{\mathsf{c}}) = \psi_H(A)$ of uniform cut sparsity. -/
theorem cutSparsity_compl (H : RegularMultigraph V) (A : Set V) :
    H.cutSparsity Aᶜ = H.cutSparsity A := by
  have hmet : cutMetric Aᶜ = cutMetric A := by
    ext x y; rw [cutMetric_apply, cutMetric_apply, cutInd_compl, cutInd_compl]
    have hsub : 1 - cutInd A x - (1 - cutInd A y) = -(cutInd A x - cutInd A y) := by ring
    rw [hsub, abs_neg]
  rw [H.cutSparsity_eq_metric_ratio, H.cutSparsity_eq_metric_ratio, hmet]

/-- Uniform sparsest cut $\psi(H) = \inf_{\emptyset \ne A \subsetneq V} \psi_H(A)$ of `H`. -/
noncomputable def sparsestCut (H : RegularMultigraph V) : ℝ :=
  sInf {r : ℝ | ∃ A : Set V, IsNontrivialCut A ∧ r = H.cutSparsity A}

/-- Definitional unfolding of `RegularMultigraph.sparsestCut`. -/
lemma sparsestCut_def (H : RegularMultigraph V) :
    H.sparsestCut = sInf {r : ℝ | ∃ A : Set V, IsNontrivialCut A ∧ r = H.cutSparsity A} := by rfl

private lemma cutSparsity_nonneg (H : RegularMultigraph V) (A : Set V) : 0 ≤ H.cutSparsity A := by
  rw [cutSparsity_eq_metric_ratio]
  exact div_nonneg (mul_nonneg (by positivity) <| Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    (mul_nonneg (by positivity) <| Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- The uniform sparsest cut `H.sparsestCut` is nonnegative. -/
theorem sparsestCut_nonneg (H : RegularMultigraph V) : 0 ≤ H.sparsestCut :=
  Real.sInf_nonneg fun _ ⟨A, _, hr⟩ ↦ hr ▸ H.cutSparsity_nonneg A

/-- Every nontrivial cut `A` satisfies `H.sparsestCut ≤ H.cutSparsity A`. -/
theorem sparsestCut_le_cutSparsity (H : RegularMultigraph V) {A : Set V} (hA : IsNontrivialCut A) :
    H.sparsestCut ≤ H.cutSparsity A :=
  csInf_le ⟨0, fun _ ⟨B, _, hr⟩ ↦ hr ▸ H.cutSparsity_nonneg B⟩ ⟨A, hA, rfl⟩

lemma sparsestCut_mul_cutDenominator_le (H : RegularMultigraph V) (A : Set V) :
    H.sparsestCut * cutDenominator A ≤ H.cutNumerator A := by
  by_cases hA : IsNontrivialCut A
  · exact (le_div_iff₀ (cutDenominator_pos_iff.mpr hA)).mp (H.sparsestCut_le_cutSparsity hA)
  · have hsame : ∀ x y : V, cutMetric A x y = 0 := fun x y ↦ by
      rw [isNontrivialCut_iff, not_and_or] at hA
      rcases hA with hemp | huniv
      · rw [Set.not_nonempty_iff_eq_empty.mp hemp]; simp [cutMetric]
      · rw [Classical.not_not.mp huniv]; simp [cutMetric]
    rw [cutDenominator_eq_metricDenominator_cutMetric, H.cutNumerator_eq_metricNumerator_cutMetric,
      metricDenominator_def, metricNumerator_def]
    simp_rw [hsame]; simp

/-- Attainment of `H.sparsestCut`: on a nontrivial finite vertex set, there exists a nontrivial
cut achieving `H.cutSparsity A = H.sparsestCut`. -/
theorem exists_isNontrivialCut_cutSparsity_eq [Nontrivial V] (H : RegularMultigraph V) :
    ∃ A : Set V, IsNontrivialCut A ∧ H.cutSparsity A = H.sparsestCut := by
  classical
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne V
  have hx₀ : IsNontrivialCut ({x₀} : Set V) :=
    ⟨⟨x₀, rfl⟩, fun hu ↦ hxy.symm (by simpa using (hu ▸ Set.mem_univ y₀ : y₀ ∈ ({x₀} : Set V)))⟩
  let S : Finset (Set V) := Finset.univ.filter IsNontrivialCut
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := Finset.exists_min_image S H.cutSparsity
    ⟨{x₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  have hA₀ : IsNontrivialCut A₀ := (Finset.mem_filter.mp hA₀_mem).2
  refine ⟨A₀, hA₀, le_antisymm (le_csInf ⟨H.cutSparsity A₀, A₀, hA₀, rfl⟩ ?_)
    (H.sparsestCut_le_cutSparsity hA₀)⟩
  rintro r ⟨A, hA, rfl⟩; exact hA₀_min A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)

end SparsestCut

end RegularMultigraph

/-! ### 3. Goemans–Linial Semidefinite Relaxation and Fundamental Chain -/

/-- A function `d : V → V → ℝ` is a semimetric if it is nonnegative, vanishes on the diagonal, is
symmetric, and satisfies the triangle inequality. -/
@[expose] def IsSemimetric {V : Type*} (d : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z)

/-- Definitional unfolding of `IsSemimetric`. -/
lemma isSemimetric_def {V : Type*} (d : V → V → ℝ) :
    IsSemimetric d = ((∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z)) := by rfl

/-- Characterization of `IsSemimetric`. -/
lemma isSemimetric_iff {V : Type*} {d : V → V → ℝ} :
    IsSemimetric d ↔ (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) := by rfl

/-- A function `d : V → V → ℝ` is squared Euclidean if there exist `m : ℕ` and an embedding
`v : V → EuclideanSpace ℝ (Fin m)` such that `d x y = ‖v x - v y‖ ^ 2` for all `x, y`. -/
@[expose] def IsSquaredEuclidean {V : Type*} (d : V → V → ℝ) : Prop :=
  ∃ (m : ℕ) (v : V → EuclideanSpace ℝ (Fin m)), ∀ x y, d x y = ‖v x - v y‖ ^ 2

/-- Definitional unfolding of `IsSquaredEuclidean`. -/
lemma isSquaredEuclidean_def {V : Type*} (d : V → V → ℝ) : IsSquaredEuclidean d =
    ∃ (m : ℕ) (v : V → EuclideanSpace ℝ (Fin m)), ∀ x y, d x y = ‖v x - v y‖ ^ 2 := by rfl

/-- Characterization of `IsSquaredEuclidean`. -/
lemma isSquaredEuclidean_iff {V : Type*} {d : V → V → ℝ} : IsSquaredEuclidean d ↔
    ∃ (m : ℕ) (v : V → EuclideanSpace ℝ (Fin m)), ∀ x y, d x y = ‖v x - v y‖ ^ 2 := by rfl

private lemma posSemidef_gram_of_innerProductSpace {V E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (v : V → E) {d : V → V → ℝ}
    (hd : ∀ x y, d x y = ‖v x - v y‖ ^ 2) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧ ∀ x y, d x y = X x x + X y y - 2 * X x y := by
  refine ⟨Matrix.gram ℝ v, Matrix.posSemidef_gram ℝ v, fun x y ↦ ?_⟩
  rw [hd x y, norm_sub_sq_real]; simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq]; ring

/-- Equivalence between squared Euclidean metrics on a finite vertex set `V` and positive
semidefinite Gram-matrix representations $d(x, y) = X_{xx} + X_{yy} - 2 X_{xy}$. -/
theorem isSquaredEuclidean_iff_posSemidef_gram {V : Type*} [Finite V] (d : V → V → ℝ) :
    IsSquaredEuclidean d ↔
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ ∀ x y, d x y = X x x + X y y - 2 * X x y := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨m, v, hv⟩; exact posSemidef_gram_of_innerProductSpace v hv
  · rintro ⟨X, hX, hd⟩
    let m : ℕ := Fintype.card V; let e : V ≃ Fin m := Fintype.equivFin V
    let hH := hX.isHermitian; let b := hH.eigenvectorBasis; let lam := hH.eigenvalues
    let v : V → EuclideanSpace ℝ (Fin m) := fun x ↦
      WithLp.toLp 2 fun j ↦ Real.sqrt (lam (e.symm j)) * b (e.symm j) x
    have hinner : ∀ x y : V, ⟪v x, v y⟫_ℝ = X x y := fun x y ↦ by
      have hspec := congr_fun (congr_fun hH.spectral_theorem x) y
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, RCLike.ofReal_real_eq_id,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
        at hspec
      have hsum_v : ⟪v x, v y⟫_ℝ = ∑ i : V, Real.sqrt (lam i) * b i y *
          (Real.sqrt (lam i) * b i x) := by
        rw [PiLp.inner_apply]; simp only [v, RCLike.inner_apply, conj_trivial]
        exact e.symm.sum_comp
          (fun i : V ↦ Real.sqrt (lam i) * b i y * (Real.sqrt (lam i) * b i x))
      rw [hsum_v, hspec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
        Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
      have hdiag : ∑ k : V, (if k = i then (b k x : ℝ) * (id ∘ lam) k else 0) = b i x * lam i :=
        by simp [Finset.sum_ite_eq']
      rw [hdiag]; calc
        Real.sqrt (lam i) * b i y * (Real.sqrt (lam i) * b i x)
            = (Real.sqrt (lam i) * Real.sqrt (lam i)) * (b i x * b i y) := by ring
        _ = b i x * lam i * b i y := by rw [hsq]; ring
    refine ⟨m, v, fun x y ↦ ?_⟩
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner x x, hinner y y, hinner x y, hd x y]; ring

/-- Any squared-norm distance realized in a real seminormed inner-product space on a finite vertex
set `V` is squared Euclidean. -/
theorem isSquaredEuclidean_of_innerProductSpace {V E : Type*} [Finite V]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (v : V → E) {d : V → V → ℝ}
    (hd : ∀ x y, d x y = ‖v x - v y‖ ^ 2) : IsSquaredEuclidean d :=
  (isSquaredEuclidean_iff_posSemidef_gram d).mpr (posSemidef_gram_of_innerProductSpace v hd)

/-- Equivalence between `IsSquaredEuclidean` on a finite vertex set `V` and squared-norm
embeddings into arbitrary real seminormed inner-product spaces in `Type`. -/
theorem isSquaredEuclidean_iff_innerProductSpace {V : Type*} [Finite V] (d : V → V → ℝ) :
    IsSquaredEuclidean d ↔
      ∃ (E : Type) (_ : SeminormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (v : V → E),
        ∀ x y, d x y = ‖v x - v y‖ ^ 2 := by
  refine ⟨fun ⟨m, v, hv⟩ ↦ ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, v, hv⟩, ?_⟩
  rintro ⟨E, _, _, v, hv⟩; exact isSquaredEuclidean_of_innerProductSpace v hv

/-- Feasibility for the Goemans–Linial SDP relaxation: `d` is squared Euclidean and satisfies all
triangle inequalities ($L_2^2$ metric). -/
@[expose] def IsGLFeasible {V : Type*} (d : V → V → ℝ) : Prop :=
  IsSquaredEuclidean d ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- Definitional unfolding of `IsGLFeasible`. -/
lemma isGLFeasible_def {V : Type*} (d : V → V → ℝ) :
    IsGLFeasible d = (IsSquaredEuclidean d ∧ ∀ x y z, d x z ≤ d x y + d y z) := by rfl

/-- Characterization of `IsGLFeasible`. -/
lemma isGLFeasible_iff {V : Type*} {d : V → V → ℝ} :
    IsGLFeasible d ↔ IsSquaredEuclidean d ∧ ∀ x y z, d x z ≤ d x y + d y z := by rfl

/-- Every Goemans–Linial feasible metric is a semimetric. -/
theorem IsGLFeasible.isSemimetric {V : Type*} {d : V → V → ℝ} (hd : IsGLFeasible d) :
    IsSemimetric d := by
  obtain ⟨⟨m, v, hv⟩, htri⟩ := hd
  exact ⟨fun x y ↦ hv x y ▸ sq_nonneg _, fun x ↦ by simp [hv x x],
    fun x y ↦ by rw [hv x y, hv y x, norm_sub_rev], htri⟩

/-- `IsGLFeasible d` is equivalent to `IsSquaredEuclidean d ∧ IsSemimetric d`. -/
theorem isGLFeasible_iff_isSquaredEuclidean_and_isSemimetric {V : Type*} {d : V → V → ℝ} :
    IsGLFeasible d ↔ IsSquaredEuclidean d ∧ IsSemimetric d :=
  ⟨fun h ↦ ⟨h.1, h.isSemimetric⟩, fun h ↦ ⟨h.1, h.2.2.2.2⟩⟩

/-- For every subset `A : Set V`, the cut metric `cutMetric A` is feasible for the Goemans–Linial
SDP relaxation. -/
theorem isGLFeasible_cutMetric {V : Type*} (A : Set V) : IsGLFeasible (cutMetric A) := by
  refine ⟨⟨1, fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ cutInd A x, fun x y ↦ ?_⟩,
    fun x y z ↦ abs_sub_le (cutInd A x) (cutInd A y) (cutInd A z)⟩
  rw [cutMetric_eq_sq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

namespace RegularMultigraph

section GoemansLinialSDP

variable {V : Type*} [Fintype V]

/-- Optimum value $\mathrm{GL}(H) = \inf \{N_H(d) / D(d) \mid d \text{ GL-feasible},\ D(d) > 0\}$
of the Goemans–Linial SDP relaxation on `H`. -/
noncomputable def glSDP (H : RegularMultigraph V) : ℝ :=
  sInf {r : ℝ | ∃ d : V → V → ℝ,
    IsGLFeasible d ∧ 0 < metricDenominator d ∧ r = H.metricNumerator d / metricDenominator d}

/-- Definitional unfolding of `RegularMultigraph.glSDP`. -/
lemma glSDP_def (H : RegularMultigraph V) : H.glSDP = sInf {r : ℝ | ∃ d : V → V → ℝ,
    IsGLFeasible d ∧ 0 < metricDenominator d ∧ r = H.metricNumerator d / metricDenominator d} :=
  by rfl
/-- Optimum value of the general semimetric Leighton–Rao relaxation on `H`. -/
noncomputable def metricRelaxation (H : RegularMultigraph V) : ℝ :=
  sInf {r : ℝ | ∃ d : V → V → ℝ,
    IsSemimetric d ∧ 0 < metricDenominator d ∧ r = H.metricNumerator d / metricDenominator d}

/-- Definitional unfolding of `RegularMultigraph.metricRelaxation`. -/
lemma metricRelaxation_def (H : RegularMultigraph V) : H.metricRelaxation = sInf {r : ℝ |
    ∃ d : V → V → ℝ, IsSemimetric d ∧ 0 < metricDenominator d ∧
      r = H.metricNumerator d / metricDenominator d} := by rfl

private lemma metric_ratio_nonneg (H : RegularMultigraph V) {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hD : 0 < metricDenominator d) :
    0 ≤ H.metricNumerator d / metricDenominator d :=
  div_nonneg (mul_nonneg (by positivity) <| Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (Nat.cast_nonneg _) (hd x y)) hD.le

/-- Any Goemans–Linial feasible metric `d` with `0 < metricDenominator d` upper-bounds `H.glSDP`. -/
theorem glSDP_le_of_isGLFeasible (H : RegularMultigraph V) {d : V → V → ℝ}
    (hd : IsGLFeasible d) (hD : 0 < metricDenominator d) :
    H.glSDP ≤ H.metricNumerator d / metricDenominator d :=
  csInf_le ⟨0, fun _ ⟨_, hd', hD', hr⟩ ↦ hr ▸ H.metric_ratio_nonneg hd'.isSemimetric.1 hD'⟩
    ⟨d, hd, hD, rfl⟩

private lemma exists_glFeasible_pos [Nontrivial V] :
    ∃ d : V → V → ℝ, IsGLFeasible d ∧ 0 < metricDenominator d := by
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne V
  have hA : IsNontrivialCut ({x₀} : Set V) :=
    ⟨⟨x₀, rfl⟩, fun hu ↦ hxy.symm (by simpa using (hu ▸ Set.mem_univ y₀ : y₀ ∈ ({x₀} : Set V)))⟩
  exact ⟨cutMetric {x₀}, isGLFeasible_cutMetric {x₀},
    cutDenominator_eq_metricDenominator_cutMetric ({x₀} : Set V) ▸ cutDenominator_pos_iff.mpr hA⟩

/-- On a nontrivial finite vertex set, the semimetric relaxation is at most `H.glSDP`. -/
theorem metricRelaxation_le_glSDP [Nontrivial V] (H : RegularMultigraph V) :
    H.metricRelaxation ≤ H.glSDP := by
  obtain ⟨d₀, hd₀, hD₀⟩ := exists_glFeasible_pos (V := V)
  refine csInf_le_csInf ⟨0, fun _ ⟨_, hd, hD, hr⟩ ↦ hr ▸ H.metric_ratio_nonneg hd.1 hD⟩
    ⟨H.metricNumerator d₀ / metricDenominator d₀, d₀, hd₀, hD₀, rfl⟩ ?_
  rintro r ⟨d, hd, hD, rfl⟩; exact ⟨d, hd.isSemimetric, hD, rfl⟩

/-- Spectral lower bound of the fundamental chain: $\lambda_2(H) \le \mathrm{GL}(H)$ on any
nontrivial finite vertex set. -/
theorem lambda2_le_glSDP [Nontrivial V] (H : RegularMultigraph V) :
    H.lambda2 ≤ H.glSDP := by
  obtain ⟨d₀, hd₀, hD₀⟩ := exists_glFeasible_pos (V := V)
  refine le_csInf ⟨H.metricNumerator d₀ / metricDenominator d₀, d₀, hd₀, hD₀, rfl⟩ ?_
  rintro r ⟨d, ⟨⟨m, v, hv⟩, _⟩, hD, rfl⟩
  have hcoord : ∀ x y : V, d x y = ∑ j : Fin m, (v x j - v y j) ^ 2 := fun x y ↦ by
    rw [hv x y, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hnum : H.metricNumerator d = ∑ j : Fin m, H.edgeSqVariation (fun x ↦ v x j) := by
    simp only [metricNumerator_def, edgeSqVariation_def, hcoord, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hden : metricDenominator d = ∑ j : Fin m, pairSqVariation (fun x ↦ v x j) := by
    simp only [metricDenominator_def, pairSqVariation_def, hcoord, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  refine (le_div_iff₀ hD).mpr ?_
  rw [hnum, hden, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ H.lambda2_mul_pairSqVariation_le (fun x ↦ v x j)

/-- Cut relaxation upper bound of the fundamental chain: $\mathrm{GL}(H) \le \psi(H)$ on any
nontrivial finite vertex set. -/
theorem glSDP_le_sparsestCut [Nontrivial V] (H : RegularMultigraph V) :
    H.glSDP ≤ H.sparsestCut := by
  obtain ⟨A₀, hA₀, _⟩ := H.exists_isNontrivialCut_cutSparsity_eq
  refine le_csInf ⟨H.cutSparsity A₀, A₀, hA₀, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  rw [H.cutSparsity_eq_metric_ratio]
  exact H.glSDP_le_of_isGLFeasible (isGLFeasible_cutMetric A)
    (cutDenominator_eq_metricDenominator_cutMetric A ▸ cutDenominator_pos_iff.mpr hA)

/-- For any connected regular multigraph on a nontrivial finite vertex set, `0 < H.glSDP`. -/
theorem glSDP_pos_of_isConnected [Nontrivial V] {H : RegularMultigraph V} (hconn : H.IsConnected) :
    0 < H.glSDP :=
  (H.lambda2_pos_iff_isConnected.mpr hconn).trans_le H.lambda2_le_glSDP

end GoemansLinialSDP

end RegularMultigraph

end Papers.arxiv_2609_05368
