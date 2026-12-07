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

public import Papers.arxiv_2609_05368.RegularMultigraph
public import Papers.arxiv_2609_05368.CharacterTheory
public import Papers.arxiv_2609_05368.PolygonThreshold

/-!
# Abelian Cayley Multigraphs, Character Diagonalization, and Quotient Rounding

This module formalizes the spectral theory, character-induced squared Euclidean geometry, and
lossless cyclic quotient rounding for finite Abelian Cayley multigraphs from `arXiv:2609.05368v1`
under standard Lean axioms:

1. **Abelian Cayley multigraphs**: construction of `cayleyMultigraph` for any nonempty symmetric
   generator multiset `S` on a finite Abelian group `Γ` (permitting `0 ∈ S` as self-loops so the
   same constructor models primal loopless Cayley graphs via `IsValidCayleyMultiset.cayley`, cyclic
   character quotients, and cyclically averaged walks), multiset random-walk operator and
   cut/metric numerator expectation identities, and subgroup-closure connectivity characterization.
2. **Character diagonalization**: normalized adjacency and Laplacian character eigenvalues
   `charAdjEigenvalue` and `charLapEigenvalue`, reality of symmetric generator expectations,
   orthonormal complex character eigenbasis `addCharBasis` of `Γ → ℂ`, and variational spectral gap
   formula expressing `lambda2` as the minimum of `charLapEigenvalue S χ` over nontrivial
   characters `χ ≠ 1`.
3. **Character metrics**: the unit-circle squared Euclidean semimetric
   `charMetric χ x y = ‖χ x - χ y‖ ^ 2`, pullback identity to the regular-polygon chordal distance
   `chordalDist (charImageCard χ)` along `charPhase χ`, explicit two-dimensional Euclidean
   realization `isSquaredEuclidean_charMetric`, and exact Rayleigh-type metric numerator,
   denominator, and objective ratio formulas (`2 * charLapEigenvalue S χ`, `2`, and
   `charLapEigenvalue S χ` for `χ ≠ 1`).
4. **Quotient rounding**: the cyclic character quotient multiset `quotientMultiset` and Cayley
   multigraph `quotientCayley` on `ZMod (charImageCard χ)`, fiber pullback cuts `charPullback χ B`,
   exact preservation of cut density, cut denominator, cut numerator, and uniform cut sparsity
   under `charPullback`, invariance of the fundamental character Laplacian eigenvalue on the
   quotient, the quotient rounding value `roundVal`, and the sandwich chain comparing the true
   sparsest cut, `roundVal`, and the kernel cut `charKer χ`.

## Main declarations

- `Papers.arxiv_2609_05368.cayleyMultigraph`,
  `Papers.arxiv_2609_05368.IsValidCayleyMultiset.cayley`,
  `Papers.arxiv_2609_05368.adjOp_cayleyMultigraph_apply`,
  `Papers.arxiv_2609_05368.adjOpComplex_cayleyMultigraph_apply`,
  `Papers.arxiv_2609_05368.metricNumerator_cayleyMultigraph`,
  `Papers.arxiv_2609_05368.metricNumerator_cayleyMultigraph_eq_sum_map`,
  `Papers.arxiv_2609_05368.cutNumerator_cayleyMultigraph`,
  `Papers.arxiv_2609_05368.isConnected_cayleyMultigraph_iff`
- `Papers.arxiv_2609_05368.charAdjEigenvalue`,
  `Papers.arxiv_2609_05368.charLapEigenvalue`,
  `Papers.arxiv_2609_05368.adjOpComplex_addChar`,
  `Papers.arxiv_2609_05368.lapOpComplex_addChar`,
  `Papers.arxiv_2609_05368.addCharBasis`,
  `Papers.arxiv_2609_05368.lambda2_cayleyMultigraph`,
  `Papers.arxiv_2609_05368.exists_ne_one_charLapEigenvalue_eq_lambda2`,
  `Papers.arxiv_2609_05368.charLapEigenvalue_ge_lambda2`
- `Papers.arxiv_2609_05368.charMetric`,
  `Papers.arxiv_2609_05368.charMetric_eq_chordalDist_charPhase`,
  `Papers.arxiv_2609_05368.isSquaredEuclidean_charMetric`,
  `Papers.arxiv_2609_05368.metricNumerator_charMetric`,
  `Papers.arxiv_2609_05368.metricDenominator_charMetric`,
  `Papers.arxiv_2609_05368.metric_ratio_charMetric`
- `Papers.arxiv_2609_05368.quotientMultiset`,
  `Papers.arxiv_2609_05368.quotientCayley`,
  `Papers.arxiv_2609_05368.charPullback`,
  `Papers.arxiv_2609_05368.cutDensity_charPullback`,
  `Papers.arxiv_2609_05368.cutDenominator_charPullback`,
  `Papers.arxiv_2609_05368.cutNumerator_charPullback`,
  `Papers.arxiv_2609_05368.cutSparsity_charPullback`,
  `Papers.arxiv_2609_05368.charLapEigenvalue_quotientMultiset`,
  `Papers.arxiv_2609_05368.roundVal`,
  `Papers.arxiv_2609_05368.isNontrivialCut_charKer`,
  `Papers.arxiv_2609_05368.sparsestCut_le_roundVal`,
  `Papers.arxiv_2609_05368.roundVal_le_cutSparsity_charKer`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 2.2 (Eq. (4)): `cutDensity_charKer`.
- Section 2.3 (Proposition 2.2, Eq. (5), Eq. (6)): `cayleyMultigraph`,
  `IsValidCayleyMultiset.cayley`, `adjOp_cayleyMultigraph_apply`,
  `adjOpComplex_cayleyMultigraph_apply`, `isConnected_cayleyMultigraph_iff`, `charAdjEigenvalue`,
  `charLapEigenvalue`, `adjOpComplex_addChar`, `lapOpComplex_addChar`, `addCharBasis`,
  `lambda2_cayleyMultigraph`, `exists_ne_one_charLapEigenvalue_eq_lambda2`,
  `charLapEigenvalue_ge_lambda2`.
- Section 2.4–2.5 (Eq. (8), Eq. (12)):
  `metricNumerator_cayleyMultigraph`, `metricNumerator_cayleyMultigraph_eq_sum_map`,
  `cutNumerator_cayleyMultigraph`.
- Section 2.6: `charMetric`,
  `charMetric_eq_chordalDist_charPhase`, `isSquaredEuclidean_charMetric`,
  `metricNumerator_charMetric`, `metricDenominator_charMetric`, `metric_ratio_charMetric`.
- Section 3: `quotientMultiset`,
  `quotientCayley`, `charPullback`, `isNontrivialCut_charPullback_iff`, `cutDensity_charPullback`,
  `cutDenominator_charPullback`, `cutNumerator_charPullback`, `cutSparsity_charPullback`,
  `charLapEigenvalue_quotientMultiset`, `roundVal`, `isNontrivialCut_charKer`,
  `sparsestCut_le_roundVal`, `roundVal_le_cutSparsity_charKer`.

## Formalization Notes

None.
-/

public section

open Module (Basis)
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_05368

/-! ### 1. Abelian Cayley Multigraphs and Random-Walk Expectations -/

section MultisetHelpers

private lemma sum_count_nsmul {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (S : Multiset α) (g : α → M) :
    (∑ a : α, S.count a • g a) = (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    have hcnt : ∀ a : α, (x ::ₘ T).count a • g a =
        (if a = x then g a else 0) + T.count a • g a := fun a ↦ by
      rw [Multiset.count_cons, add_nsmul]
      by_cases h : a = x <;> simp [h, add_comm]
    simp_rw [hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih,
      Multiset.map_cons, Multiset.sum_cons]

private lemma sum_count_eq_card {α : Type*} [Fintype α] [DecidableEq α] (S : Multiset α) :
    (∑ a : α, S.count a) = S.card := by
  simp

private lemma sum_count_sub_mul {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    [Semiring R] (S : Multiset Γ) (x : Γ) (h : Γ → R) :
    (∑ y : Γ, (S.count (y - x) : R) * h y) = (S.map fun s ↦ h (x + s)).sum := by
  have heq : (∑ y : Γ, (S.count (y - x) : R) * h y) =
      ∑ s : Γ, S.count s • h (x + s) := by
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ ?_
    simp [Equiv.subRight, add_comm, nsmul_eq_mul]
  rw [heq, sum_count_nsmul]

private lemma multiset_sum_mul {α R : Type*} [Semiring R] (c : R) (S : Multiset α) (f : α → R) :
    (S.map fun a ↦ c * f a).sum = c * (S.map f).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [ih, mul_add]

private lemma multiset_sum_sub {α G : Type*} [AddCommGroup G] (S : Multiset α) (f g : α → G) :
    (S.map fun a ↦ f a - g a).sum = (S.map f).sum - (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    abel

private lemma multiset_sum_neg {α G : Type*} [AddCommGroup G] (S : Multiset α) (f : α → G) :
    (S.map fun a ↦ -f a).sum = -(S.map f).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    abel

private lemma multiset_sum_const_real {α : Type*} (S : Multiset α) (c : ℝ) :
    (S.map fun _ ↦ c).sum = (S.card : ℝ) * c := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

private lemma finset_sum_multiset_map {α β M : Type*} [Fintype α] [AddCommMonoid M]
    (S : Multiset β) (g : α → β → M) :
    (∑ x : α, (S.map fun s ↦ g x s).sum) = (S.map fun s ↦ ∑ x : α, g x s).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s T ih => simp [Finset.sum_add_distrib, ih]

private lemma multiset_sum_le_sum {α : Type*} (S : Multiset α) {f g : α → ℝ}
    (hfg : ∀ s ∈ S, f s ≤ g s) : (S.map f).sum ≤ (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (hfg a (Multiset.mem_cons_self a T))
      (ih fun s hs ↦ hfg s (Multiset.mem_cons_of_mem hs))

private lemma multiset_re_sum {α : Type*} (S : Multiset α) (f : α → ℂ) :
    ((S.map f).sum).re = (S.map fun a ↦ (f a).re).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [ih]

private lemma multiset_im_sum {α : Type*} (S : Multiset α) (f : α → ℂ) :
    ((S.map f).sum).im = (S.map fun a ↦ (f a).im).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [ih]

end MultisetHelpers

section CayleyMultigraph

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Finite Abelian Cayley regular multigraph $\mathrm{Cay}(\Gamma, S)$ associated with a nonempty
symmetric multiset `S` of generators (allowing `0 ∈ S` as self-loops), with regularity degree
`S.card` and transition multiplicity from `x` to `y` equal to the multiplicity of `y - x` in `S`. -/
noncomputable def cayleyMultigraph (S : Multiset Γ) (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) : RegularMultigraph Γ where
  edgeMult x y :=
    let _ := Classical.decEq Γ
    S.count (y - x)
  degree := S.card
  degree_pos := by exact Multiset.card_pos.mpr hS_ne
  symm := by
    intro x y
    let _ := Classical.decEq Γ
    have hneg : -(y - x) = x - y := neg_sub y x
    simpa only [hneg] using (hS_symm.count_neg (y - x)).symm
  sum_edgeMult := by
    intro x
    let _ := Classical.decEq Γ
    have hshift : (∑ y : Γ, S.count (y - x)) = ∑ s : Γ, S.count s :=
      sum_sub_eq (fun s ↦ S.count s) x
    exact hshift.trans (sum_count_eq_card S)

/-- The regularity degree of `cayleyMultigraph S hS_ne hS_symm` equals `S.card`. -/
@[simp, grind =]
theorem degree_cayleyMultigraph (S : Multiset Γ) (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) :
    (cayleyMultigraph S hS_ne hS_symm).degree = S.card :=
  by rfl

/-- Transition multiplicity in `cayleyMultigraph S hS_ne hS_symm` equals `S.count (y - x)`. -/
theorem edgeMult_cayleyMultigraph [DecidableEq Γ] (S : Multiset Γ) (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (x y : Γ) :
    (cayleyMultigraph S hS_ne hS_symm).edgeMult x y = S.count (y - x) := by
  dsimp [cayleyMultigraph]
  congr!

/-- Directed transition `(x, y)` has positive multiplicity in `cayleyMultigraph S hS_ne hS_symm`
if and only if `y - x ∈ S`. -/
@[simp, grind =]
theorem edgeMult_cayleyMultigraph_pos_iff {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (x y : Γ) :
    0 < (cayleyMultigraph S hS_ne hS_symm).edgeMult x y ↔ y - x ∈ S := by
  classical
  rw [edgeMult_cayleyMultigraph, Multiset.count_pos]

/-- Directed transition `(x, y)` has zero multiplicity in `cayleyMultigraph S hS_ne hS_symm`
if and only if `y - x ∉ S`. -/
@[simp, grind =]
theorem edgeMult_cayleyMultigraph_eq_zero_iff {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (x y : Γ) :
    (cayleyMultigraph S hS_ne hS_symm).edgeMult x y = 0 ↔ y - x ∉ S := by
  classical
  rw [edgeMult_cayleyMultigraph, Multiset.count_eq_zero]

/-- Primal loopless Abelian Cayley multigraph associated with a valid generator multiset
`hS : IsValidCayleyMultiset S`. -/
@[expose] noncomputable def IsValidCayleyMultiset.cayley {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) : RegularMultigraph Γ :=
  cayleyMultigraph S hS.ne_zero hS.symm

/-- Definitional unfolding of `IsValidCayleyMultiset.cayley`. -/
theorem IsValidCayleyMultiset.cayley_def {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley = cayleyMultigraph S hS.ne_zero hS.symm :=
  by rfl

/-- The degree of `hS.cayley` equals `S.card`. -/
@[simp, grind =]
theorem IsValidCayleyMultiset.degree_cayley {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley.degree = S.card :=
  by rfl

/-- A primal Cayley multigraph built from `IsValidCayleyMultiset S` has no self-loops. -/
theorem IsValidCayleyMultiset.edgeMult_cayley_self {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (x : Γ) :
    hS.cayley.edgeMult x x = 0 := by
  rw [IsValidCayleyMultiset.cayley_def, edgeMult_cayleyMultigraph_eq_zero_iff, sub_self]
  exact hS.zero_notMem

/-- Multiset expectation formula for the real normalized adjacency operator on an Abelian Cayley
multigraph: $(A_G f)(x) = \frac{1}{|S|} \sum_{s \in S} f(x + s)$. -/
theorem adjOp_cayleyMultigraph_apply {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (f : Γ → ℝ) (x : Γ) :
    (cayleyMultigraph S hS_ne hS_symm).adjOp f x =
      (1 / (S.card : ℝ)) * (S.map fun s ↦ f (x + s)).sum := by
  classical
  rw [RegularMultigraph.adjOp_apply, degree_cayleyMultigraph]
  simp_rw [edgeMult_cayleyMultigraph]
  rw [sum_count_sub_mul]

/-- Multiset expectation formula for the real normalized Laplacian operator on an Abelian Cayley
multigraph. -/
theorem lapOp_cayleyMultigraph_apply {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (f : Γ → ℝ) (x : Γ) :
    (cayleyMultigraph S hS_ne hS_symm).lapOp f x =
      f x - (1 / (S.card : ℝ)) * (S.map fun s ↦ f (x + s)).sum := by
  rw [RegularMultigraph.lapOp_apply, adjOp_cayleyMultigraph_apply]

/-- Multiset expectation formula for the complex normalized adjacency operator on an Abelian Cayley
multigraph: $(A_G f)(x) = \frac{1}{|S|} \sum_{s \in S} f(x + s)$. -/
theorem adjOpComplex_cayleyMultigraph_apply {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (f : Γ → ℂ) (x : Γ) :
    (cayleyMultigraph S hS_ne hS_symm).adjOpComplex f x =
      (1 / (S.card : ℂ)) * (S.map fun s ↦ f (x + s)).sum := by
  classical
  rw [RegularMultigraph.adjOpComplex_apply, degree_cayleyMultigraph]
  simp_rw [edgeMult_cayleyMultigraph]
  rw [sum_count_sub_mul]

/-- Multiset expectation formula for the complex normalized Laplacian operator on an Abelian Cayley
multigraph. -/
theorem lapOpComplex_cayleyMultigraph_apply {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (f : Γ → ℂ) (x : Γ) :
    (cayleyMultigraph S hS_ne hS_symm).lapOpComplex f x =
      f x - (1 / (S.card : ℂ)) * (S.map fun s ↦ f (x + s)).sum := by
  rw [RegularMultigraph.lapOpComplex_apply, adjOpComplex_cayleyMultigraph_apply]

/-- Multiset expectation formula for the normalized edge squared variation on an Abelian Cayley
multigraph. -/
theorem edgeSqVariation_cayleyMultigraph {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (f : Γ → ℝ) :
    (cayleyMultigraph S hS_ne hS_symm).edgeSqVariation f =
      (1 / ((Fintype.card Γ : ℝ) * (S.card : ℝ))) *
        ∑ x : Γ, (S.map fun s ↦ (f x - f (x + s)) ^ 2).sum := by
  classical
  rw [RegularMultigraph.edgeSqVariation_def, degree_cayleyMultigraph]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [edgeMult_cayleyMultigraph]
  exact sum_count_sub_mul S x fun y ↦ (f x - f y) ^ 2

/-- Multiset expectation formula $N_G(d) = \frac{1}{|\Gamma| |S|} \sum_{x \in \Gamma}
\sum_{s \in S} d(x, x + s)$ for the metric numerator on an Abelian Cayley multigraph. -/
theorem metricNumerator_cayleyMultigraph {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (d : Γ → Γ → ℝ) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator d =
      (1 / ((Fintype.card Γ : ℝ) * (S.card : ℝ))) *
        ∑ x : Γ, (S.map fun s ↦ d x (x + s)).sum := by
  classical
  rw [RegularMultigraph.metricNumerator_def, degree_cayleyMultigraph]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [edgeMult_cayleyMultigraph]
  exact sum_count_sub_mul S x (d x)

/-- Iterated expectation formula $N_G(d) = \frac{1}{|S|} \sum_{s \in S} \frac{1}{|\Gamma|}
\sum_{x \in \Gamma} d(x, x + s)$ grouping the metric numerator by generator direction `s ∈ S`. -/
theorem metricNumerator_cayleyMultigraph_eq_sum_map {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (d : Γ → Γ → ℝ) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator d =
      (1 / (S.card : ℝ)) *
        (S.map fun s ↦ (1 / (Fintype.card Γ : ℝ)) * ∑ x : Γ, d x (x + s)).sum := by
  rw [metricNumerator_cayleyMultigraph, finset_sum_multiset_map, multiset_sum_mul]
  ring

/-- Multiset expectation formula $N_G(A) = \frac{1}{|\Gamma| |S|} \sum_{x \in \Gamma}
\sum_{s \in S} d_A(x, x + s)$ for the cut edge-crossing probability on an Abelian Cayley
multigraph. -/
theorem cutNumerator_cayleyMultigraph {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (A : Set Γ) :
    (cayleyMultigraph S hS_ne hS_symm).cutNumerator A =
      (1 / ((Fintype.card Γ : ℝ) * (S.card : ℝ))) *
        ∑ x : Γ, (S.map fun s ↦ cutMetric A x (x + s)).sum := by
  rw [(cayleyMultigraph S hS_ne hS_symm).cutNumerator_eq_metricNumerator_cutMetric,
    metricNumerator_cayleyMultigraph]

/-- Subgroup generation characterization of walk connectivity: `cayleyMultigraph S hS_ne hS_symm`
is connected if and only if the support `{s : Γ | s ∈ S}` generates the whole group `Γ`. -/
theorem isConnected_cayleyMultigraph_iff {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) :
    (cayleyMultigraph S hS_ne hS_symm).IsConnected ↔
      AddSubgroup.closure {s : Γ | s ∈ S} = ⊤ := by
  let R : Γ → Γ → Prop := fun u v ↦ v - u ∈ S
  have hR_eq : (fun u v : Γ ↦ 0 < (cayleyMultigraph S hS_ne hS_symm).edgeMult u v) = R := by
    ext u v
    exact edgeMult_cayleyMultigraph_pos_iff hS_ne hS_symm u v
  have hRT_symm : ∀ {u v : Γ}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hlast ih =>
      have hrev : R c b := by
        change b - c ∈ S
        rw [← neg_sub c b]
        exact hS_symm.neg_mem_iff.mpr hlast
      exact (Relation.ReflTransGen.single hrev).trans ih
  let Hsub : AddSubgroup Γ :=
    { carrier := {g : Γ | ∀ x : Γ, Relation.ReflTransGen R x (x + g)}
      zero_mem' := fun x ↦ by simp [Relation.ReflTransGen.refl]
      add_mem' := fun {a b} ha hb x ↦
        (ha x).trans (by simpa only [add_assoc] using hb (x + a))
      neg_mem' := fun {a} ha x ↦ by
        have hstep := ha (x - a)
        rw [sub_add_cancel] at hstep
        simpa only [sub_eq_add_neg] using hRT_symm hstep }
  have hclosure_le : AddSubgroup.closure {s : Γ | s ∈ S} ≤ Hsub :=
    (AddSubgroup.closure_le (K := Hsub)).mpr fun s hs x ↦
      Relation.ReflTransGen.single (by simpa [R] using hs)
  have hreach_mem : ∀ x y : Γ, Relation.ReflTransGen R x y →
      y - x ∈ AddSubgroup.closure {s : Γ | s ∈ S} := by
    intro x y hxy
    induction hxy with
    | refl => simp
    | tail _ hlast ih =>
      have hmem : _ ∈ AddSubgroup.closure {s : Γ | s ∈ S} :=
        AddSubgroup.subset_closure hlast
      have hsum := (AddSubgroup.closure {s : Γ | s ∈ S}).add_mem hmem ih
      simpa only [sub_add_sub_cancel] using hsum
  rw [RegularMultigraph.isConnected_iff, hR_eq, AddSubgroup.eq_top_iff']
  constructor
  · intro hconn g
    simpa using hreach_mem 0 g (hconn 0 g)
  · intro htop x y
    have hyx : y - x ∈ Hsub := hclosure_le (htop (y - x))
    simpa only [add_sub_cancel] using hyx x

end CayleyMultigraph

/-! ### 2. Character Diagonalization and Spectral Gap Formula -/

section CharacterEigenvalues

variable {Γ : Type*} [AddCommGroup Γ]

/-- Normalized adjacency eigenvalue $a_\chi(G) = \frac{1}{|S|} \sum_{s \in S} \mathrm{Re}\,\chi(s)$
associated with a multiset `S` and complex additive character `χ`. -/
noncomputable def charAdjEigenvalue (S : Multiset Γ) (χ : AddChar Γ ℂ) : ℝ :=
  (1 / (S.card : ℝ)) * (S.map fun s ↦ (χ s).re).sum

/-- Definitional unfolding of `charAdjEigenvalue`. -/
theorem charAdjEigenvalue_def (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charAdjEigenvalue S χ = (1 / (S.card : ℝ)) * (S.map fun s ↦ (χ s).re).sum :=
  by rfl

/-- Normalized Laplacian eigenvalue $\lambda_\chi(G) = 1 - a_\chi(G)$ associated with `S` and
`χ`. -/
noncomputable def charLapEigenvalue (S : Multiset Γ) (χ : AddChar Γ ℂ) : ℝ :=
  1 - charAdjEigenvalue S χ

/-- Definitional unfolding of `charLapEigenvalue`. -/
theorem charLapEigenvalue_def (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charLapEigenvalue S χ = 1 - charAdjEigenvalue S χ :=
  by rfl

/-- Explicit real-part expectation formula for `charLapEigenvalue`. -/
theorem charLapEigenvalue_eq_one_sub_re (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charLapEigenvalue S χ = 1 - (1 / (S.card : ℝ)) * (S.map fun s ↦ (χ s).re).sum :=
  by rfl

/-- On any nonempty multiset `S`, the trivial character `1` has normalized adjacency eigenvalue
`1`. -/
@[simp, grind =]
theorem charAdjEigenvalue_one {S : Multiset Γ} (hS_ne : S ≠ 0) :
    charAdjEigenvalue S (1 : AddChar Γ ℂ) = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS_ne).ne'
  rw [charAdjEigenvalue_def]
  have hmap : (S.map fun s : Γ ↦ ((1 : AddChar Γ ℂ) s).re).sum = (S.card : ℝ) := by
    simp
  rw [hmap, one_div, inv_mul_cancel₀ hcard]

/-- On any nonempty multiset `S`, the trivial character `1` has normalized Laplacian eigenvalue
`0`. -/
@[simp, grind =]
theorem charLapEigenvalue_one {S : Multiset Γ} (hS_ne : S ≠ 0) :
    charLapEigenvalue S (1 : AddChar Γ ℂ) = 0 := by
  rw [charLapEigenvalue_def, charAdjEigenvalue_one hS_ne, sub_self]

end CharacterEigenvalues

section CharacterBoundsAndReality

variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]

/-- On a finite Abelian group, `charAdjEigenvalue S χ` always lies in `[-1, 1]`. -/
theorem charAdjEigenvalue_mem_Icc (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    -1 ≤ charAdjEigenvalue S χ ∧ charAdjEigenvalue S χ ≤ 1 := by
  rcases eq_or_ne S 0 with rfl | hS_ne
  · simp [charAdjEigenvalue_def]
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hS_ne)
    have hre_le : ∀ s ∈ S, (χ s).re ≤ (1 : ℝ) := fun s _ ↦
      (le_abs_self _).trans ((Complex.abs_re_le_norm (χ s)).trans_eq (norm_addChar_eq_one χ s))
    have hre_ge : ∀ s ∈ S, (-1 : ℝ) ≤ (χ s).re := fun s _ ↦ by
      have habs : |(χ s).re| ≤ 1 :=
        (Complex.abs_re_le_norm (χ s)).trans_eq (norm_addChar_eq_one χ s)
      exact neg_le_of_abs_le habs
    have hsum_upper : (S.map fun s ↦ (χ s).re).sum ≤ (S.card : ℝ) := by
      simpa [multiset_sum_const_real] using multiset_sum_le_sum S hre_le
    have hsum_lower : -(S.card : ℝ) ≤ (S.map fun s ↦ (χ s).re).sum := by
      simpa [multiset_sum_const_real] using multiset_sum_le_sum S hre_ge
    rw [charAdjEigenvalue_def]
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hsum_lower
        (by positivity : (0 : ℝ) ≤ 1 / (S.card : ℝ))
      have h1 : (1 / (S.card : ℝ)) * (-(S.card : ℝ)) = -1 := by
        field_simp [hcard_pos.ne']
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hsum_upper
        (by positivity : (0 : ℝ) ≤ 1 / (S.card : ℝ))
      have h1 : (1 / (S.card : ℝ)) * (S.card : ℝ) = 1 := one_div_mul_cancel hcard_pos.ne'
      linarith

/-- On a finite Abelian group, `charLapEigenvalue S χ` lies in `[0, 2]`. -/
theorem charLapEigenvalue_bounds (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    0 ≤ charLapEigenvalue S χ ∧ charLapEigenvalue S χ ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := charAdjEigenvalue_mem_Icc S χ
  rw [charLapEigenvalue_def]
  exact ⟨by linarith, by linarith⟩

/-- Every character normalized Laplacian eigenvalue on a finite Abelian group is nonnegative. -/
theorem charLapEigenvalue_nonneg (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    0 ≤ charLapEigenvalue S χ :=
  (charLapEigenvalue_bounds S χ).1

/-- Every character normalized Laplacian eigenvalue on a finite Abelian group is at most `2`. -/
theorem charLapEigenvalue_le_two (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charLapEigenvalue S χ ≤ 2 :=
  (charLapEigenvalue_bounds S χ).2

/-- For a symmetric multiset `S` on a finite Abelian group, the complex generator expectation
$\frac{1}{|S|} \sum_{s \in S} \chi(s)$ is real and equals `(charAdjEigenvalue S χ : ℂ)`. -/
theorem charAdjEigenvalue_coe_eq {S : Multiset Γ} (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    (1 / (S.card : ℂ)) * (S.map fun s ↦ χ s).sum = (charAdjEigenvalue S χ : ℂ) := by
  have him0 : (S.map fun s ↦ (χ s).im).sum = 0 := by
    have hsym := congrArg Multiset.sum (hS_symm.map_neg_fun fun s ↦ (χ s).im)
    simp_rw [addChar_im_neg] at hsym
    rw [multiset_sum_neg] at hsym
    linarith
  have hsum_eq : (S.map fun s ↦ χ s).sum = (((S.map fun s ↦ (χ s).re).sum : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [multiset_re_sum, Complex.ofReal_re]
    · rw [multiset_im_sum, him0, Complex.ofReal_im]
  rw [hsum_eq, charAdjEigenvalue_def]
  push_cast
  ring

end CharacterBoundsAndReality

section CharacterDiagonalization

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Every complex character `χ` is an eigenfunction of `adjOpComplex` on `cayleyMultigraph` with
real eigenvalue `charAdjEigenvalue S χ`. -/
theorem adjOpComplex_addChar {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    (cayleyMultigraph S hS_ne hS_symm).adjOpComplex (χ : Γ → ℂ) =
      (charAdjEigenvalue S χ : ℂ) • (χ : Γ → ℂ) := by
  ext x
  rw [adjOpComplex_cayleyMultigraph_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (S.map fun s ↦ χ (x + s)).sum = χ x * (S.map fun s ↦ χ s).sum := by
    simp_rw [χ.map_add_eq_mul x]
    exact multiset_sum_mul (χ x) S χ
  rw [hmul, ← mul_assoc, mul_comm (1 / (S.card : ℂ)) (χ x), mul_assoc,
    charAdjEigenvalue_coe_eq hS_symm χ, mul_comm]

/-- Every complex character `χ` is an eigenfunction of `lapOpComplex` on `cayleyMultigraph` with
real eigenvalue `charLapEigenvalue S χ`. -/
theorem lapOpComplex_addChar {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    (cayleyMultigraph S hS_ne hS_symm).lapOpComplex (χ : Γ → ℂ) =
      (charLapEigenvalue S χ : ℂ) • (χ : Γ → ℂ) := by
  ext x
  rw [RegularMultigraph.lapOpComplex_apply, congr_fun (adjOpComplex_addChar hS_ne hS_symm χ) x,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, charLapEigenvalue_def]
  push_cast
  ring

end CharacterDiagonalization

section LinearIndependentAddChar

/-- Complex additive characters of a finite Abelian group `Γ` are linearly independent over `ℂ`
inside `Γ → ℂ`. -/
theorem linearIndependent_addChar {Γ : Type*} [AddCommGroup Γ] [Finite Γ] :
    LinearIndependent ℂ (fun χ : AddChar Γ ℂ ↦ (χ : Γ → ℂ)) := by
  classical
  cases nonempty_fintype Γ
  rw [Fintype.linearIndependent_iff]
  intro c hc χ₀
  have hcard_ne : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hzero : ∑ x : Γ, (∑ χ : AddChar Γ ℂ, c χ • (χ : Γ → ℂ)) x * starRingEnd ℂ (χ₀ x) = 0 := by
    rw [hc]
    simp
  have horth : ∑ x : Γ, (∑ χ : AddChar Γ ℂ, c χ • (χ : Γ → ℂ)) x * starRingEnd ℂ (χ₀ x) =
      c χ₀ * (Fintype.card Γ : ℂ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ χ : AddChar Γ ℂ,
        (∑ x : Γ, c χ * χ x * starRingEnd ℂ (χ₀ x)) =
          c χ * ∑ x : Γ, χ x * starRingEnd ℂ (χ₀ x) := fun χ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm, sum_mul_conj_addChar, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  exact (mul_eq_zero.mp (hzero ▸ horth).symm).resolve_right hcard_ne

end LinearIndependentAddChar

section AddCharBasis

variable (Γ : Type*) [AddCommGroup Γ] [Fintype Γ]

/-- Canonical complex basis of `Γ → ℂ` formed by the additive characters `AddChar Γ ℂ` of a finite
Abelian group `Γ`. -/
noncomputable def addCharBasis : Basis (AddChar Γ ℂ) ℂ (Γ → ℂ) :=
  Basis.mk (v := fun χ : AddChar Γ ℂ ↦ (χ : Γ → ℂ))
    (by exact linearIndependent_addChar)
    (by
      exact (linearIndependent_addChar.span_eq_top_of_card_eq_finrank'
        (by simp [card_addChar_eq Γ])).ge)

end AddCharBasis

section CharacterBasisAndLambda2

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Evaluating `addCharBasis Γ` at `χ` yields the underlying complex function `(χ : Γ → ℂ)`. -/
@[simp, grind =]
theorem addCharBasis_apply (χ : AddChar Γ ℂ) :
    addCharBasis Γ χ = (χ : Γ → ℂ) := by
  dsimp [addCharBasis]
  rw [Basis.coe_mk]

/-- Spectral diagonalization formula for $\lambda_2$ on an Abelian Cayley multigraph: on any
nontrivial finite Abelian group `Γ`, $\lambda_2$ equals the infimum of `charLapEigenvalue S χ`
over all nontrivial characters `χ ≠ 1`. -/
theorem lambda2_cayleyMultigraph [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) :
    (cayleyMultigraph S hS_ne hS_symm).lambda2 =
      sInf {r : ℝ | ∃ χ : AddChar Γ ℂ, χ ≠ 1 ∧ r = charLapEigenvalue S χ} := by
  refine (cayleyMultigraph S hS_ne hS_symm).lambda2_eq_sInf_of_complex_eigenbasis
    (1 : AddChar Γ ℂ) (addCharBasis Γ) (charLapEigenvalue S) ?_ ?_ ?_ ?_
  · ext x
    simp
  · intro χ hχ
    rw [addCharBasis_apply]
    exact sum_addChar_eq_zero_of_ne_one hχ
  · intro χ₁ χ₂ hne
    rw [addCharBasis_apply, addCharBasis_apply, sum_mul_conj_addChar]
    simp [hne]
  · intro χ
    rw [addCharBasis_apply]
    exact lapOpComplex_addChar hS_ne hS_symm χ

/-- Attainment of $\lambda_2$ by a nontrivial character on an Abelian Cayley multigraph: on any
nontrivial finite Abelian group `Γ`, there exists `χ ≠ 1` with
`(cayleyMultigraph S hS_ne hS_symm).lambda2 = charLapEigenvalue S χ`. -/
theorem exists_ne_one_charLapEigenvalue_eq_lambda2 [Nontrivial Γ] {S : Multiset Γ}
    (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) :
    ∃ χ : AddChar Γ ℂ, χ ≠ 1 ∧
      (cayleyMultigraph S hS_ne hS_symm).lambda2 = charLapEigenvalue S χ := by
  refine (cayleyMultigraph S hS_ne hS_symm).exists_ne_lambda2_eq_of_complex_eigenbasis
    (1 : AddChar Γ ℂ) (addCharBasis Γ) (charLapEigenvalue S) ?_ ?_ ?_ ?_
  · ext x
    simp
  · intro χ hχ
    rw [addCharBasis_apply]
    exact sum_addChar_eq_zero_of_ne_one hχ
  · intro χ₁ χ₂ hne
    rw [addCharBasis_apply, addCharBasis_apply, sum_mul_conj_addChar]
    simp [hne]
  · intro χ
    rw [addCharBasis_apply]
    exact lapOpComplex_addChar hS_ne hS_symm χ

/-- Every nontrivial character eigenvalue `charLapEigenvalue S χ` (`χ ≠ 1`) is bounded below by
`(cayleyMultigraph S hS_ne hS_symm).lambda2`. -/
theorem charLapEigenvalue_ge_lambda2 [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    (cayleyMultigraph S hS_ne hS_symm).lambda2 ≤ charLapEigenvalue S χ := by
  rw [lambda2_cayleyMultigraph hS_ne hS_symm]
  exact csInf_le ⟨0, fun _ ⟨ψ, _, hr⟩ ↦ hr ▸ charLapEigenvalue_nonneg S ψ⟩ ⟨χ, hχ, rfl⟩

/-- Spectral positivity and subgroup generation equivalence on a nontrivial finite Abelian group:
`0 < (cayleyMultigraph S hS_ne hS_symm).lambda2` holds if and only if `{s : Γ | s ∈ S}` generates
`Γ`. -/
theorem lambda2_cayleyMultigraph_pos_iff [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) :
    0 < (cayleyMultigraph S hS_ne hS_symm).lambda2 ↔
      AddSubgroup.closure {s : Γ | s ∈ S} = ⊤ := by
  rw [(cayleyMultigraph S hS_ne hS_symm).lambda2_pos_iff_isConnected,
    isConnected_cayleyMultigraph_iff]

/-- For a valid primal Cayley generator multiset `hS : IsValidCayleyMultiset S`, the spectral gap
`hS.cayley.lambda2` is the infimum of `charLapEigenvalue S χ` over nontrivial characters `χ ≠ 1`
(discharging `Nontrivial Γ` automatically from `hS`). -/
theorem IsValidCayleyMultiset.lambda2_cayley {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley.lambda2 = sInf {r : ℝ | ∃ χ : AddChar Γ ℂ, χ ≠ 1 ∧ r = charLapEigenvalue S χ} := by
  have := hS.nontrivial
  exact lambda2_cayleyMultigraph hS.ne_zero hS.symm

/-- For a valid primal Cayley generator multiset `hS : IsValidCayleyMultiset S`, some nontrivial
character `χ ≠ 1` attains `hS.cayley.lambda2 = charLapEigenvalue S χ`. -/
theorem IsValidCayleyMultiset.exists_ne_one_charLapEigenvalue_eq_lambda2 {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) :
    ∃ χ : AddChar Γ ℂ, χ ≠ 1 ∧ hS.cayley.lambda2 = charLapEigenvalue S χ := by
  have := hS.nontrivial
  exact Papers.arxiv_2609_05368.exists_ne_one_charLapEigenvalue_eq_lambda2 hS.ne_zero hS.symm

/-- For a valid primal Cayley generator multiset `hS : IsValidCayleyMultiset S`, every nontrivial
character `χ ≠ 1` satisfies `hS.cayley.lambda2 ≤ charLapEigenvalue S χ`. -/
theorem IsValidCayleyMultiset.charLapEigenvalue_ge_lambda2 {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    hS.cayley.lambda2 ≤ charLapEigenvalue S χ := by
  have := hS.nontrivial
  exact Papers.arxiv_2609_05368.charLapEigenvalue_ge_lambda2 hS.ne_zero hS.symm hχ

end CharacterBasisAndLambda2

/-! ### 3. Character Metrics and Exact Spectral Objective Ratio -/

section CharacterMetricBasic

variable {Γ : Type*} [AddCommGroup Γ]

/-- Squared Euclidean character semimetric $d_\chi(x, y) = |\chi(x) - \chi(y)|^2$ induced on `Γ`
by a complex additive character `χ`. -/
noncomputable def charMetric (χ : AddChar Γ ℂ) (x y : Γ) : ℝ :=
  ‖χ x - χ y‖ ^ 2

/-- Definitional unfolding of `charMetric`. -/
theorem charMetric_def (χ : AddChar Γ ℂ) :
    charMetric χ = fun x y ↦ ‖χ x - χ y‖ ^ 2 :=
  by rfl

/-- Pointwise evaluation of `charMetric`. -/
@[simp, grind =]
theorem charMetric_apply (χ : AddChar Γ ℂ) (x y : Γ) :
    charMetric χ x y = ‖χ x - χ y‖ ^ 2 :=
  by rfl

/-- `charMetric χ` vanishes on the diagonal. -/
theorem charMetric_self (χ : AddChar Γ ℂ) (x : Γ) : charMetric χ x x = 0 := by
  simp

/-- `charMetric χ` is symmetric. -/
theorem charMetric_comm (χ : AddChar Γ ℂ) (x y : Γ) :
    charMetric χ x y = charMetric χ y x := by
  rw [charMetric_apply, charMetric_apply, norm_sub_rev]

/-- `charMetric χ` is nonnegative everywhere. -/
theorem charMetric_nonneg (χ : AddChar Γ ℂ) (x y : Γ) : 0 ≤ charMetric χ x y :=
  sq_nonneg _

/-- Every character metric `charMetric χ` is squared Euclidean, realized explicitly by the
two-dimensional real coordinate embedding
$x \mapsto (\mathrm{Re}\,\chi(x), \mathrm{Im}\,\chi(x))$. -/
theorem isSquaredEuclidean_charMetric (χ : AddChar Γ ℂ) :
    IsSquaredEuclidean (charMetric χ) := by
  let v : Γ → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ if i.val = 0 then (χ x).re else (χ x).im
  refine ⟨2, v, fun x y ↦ ?_⟩
  rw [charMetric_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [v, PiLp.sub_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

end CharacterMetricBasic

section CharacterMetricFiniteGroup

variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]

/-- Real-part cosine identity $d_\chi(x, y) = 2 (1 - \mathrm{Re}\,\chi(y - x))$ for a character
metric on a finite Abelian group. -/
theorem charMetric_eq_two_mul_one_sub_re (χ : AddChar Γ ℂ) (x y : Γ) :
    charMetric χ x y = 2 * (1 - (χ (y - x)).re) := by
  cases nonempty_fintype Γ
  rw [charMetric_apply, ← stdAddChar_charPhase χ x, ← stdAddChar_charPhase χ y, ← chordalDist_def,
    chordalDist_eq_two_mul_one_sub_re, ← map_sub, stdAddChar_charPhase]

/-- Translation invariance of `charMetric χ` on the right on a finite Abelian group. -/
theorem charMetric_add_right (χ : AddChar Γ ℂ) (x y z : Γ) :
    charMetric χ (x + z) (y + z) = charMetric χ x y := by
  rw [charMetric_eq_two_mul_one_sub_re, charMetric_eq_two_mul_one_sub_re, add_sub_add_right_eq_sub]

/-- Translation invariance of `charMetric χ` on the left on a finite Abelian group. -/
theorem charMetric_add_left (χ : AddChar Γ ℂ) (z x y : Γ) :
    charMetric χ (z + x) (z + y) = charMetric χ x y := by
  rw [add_comm z x, add_comm z y, charMetric_add_right]

end CharacterMetricFiniteGroup

section CharacterMetricFinite

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Pulling back the regular-polygon squared chordal distance `chordalDist (charImageCard χ)` along
`charPhase χ` recovers `charMetric χ`. -/
theorem charMetric_eq_chordalDist_charPhase (χ : AddChar Γ ℂ) (x y : Γ) :
    charMetric χ x y = chordalDist (charImageCard χ) (charPhase χ x) (charPhase χ y) := by
  rw [charMetric_apply, chordalDist_def, stdAddChar_charPhase, stdAddChar_charPhase]

/-- Exact spectral formula $N_G(d_\chi) = 2 \lambda_\chi(G)$ for the metric numerator of any
character metric `charMetric χ` on an Abelian Cayley multigraph. -/
theorem metricNumerator_charMetric {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator (charMetric χ) =
      2 * charLapEigenvalue S χ := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS_ne).ne'
  rw [metricNumerator_cayleyMultigraph]
  have hstep : ∀ x : Γ, (S.map fun s ↦ charMetric χ x (x + s)).sum =
      2 * (S.card : ℝ) - 2 * (S.map fun s ↦ (χ s).re).sum := fun x ↦ by
    have hpt : (fun s : Γ ↦ charMetric χ x (x + s)) = fun s ↦ 2 - 2 * (χ s).re := by
      ext s
      rw [charMetric_eq_two_mul_one_sub_re, add_sub_cancel_left]
      ring
    rw [hpt, multiset_sum_sub, multiset_sum_const_real, multiset_sum_mul]
    ring
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [charLapEigenvalue_def, charAdjEigenvalue_def]
  field_simp

/-- For every nontrivial character `χ ≠ 1`, the uniform all-pairs denominator of `charMetric χ`
equals `2`. -/
theorem metricDenominator_charMetric {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    metricDenominator (charMetric χ) = 2 := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_re : ∑ u : Γ, (χ u).re = 0 := by
    simpa [Complex.re_sum] using congrArg Complex.re (sum_addChar_eq_zero_of_ne_one hχ)
  rw [metricDenominator_def]
  have hinner : ∀ x : Γ, ∑ y : Γ, charMetric χ x y = 2 * (Fintype.card Γ : ℝ) := fun x ↦ by
    simp_rw [charMetric_eq_two_mul_one_sub_re]
    rw [sum_sub_eq (fun u ↦ 2 * (1 - (χ u).re)) x]
    have hexp : ∀ u : Γ, 2 * (1 - (χ u).re) = (2 : ℝ) - 2 * (χ u).re := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_re]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- For every nontrivial character `χ ≠ 1`, the metric objective ratio $N_G(d_\chi) / D(d_\chi)$
equals the character Laplacian eigenvalue `charLapEigenvalue S χ`. -/
theorem metric_ratio_charMetric {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator (charMetric χ) /
      metricDenominator (charMetric χ) = charLapEigenvalue S χ := by
  rw [metricNumerator_charMetric hS_ne hS_symm χ, metricDenominator_charMetric hχ]
  ring

end CharacterMetricFinite

/-! ### 4. Quotient Rounding, Exact Pullback Identity, and Kernel Chain -/

section QuotientRounding

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Pushforward generator multiset $\{a_s : s \in S\}$ in `ZMod (charImageCard χ)` along the
canonical phase homomorphism `charPhase χ` (retaining multiplicities and `0` as self-loops). -/
noncomputable def quotientMultiset (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    Multiset (ZMod (charImageCard χ)) :=
  S.map (charPhase χ)

/-- Definitional unfolding of `quotientMultiset`. -/
theorem quotientMultiset_def (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    quotientMultiset S χ = S.map (charPhase χ) :=
  by rfl

/-- `quotientMultiset S χ` has the same cardinality (degree) as `S`. -/
@[simp, grind =]
theorem card_quotientMultiset (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    (quotientMultiset S χ).card = S.card :=
  Multiset.card_map _ _

/-- Membership characterization for `quotientMultiset S χ`. -/
@[simp, grind =]
theorem mem_quotientMultiset_iff {S : Multiset Γ} {χ : AddChar Γ ℂ}
    {a : ZMod (charImageCard χ)} :
    a ∈ quotientMultiset S χ ↔ ∃ s ∈ S, charPhase χ s = a :=
  Multiset.mem_map

/-- Pushing a nonempty multiset `S` forward to `ZMod (charImageCard χ)` yields a nonempty
multiset. -/
theorem quotientMultiset_ne_zero {S : Multiset Γ} (hS_ne : S ≠ 0) (χ : AddChar Γ ℂ) :
    quotientMultiset S χ ≠ 0 := by
  rw [← Multiset.card_pos, card_quotientMultiset]
  exact Multiset.card_pos.mpr hS_ne

/-- Pushing a symmetric multiset `S` forward along `charPhase χ` preserves symmetry. -/
theorem isSymmMultiset_quotientMultiset {S : Multiset Γ} (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    IsSymmMultiset (quotientMultiset S χ) :=
  hS_symm.map_addMonoidHom (charPhase χ)

/-- Cyclic character quotient Cayley multigraph
$Q_\chi = \mathrm{Cay}(\mathbb{Z}_q, \{a_s : s \in S\})$ on `ZMod (charImageCard χ)` associated with
`S` and `χ`. -/
noncomputable def quotientCayley (S : Multiset Γ) (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) : RegularMultigraph (ZMod (charImageCard χ)) :=
  cayleyMultigraph (quotientMultiset S χ) (quotientMultiset_ne_zero hS_ne χ)
    (isSymmMultiset_quotientMultiset hS_symm χ)

/-- Definitional unfolding of `quotientCayley`. -/
theorem quotientCayley_def (S : Multiset Γ) (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    quotientCayley S hS_ne hS_symm χ =
      cayleyMultigraph (quotientMultiset S χ) (quotientMultiset_ne_zero hS_ne χ)
        (isSymmMultiset_quotientMultiset hS_symm χ) :=
  by rfl

/-- The regularity degree of `quotientCayley S hS_ne hS_symm χ` equals `S.card`. -/
@[simp, grind =]
theorem degree_quotientCayley (S : Multiset Γ) (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    (quotientCayley S hS_ne hS_symm χ).degree = S.card :=
  Multiset.card_map _ _

/-- The fundamental character `ZMod.stdAddChar` on `quotientMultiset S χ` has the same normalized
adjacency eigenvalue as `χ` on `S`. -/
theorem charAdjEigenvalue_quotientMultiset (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charAdjEigenvalue (quotientMultiset S χ) ZMod.stdAddChar = charAdjEigenvalue S χ := by
  rw [charAdjEigenvalue_def, charAdjEigenvalue_def, quotientMultiset_def, Multiset.card_map,
    Multiset.map_map]
  simp only [Function.comp_def, stdAddChar_charPhase]

/-- The fundamental character `ZMod.stdAddChar` on `quotientMultiset S χ` has the same normalized
Laplacian eigenvalue as `χ` on `S`. -/
theorem charLapEigenvalue_quotientMultiset (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charLapEigenvalue (quotientMultiset S χ) ZMod.stdAddChar = charLapEigenvalue S χ := by
  rw [charLapEigenvalue_def, charLapEigenvalue_def, charAdjEigenvalue_quotientMultiset]

/-- Pullback (lift) `{x : Γ | charPhase χ x ∈ B}` of a subset `B ⊆ ZMod (charImageCard χ)` to a
union of `ker χ`-coset fibers in `Γ`. -/
noncomputable def charPullback (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) : Set Γ :=
  charPhase χ ⁻¹' B

/-- Definitional unfolding of `charPullback`. -/
theorem charPullback_def (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) :
    charPullback χ B = charPhase χ ⁻¹' B :=
  by rfl

/-- Membership characterization for `charPullback χ B`. -/
@[simp, grind =]
theorem mem_charPullback_iff {χ : AddChar Γ ℂ} {B : Set (ZMod (charImageCard χ))} {x : Γ} :
    x ∈ charPullback χ B ↔ charPhase χ x ∈ B :=
  by rfl

/-- Equivalence between `charPullback χ B` via `charPhase χ` and the preimage under `χ` of the
root-of-unity subset `ZMod.stdAddChar '' B ⊆ ℂ`. -/
theorem charPullback_eq_preimage_image_stdAddChar (χ : AddChar Γ ℂ)
    (B : Set (ZMod (charImageCard χ))) :
    charPullback χ B = χ ⁻¹' (ZMod.stdAddChar '' B) := by
  ext x
  rw [mem_charPullback_iff, Set.mem_preimage, ← stdAddChar_charPhase χ x,
    (ZMod.injective_stdAddChar (N := charImageCard χ)).mem_set_image]

/-- Pulling back the singleton `{0}` in `ZMod (charImageCard χ)` yields the character kernel
subgroup `charKer χ`. -/
@[simp, grind =]
theorem charPullback_singleton_zero (χ : AddChar Γ ℂ) :
    charPullback χ {0} = (charKer χ : Set Γ) := by
  ext x
  simp [mem_charPullback_iff, charPhase_eq_zero_iff]

/-- Pointwise pullback identity for cut indicator functions along `charPhase χ`. -/
theorem cutInd_charPullback (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) (x : Γ) :
    cutInd (charPullback χ B) x = cutInd B (charPhase χ x) := by
  by_cases hx : charPhase χ x ∈ B <;> simp [hx]

/-- Pointwise pullback identity for cut semimetrics along `charPhase χ`. -/
theorem cutMetric_charPullback (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) (x y : Γ) :
    cutMetric (charPullback χ B) x y = cutMetric B (charPhase χ x) (charPhase χ y) := by
  rw [cutMetric_apply, cutMetric_apply, cutInd_charPullback, cutInd_charPullback]

/-- A pullback cut `charPullback χ B` is nontrivial in `Γ` if and only if `B` is nontrivial in
`ZMod (charImageCard χ)`. -/
@[simp, grind =]
theorem isNontrivialCut_charPullback_iff (χ : AddChar Γ ℂ)
    (B : Set (ZMod (charImageCard χ))) :
    IsNontrivialCut (charPullback χ B) ↔ IsNontrivialCut B := by
  rw [isNontrivialCut_iff, isNontrivialCut_iff, charPullback_def]
  constructor
  · rintro ⟨⟨x, hx⟩, hne_univ⟩
    refine ⟨⟨charPhase χ x, hx⟩, fun hB ↦ hne_univ ?_⟩
    rw [hB, Set.preimage_univ]
  · rintro ⟨⟨a, ha⟩, hne_univ⟩
    obtain ⟨x, rfl⟩ := charPhase_surjective χ a
    refine ⟨⟨x, ha⟩, fun hpre ↦ hne_univ (Set.eq_univ_of_forall fun b ↦ ?_)⟩
    obtain ⟨y, rfl⟩ := charPhase_surjective χ b
    have hy : y ∈ charPhase χ ⁻¹' B := hpre.symm ▸ Set.mem_univ y
    exact hy

/-- Exact metric numerator transfer: pulling a pairwise function `d` on `ZMod (charImageCard χ)`
back along `charPhase χ` preserves the Cayley metric numerator. -/
theorem metricNumerator_comp_charPhase {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (χ : AddChar Γ ℂ)
    (d : ZMod (charImageCard χ) → ZMod (charImageCard χ) → ℝ) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator
        (fun x y ↦ d (charPhase χ x) (charPhase χ y)) =
      (quotientCayley S hS_ne hS_symm χ).metricNumerator d := by
  have hker : (Nat.card (charKer χ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_charKer_pos χ).ne'
  rw [quotientCayley_def, metricNumerator_cayleyMultigraph, metricNumerator_cayleyMultigraph,
    card_quotientMultiset, ZMod.card, card_eq_card_charKer_mul_charImageCard χ]
  have hmap_eq : ∀ x : Γ,
      (S.map fun s ↦ d (charPhase χ x) (charPhase χ (x + s))).sum =
        ((quotientMultiset S χ).map fun a ↦ d (charPhase χ x) (charPhase χ x + a)).sum :=
    fun x ↦ by
      rw [quotientMultiset_def, Multiset.map_map]
      simp only [Function.comp_def, map_add]
  simp_rw [hmap_eq]
  rw [sum_comp_charPhase χ
      (fun u ↦ ((quotientMultiset S χ).map fun a ↦ d u (u + a)).sum),
    nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- Exact metric denominator transfer: pulling a pairwise function `d` on `ZMod (charImageCard χ)`
back along `charPhase χ` preserves `metricDenominator`. -/
theorem metricDenominator_comp_charPhase (χ : AddChar Γ ℂ)
    (d : ZMod (charImageCard χ) → ZMod (charImageCard χ) → ℝ) :
    metricDenominator (fun x y ↦ d (charPhase χ x) (charPhase χ y)) = metricDenominator d := by
  have hker : (Nat.card (charKer χ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_charKer_pos χ).ne'
  rw [metricDenominator_def, metricDenominator_def, ZMod.card,
    card_eq_card_charKer_mul_charImageCard χ]
  have hinner : ∀ x : Γ,
      (∑ y : Γ, d (charPhase χ x) (charPhase χ y)) =
        (Nat.card (charKer χ) : ℝ) * ∑ b : ZMod (charImageCard χ), d (charPhase χ x) b :=
    fun x ↦ by rw [sum_comp_charPhase χ (fun b ↦ d (charPhase χ x) b), nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum,
    sum_comp_charPhase χ (fun a ↦ ∑ b : ZMod (charImageCard χ), d a b),
    nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- Pulling a cut `B` back along `charPhase χ` preserves uniform vertex density:
`cutDensity (charPullback χ B) = cutDensity B`. -/
theorem cutDensity_charPullback (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) :
    cutDensity (charPullback χ B) = cutDensity B := by
  have hker : (Nat.card (charKer χ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_charKer_pos χ).ne'
  have hcard_pull : (Nat.card (charPullback χ B) : ℝ) =
      (Nat.card (charKer χ) : ℝ) * (Nat.card B : ℝ) := by
    rw [← sum_cutInd (charPullback χ B)]
    simp_rw [cutInd_charPullback]
    rw [sum_comp_charPhase χ (cutInd B), nsmul_eq_mul, sum_cutInd B]
  rw [cutDensity_def, cutDensity_def, hcard_pull, card_eq_card_charKer_mul_charImageCard χ,
    ZMod.card, Nat.cast_mul, mul_div_mul_left _ _ hker]

/-- The uniform density of the kernel subgroup `charKer χ` equals `1 / charImageCard χ`. -/
theorem cutDensity_charKer (χ : AddChar Γ ℂ) :
    cutDensity (charKer χ : Set Γ) = 1 / (charImageCard χ : ℝ) := by
  rw [← charPullback_singleton_zero χ, cutDensity_charPullback, cutDensity_def, ZMod.card]
  simp

/-- Pulling a cut `B` back along `charPhase χ` preserves the uniform separation denominator:
`cutDenominator (charPullback χ B) = cutDenominator B`. -/
theorem cutDenominator_charPullback (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) :
    cutDenominator (charPullback χ B) = cutDenominator B := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDenominator_eq_two_mul_cutDensity,
    cutDensity_charPullback]

/-- Pulling a cut `B` back along `charPhase χ` preserves the Cayley edge-crossing numerator:
`(cayleyMultigraph S hS_ne hS_symm).cutNumerator (charPullback χ B) =
(quotientCayley S hS_ne hS_symm χ).cutNumerator B`. -/
theorem cutNumerator_charPullback {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) :
    (cayleyMultigraph S hS_ne hS_symm).cutNumerator (charPullback χ B) =
      (quotientCayley S hS_ne hS_symm χ).cutNumerator B := by
  rw [(cayleyMultigraph S hS_ne hS_symm).cutNumerator_eq_metricNumerator_cutMetric,
    (quotientCayley S hS_ne hS_symm χ).cutNumerator_eq_metricNumerator_cutMetric]
  have hcm : cutMetric (charPullback χ B) =
      fun x y ↦ cutMetric B (charPhase χ x) (charPhase χ y) := by
    ext x y
    exact cutMetric_charPullback χ B x y
  rw [hcm, metricNumerator_comp_charPhase]

/-- Exact pullback sparsity identity: for every subset `B ⊆ ZMod (charImageCard χ)`, the uniform
cut sparsity of `charPullback χ B` in `cayleyMultigraph S hS_ne hS_symm` equals the uniform cut
sparsity of `B` in `quotientCayley S hS_ne hS_symm χ`. -/
theorem cutSparsity_charPullback {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) (B : Set (ZMod (charImageCard χ))) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charPullback χ B) =
      (quotientCayley S hS_ne hS_symm χ).cutSparsity B := by
  rw [RegularMultigraph.cutSparsity_def, RegularMultigraph.cutSparsity_def,
    cutNumerator_charPullback, cutDenominator_charPullback]

/-- Quotient rounding value $\mathrm{round}(\chi) = \psi(Q_\chi)$, defined as the uniform sparsest
cut of the cyclic character quotient multigraph `quotientCayley S hS_ne hS_symm χ`. -/
noncomputable def roundVal (S : Multiset Γ) (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) : ℝ :=
  (quotientCayley S hS_ne hS_symm χ).sparsestCut

/-- Definitional unfolding of `roundVal`. -/
theorem roundVal_def (S : Multiset Γ) (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    roundVal S hS_ne hS_symm χ = (quotientCayley S hS_ne hS_symm χ).sparsestCut :=
  by rfl

/-- The quotient rounding value `roundVal` is always nonnegative. -/
theorem roundVal_nonneg {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    0 ≤ roundVal S hS_ne hS_symm χ :=
  (quotientCayley S hS_ne hS_symm χ).sparsestCut_nonneg

/-- Any nontrivial quotient cut `B ⊆ ZMod (charImageCard χ)` upper-bounds `roundVal` via its
quotient sparsity. -/
theorem roundVal_le_cutSparsity_quotient {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (χ : AddChar Γ ℂ) {B : Set (ZMod (charImageCard χ))}
    (hB : IsNontrivialCut B) :
    roundVal S hS_ne hS_symm χ ≤ (quotientCayley S hS_ne hS_symm χ).cutSparsity B :=
  (quotientCayley S hS_ne hS_symm χ).sparsestCut_le_cutSparsity hB

/-- Any nontrivial quotient cut `B ⊆ ZMod (charImageCard χ)` upper-bounds `roundVal` via the
sparsity of its fiber pullback `charPullback χ B` in the primal Cayley multigraph. -/
theorem roundVal_le_cutSparsity_charPullback {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (χ : AddChar Γ ℂ) {B : Set (ZMod (charImageCard χ))}
    (hB : IsNontrivialCut B) :
    roundVal S hS_ne hS_symm χ ≤
      (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charPullback χ B) := by
  rw [cutSparsity_charPullback]
  exact roundVal_le_cutSparsity_quotient hS_ne hS_symm χ hB

private lemma nontrivial_zmod_charImageCard {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    Nontrivial (ZMod (charImageCard χ)) := by
  have h2 : 2 ≤ charImageCard χ := (two_le_charImageCard_iff χ).mpr hχ
  exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card]; omega)

private lemma isNontrivialCut_singleton_zero_zmod {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    IsNontrivialCut ({0} : Set (ZMod (charImageCard χ))) := by
  have : Nontrivial (ZMod (charImageCard χ)) := nontrivial_zmod_charImageCard hχ
  obtain ⟨a, ha⟩ := exists_ne (0 : ZMod (charImageCard χ))
  refine ⟨⟨0, rfl⟩, fun huniv ↦ ha ?_⟩
  have hmem : a ∈ ({0} : Set (ZMod (charImageCard χ))) := huniv.symm ▸ Set.mem_univ a
  simpa using hmem

end QuotientRounding

section CharKerCut

/-- For every nontrivial character `χ ≠ 1`, the kernel subgroup `charKer χ` forms a nontrivial cut
in `Γ`. -/
theorem isNontrivialCut_charKer {Γ : Type*} [AddCommGroup Γ] {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    IsNontrivialCut (charKer χ : Set Γ) := by
  rw [isNontrivialCut_iff]
  refine ⟨⟨0, (charKer χ).zero_mem⟩, fun huniv ↦ hχ ?_⟩
  exact (charKer_eq_top_iff χ).mp (SetLike.ext' huniv)

end CharKerCut

section QuotientRoundingBounds

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Attainment of `roundVal` by a lifted fiber cut: for every nontrivial character `χ ≠ 1`, there
exists a nontrivial quotient cut `B ⊆ ZMod (charImageCard χ)` whose pullback `charPullback χ B`
achieves `roundVal S hS_ne hS_symm χ` in `cayleyMultigraph S hS_ne hS_symm`. -/
theorem exists_isNontrivialCut_charPullback_eq_roundVal {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    ∃ B : Set (ZMod (charImageCard χ)), IsNontrivialCut B ∧
      (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charPullback χ B) =
        roundVal S hS_ne hS_symm χ := by
  have : Nontrivial (ZMod (charImageCard χ)) := nontrivial_zmod_charImageCard hχ
  obtain ⟨B, hB, hB_eq⟩ :=
    (quotientCayley S hS_ne hS_symm χ).exists_isNontrivialCut_cutSparsity_eq
  refine ⟨B, hB, ?_⟩
  rw [cutSparsity_charPullback, hB_eq, roundVal_def]

/-- Lower half of the quotient–kernel sandwich: for every nontrivial character `χ ≠ 1`, the true
sparsest cut of `cayleyMultigraph S hS_ne hS_symm` is at most `roundVal S hS_ne hS_symm χ`. -/
theorem sparsestCut_le_roundVal {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    (cayleyMultigraph S hS_ne hS_symm).sparsestCut ≤ roundVal S hS_ne hS_symm χ := by
  obtain ⟨B, hB, hB_eq⟩ := exists_isNontrivialCut_charPullback_eq_roundVal hS_ne hS_symm hχ
  rw [← hB_eq]
  exact (cayleyMultigraph S hS_ne hS_symm).sparsestCut_le_cutSparsity
    ((isNontrivialCut_charPullback_iff χ B).mpr hB)

/-- Upper half of the quotient–kernel sandwich: for every nontrivial character `χ ≠ 1`,
`roundVal S hS_ne hS_symm χ` is at most the uniform cut sparsity of the kernel `charKer χ`. -/
theorem roundVal_le_cutSparsity_charKer {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    roundVal S hS_ne hS_symm χ ≤
      (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) := by
  rw [← charPullback_singleton_zero χ]
  exact roundVal_le_cutSparsity_charPullback hS_ne hS_symm χ
    (isNontrivialCut_singleton_zero_zmod hχ)

/-- Ergonomic quotient Cayley multigraph constructor for a valid primal generator multiset
`hS : IsValidCayleyMultiset S`. -/
noncomputable def IsValidCayleyMultiset.quotientCayley {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (χ : AddChar Γ ℂ) :
    RegularMultigraph (ZMod (charImageCard χ)) :=
  Papers.arxiv_2609_05368.quotientCayley S hS.ne_zero hS.symm χ

/-- Definitional unfolding of `IsValidCayleyMultiset.quotientCayley`. -/
theorem IsValidCayleyMultiset.quotientCayley_def {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (χ : AddChar Γ ℂ) :
    hS.quotientCayley χ = Papers.arxiv_2609_05368.quotientCayley S hS.ne_zero hS.symm χ :=
  by rfl

/-- Ergonomic quotient rounding value `hS.roundVal χ` for a valid primal generator multiset
`hS : IsValidCayleyMultiset S`. -/
@[expose] noncomputable def IsValidCayleyMultiset.roundVal {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (χ : AddChar Γ ℂ) : ℝ :=
  Papers.arxiv_2609_05368.roundVal S hS.ne_zero hS.symm χ

/-- Definitional unfolding of `IsValidCayleyMultiset.roundVal`. -/
theorem IsValidCayleyMultiset.roundVal_def {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (χ : AddChar Γ ℂ) :
    hS.roundVal χ = Papers.arxiv_2609_05368.roundVal S hS.ne_zero hS.symm χ :=
  by rfl

/-- Lower quotient–kernel inequality specialized to `hS : IsValidCayleyMultiset S`. -/
theorem IsValidCayleyMultiset.sparsestCut_le_roundVal {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    hS.cayley.sparsestCut ≤ hS.roundVal χ :=
  Papers.arxiv_2609_05368.sparsestCut_le_roundVal hS.ne_zero hS.symm hχ

/-- Upper quotient–kernel inequality specialized to `hS : IsValidCayleyMultiset S`. -/
theorem IsValidCayleyMultiset.roundVal_le_cutSparsity_charKer {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    hS.roundVal χ ≤ hS.cayley.cutSparsity (charKer χ : Set Γ) :=
  Papers.arxiv_2609_05368.roundVal_le_cutSparsity_charKer hS.ne_zero hS.symm hχ

end QuotientRoundingBounds

end Papers.arxiv_2609_05368
