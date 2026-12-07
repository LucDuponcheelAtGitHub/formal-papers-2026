module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Demin and Fabrice Rouillier,
   "Fast Rational Univariate Representation via Gaussian Elimination", arXiv:2607.06397 (v2),
   https://arxiv.org/abs/2607.06397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplication matrices and quotient representations modulo Gröbner bases

This module formalizes the quotient monomial basis representation, variable and linear-form
multiplication matrices, the three-case column construction of multiplication tables from a
reduced Gröbner basis, Case-3 strict monomial-order descent, and the matrix density analysis of
Demin and Rouillier (`arXiv:2607.06397v2`, Sections 3, 4.1, and 5.1). All declarations live in
`Papers.arxiv_2607_06397`.

Given a field `k`, a monomial order `m : MonomialOrder σ`, and an ideal
`I : Ideal (MvPolynomial σ k)`, the standard monomials `m.standardMonomials I` index a
`k`-vector space basis `quotientMonomialBasis m I` of the quotient algebra
`MvPolynomial σ k ⧸ I`. Every polynomial `p : MvPolynomial σ k` has a canonical normal form
`quotientNormalForm m I p` supported on `m.standardMonomials I` and a coordinate representation
vector `quotientReprVec m I p : m.standardMonomials I → k` ($v(p)$ in the paper).

When `m.standardMonomials I` is finite, multiplication by `p` on `MvPolynomial σ k ⧸ I` is
represented in `quotientMonomialBasis m I` by the matrix `quotientMulMatrix m I p`. In
particular, multiplication by $x_i$ gives `varMulMatrix m I i` ($M_{x_i}$) and multiplication by a
linear form $t = \sum_i a_i x_i$ gives `linearFormMulMatrix m I a` ($M_T$), satisfying
$M_T = \sum_i a_i M_{x_i}$ and the Krylov power recurrence $v(t^{r+1}) = M_T v(t^r)$.

For each standard monomial $w_j \in \mathcal{B}$ and variable $x_i$, the $w_j$-th column of
$M_{x_i}$ is the coordinate vector $v(w_j x_i)$ of the exponent $\alpha = w_j + e_i$, which falls
into three exhaustive cases relative to a reduced Gröbner basis $G$ of $I$:
1. $\alpha \in \mathcal{B}$: $v(w_j x_i)$ is the standard unit vector at $\alpha$;
2. $\alpha \in \mathrm{lt}(G)$: there is a unique $g \in G$ with $\mathrm{deg}_m(g) = \alpha$,
   and $v(w_j x_i)_w = -g_w$ for all $w \in \mathcal{B}$;
3. $\alpha \notin \mathcal{B} \cup \mathrm{lt}(G)$: there exists a variable $x_k$ with $k \neq i$
   dividing $w_j$ such that $w_j / x_k \in \mathcal{B}$,
   $\alpha' := (w_j / x_k) x_i \notin \mathcal{B}$ (preventing circularity),
   $v(w_j x_i) = \sum_{w \in \mathcal{B}} v(\alpha')_w v(w x_k)$, and every nonzero term satisfies
   $\alpha' \prec_m \alpha$ and $w x_k \prec_m \alpha$, ensuring acyclic traversal.

Finally, we define the nonzero entry count `nnzCount` and density ratio `entryDensity` of a finite
matrix and formalize the observation that shape position does not imply sparsity of $M_T$: we
exhibit an explicit two-variable zero-dimensional radical ideal in $\mathbb{Q}[x_0, x_1]$ with an
explicit reduced lexicographic Gröbner basis in shape position for which $M_T$ has entry density
`1`.

## Main declarations

* `quotientMonomialBasis`: the standard monomial basis $\mathcal{B}$ of `MvPolynomial σ k ⧸ I`
  over a field `k`.
* `quotientNormalForm`: the canonical `k`-linear normal form modulo `I`.
* `quotientReprFinsupp`, `quotientReprVec`, `monomialReprVec`: the coordinate representation
  $v(p)$ and monomial representation $v(x^\alpha)$ in the standard monomial basis.
* `quotientMulLinearMap`, `varMulLinearMap`: multiplication endomorphisms on
  `MvPolynomial σ k ⧸ I`.
* `quotientMulMatrix`, `varMulMatrix`, `linearFormMulMatrix`: the multiplication matrices $M_p$,
  $M_{x_i}$, and $M_T$ in the standard monomial basis.
* `linearFormMulMatrix_eq_sum`: $M_T = \sum_{i} a_i M_{x_i}$.
* `quotientMulMatrix_mulVec_quotientReprVec`, `quotientReprVec_linearForm_pow_succ`,
  `quotientReprVec_linearForm_pow`: matrix-vector product law and power recurrence
  $v(t^{r+1}) = M_T v(t^r)$.
* `monomialReprVec_of_mem_standardMonomials`, `varMulMatrix_col_of_mem_standardMonomials`: Case 1
  ($w_j x_i \in \mathcal{B}$).
* `existsUnique_mem_of_mem_image_degree`, `quotientNormalForm_monomial_of_degree_eq`,
  `monomialReprVec_of_degree_eq`, `varMulMatrix_apply_of_degree_eq`: Case 2
  ($w_j x_i \in \mathrm{lt}(G)$).
* `mem_standardMonomials_of_le`, `exists_dividing_var_of_notMem_standardMonomials`,
  `monomialReprVec_add_single`, `monomialReprVec_sub_single_add_single`,
  `degree_quotientNormalForm_monomial_le`, `le_of_mem_support_quotientNormalForm_monomial`,
  `lt_of_monomialReprVec_ne_zero_of_notMem`, `sub_single_add_single_lt`,
  `add_single_lt_of_monomialReprVec_ne_zero`: Case 3 ($w_j x_i \notin \mathcal{B} \cup
  \mathrm{lt}(G)$), non-circularity, linear expansion, and strict monomial-order descent.
* `nnzCount`, `entryDensity`: number and ratio of nonzero entries of a finite matrix.
* `shapeExampleIdeal`, `isReducedGroebnerBasis_shapeExampleBasis`,
  `entryDensity_linearFormMulMatrix_shapeExampleIdeal`: explicit zero-dimensional ideal in shape
  position whose linear-form multiplication matrix $M_T$ has entry density `1`.

## Source correspondence

* Algorithm 1, Steps 1–3 and Step 4(a), lines 166–177, 204–208, 253:
  `varMulMatrix`, `linearFormMulMatrix`, `linearFormMulMatrix_eq_sum`,
  `quotientReprVec_linearForm_pow_succ`, `quotientReprVec_linearForm_pow`, `quotientReprVec_one`.
* Section 4.1, Case 1 (line 233):
  `monomialReprVec_of_mem_standardMonomials`, `varMulMatrix_col_of_mem_standardMonomials`.
* Section 4.1, Case 2 (line 234):
  `existsUnique_mem_of_mem_image_degree`, `quotientNormalForm_monomial_of_degree_eq`,
  `monomialReprVec_of_degree_eq`, `varMulMatrix_apply_of_degree_eq`.
* Section 4.1, Case 3 (lines 235–250) and Equation (1) (lines 241–243):
  `mem_standardMonomials_of_le`, `exists_dividing_var_of_notMem_standardMonomials`,
  `monomialReprVec_add_single`, `monomialReprVec_sub_single_add_single`,
  `degree_quotientNormalForm_monomial_le`, `le_of_mem_support_quotientNormalForm_monomial`,
  `lt_of_monomialReprVec_ne_zero_of_notMem`, `sub_single_add_single_lt`,
  `add_single_lt_of_monomialReprVec_ne_zero`.
* Section 5.1, Figure 1 and Remark 2 (lines 332–360):
  `nnzCount`, `entryDensity`, `shapeExampleIdeal`, `isReducedGroebnerBasis_shapeExampleBasis`,
  `entryDensity_linearFormMulMatrix_shapeExampleIdeal`.
-/

public section

namespace Papers.arxiv_2607_06397

open scoped Matrix MonomialOrder
open MvPolynomial MonomialOrder

section DownwardClosure

variable {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
  {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}

/-- The set of standard monomials of an ideal is closed downwards under monomial divisibility
(componentwise order on exponents). -/
theorem mem_standardMonomials_of_le {β γ : σ →₀ ℕ} (hβγ : β ≤ γ)
    (hγ : γ ∈ m.standardMonomials I) : β ∈ m.standardMonomials I := by
  rw [mem_standardMonomials_iff] at hγ ⊢
  exact fun p hp hp0 hdeg ↦ hγ p hp hp0 (hdeg.trans hβγ)

/-- Dividing a standard monomial by a variable yields a standard monomial. -/
theorem sub_single_mem_standardMonomials {w : σ →₀ ℕ} (hw : w ∈ m.standardMonomials I)
    (k : σ) : w - Finsupp.single k 1 ∈ m.standardMonomials I :=
  mem_standardMonomials_of_le tsub_le_self hw

/-- In a reduced Gröbner basis `G`, any exponent `α` in the image `m.degree '' G` is the leading
exponent of a unique polynomial `g ∈ G`. -/
theorem existsUnique_mem_of_mem_image_degree
    (hG : m.IsReducedGroebnerBasis G I) {α : σ →₀ ℕ} (hα : α ∈ m.degree '' G) :
    ∃! g, g ∈ G ∧ m.degree g = α := by
  obtain ⟨g, hg, rfl⟩ := hα
  exact ⟨g, ⟨hg, rfl⟩, fun g' ⟨hg', hdeg⟩ ↦ hG.eq_of_degree_le hg hg' hdeg.le⟩

/-- If `w_j` is a standard monomial of `I` and `α = w_j + Finsupp.single i 1` is neither a
standard monomial of `I` nor the leading exponent of any element of a Gröbner basis `G` of `I`,
then there exists a variable `k ≠ i` dividing `w_j` (`Finsupp.single k 1 ≤ w_j`) such that
`w_j - Finsupp.single k 1 ∈ m.standardMonomials I` and
`(w_j - Finsupp.single k 1) + Finsupp.single i 1 ∉ m.standardMonomials I`. -/
theorem exists_dividing_var_of_notMem_standardMonomials
    (hG : m.IsGroebnerBasis G I) {w_j : σ →₀ ℕ} (hw : w_j ∈ m.standardMonomials I) (i : σ)
    (hα_not_std : w_j + Finsupp.single i 1 ∉ m.standardMonomials I)
    (hα_not_lt : w_j + Finsupp.single i 1 ∉ m.degree '' G) :
    ∃ k : σ, k ≠ i ∧ Finsupp.single k 1 ≤ w_j ∧
      w_j - Finsupp.single k 1 ∈ m.standardMonomials I ∧
      (w_j - Finsupp.single k 1) + Finsupp.single i 1 ∉ m.standardMonomials I := by
  classical
  rw [hG.mem_standardMonomials_iff] at hα_not_std
  push Not at hα_not_std
  obtain ⟨g, hgG, hg0, hdeg_le⟩ := hα_not_std
  have hdeg_ne : m.degree g ≠ w_j + Finsupp.single i 1 := fun h ↦ hα_not_lt ⟨g, hgG, h⟩
  have hnot_le_wj : ¬ m.degree g ≤ w_j :=
    (hG.mem_standardMonomials_iff.1 hw) g hgG hg0
  have hdeg_i : m.degree g i = w_j i + 1 := by
    have hle_i : m.degree g i ≤ w_j i + 1 := by
      simpa [Finsupp.add_apply] using hdeg_le i
    have hgt_i : w_j i < m.degree g i := by
      by_contra hle
      push Not at hle
      apply hnot_le_wj
      intro s
      rcases eq_or_ne s i with rfl | hsi
      · exact hle
      · have hs := hdeg_le s
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hsi, add_zero] at hs
        exact hs
    omega
  have hex_k : ∃ k : σ, m.degree g k < (w_j + Finsupp.single i 1 : σ →₀ ℕ) k := by
    by_contra hforall
    push Not at hforall
    apply hdeg_ne
    ext s
    exact le_antisymm (hdeg_le s) (hforall s)
  obtain ⟨k, hk_lt⟩ := hex_k
  have hki : k ≠ i := by
    rintro rfl
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hdeg_i] at hk_lt
    exact lt_irrefl _ hk_lt
  have hk_lt_wj : m.degree g k < w_j k := by
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hki, add_zero] at hk_lt
  have hsingle_le : Finsupp.single k 1 ≤ w_j := by
    intro s
    rcases eq_or_ne s k with rfl | hsk
    · simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hsk]
      exact Nat.zero_le _
  refine ⟨k, hki, hsingle_le, sub_single_mem_standardMonomials hw k, ?_⟩
  rw [hG.mem_standardMonomials_iff]
  intro hstd'
  refine hstd' g hgG hg0 ?_
  intro s
  rcases eq_or_ne s k with rfl | hsk
  · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hki, add_zero]
    omega
  · have hs := hdeg_le s
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hsk, Nat.sub_zero]
    simpa [Finsupp.add_apply] using hs

end DownwardClosure

section Field

variable {σ k : Type*} [Field k] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))

/-- The standard monomial basis $\mathcal{B}$ of the quotient `MvPolynomial σ k ⧸ I` over a
field `k`, indexed by `m.standardMonomials I`. -/
noncomputable def quotientMonomialBasis :
    Module.Basis (m.standardMonomials I) k (MvPolynomial σ k ⧸ I) :=
  (m.isGroebnerBasis_self I).basisQuotient (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h)

theorem quotientMonomialBasis_def :
    quotientMonomialBasis m I =
      (m.isGroebnerBasis_self I).basisQuotient (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h) := by
  rfl

/-- The canonical `k`-linear normal form map on `MvPolynomial σ k` modulo `I`, sending each
polynomial to the unique polynomial supported on `m.standardMonomials I` congruent to it
modulo `I`. -/
noncomputable def quotientNormalForm : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (m.isGroebnerBasis_self I).normalForm (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h)

theorem quotientNormalForm_def :
    quotientNormalForm m I =
      (m.isGroebnerBasis_self I).normalForm (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h) := by
  rfl

/-- The finitely supported coordinate representation of `p : MvPolynomial σ k` in the standard
monomial basis of `MvPolynomial σ k ⧸ I`. -/
noncomputable def quotientReprFinsupp (p : MvPolynomial σ k) : m.standardMonomials I →₀ k :=
  (quotientMonomialBasis m I).repr (Ideal.Quotient.mk I p)

theorem quotientReprFinsupp_def (p : MvPolynomial σ k) :
    quotientReprFinsupp m I p = (quotientMonomialBasis m I).repr (Ideal.Quotient.mk I p) := by
  rfl

/-- The coordinate vector $v(p) : \mathcal{B} \to k$ representing `p : MvPolynomial σ k` in the
standard monomial basis of `MvPolynomial σ k ⧸ I`. -/
noncomputable def quotientReprVec (p : MvPolynomial σ k) : m.standardMonomials I → k :=
  fun w ↦ quotientReprFinsupp m I p w

theorem quotientReprVec_def (p : MvPolynomial σ k) :
    quotientReprVec m I p = fun w ↦ quotientReprFinsupp m I p w := by
  rfl

/-- The coordinate vector $v(x^\alpha) : \mathcal{B} \to k$ representing the monomial `X^α` in
the standard monomial basis of `MvPolynomial σ k ⧸ I`. -/
noncomputable def monomialReprVec (α : σ →₀ ℕ) : m.standardMonomials I → k :=
  quotientReprVec m I (monomial α 1)

theorem monomialReprVec_def (α : σ →₀ ℕ) :
    monomialReprVec m I α = quotientReprVec m I (monomial α 1) := by
  rfl

variable {m I} {G : Set (MvPolynomial σ k)} {p q r : MvPolynomial σ k}

@[simp, grind =]
theorem quotientMonomialBasis_apply (c : m.standardMonomials I) :
    quotientMonomialBasis m I c = Ideal.Quotient.mk I (monomial (c : σ →₀ ℕ) 1) := by
  simp [quotientMonomialBasis]

@[simp]
theorem quotientNormalForm_mem_restrictSupport (p : MvPolynomial σ k) :
    quotientNormalForm m I p ∈ restrictSupport k (m.standardMonomials I) :=
  (m.isGroebnerBasis_self I).normalForm_mem_restrictSupport _ p

@[simp]
theorem mk_quotientNormalForm (p : MvPolynomial σ k) :
    Ideal.Quotient.mk I (quotientNormalForm m I p) = Ideal.Quotient.mk I p :=
  (m.isGroebnerBasis_self I).mk_normalForm _ p

@[simp]
theorem sub_quotientNormalForm_mem (p : MvPolynomial σ k) :
    p - quotientNormalForm m I p ∈ I :=
  (m.isGroebnerBasis_self I).sub_normalForm_mem _ p

theorem quotientNormalForm_eq_iff :
    quotientNormalForm m I p = r ↔
      r ∈ restrictSupport k (m.standardMonomials I) ∧ p - r ∈ I :=
  (m.isGroebnerBasis_self I).normalForm_eq_iff _

@[simp]
theorem quotientNormalForm_of_mem_restrictSupport
    (hr : r ∈ restrictSupport k (m.standardMonomials I)) :
    quotientNormalForm m I r = r :=
  (m.isGroebnerBasis_self I).normalForm_of_mem_restrictSupport _ hr

theorem quotientNormalForm_quotientNormalForm (p : MvPolynomial σ k) :
    quotientNormalForm m I (quotientNormalForm m I p) = quotientNormalForm m I p :=
  (m.isGroebnerBasis_self I).normalForm_normalForm _ p

theorem quotientNormalForm_eq_quotientNormalForm_iff :
    quotientNormalForm m I p = quotientNormalForm m I q ↔ p - q ∈ I :=
  (m.isGroebnerBasis_self I).normalForm_eq_normalForm_iff _

@[simp, grind =]
theorem quotientNormalForm_eq_zero_iff : quotientNormalForm m I p = 0 ↔ p ∈ I :=
  (m.isGroebnerBasis_self I).normalForm_eq_zero_iff _

@[simp]
theorem quotientNormalForm_normalForm_mul (p q : MvPolynomial σ k) :
    quotientNormalForm m I (quotientNormalForm m I p * q) = quotientNormalForm m I (p * q) :=
  (m.isGroebnerBasis_self I).normalForm_normalForm_mul _ p q

@[simp]
theorem quotientNormalForm_mul_normalForm (p q : MvPolynomial σ k) :
    quotientNormalForm m I (p * quotientNormalForm m I q) = quotientNormalForm m I (p * q) :=
  (m.isGroebnerBasis_self I).normalForm_mul_normalForm _ p q

/-- The normal form map defined from any Gröbner basis `G` of `I` coincides with
`quotientNormalForm m I`. -/
theorem normalForm_eq_quotientNormalForm (hG : m.IsGroebnerBasis G I)
    (hu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    hG.normalForm hu = quotientNormalForm m I :=
  LinearMap.ext fun p ↦ (quotientNormalForm_eq_iff.2
    ⟨hG.normalForm_mem_restrictSupport hu p, hG.sub_normalForm_mem hu p⟩).symm

/-- The quotient monomial basis defined from any Gröbner basis `G` of `I` coincides with
`quotientMonomialBasis m I`. -/
theorem basisQuotient_eq_quotientMonomialBasis (hG : m.IsGroebnerBasis G I)
    (hu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    hG.basisQuotient hu = quotientMonomialBasis m I := by
  ext c
  simp

@[simp, grind =]
theorem quotientReprFinsupp_apply (p : MvPolynomial σ k) (w : m.standardMonomials I) :
    quotientReprFinsupp m I p w = (quotientNormalForm m I p).coeff w.1 :=
  (m.isGroebnerBasis_self I).basisQuotient_repr_mk _ p w

@[simp, grind =]
theorem quotientReprVec_apply (p : MvPolynomial σ k) (w : m.standardMonomials I) :
    quotientReprVec m I p w = (quotientNormalForm m I p).coeff w.1 :=
  quotientReprFinsupp_apply p w

@[simp, grind =]
theorem monomialReprVec_apply (α : σ →₀ ℕ) (w : m.standardMonomials I) :
    monomialReprVec m I α w = (quotientNormalForm m I (monomial α 1)).coeff w.1 :=
  quotientReprVec_apply (monomial α 1) w

/-- For any Gröbner basis `G` of `I`, the coordinate vector `quotientReprVec m I p` reads off
the coefficients of `hG.normalForm`. -/
theorem quotientReprVec_eq_coeff_normalForm (hG : m.IsGroebnerBasis G I)
    (hu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) (p : MvPolynomial σ k)
    (w : m.standardMonomials I) :
    quotientReprVec m I p w = (hG.normalForm hu p).coeff w.1 := by
  rw [normalForm_eq_quotientNormalForm hG hu, quotientReprVec_apply]

@[simp]
theorem quotientReprVec_zero : quotientReprVec m I 0 = 0 := by
  ext w
  simp

@[simp]
theorem quotientReprVec_add (p q : MvPolynomial σ k) :
    quotientReprVec m I (p + q) = quotientReprVec m I p + quotientReprVec m I q := by
  ext w
  simp

@[simp]
theorem quotientReprVec_sub (p q : MvPolynomial σ k) :
    quotientReprVec m I (p - q) = quotientReprVec m I p - quotientReprVec m I q := by
  ext w
  simp

@[simp]
theorem quotientReprVec_neg (p : MvPolynomial σ k) :
    quotientReprVec m I (-p) = -quotientReprVec m I p := by
  ext w
  simp

@[simp]
theorem quotientReprVec_smul (c : k) (p : MvPolynomial σ k) :
    quotientReprVec m I (c • p) = c • quotientReprVec m I p := by
  ext w
  simp

@[simp]
theorem quotientReprVec_C_mul (c : k) (p : MvPolynomial σ k) :
    quotientReprVec m I (C c * p) = c • quotientReprVec m I p := by
  rw [← smul_eq_C_mul, quotientReprVec_smul]

theorem quotientReprVec_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    quotientReprVec m I (∑ i ∈ s, f i) = ∑ i ∈ s, quotientReprVec m I (f i) := by
  ext w
  simp

/-- The normal form of `p` decomposes as the linear combination of standard monomials weighted by
`quotientReprFinsupp m I p`. -/
theorem quotientNormalForm_eq_sum_quotientReprFinsupp (p : MvPolynomial σ k) :
    quotientNormalForm m I p =
      (quotientReprFinsupp m I p).sum (fun w c ↦ monomial w.1 c) := by
  classical
  set nf := quotientNormalForm m I p
  have hmem : nf ∈ restrictSupport k (m.standardMonomials I) :=
    quotientNormalForm_mem_restrictSupport (m := m) (I := I) p
  ext d
  rw [Finsupp.sum, coeff_sum]
  by_cases hd : d ∈ m.standardMonomials I
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp [nf]
    · intro w _ hw
      have hne : w.1 ≠ d := fun h ↦ hw (Subtype.ext h)
      simp [coeff_monomial, hne]
    · intro hnotMem
      have h0 : quotientReprFinsupp m I p ⟨d, hd⟩ = 0 :=
        Finsupp.notMem_support_iff.1 hnotMem
      simp at h0
      simp [h0]
  · have hnot : d ∉ nf.support := fun h ↦ hd ((mem_restrictSupport_iff k).1 hmem h)
    rw [notMem_support_iff.1 hnot, eq_comm]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : w.1 ≠ d := fun h ↦ hd (h ▸ w.2)
    simp [coeff_monomial, hne]

/-- The coordinate vector $v(p)$ vanishes if and only if $p \in I$. -/
@[simp, grind =]
theorem quotientReprVec_eq_zero_iff : quotientReprVec m I p = 0 ↔ p ∈ I := by
  rw [← quotientNormalForm_eq_zero_iff (m := m)]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext w; simp [h]⟩
  have hmem := quotientNormalForm_mem_restrictSupport (m := m) (I := I) p
  ext d
  by_cases hd : d ∈ m.standardMonomials I
  · have hw := congrFun h ⟨d, hd⟩
    simpa using hw
  · have hnot : d ∉ (quotientNormalForm m I p).support :=
      fun hsupp ↦ hd ((mem_restrictSupport_iff k).1 hmem hsupp)
    simpa using notMem_support_iff.1 hnot

/-- Two polynomials have the same coordinate representation vector if and only if they are
congruent modulo `I`. -/
theorem quotientReprVec_eq_iff :
    quotientReprVec m I p = quotientReprVec m I q ↔ p - q ∈ I := by
  rw [← sub_eq_zero, ← quotientReprVec_sub, quotientReprVec_eq_zero_iff]

/-- The zero exponent `0` is a standard monomial of `I` if and only if `I ≠ ⊤`. -/
theorem zero_mem_standardMonomials_iff :
    (0 : σ →₀ ℕ) ∈ m.standardMonomials I ↔ I ≠ ⊤ := by
  rw [mem_standardMonomials_iff]
  refine ⟨fun h htop ↦ ?_, fun hne p hp hp0 hdeg ↦ hne ?_⟩
  · refine h 1 (htop.symm ▸ Submodule.mem_top) one_ne_zero ?_
    simp
  · have hdeg0 : m.degree p = 0 := nonpos_iff_eq_zero.1 hdeg
    set c := m.leadingCoeff p
    have hpC : p = C c := m.eq_C_of_degree_eq_zero hdeg0
    have hlc : c ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hp0
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : MvPolynomial σ k) = C c⁻¹ * p := by
      rw [hpC, ← map_mul, inv_mul_cancel₀ hlc, map_one]
    rw [h1]
    exact I.mul_mem_left _ hp

/-- If `α ∈ m.standardMonomials I`, then the normal form of `monomial α 1` modulo `I` is
`monomial α 1`. -/
theorem quotientNormalForm_monomial_of_mem_standardMonomials {α : σ →₀ ℕ}
    (hα : α ∈ m.standardMonomials I) :
    quotientNormalForm m I (monomial α 1) = monomial α 1 := by
  refine quotientNormalForm_of_mem_restrictSupport ?_
  rw [mem_restrictSupport_iff]
  intro c hc
  rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
  exact hα

/-- If `α ∈ m.standardMonomials I`, then the monomial representation vector $v(x^\alpha)$ is the
standard unit vector at `⟨α, hα⟩`. -/
theorem monomialReprVec_of_mem_standardMonomials [DecidableEq (m.standardMonomials I)]
    {α : σ →₀ ℕ} (hα : α ∈ m.standardMonomials I) :
    monomialReprVec m I α = Pi.single (⟨α, hα⟩ : m.standardMonomials I) 1 := by
  classical
  ext w
  rw [monomialReprVec_apply, quotientNormalForm_monomial_of_mem_standardMonomials hα,
    coeff_monomial, Pi.single_apply]
  by_cases hw : w = ⟨α, hα⟩
  · subst hw
    simp
  · have hne : α ≠ w.1 := fun h ↦ hw (Subtype.ext h.symm)
    simp [hw, hne]

/-- When `I ≠ ⊤`, the representation vector $v(1)$ of `1` is the standard unit vector at `0`. -/
theorem quotientReprVec_one [DecidableEq (m.standardMonomials I)] (hI : I ≠ ⊤) :
    quotientReprVec m I 1 =
      Pi.single (⟨0, zero_mem_standardMonomials_iff.2 hI⟩ : m.standardMonomials I) 1 := by
  have h1 : (1 : MvPolynomial σ k) = monomial 0 1 := MvPolynomial.one_def
  rw [h1]
  exact monomialReprVec_of_mem_standardMonomials (zero_mem_standardMonomials_iff.2 hI)

/-- If `G` is a reduced Gröbner basis of `I` and `g ∈ G` has leading exponent `m.degree g = α`,
then `monomial α 1 - g` is supported on the standard monomials of `I`. -/
theorem monomial_sub_mem_restrictSupport
    (hG : m.IsReducedGroebnerBasis G I) {g : MvPolynomial σ k} (hg : g ∈ G) {α : σ →₀ ℕ}
    (hdeg : m.degree g = α) :
    monomial α 1 - g ∈ restrictSupport k (m.standardMonomials I) := by
  classical
  rw [mem_restrictSupport_iff]
  intro c hc
  have hmonic : g.coeff α = 1 := by
    rw [← hdeg]
    exact (hG.monic g hg).coeff_degree
  have hc_ne : c ≠ α := by
    rintro rfl
    refine (mem_support_iff.1 hc) ?_
    simp [hmonic]
  have hc_g : c ∈ g.support := by
    rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hmon | hgsupp
    · exact absurd (Finset.mem_singleton.1 (support_monomial_subset hmon)) hc_ne
    · exact hgsupp
  rw [hG.isGroebnerBasis.mem_standardMonomials_iff]
  intro h hh hh0 hle
  rcases eq_or_ne h g with rfl | hne
  · apply hc_ne
    apply m.toSyn.injective
    refine le_antisymm (hdeg ▸ m.le_degree hc_g) ?_
    rw [← hdeg]
    exact m.toSyn_monotone hle
  · exact hG.not_degree_le g hg c hc_g h hh hne hle

/-- If `G` is a reduced Gröbner basis of `I` and `g ∈ G` has leading exponent `m.degree g = α`,
then the normal form of `monomial α 1` modulo `I` is `monomial α 1 - g`. -/
theorem quotientNormalForm_monomial_of_degree_eq
    (hG : m.IsReducedGroebnerBasis G I) {g : MvPolynomial σ k} (hg : g ∈ G) {α : σ →₀ ℕ}
    (hdeg : m.degree g = α) :
    quotientNormalForm m I (monomial α 1) = monomial α 1 - g := by
  refine quotientNormalForm_eq_iff.2 ⟨monomial_sub_mem_restrictSupport hG hg hdeg, ?_⟩
  simpa using hG.isGroebnerBasis.subset hg

/-- If `G` is a reduced Gröbner basis of `I` and `g ∈ G` has leading exponent `m.degree g = α`,
then the coordinate representation vector $v(x^\alpha)$ is read off directly from the
non-leading coefficients of `g` as $v(x^\alpha)_w = -g_w$. -/
theorem monomialReprVec_of_degree_eq
    (hG : m.IsReducedGroebnerBasis G I) {g : MvPolynomial σ k} (hg : g ∈ G) {α : σ →₀ ℕ}
    (hdeg : m.degree g = α) (w : m.standardMonomials I) :
    monomialReprVec m I α w = -g.coeff w.1 := by
  classical
  rw [monomialReprVec_apply, quotientNormalForm_monomial_of_degree_eq hG hg hdeg,
    coeff_sub, coeff_monomial]
  have hne : α ≠ w.1 := by
    rintro rfl
    exact (mem_standardMonomials_iff.1 w.2) g (hG.isGroebnerBasis.subset hg)
      (hG.ne_zero g hg) hdeg.le
  simp [hne]

variable (I) in
/-- Left multiplication by the residue class of `p : MvPolynomial σ k` as a `k`-linear
endomorphism of the quotient algebra `MvPolynomial σ k ⧸ I`. -/
noncomputable def quotientMulLinearMap (p : MvPolynomial σ k) :
    (MvPolynomial σ k ⧸ I) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
  LinearMap.mulLeft k (Ideal.Quotient.mk I p)

theorem quotientMulLinearMap_def (p : MvPolynomial σ k) :
    quotientMulLinearMap I p = LinearMap.mulLeft k (Ideal.Quotient.mk I p) := by
  rfl

variable (I) in
/-- Left multiplication by the indeterminate `X i` as a `k`-linear endomorphism of
`MvPolynomial σ k ⧸ I`. -/
noncomputable def varMulLinearMap (i : σ) :
    (MvPolynomial σ k ⧸ I) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
  quotientMulLinearMap I (X i)

theorem varMulLinearMap_def (i : σ) :
    varMulLinearMap I i = quotientMulLinearMap I (X i) := by
  rfl

@[simp, grind =]
theorem quotientMulLinearMap_apply (p : MvPolynomial σ k) (x : MvPolynomial σ k ⧸ I) :
    quotientMulLinearMap I p x = Ideal.Quotient.mk I p * x := by
  rfl

theorem quotientMulLinearMap_mk (p q : MvPolynomial σ k) :
    quotientMulLinearMap I p (Ideal.Quotient.mk I q) = Ideal.Quotient.mk I (p * q) := by
  rw [quotientMulLinearMap_apply, ← map_mul]

@[simp, grind =]
theorem varMulLinearMap_apply (i : σ) (x : MvPolynomial σ k ⧸ I) :
    varMulLinearMap I i x = Ideal.Quotient.mk I (X i) * x := by
  rfl

theorem varMulLinearMap_mk (i : σ) (q : MvPolynomial σ k) :
    varMulLinearMap I i (Ideal.Quotient.mk I q) = Ideal.Quotient.mk I (X i * q) :=
  quotientMulLinearMap_mk (X i) q

@[simp]
theorem quotientMulLinearMap_zero :
    quotientMulLinearMap I (0 : MvPolynomial σ k) = 0 := by
  ext x
  simp

@[simp]
theorem quotientMulLinearMap_one :
    quotientMulLinearMap I (1 : MvPolynomial σ k) = LinearMap.id := by
  ext x
  simp

@[simp]
theorem quotientMulLinearMap_add (p q : MvPolynomial σ k) :
    quotientMulLinearMap I (p + q) = quotientMulLinearMap I p + quotientMulLinearMap I q := by
  ext x
  simp [add_mul]

@[simp]
theorem quotientMulLinearMap_sub (p q : MvPolynomial σ k) :
    quotientMulLinearMap I (p - q) = quotientMulLinearMap I p - quotientMulLinearMap I q := by
  ext x
  simp [sub_mul]

@[simp]
theorem quotientMulLinearMap_smul (c : k) (p : MvPolynomial σ k) :
    quotientMulLinearMap I (c • p) = c • quotientMulLinearMap I p := by
  ext x
  change Ideal.Quotient.mkₐ k I (c • p) * x = c • (Ideal.Quotient.mk I p * x)
  rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, smul_mul_assoc]

theorem quotientMulLinearMap_C_mul (c : k) (p : MvPolynomial σ k) :
    quotientMulLinearMap I (C c * p) = c • quotientMulLinearMap I p := by
  rw [← smul_eq_C_mul, quotientMulLinearMap_smul]

@[simp]
theorem quotientMulLinearMap_mul (p q : MvPolynomial σ k) :
    quotientMulLinearMap I (p * q) =
      quotientMulLinearMap I p ∘ₗ quotientMulLinearMap I q := by
  ext x
  simp [mul_assoc]

theorem quotientMulLinearMap_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    quotientMulLinearMap I (∑ i ∈ s, f i) = ∑ i ∈ s, quotientMulLinearMap I (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, quotientMulLinearMap_add, ih,
      Finset.sum_insert ha]

section MultiplicationMatrix

variable (m I)
variable [Fintype (m.standardMonomials I)] [DecidableEq (m.standardMonomials I)]

/-- The multiplication matrix $M_p \in k^{\mathcal{B} \times \mathcal{B}}$ representing
multiplication by `p : MvPolynomial σ k` on `MvPolynomial σ k ⧸ I` in the standard monomial
basis `quotientMonomialBasis m I`. -/
noncomputable def quotientMulMatrix (p : MvPolynomial σ k) :
    Matrix (m.standardMonomials I) (m.standardMonomials I) k :=
  LinearMap.toMatrix (quotientMonomialBasis m I) (quotientMonomialBasis m I)
    (quotientMulLinearMap I p)

theorem quotientMulMatrix_def (p : MvPolynomial σ k) :
    quotientMulMatrix m I p =
      LinearMap.toMatrix (quotientMonomialBasis m I) (quotientMonomialBasis m I)
        (quotientMulLinearMap I p) := by
  rfl

/-- The multiplication matrix $M_{x_i} \in k^{\mathcal{B} \times \mathcal{B}}$ representing
multiplication by the indeterminate `X i` on `MvPolynomial σ k ⧸ I` in the standard monomial
basis `quotientMonomialBasis m I`. -/
noncomputable def varMulMatrix (i : σ) :
    Matrix (m.standardMonomials I) (m.standardMonomials I) k :=
  quotientMulMatrix m I (X i)

theorem varMulMatrix_def (i : σ) :
    varMulMatrix m I i = quotientMulMatrix m I (X i) := by
  rfl

/-- The multiplication matrix $M_T \in k^{\mathcal{B} \times \mathcal{B}}$ of a linear form
$t = \sum_{i} a_i x_i$ on `MvPolynomial σ k ⧸ I` in the standard monomial basis
`quotientMonomialBasis m I`. -/
noncomputable def linearFormMulMatrix [Fintype σ] (a : σ → k) :
    Matrix (m.standardMonomials I) (m.standardMonomials I) k :=
  quotientMulMatrix m I (∑ i : σ, C (a i) * X i)

theorem linearFormMulMatrix_def [Fintype σ] (a : σ → k) :
    linearFormMulMatrix m I a = quotientMulMatrix m I (∑ i : σ, C (a i) * X i) := by
  rfl

@[simp]
theorem quotientMulMatrix_zero :
    quotientMulMatrix m I (0 : MvPolynomial σ k) = 0 := by
  simp [quotientMulMatrix]

@[simp]
theorem quotientMulMatrix_one :
    quotientMulMatrix m I (1 : MvPolynomial σ k) = 1 := by
  rw [quotientMulMatrix, quotientMulLinearMap_one, LinearMap.toMatrix_id]

@[simp]
theorem quotientMulMatrix_add (p q : MvPolynomial σ k) :
    quotientMulMatrix m I (p + q) = quotientMulMatrix m I p + quotientMulMatrix m I q := by
  simp [quotientMulMatrix]

@[simp]
theorem quotientMulMatrix_sub (p q : MvPolynomial σ k) :
    quotientMulMatrix m I (p - q) = quotientMulMatrix m I p - quotientMulMatrix m I q := by
  simp [quotientMulMatrix]

@[simp]
theorem quotientMulMatrix_smul (c : k) (p : MvPolynomial σ k) :
    quotientMulMatrix m I (c • p) = c • quotientMulMatrix m I p := by
  simp [quotientMulMatrix]

theorem quotientMulMatrix_C_mul (c : k) (p : MvPolynomial σ k) :
    quotientMulMatrix m I (C c * p) = c • quotientMulMatrix m I p := by
  rw [← smul_eq_C_mul, quotientMulMatrix_smul]

@[simp]
theorem quotientMulMatrix_mul (p q : MvPolynomial σ k) :
    quotientMulMatrix m I (p * q) = quotientMulMatrix m I p * quotientMulMatrix m I q := by
  rw [quotientMulMatrix, quotientMulLinearMap_mul,
    LinearMap.toMatrix_comp (quotientMonomialBasis m I) (quotientMonomialBasis m I)
      (quotientMonomialBasis m I)]
  rfl

@[simp]
theorem quotientMulMatrix_pow (p : MvPolynomial σ k) (r : ℕ) :
    quotientMulMatrix m I (p ^ r) = (quotientMulMatrix m I p) ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, quotientMulMatrix_one]
  | succ r ih => rw [pow_succ, quotientMulMatrix_mul, ih, pow_succ]

theorem quotientMulMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    quotientMulMatrix m I (∑ i ∈ s, f i) = ∑ i ∈ s, quotientMulMatrix m I (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, quotientMulMatrix_add, ih, Finset.sum_insert ha]

/-- The multiplication matrix of a linear form $t = \sum_{i} a_i x_i$ decomposes as the linear
combination $M_T = \sum_{i} a_i M_{x_i}$. -/
theorem linearFormMulMatrix_eq_sum [Fintype σ] (a : σ → k) :
    linearFormMulMatrix m I a = ∑ i : σ, a i • varMulMatrix m I i := by
  rw [linearFormMulMatrix, quotientMulMatrix_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quotientMulMatrix_C_mul, varMulMatrix]

/-- Entry formula for `quotientMulMatrix m I p`: the `(w, w_j)` entry is the `w`-coordinate of
$v(p \cdot w_j)$. -/
@[simp, grind =]
theorem quotientMulMatrix_apply (p : MvPolynomial σ k) (w w_j : m.standardMonomials I) :
    quotientMulMatrix m I p w w_j = quotientReprVec m I (p * monomial w_j.1 1) w := by
  rw [quotientMulMatrix, LinearMap.toMatrix_apply, quotientMonomialBasis_apply,
    quotientMulLinearMap_mk]
  rfl

/-- Column formula for `varMulMatrix m I i`: the `(w, w_j)` entry of $M_{x_i}$ is the
`w`-coordinate of $v(w_j x_i)$. -/
@[simp, grind =]
theorem varMulMatrix_apply (i : σ) (w w_j : m.standardMonomials I) :
    varMulMatrix m I i w w_j = monomialReprVec m I (w_j.1 + Finsupp.single i 1) w := by
  rw [varMulMatrix, quotientMulMatrix_apply, X, monomial_mul_monomial, one_mul, add_comm,
    monomialReprVec]

/-- Entry formula for `linearFormMulMatrix m I a`: the `(w, w_j)` entry of $M_T$ is the
`w`-coordinate of $v((\sum_i a_i x_i) \cdot w_j)$. -/
@[simp, grind =]
theorem linearFormMulMatrix_apply [Fintype σ] (a : σ → k) (w w_j : m.standardMonomials I) :
    linearFormMulMatrix m I a w w_j =
      quotientReprVec m I ((∑ i : σ, C (a i) * X i) * monomial w_j.1 1) w := by
  rw [linearFormMulMatrix, quotientMulMatrix_apply]

/-- The `w_j`-th column of `varMulMatrix m I i` is the representation vector
`monomialReprVec m I (w_j.1 + Finsupp.single i 1)`. -/
theorem varMulMatrix_col (i : σ) (w_j : m.standardMonomials I) :
    (fun w ↦ varMulMatrix m I i w w_j) = monomialReprVec m I (w_j.1 + Finsupp.single i 1) := by
  ext w
  exact varMulMatrix_apply m I i w w_j

/-- If `hα : w_j.1 + Finsupp.single i 1 ∈ m.standardMonomials I`, then the `w_j`-th column of
`varMulMatrix m I i` is the standard unit vector at `⟨w_j.1 + Finsupp.single i 1, hα⟩`. -/
theorem varMulMatrix_col_of_mem_standardMonomials (i : σ) (w_j : m.standardMonomials I)
    (hα : w_j.1 + Finsupp.single i 1 ∈ m.standardMonomials I) :
    (fun w ↦ varMulMatrix m I i w w_j) =
      Pi.single (⟨w_j.1 + Finsupp.single i 1, hα⟩ : m.standardMonomials I) 1 := by
  rw [varMulMatrix_col, monomialReprVec_of_mem_standardMonomials hα]

/-- If `G` is a reduced Gröbner basis of `I` and `g ∈ G` has leading exponent
`m.degree g = w_j.1 + Finsupp.single i 1`, then the `(w, w_j)` entry of `varMulMatrix m I i`
is `-g.coeff w.1`. -/
theorem varMulMatrix_apply_of_degree_eq
    (hG : m.IsReducedGroebnerBasis G I) {i : σ} {w w_j : m.standardMonomials I}
    {g : MvPolynomial σ k} (hg : g ∈ G) (hdeg : m.degree g = w_j.1 + Finsupp.single i 1) :
    varMulMatrix m I i w w_j = -g.coeff w.1 := by
  rw [varMulMatrix_apply, monomialReprVec_of_degree_eq hG hg hdeg]

/-- Matrix-vector product law: multiplying `quotientMulMatrix m I p` by the coordinate vector
$v(q)$ produces the coordinate vector $v(p q)$. -/
@[simp]
theorem quotientMulMatrix_mulVec_quotientReprVec (p q : MvPolynomial σ k) :
    quotientMulMatrix m I p *ᵥ quotientReprVec m I q = quotientReprVec m I (p * q) := by
  have h := LinearMap.toMatrix_mulVec_repr (quotientMonomialBasis m I)
    (quotientMonomialBasis m I) (quotientMulLinearMap I p) (Ideal.Quotient.mk I q)
  rw [quotientMulLinearMap_mk] at h
  exact h

/-- Multiplying `varMulMatrix m I i` by the coordinate vector $v(q)$ produces $v(x_i q)$. -/
@[simp]
theorem varMulMatrix_mulVec_quotientReprVec (i : σ) (q : MvPolynomial σ k) :
    varMulMatrix m I i *ᵥ quotientReprVec m I q = quotientReprVec m I (X i * q) :=
  quotientMulMatrix_mulVec_quotientReprVec m I (X i) q

/-- Multiplying `varMulMatrix m I k` by $v(x^{\alpha'})$ produces $v(x^{\alpha' + e_k})$. -/
@[simp]
theorem varMulMatrix_mulVec_monomialReprVec (k : σ) (α' : σ →₀ ℕ) :
    varMulMatrix m I k *ᵥ monomialReprVec m I α' =
      monomialReprVec m I (α' + Finsupp.single k 1) := by
  rw [monomialReprVec, varMulMatrix_mulVec_quotientReprVec, X, monomial_mul_monomial, one_mul,
    add_comm, monomialReprVec]

/-- Power recurrence for multiplication matrices: for any `p : MvPolynomial σ k` and `r : ℕ`,
$v(p^{r+1}) = M_p v(p^r)$. -/
theorem quotientReprVec_pow_succ (p : MvPolynomial σ k) (r : ℕ) :
    quotientReprVec m I (p ^ (r + 1)) =
      quotientMulMatrix m I p *ᵥ quotientReprVec m I (p ^ r) := by
  rw [pow_succ', quotientMulMatrix_mulVec_quotientReprVec]

/-- Iterated matrix-vector power formula: $v(p^r) = M_p^r v(1)$. -/
theorem quotientReprVec_pow (p : MvPolynomial σ k) (r : ℕ) :
    quotientReprVec m I (p ^ r) =
      (quotientMulMatrix m I p ^ r) *ᵥ quotientReprVec m I 1 := by
  rw [← quotientMulMatrix_pow, quotientMulMatrix_mulVec_quotientReprVec, mul_one]

/-- For a linear form $t = \sum_i a_i x_i$, the power coordinate vectors satisfy the recurrence
$v(t^{r+1}) = M_T v(t^r)$. -/
theorem quotientReprVec_linearForm_pow_succ [Fintype σ] (a : σ → k) (r : ℕ) :
    quotientReprVec m I ((∑ i : σ, C (a i) * X i) ^ (r + 1)) =
      linearFormMulMatrix m I a *ᵥ
        quotientReprVec m I ((∑ i : σ, C (a i) * X i) ^ r) :=
  quotientReprVec_pow_succ m I (∑ i : σ, C (a i) * X i) r

/-- Iterated power formula for a linear form $t = \sum_i a_i x_i$:
$v(t^r) = M_T^r v(1)$. -/
theorem quotientReprVec_linearForm_pow [Fintype σ] (a : σ → k) (r : ℕ) :
    quotientReprVec m I ((∑ i : σ, C (a i) * X i) ^ r) =
      (linearFormMulMatrix m I a ^ r) *ᵥ quotientReprVec m I 1 :=
  quotientReprVec_pow m I (∑ i : σ, C (a i) * X i) r

end MultiplicationMatrix

variable (m I) in
/-- For any exponent `α' : σ →₀ ℕ` and variable `k : σ`, the representation vector
$v(x^{\alpha'} x_k)$ expands as the linear combination
$\sum_{w \in \mathcal{B}} v(x^{\alpha'})_w v(w x_k)$. -/
theorem monomialReprVec_add_single [Fintype (m.standardMonomials I)]
    (α' : σ →₀ ℕ) (k : σ) :
    monomialReprVec m I (α' + Finsupp.single k 1) =
      ∑ w : m.standardMonomials I,
        monomialReprVec m I α' w • monomialReprVec m I (w.1 + Finsupp.single k 1) := by
  classical
  ext u
  rw [← varMulMatrix_mulVec_monomialReprVec m I k α', Matrix.mulVec, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, varMulMatrix_apply, mul_comm]

variable (m I) in
/-- When `x_k` divides `w_j` (`Finsupp.single k 1 ≤ w_j`), setting $m' = (w_j / x_k) x_i$, the
representation vector $v(w_j x_i)$ expands as $\sum_{w \in \mathcal{B}} v(m')_w v(w x_k)$. -/
theorem monomialReprVec_sub_single_add_single [Fintype (m.standardMonomials I)]
    {w_j : σ →₀ ℕ} {k : σ} (hk : Finsupp.single k 1 ≤ w_j) (i : σ) :
    monomialReprVec m I (w_j + Finsupp.single i 1) =
      ∑ w : m.standardMonomials I,
        monomialReprVec m I ((w_j - Finsupp.single k 1) + Finsupp.single i 1) w •
          monomialReprVec m I (w.1 + Finsupp.single k 1) := by
  have heq : (w_j - Finsupp.single k 1) + Finsupp.single i 1 + Finsupp.single k 1 =
      w_j + Finsupp.single i 1 := by
    rw [add_right_comm, tsub_add_cancel_of_le hk]
  rw [← heq, monomialReprVec_add_single]

/-- The leading exponent of the normal form of `monomial α 1` modulo `I` is at most `α` in the
monomial order `m`. -/
theorem degree_quotientNormalForm_monomial_le (α : σ →₀ ℕ) :
    m.degree (quotientNormalForm m I (monomial α 1)) ≼[m] α := by
  classical
  set nf := quotientNormalForm m I (monomial α 1)
  rcases eq_or_ne nf 0 with hnf | hnf
  · rw [hnf, degree_zero, map_zero, ← m.bot_eq_zero]
    exact bot_le
  · by_contra hnot
    rw [not_le] at hnot
    have hdeg_mon : m.degree (monomial α (1 : k)) = α := by
      rw [degree_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
    have hlt : m.toSyn (m.degree (monomial α (1 : k))) < m.toSyn (m.degree nf) := by
      rwa [hdeg_mon]
    have hdeg_sub : m.degree (nf - monomial α 1) = m.degree nf :=
      m.degree_sub_of_lt hlt
    have hne_sub : nf - monomial α 1 ≠ 0 := by
      intro h0
      have heq : nf = monomial α 1 := sub_eq_zero.1 h0
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hmem_I : nf - monomial α 1 ∈ I := by
      simpa [nf] using
        I.neg_mem (sub_quotientNormalForm_mem (m := m) (I := I) (monomial α 1))
    have hstd : m.degree nf ∈ m.standardMonomials I :=
      (mem_restrictSupport_iff k).1
        (quotientNormalForm_mem_restrictSupport (m := m) (I := I) (monomial α 1))
        (m.degree_mem_support hnf)
    exact (mem_standardMonomials_iff.1 hstd) _ hmem_I hne_sub hdeg_sub.le

/-- Every exponent in the support of the normal form of `monomial α 1` modulo `I` is at most
`α` in the monomial order `m`. -/
theorem le_of_mem_support_quotientNormalForm_monomial {α w : σ →₀ ℕ}
    (hw : w ∈ (quotientNormalForm m I (monomial α 1)).support) :
    w ≼[m] α :=
  (m.le_degree hw).trans (degree_quotientNormalForm_monomial_le α)

/-- If `α` is not a standard monomial of `I`, then every standard monomial `w` with nonzero
coefficient in `monomialReprVec m I α` satisfies `w.1 ≺[m] α`. -/
theorem lt_of_monomialReprVec_ne_zero_of_notMem {α : σ →₀ ℕ}
    (hα : α ∉ m.standardMonomials I) {w : m.standardMonomials I}
    (hw : monomialReprVec m I α w ≠ 0) :
    w.1 ≺[m] α := by
  have hsupp : w.1 ∈ (quotientNormalForm m I (monomial α 1)).support := by
    rw [mem_support_iff, ← monomialReprVec_apply]
    exact hw
  have hle : w.1 ≼[m] α := le_of_mem_support_quotientNormalForm_monomial hsupp
  have hne : w.1 ≠ α := fun h ↦ hα (h ▸ w.2)
  exact lt_of_le_of_ne hle (fun h ↦ hne (m.toSyn.injective h))

/-- Dividing `w_j` by a variable `x_k` with `Finsupp.single k 1 ≤ w_j` and multiplying by `x_i`
strictly decreases the monomial order: `(w_j - Finsupp.single k 1) + Finsupp.single i 1 ≺[m]
w_j + Finsupp.single i 1`. -/
theorem sub_single_add_single_lt {σ : Type*} {m : MonomialOrder σ} {w_j : σ →₀ ℕ} {k : σ}
    (hk : Finsupp.single k 1 ≤ w_j) (i : σ) :
    (w_j - Finsupp.single k 1) + Finsupp.single i 1 ≺[m] w_j + Finsupp.single i 1 := by
  have hpos : (0 : m.syn) < m.toSyn (Finsupp.single k 1) := by
    rw [m.toSyn_lt_iff_ne_zero, ne_eq, m.toSyn_eq_zero_iff]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have heq : (w_j - Finsupp.single k 1) + Finsupp.single i 1 + Finsupp.single k 1 =
      w_j + Finsupp.single i 1 := by
    rw [add_right_comm, tsub_add_cancel_of_le hk]
  calc m.toSyn ((w_j - Finsupp.single k 1) + Finsupp.single i 1)
      < m.toSyn ((w_j - Finsupp.single k 1) + Finsupp.single i 1) +
          m.toSyn (Finsupp.single k 1) := lt_add_of_pos_right _ hpos
    _ = m.toSyn (w_j + Finsupp.single i 1) := by rw [← map_add, heq]

/-- For every nonzero term indexed by `w` in the expansion of `w_j + Finsupp.single i 1` via
`m' = (w_j - Finsupp.single k 1) + Finsupp.single i 1 ∉ m.standardMonomials I`, the product
`w.1 + Finsupp.single k 1` strictly precedes `w_j + Finsupp.single i 1` in `m`, establishing
well-founded traversal order. -/
theorem add_single_lt_of_monomialReprVec_ne_zero {w_j : σ →₀ ℕ} {k : σ}
    (hk : Finsupp.single k 1 ≤ w_j) {i : σ}
    (hm' : (w_j - Finsupp.single k 1) + Finsupp.single i 1 ∉ m.standardMonomials I)
    {w : m.standardMonomials I}
    (hw : monomialReprVec m I ((w_j - Finsupp.single k 1) + Finsupp.single i 1) w ≠ 0) :
    w.1 + Finsupp.single k 1 ≺[m] w_j + Finsupp.single i 1 := by
  have hlt : w.1 ≺[m] (w_j - Finsupp.single k 1) + Finsupp.single i 1 :=
    lt_of_monomialReprVec_ne_zero_of_notMem hm' hw
  have heq : (w_j - Finsupp.single k 1) + Finsupp.single i 1 + Finsupp.single k 1 =
      w_j + Finsupp.single i 1 := by
    rw [add_right_comm, tsub_add_cancel_of_le hk]
  calc m.toSyn (w.1 + Finsupp.single k 1)
      = m.toSyn w.1 + m.toSyn (Finsupp.single k 1) := map_add _ _ _
    _ < m.toSyn ((w_j - Finsupp.single k 1) + Finsupp.single i 1) +
          m.toSyn (Finsupp.single k 1) := add_lt_add_left hlt _
    _ = m.toSyn (w_j + Finsupp.single i 1) := by rw [← map_add, heq]

end Field

section MatrixDensity

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Zero R] [DecidableEq R]

/-- The number of nonzero entries of a finite matrix `M : Matrix ι₁ ι₂ R`. -/
def nnzCount (M : Matrix ι₁ ι₂ R) : ℕ :=
  ((Finset.univ : Finset (ι₁ × ι₂)).filter (fun p ↦ M p.1 p.2 ≠ 0)).card

theorem nnzCount_def (M : Matrix ι₁ ι₂ R) :
    nnzCount M = ((Finset.univ : Finset (ι₁ × ι₂)).filter (fun p ↦ M p.1 p.2 ≠ 0)).card := by
  rfl

/-- The density of a finite matrix `M : Matrix ι₁ ι₂ R`, measured as the ratio of nonzero
entries to the total number of entries. -/
def entryDensity (M : Matrix ι₁ ι₂ R) : ℚ :=
  (nnzCount M : ℚ) / ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℚ)

theorem entryDensity_def (M : Matrix ι₁ ι₂ R) :
    entryDensity M = (nnzCount M : ℚ) / ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℚ) := by
  rfl

/-- The number of nonzero entries of a matrix is at most the total number of entries. -/
theorem nnzCount_le_card_mul_card (M : Matrix ι₁ ι₂ R) :
    nnzCount M ≤ Fintype.card ι₁ * Fintype.card ι₂ := by
  calc nnzCount M ≤ (Finset.univ : Finset (ι₁ × ι₂)).card := Finset.card_filter_le _ _
    _ = Fintype.card (ι₁ × ι₂) := Finset.card_univ
    _ = Fintype.card ι₁ * Fintype.card ι₂ := Fintype.card_prod ι₁ ι₂

@[simp]
theorem nnzCount_zero : nnzCount (0 : Matrix ι₁ ι₂ R) = 0 := by
  simp [nnzCount]

@[simp, grind =]
theorem nnzCount_eq_zero_iff (M : Matrix ι₁ ι₂ R) :
    nnzCount M = 0 ↔ M = 0 := by
  simp [nnzCount, Finset.filter_eq_empty_iff, ← Matrix.ext_iff]

/-- Every entry of `M` is nonzero if and only if `nnzCount M` equals the total number of
entries. -/
theorem nnzCount_eq_card_mul_card_iff (M : Matrix ι₁ ι₂ R) :
    nnzCount M = Fintype.card ι₁ * Fintype.card ι₂ ↔ ∀ i j, M i j ≠ 0 := by
  rw [nnzCount, ← Fintype.card_prod, ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp [Prod.forall]

/-- The entry density of any matrix is nonnegative. -/
theorem entryDensity_nonneg (M : Matrix ι₁ ι₂ R) : 0 ≤ entryDensity M := by
  rw [entryDensity]
  positivity

/-- The entry density of any matrix is at most `1`. -/
theorem entryDensity_le_one (M : Matrix ι₁ ι₂ R) : entryDensity M ≤ 1 := by
  rw [entryDensity]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact Nat.cast_le.2 (nnzCount_le_card_mul_card M)

@[simp]
theorem entryDensity_zero : entryDensity (0 : Matrix ι₁ ι₂ R) = 0 := by
  simp [entryDensity]

/-- A matrix with nonempty row and column index types has entry density `1` if and only if every
entry is nonzero. -/
theorem entryDensity_eq_one_iff_forall_ne_zero [Nonempty ι₁] [Nonempty ι₂]
    (M : Matrix ι₁ ι₂ R) :
    entryDensity M = 1 ↔ ∀ i j, M i j ≠ 0 := by
  have hpos : (0 : ℚ) < ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℚ) := by
    exact Nat.cast_pos.2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  rw [entryDensity, div_eq_one_iff_eq hpos.ne', Nat.cast_inj, nnzCount_eq_card_mul_card_iff]

end MatrixDensity

section ShapeDensityExample

/-- The first generator $x_0 - 1 \in \mathbb{Q}[x_0, x_1]$ of the concrete shape-position ideal
`shapeExampleIdeal`. -/
noncomputable def shapeExampleGen0 : MvPolynomial (Fin 2) ℚ :=
  X 0 - 1

theorem shapeExampleGen0_def : shapeExampleGen0 = X 0 - 1 := by
  rfl

/-- The second generator $x_1^2 - 1 \in \mathbb{Q}[x_0, x_1]$ of the concrete shape-position
ideal `shapeExampleIdeal`. -/
noncomputable def shapeExampleGen1 : MvPolynomial (Fin 2) ℚ :=
  X 1 ^ 2 - 1

theorem shapeExampleGen1_def : shapeExampleGen1 = X 1 ^ 2 - 1 := by
  rfl

/-- The two-element generating set $G = \{x_0 - 1, x_1^2 - 1\} \subseteq \mathbb{Q}[x_0, x_1]$
in shape position with respect to $x_1$ (under `MonomialOrder.lex`, where
$x_1 \prec_{\mathrm{lex}} x_0$). -/
noncomputable def shapeExampleBasis : Set (MvPolynomial (Fin 2) ℚ) :=
  {shapeExampleGen0, shapeExampleGen1}

theorem shapeExampleBasis_def :
    shapeExampleBasis = {shapeExampleGen0, shapeExampleGen1} := by
  rfl

@[simp]
theorem mem_shapeExampleBasis_iff (g : MvPolynomial (Fin 2) ℚ) :
    g ∈ shapeExampleBasis ↔ g = shapeExampleGen0 ∨ g = shapeExampleGen1 := by
  rfl

/-- The zero-dimensional radical ideal $I = \langle x_0 - 1, x_1^2 - 1 \rangle \subseteq
\mathbb{Q}[x_0, x_1]$ in shape position with respect to $x_1$. -/
noncomputable def shapeExampleIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span shapeExampleBasis

theorem shapeExampleIdeal_def : shapeExampleIdeal = Ideal.span shapeExampleBasis := by
  rfl

theorem shapeExampleGen0_mem_shapeExampleIdeal : shapeExampleGen0 ∈ shapeExampleIdeal :=
  Ideal.subset_span (Or.inl rfl)

theorem shapeExampleGen1_mem_shapeExampleIdeal : shapeExampleGen1 ∈ shapeExampleIdeal :=
  Ideal.subset_span (Or.inr rfl)

private theorem degree_monomial_one_sub_one (m : MonomialOrder (Fin 2)) {d : Fin 2 →₀ ℕ}
    (hd : d ≠ 0) :
    m.degree (monomial d (1 : ℚ) - 1) = d := by
  classical
  have hdeg : m.degree (monomial d (1 : ℚ)) = d := by
    rw [degree_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  rw [m.degree_sub_of_lt, hdeg]
  rw [degree_one, hdeg, map_zero, toSyn_lt_iff_ne_zero, ne_eq, toSyn_eq_zero_iff]
  exact hd

private theorem monic_monomial_one_sub_one (m : MonomialOrder (Fin 2)) {d : Fin 2 →₀ ℕ}
    (hd : d ≠ 0) :
    m.Monic (monomial d (1 : ℚ) - 1) := by
  classical
  have hdeg : m.degree (monomial d (1 : ℚ)) = d := by
    rw [degree_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  rw [Monic, m.leadingCoeff_sub_of_lt, leadingCoeff_monomial]
  rw [degree_one, hdeg, map_zero, toSyn_lt_iff_ne_zero, ne_eq, toSyn_eq_zero_iff]
  exact hd

private theorem single_zero_one_ne_zero : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
  intro h
  have h0 := Finsupp.ext_iff.1 h 0
  simp at h0

private theorem single_one_two_ne_zero : (Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ 0 := by
  intro h
  have h1 := Finsupp.ext_iff.1 h 1
  simp at h1

private theorem shapeExampleGen1_eq :
    shapeExampleGen1 = monomial (Finsupp.single 1 2) (1 : ℚ) - 1 := by
  rw [shapeExampleGen1, X, monomial_pow, one_pow]
  have h2 : 2 • Finsupp.single (1 : Fin 2) 1 = Finsupp.single (1 : Fin 2) 2 := by
    rw [two_nsmul, ← Finsupp.single_add]
  rw [h2]

@[simp]
theorem degree_shapeExampleGen0 (m : MonomialOrder (Fin 2)) :
    m.degree shapeExampleGen0 = Finsupp.single 0 1 :=
  degree_monomial_one_sub_one m single_zero_one_ne_zero

@[simp]
theorem degree_shapeExampleGen1 (m : MonomialOrder (Fin 2)) :
    m.degree shapeExampleGen1 = Finsupp.single 1 2 := by
  rw [shapeExampleGen1_eq]
  exact degree_monomial_one_sub_one m single_one_two_ne_zero

theorem monic_shapeExampleGen0 (m : MonomialOrder (Fin 2)) :
    m.Monic shapeExampleGen0 :=
  monic_monomial_one_sub_one m single_zero_one_ne_zero

theorem monic_shapeExampleGen1 (m : MonomialOrder (Fin 2)) :
    m.Monic shapeExampleGen1 := by
  rw [shapeExampleGen1_eq]
  exact monic_monomial_one_sub_one m single_one_two_ne_zero

private theorem not_single_zero_one_le_and_not_single_one_two_le_iff (c : Fin 2 →₀ ℕ) :
    (¬ Finsupp.single 0 1 ≤ c ∧ ¬ Finsupp.single 1 2 ≤ c) ↔
      (c = 0 ∨ c = Finsupp.single 1 1) := by
  have h0 : Finsupp.single 0 1 ≤ c ↔ 1 ≤ c 0 := by
    refine ⟨fun h ↦ by simpa using h 0, fun h i ↦ ?_⟩
    fin_cases i
    · simpa using h
    · simp
  have h1 : Finsupp.single 1 2 ≤ c ↔ 2 ≤ c 1 := by
    refine ⟨fun h ↦ by simpa using h 1, fun h i ↦ ?_⟩
    fin_cases i
    · simp
    · simpa using h
  rw [h0, h1]
  refine ⟨fun ⟨hc0, hc1⟩ ↦ ?_, ?_⟩
  · have hc0' : c 0 = 0 := by omega
    have hc1' : c 1 = 0 ∨ c 1 = 1 := by omega
    rcases hc1' with h10 | h11
    · left
      ext i
      fin_cases i <;> simp [hc0', h10]
    · right
      ext i
      fin_cases i <;> simp [hc0', h11]
  · rintro (rfl | rfl) <;> simp

private theorem eval_pos_eq_zero_of_mem_shapeExampleIdeal {p : MvPolynomial (Fin 2) ℚ}
    (hp : p ∈ shapeExampleIdeal) :
    eval ![(1 : ℚ), 1] p = 0 := by
  have hle : shapeExampleIdeal ≤ RingHom.ker (eval ![(1 : ℚ), 1]) := by
    rw [shapeExampleIdeal, Ideal.span_le]
    rintro g (rfl | rfl)
    · change eval ![(1 : ℚ), 1] (X 0 - 1) = 0
      simp
    · change eval ![(1 : ℚ), 1] (X 1 ^ 2 - 1) = 0
      simp
  exact hle hp

private theorem eval_neg_eq_zero_of_mem_shapeExampleIdeal {p : MvPolynomial (Fin 2) ℚ}
    (hp : p ∈ shapeExampleIdeal) :
    eval ![(1 : ℚ), -1] p = 0 := by
  have hle : shapeExampleIdeal ≤ RingHom.ker (eval ![(1 : ℚ), -1]) := by
    rw [shapeExampleIdeal, Ideal.span_le]
    rintro g (rfl | rfl)
    · change eval ![(1 : ℚ), -1] (X 0 - 1) = 0
      simp
    · change eval ![(1 : ℚ), -1] (X 1 ^ 2 - 1) = 0
      simp
  exact hle hp

private theorem eq_zero_of_mem_shapeExampleIdeal_of_support_subset {r : MvPolynomial (Fin 2) ℚ}
    (hrI : r ∈ shapeExampleIdeal)
    (hsupp : ∀ c ∈ r.support, c = 0 ∨ c = Finsupp.single 1 1) :
    r = 0 := by
  classical
  have hr_decomp : r = C (r.coeff 0) + C (r.coeff (Finsupp.single 1 1)) * X 1 := by
    ext c
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, X, coeff_monomial]
    rcases eq_or_ne c 0 with rfl | hc0
    · have h01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
        intro h
        have := Finsupp.ext_iff.1 h 1
        simp at this
      simp [h01]
    · rcases eq_or_ne c (Finsupp.single 1 1) with rfl | hc1
      · simp [hc0.symm]
      · have hnot : c ∉ r.support := fun hc ↦ (hsupp c hc).elim hc0 hc1
        rw [notMem_support_iff.1 hnot]
        simp [hc0.symm, Ne.symm hc1]
  have hpos := eval_pos_eq_zero_of_mem_shapeExampleIdeal hrI
  have hneg := eval_neg_eq_zero_of_mem_shapeExampleIdeal hrI
  rw [hr_decomp] at hpos hneg
  simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    at hpos hneg
  have hc0 : r.coeff 0 = 0 := by linarith
  have hc1 : r.coeff (Finsupp.single 1 1) = 0 := by linarith
  rw [hr_decomp, hc0, hc1]
  simp

/-- The basis `shapeExampleBasis = {X 0 - 1, X 1 ^ 2 - 1}` is a Gröbner basis of
`shapeExampleIdeal` for any monomial order `m` on `Fin 2`. -/
theorem isGroebnerBasis_shapeExampleBasis (m : MonomialOrder (Fin 2)) :
    m.IsGroebnerBasis shapeExampleBasis shapeExampleIdeal := by
  rw [isGroebnerBasis_iff_isRemainder_zero]
  refine ⟨Ideal.subset_span, fun f hf ↦ ?_⟩
  obtain ⟨r, hr⟩ := m.exists_isRemainder (B := shapeExampleBasis)
    (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h) f
  have hrI : r ∈ shapeExampleIdeal := by
    have hfr : f - r ∈ shapeExampleIdeal := hr.sub_mem_span
    simpa using shapeExampleIdeal.sub_mem hf hfr
  have hr0 : r = 0 := by
    refine eq_zero_of_mem_shapeExampleIdeal_of_support_subset hrI fun c hc ↦ ?_
    refine (not_single_zero_one_le_and_not_single_one_two_le_iff c).1 ⟨?_, ?_⟩
    · rw [← degree_shapeExampleGen0 m]
      exact hr.not_degree_le hc (Or.inl rfl) (monic_shapeExampleGen0 m).ne_zero
    · rw [← degree_shapeExampleGen1 m]
      exact hr.not_degree_le hc (Or.inr rfl) (monic_shapeExampleGen1 m).ne_zero
  rwa [hr0] at hr

/-- The two-element set `shapeExampleBasis = {X 0 - 1, X 1 ^ 2 - 1}` is the reduced monic
Gröbner basis of `shapeExampleIdeal` with respect to any monomial order `m` on `Fin 2` (in
particular `MonomialOrder.lex`, placing `shapeExampleIdeal` in shape position with respect to
$x_1$). -/
theorem isReducedGroebnerBasis_shapeExampleBasis (m : MonomialOrder (Fin 2)) :
    m.IsReducedGroebnerBasis shapeExampleBasis shapeExampleIdeal where
  isGroebnerBasis := isGroebnerBasis_shapeExampleBasis m
  ne_zero := by
    rintro g (rfl | rfl)
    · exact (monic_shapeExampleGen0 m).ne_zero
    · exact (monic_shapeExampleGen1 m).ne_zero
  monic := by
    rintro g (rfl | rfl)
    · exact monic_shapeExampleGen0 m
    · exact monic_shapeExampleGen1 m
  not_degree_le := by
    classical
    rintro g (rfl | rfl) c hc h (rfl | rfl) hne
    · exact (hne rfl).elim
    · rw [degree_shapeExampleGen1]
      rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc0
      · rw [X] at hc1
        rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]
        intro hle
        have := hle 1
        simp at this
      · rw [MvPolynomial.one_def] at hc0
        rw [Finset.mem_singleton.1 (support_monomial_subset hc0)]
        intro hle
        have := hle 1
        simp at this
    · rw [degree_shapeExampleGen0]
      rw [shapeExampleGen1_eq] at hc
      rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc0
      · rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]
        intro hle
        have := hle 0
        simp at this
      · rw [MvPolynomial.one_def] at hc0
        rw [Finset.mem_singleton.1 (support_monomial_subset hc0)]
        intro hle
        have := hle 0
        simp at this
    · exact (hne rfl).elim

/-- The standard monomial basis $\mathcal{B}$ of `shapeExampleIdeal` consists of the two
exponents `0` and `Finsupp.single 1 1` (corresponding to $\{1, x_1\}$, so $D = 2$). -/
theorem standardMonomials_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    m.standardMonomials shapeExampleIdeal = {0, Finsupp.single 1 1} := by
  ext c
  rw [(isGroebnerBasis_shapeExampleBasis m).mem_standardMonomials_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← not_single_zero_one_le_and_not_single_one_two_le_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ g hg _ ↦ ?_⟩
  · rw [← degree_shapeExampleGen0 m]
    exact h shapeExampleGen0 (Or.inl rfl) (monic_shapeExampleGen0 m).ne_zero
  · rw [← degree_shapeExampleGen1 m]
    exact h shapeExampleGen1 (Or.inr rfl) (monic_shapeExampleGen1 m).ne_zero
  · rcases hg with rfl | rfl
    · rwa [degree_shapeExampleGen0 m]
    · rwa [degree_shapeExampleGen1 m]

/-- Finite type instance for the standard monomials of `shapeExampleIdeal`. -/
noncomputable scoped instance instFintypeStandardMonomialsShapeExampleIdeal
    (m : MonomialOrder (Fin 2)) :
    Fintype (m.standardMonomials shapeExampleIdeal) :=
  Fintype.ofFinset ({0, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) fun c ↦ by
    simp [standardMonomials_shapeExampleIdeal]

/-- Nonemptiness of the standard monomial basis of `shapeExampleIdeal`. -/
scoped instance instNonemptyStandardMonomialsShapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    Nonempty (m.standardMonomials shapeExampleIdeal) :=
  ⟨⟨0, by rw [standardMonomials_shapeExampleIdeal]; exact Or.inl rfl⟩⟩

/-- The dimension $D = |\mathcal{B}|$ of $\mathbb{Q}[x_0, x_1] / \mathrm{shapeExampleIdeal}$ is
$2$. -/
theorem card_standardMonomials_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    Fintype.card (m.standardMonomials shapeExampleIdeal) = 2 := by
  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have := Finsupp.ext_iff.1 h 1
    simp at this
  rw [Fintype.card_ofFinset, Finset.card_pair hne]

private theorem mem_restrictSupport_shapeExampleIdeal (m : MonomialOrder (Fin 2))
    (c₀ c₁ : ℚ) :
    monomial 0 c₀ + monomial (Finsupp.single 1 1) c₁ ∈
      restrictSupport ℚ (m.standardMonomials shapeExampleIdeal) := by
  classical
  rw [mem_restrictSupport_iff, standardMonomials_shapeExampleIdeal]
  intro c hc
  rcases Finset.mem_union.1 (support_add hc) with h0 | h1
  · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset h0))
  · exact Or.inr (Finset.mem_singleton.1 (support_monomial_subset h1))

private theorem linearForm_shapeExample :
    (∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i : MvPolynomial (Fin 2) ℚ) =
      X 0 + C 2 * X 1 := by
  rw [Fin.sum_univ_two]
  simp

private theorem quotientNormalForm_linearForm_mul_zero (m : MonomialOrder (Fin 2)) :
    quotientNormalForm m shapeExampleIdeal
        ((∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i) * monomial 0 1) =
      monomial 0 1 + monomial (Finsupp.single 1 1) 2 := by
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExampleIdeal m 1 2, ?_⟩
  have hsub : (∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i) * monomial 0 1 -
      (monomial 0 1 + monomial (Finsupp.single 1 1) 2) = shapeExampleGen0 := by
    rw [linearForm_shapeExample, shapeExampleGen0, ← MvPolynomial.one_def, mul_one,
      X, X, C_mul_monomial, mul_one]
    ring
  rw [hsub]
  exact Ideal.subset_span (Or.inl rfl)

private theorem quotientNormalForm_linearForm_mul_single_one (m : MonomialOrder (Fin 2)) :
    quotientNormalForm m shapeExampleIdeal
        ((∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i) * monomial (Finsupp.single 1 1) 1) =
      monomial 0 2 + monomial (Finsupp.single 1 1) 1 := by
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExampleIdeal m 2 1, ?_⟩
  have hsub : (∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i) * monomial (Finsupp.single 1 1) 1 -
      (monomial 0 2 + monomial (Finsupp.single 1 1) 1) =
        X 1 * shapeExampleGen0 + C 2 * shapeExampleGen1 := by
    have h2 : (monomial 0 (2 : ℚ) : MvPolynomial (Fin 2) ℚ) = C 2 * 1 := by
      rw [MvPolynomial.one_def, C_mul_monomial, mul_one]
    have hX1 : (monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) : MvPolynomial (Fin 2) ℚ) =
      X 1 := rfl
    rw [linearForm_shapeExample, h2, hX1, shapeExampleGen0, shapeExampleGen1]
    ring
  rw [hsub]
  exact shapeExampleIdeal.add_mem
    (shapeExampleIdeal.mul_mem_left _ (Ideal.subset_span (Or.inl rfl)))
    (shapeExampleIdeal.mul_mem_left _ (Ideal.subset_span (Or.inr rfl)))

/-- Every entry of the multiplication matrix $M_T$ of the linear form $t = x_0 + 2 x_1$ on
$\mathbb{Q}[x_0, x_1] / \mathrm{shapeExampleIdeal}$ is nonzero. -/
theorem linearFormMulMatrix_shapeExampleIdeal_ne_zero (m : MonomialOrder (Fin 2))
    [DecidableEq (m.standardMonomials shapeExampleIdeal)]
    (w w_j : m.standardMonomials shapeExampleIdeal) :
    linearFormMulMatrix m shapeExampleIdeal ![(1 : ℚ), 2] w w_j ≠ 0 := by
  classical
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have := Finsupp.ext_iff.1 h 1
    simp at this
  rw [linearFormMulMatrix, quotientMulMatrix_apply, quotientReprVec_apply]
  have hw : w.1 = 0 ∨ w.1 = Finsupp.single 1 1 := by
    simpa [standardMonomials_shapeExampleIdeal] using w.2
  have hw_j : w_j.1 = 0 ∨ w_j.1 = Finsupp.single 1 1 := by
    simpa [standardMonomials_shapeExampleIdeal] using w_j.2
  rcases hw_j with hw_j0 | hw_j1 <;> rcases hw with hw0 | hw1
  · rw [hw_j0, quotientNormalForm_linearForm_mul_zero, hw0, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial, coeff_monomial]
    simp [h01.symm]
  · rw [hw_j0, quotientNormalForm_linearForm_mul_zero, hw1, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial, coeff_monomial]
    simp [h01]
  · rw [hw_j1, quotientNormalForm_linearForm_mul_single_one, hw0, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial, coeff_monomial]
    simp [h01.symm]
  · rw [hw_j1, quotientNormalForm_linearForm_mul_single_one, hw1, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial, coeff_monomial]
    simp [h01]

/-- Although `shapeExampleIdeal` is a zero-dimensional radical ideal in shape position with
respect to $x_1$ (`isReducedGroebnerBasis_shapeExampleBasis MonomialOrder.lex`), the
multiplication matrix $M_T$ of the linear form $t = x_0 + 2 x_1$ has entry density `1` ($100\%$
dense). -/
theorem entryDensity_linearFormMulMatrix_shapeExampleIdeal
    [DecidableEq (MonomialOrder.lex.standardMonomials shapeExampleIdeal)] :
    entryDensity
        (linearFormMulMatrix MonomialOrder.lex shapeExampleIdeal ![(1 : ℚ), 2]) = 1 := by
  rw [entryDensity_eq_one_iff_forall_ne_zero]
  exact linearFormMulMatrix_shapeExampleIdeal_ne_zero MonomialOrder.lex

end ShapeDensityExample

end Papers.arxiv_2607_06397
