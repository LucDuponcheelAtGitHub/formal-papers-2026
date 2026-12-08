module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyu Guo, Hao Shen, Junqi Liu, Lihong Zhi,
   "Formalizing Gröbner Basis Theory in Lean", arXiv:2602.12772,
   https://arxiv.org/abs/2602.12772. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12772.Prerequisites.RingTheory.Groebner.Embedding

/-!
# Finite Characterization of Infinite Gröbner Bases

Formalization of Section 4 (*Finite Characterization of Infinite Gröbner Bases*) of Guo, Shen,
Liu, and Zhi, *Formalizing Gröbner Basis Theory in Lean* (`arXiv:2602.12772`), over standard
Lean axioms. We formalize monomial order embeddings (`OrderEmbedding`), pullback monomial orders
(`ofInjective`), invariance of remainders and Gröbner bases under variable embeddings, existence of
finite Gröbner bases for finitely generated ideals over arbitrary variable index types, the
general filter `liminf` and `⋃_{s ∈ F} ⋂_{j ∈ s}` reduced Gröbner basis limit theorems, the
countable Iima–Yoshino `ℕ` specialization, and a concrete non-Noetherian infinite-variable witness
in `MvPolynomial ℕ ℚ`.

## Main declarations

- `Papers.arxiv_2602_12772.OrderEmbedding`,
  `Papers.arxiv_2602_12772.orderEmbedding_injective`,
  `Papers.arxiv_2602_12772.orderEmbedding_monotone`: monomial order embeddings and their
  defining injectivity and monotonicity properties.
- `Papers.arxiv_2602_12772.ofInjective`,
  `Papers.arxiv_2602_12772.embeddingOfInjective`,
  `Papers.arxiv_2602_12772.embeddingLex`: pullback monomial orders along injections and
  lexicographic embeddings along strictly monotone maps.
- `Papers.arxiv_2602_12772.isRemainder_killCompl_of_isRemainder_rename`,
  `Papers.arxiv_2602_12772.isRemainder_iff_isRemainder_rename`,
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_isGroebnerBasis_rename`,
  `Papers.arxiv_2602_12772.isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename`: invariance
  of polynomial remainders, Gröbner bases, and reduced Gröbner bases under variable embeddings.
- `Papers.arxiv_2602_12772.exists_isGroebnerBasis_finite_of_exists_span_finite`,
  `Papers.arxiv_2602_12772.fg_iff_exists_finset_isGroebnerBasis`: finite Gröbner bases for
  finitely generated ideals over arbitrary variable types.
- `Papers.arxiv_2602_12772.isReduced_liminf`,
  `Papers.arxiv_2602_12772.isReduced_iUnion_iInter_filter`: filter-limit characterizations of
  reduced Gröbner bases over arbitrary index types.
- `Papers.arxiv_2602_12772.iUnion_iInter_cofinite_eq_iUnion_iInter_ge`,
  `Papers.arxiv_2602_12772.isReduced_iUnion_iInter_nat`,
  `Papers.arxiv_2602_12772.isReduced_iUnion_iInter_Iic_nat`: countable Iima–Yoshino
  specialization over `ℕ`.
- `Papers.arxiv_2602_12772.natOrder`, `Papers.arxiv_2602_12772.infiniteIdempotentBasis`,
  `Papers.arxiv_2602_12772.infiniteIdempotentBasisPrefix`,
  `Papers.arxiv_2602_12772.isReducedGroebnerBasis_infiniteIdempotentBasis`,
  `Papers.arxiv_2602_12772.not_fg_ideal_span_infiniteIdempotentBasis`,
  `Papers.arxiv_2602_12772.isReducedGroebnerBasis_infiniteIdempotentBasisPrefix`,
  `Papers.arxiv_2602_12772.liminf_infiniteIdempotentBasis_eq`,
  `Papers.arxiv_2602_12772.infiniteIdempotentBasis_joint_witness`: concrete non-Noetherian
  infinite-variable witness in `MvPolynomial ℕ ℚ`.

## Source correspondence

Corresponds to `main.tex` (Section 4,
lines 598–707):
- Definition 11 (`\label{order_embedding}`, lines 606–619):
  `Papers.arxiv_2602_12772.OrderEmbedding`,
  `Papers.arxiv_2602_12772.orderEmbedding_injective`,
  `Papers.arxiv_2602_12772.orderEmbedding_monotone`.
- Pullback order and embeddings (lines 620–635):
  `Papers.arxiv_2602_12772.ofInjective`,
  `Papers.arxiv_2602_12772.embeddingOfInjective`,
  `Papers.arxiv_2602_12772.embeddingLex`.
- Lemma 1 (lines 636–646):
  `Papers.arxiv_2602_12772.isRemainder_killCompl_of_isRemainder_rename`.
- Lemma 2 (`\label{remainder_invar}`, lines 648–660):
  `Papers.arxiv_2602_12772.isRemainder_iff_isRemainder_rename`.
- Lemma 3 (`\label{gb_invar}`, lines 662–674):
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_isGroebnerBasis_rename`,
  `Papers.arxiv_2602_12772.isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename`.
- Lemma 4 (`\label{gb_exist'}`, lines 675–685):
  `Papers.arxiv_2602_12772.exists_isGroebnerBasis_finite_of_exists_span_finite`,
  `Papers.arxiv_2602_12772.fg_iff_exists_finset_isGroebnerBasis`.
- Theorem 10 (`\label{reduced_gb_lim}`, lines 687–704):
  `Papers.arxiv_2602_12772.isReduced_liminf`,
  `Papers.arxiv_2602_12772.isReduced_iUnion_iInter_filter`.
- Countable Iima–Yoshino specialization (lines 705–707):
  `Papers.arxiv_2602_12772.iUnion_iInter_cofinite_eq_iUnion_iInter_ge`,
  `Papers.arxiv_2602_12772.isReduced_iUnion_iInter_nat`,
  `Papers.arxiv_2602_12772.isReduced_iUnion_iInter_Iic_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12772

open MvPolynomial MonomialOrder Filter
open scoped MonomialOrder

/-! ### 1. Monomial order embeddings and pullback orders -/

/-- **Definition 11**: an embedding of monomial orders from
`m' : MonomialOrder σ'` into `m : MonomialOrder σ` is an injective variable map `σ' ↪ σ` whose
induced exponent-vector pushforward `Finsupp.mapDomain` is monotone with respect to `m'` and `m`.
-/
abbrev OrderEmbedding := @_root_.MonomialOrder.Embedding

/-- Condition (1) of Definition 11: the underlying variable map of an `OrderEmbedding` is
injective. -/
theorem orderEmbedding_injective {σ' σ : Type*} {m' : MonomialOrder σ'}
    {m : MonomialOrder σ} (e : OrderEmbedding m' m) : Function.Injective e :=
  e.coe_injective

/-- Condition (2) of Definition 11: the exponent-vector pushforward induced by an `OrderEmbedding`
is monotone. -/
theorem orderEmbedding_monotone {σ' σ : Type*} {m' : MonomialOrder σ'}
    {m : MonomialOrder σ} (e : OrderEmbedding m' m) :
    Monotone (m.toSyn ∘ Finsupp.mapDomain e ∘ m'.toSyn.symm) :=
  e.monotone

/-- Pullback monomial order on `σ' →₀ ℕ` induced by an injective variable map `f : σ' → σ` and
a monomial order `m` on `σ →₀ ℕ`. -/
noncomputable abbrev ofInjective := @_root_.MonomialOrder.ofInjective

/-- Canonical monomial order embedding from the pullback order `ofInjective m hf` into `m`. -/
noncomputable abbrev embeddingOfInjective := @_root_.MonomialOrder.Embedding.ofInjective

/-- Monomial order embedding between lexicographic orders induced by a strictly monotone variable
map. -/
noncomputable abbrev embeddingLex := @_root_.MonomialOrder.Embedding.lex

/-! ### 2. Invariance of remainders and Gröbner bases under embeddings -/

/-- **Lemma 1** (`arXiv:2602.12772`, Section 4): if `r` is a remainder of `p.rename e` on
division by `rename e '' B` in the ambient polynomial ring, then `r.killCompl e.coe_injective` is
a remainder of `p` on division by `B`. -/
theorem isRemainder_killCompl_of_isRemainder_rename {σ' σ R : Type*} [CommSemiring R]
    {m' : MonomialOrder σ'} {m : MonomialOrder σ} (e : OrderEmbedding m' m)
    {p : MvPolynomial σ' R} {B : Set (MvPolynomial σ' R)} {r : MvPolynomial σ R}
    (h : m.IsRemainder (p.rename e) (rename e '' B) r) :
    m'.IsRemainder p B (r.killCompl e.coe_injective) :=
  e.isRemainder_killCompl_of_isRemainder_rename h

/-- **Lemma 2**: `r` is a remainder of `p` on division by `B` if and
only if `r.rename e` is a remainder of `p.rename e` on division by `rename e '' B`. -/
theorem isRemainder_iff_isRemainder_rename {σ' σ R : Type*} [CommSemiring R]
    {m' : MonomialOrder σ'} {m : MonomialOrder σ} (e : OrderEmbedding m' m)
    (p : MvPolynomial σ' R) (B : Set (MvPolynomial σ' R)) (r : MvPolynomial σ' R) :
    m'.IsRemainder p B r ↔ m.IsRemainder (p.rename e) (rename e '' B) (r.rename e) :=
  e.isRemainder_iff_isRemainder_rename p B r

/-- **Lemma 3**: `G` is a Gröbner basis of `I` if and only if
`rename e '' G` is a Gröbner basis of the extended ideal `I.map (rename e)`. -/
theorem isGroebnerBasis_iff_isGroebnerBasis_rename {σ' σ R : Type*} [CommSemiring R]
    {m' : MonomialOrder σ'} {m : MonomialOrder σ} (e : OrderEmbedding m' m)
    (G : Set (MvPolynomial σ' R)) (I : Ideal (MvPolynomial σ' R)) :
    m'.IsGroebnerBasis G I ↔
      m.IsGroebnerBasis (rename e '' G) (I.map (rename (e : σ' → σ))) :=
  e.isGroebnerBasis_iff_isGroebnerBasis_rename G I

/-- Under a monomial order embedding, `G` is a reduced monic Gröbner basis of `I` if and only if
`rename e '' G` is a reduced monic Gröbner basis of `I.map (rename e)`. -/
theorem isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename {σ' σ R : Type*}
    [CommSemiring R] {m' : MonomialOrder σ'} {m : MonomialOrder σ} (e : OrderEmbedding m' m)
    (G : Set (MvPolynomial σ' R)) (I : Ideal (MvPolynomial σ' R)) :
    m'.IsReducedGroebnerBasis G I ↔
      m.IsReducedGroebnerBasis (rename e '' G) (I.map (rename (e : σ' → σ))) :=
  e.isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename G I

/-! ### 3. Finite Gröbner bases for finitely generated ideals -/

/-- **Lemma 4**: over a field, any ideal spanned by a finite set of
polynomials in `MvPolynomial σ k` admits a finite Gröbner basis. -/
theorem exists_isGroebnerBasis_finite_of_exists_span_finite {σ k : Type*} [Field k]
    (m : MonomialOrder σ) {B : Set (MvPolynomial σ k)} (hB : B.Finite) :
    ∃ G : Set (MvPolynomial σ k), m.IsGroebnerBasis G (Ideal.span B) ∧ G.Finite :=
  m.exists_isGroebnerBasis_finite_of_finite hB

/-- In a polynomial ring over a Noetherian commutative ring (in particular, over a field) with
arbitrary variable index type `σ`, an ideal is finitely generated if and only if it admits a
finite Gröbner basis. -/
theorem fg_iff_exists_finset_isGroebnerBasis {σ R : Type*} [CommRing R] [IsNoetherianRing R]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) :
    I.FG ↔ ∃ G : Finset (MvPolynomial σ R), m.IsGroebnerBasis G I :=
  m.fg_iff_exists_finset_isGroebnerBasis I

/-! ### 4. Filter limits of reduced Gröbner bases and countable specialization -/

private theorem iUnion_iInter_filter_eq_liminf {ι β : Type*} (f : Filter ι) (A : ι → Set β) :
    (⋃ s ∈ f, ⋂ j ∈ s, A j) = f.liminf A := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop, Filter.mem_liminf_iff_eventually_mem,
    Filter.eventually_iff_exists_mem]

/-- **Theorem 10** (`\label{reduced_gb_lim}`, filter `liminf` formulation): over a field, if `f`
is a proper filter on `α` (`f.NeBot`) and `e a : OrderEmbedding (m' a) m` is a family of
monomial order embeddings whose images cover `Set.univ` in `Filter.liminf`, then
`f.liminf fun a ↦ rename (e a) '' G' a` is the reduced monic Gröbner basis of `I`. -/
theorem isReduced_liminf {σ α k : Type*} [Field k] {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ k)} {σ' : α → Type*} {m' : (a : α) → MonomialOrder (σ' a)}
    {f : Filter α} [f.NeBot] (e : (a : α) → OrderEmbedding (m' a) m)
    (hI : (Set.univ : Set σ) = f.liminf (fun x ↦ Set.range (e x)))
    {G' : (a : α) → Set (MvPolynomial (σ' a) k)}
    (hG' : ∀ a, (m' a).IsReducedGroebnerBasis (G' a) (I.comap (rename (e a)))) :
    m.IsReducedGroebnerBasis (f.liminf fun a ↦ rename (e a) '' G' a) I :=
  IsReducedGroebnerBasis.liminf e hI hG'

/-- **Theorem 10** (`\label{reduced_gb_lim}`, filter `⋃_{s ∈ F} ⋂_{j ∈ s}` formulation): for any
family of variable subsets `σ' : ι → Set σ` and proper filter `f : Filter ι` (`f.NeBot`) with
`(⋃ s ∈ f, ⋂ j ∈ s, σ' j) = Set.univ`, if `G j` is the reduced monic Gröbner basis of
`I.comap (rename Subtype.val)` under `ofInjective m Subtype.val_injective`, then
`⋃ s ∈ f, ⋂ j ∈ s, rename (Subtype.val : σ' j → σ) '' G j` is the reduced monic Gröbner basis
of `I`. -/
theorem isReduced_iUnion_iInter_filter {σ ι k : Type*} [Field k] {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ k)} {σ' : ι → Set σ} {f : Filter ι} [f.NeBot]
    (hcover : (⋃ s ∈ f, ⋂ j ∈ s, σ' j) = Set.univ)
    {G : (j : ι) → Set (MvPolynomial (σ' j) k)}
    (hG : ∀ j,
      (ofInjective m (Subtype.val_injective (p := (· ∈ σ' j)))).IsReducedGroebnerBasis
        (G j) (I.comap (rename (Subtype.val : σ' j → σ)))) :
    m.IsReducedGroebnerBasis
      (⋃ s ∈ f, ⋂ j ∈ s, rename (Subtype.val : σ' j → σ) '' G j) I := by
  let e := fun j : ι ↦ embeddingOfInjective m (Subtype.val_injective (p := (· ∈ σ' j)))
  have hrange : ∀ j : ι, Set.range (e j) = σ' j := fun j ↦ by
    ext x
    simp [e, embeddingOfInjective]
  have hlim : (Set.univ : Set σ) = f.liminf (fun j ↦ Set.range (e j)) := by
    rw [← iUnion_iInter_filter_eq_liminf]
    simp_rw [hrange]
    exact hcover.symm
  rw [iUnion_iInter_filter_eq_liminf]
  exact isReduced_liminf e hlim hG

/-- On `ℕ`, the union-intersection over the cofinite filter coincides with the eventual union
`⋃ n : ℕ, ⋂ i ≥ n, G i`. -/
theorem iUnion_iInter_cofinite_eq_iUnion_iInter_ge {β : Type*} (G : ℕ → Set β) :
    (⋃ A ∈ (Filter.cofinite : Filter ℕ), ⋂ i ∈ A, G i) = ⋃ n : ℕ, ⋂ i ≥ n, G i := by
  rw [iUnion_iInter_filter_eq_liminf]
  ext x
  simp [Filter.mem_liminf_iff_eventually_mem, Nat.cofinite_eq_atTop, Filter.eventually_atTop]

/-- Countable `Filter.cofinite` limit of reduced Gröbner bases along a sequence of monomial order
embeddings `e n : OrderEmbedding (m' n) m`. -/
theorem isReduced_iUnion_iInter_nat {σ k : Type*} [Field k] {m : MonomialOrder σ}
    {σ' : ℕ → Type*} {m' : (n : ℕ) → MonomialOrder (σ' n)}
    (e : (n : ℕ) → OrderEmbedding (m' n) m)
    (hlim : (Set.univ : Set σ) = Filter.cofinite.liminf (fun n ↦ Set.range (e n)))
    {I : Ideal (MvPolynomial σ k)} {G' : (n : ℕ) → Set (MvPolynomial (σ' n) k)}
    (hG' : ∀ n, (m' n).IsReducedGroebnerBasis (G' n) (I.comap (rename (e n)))) :
    m.IsReducedGroebnerBasis (⋃ n : ℕ, ⋂ i ≥ n, rename (e i) '' G' i) I :=
  IsReducedGroebnerBasis.iUnion_iInter_nat e hlim hG'

/-- **Countable Iima–Yoshino specialization**: for any ideal `I` in `MvPolynomial ℕ k`, if `G' n`
is the reduced monic Gröbner basis of `I.comap (rename Subtype.val)` on `Set.Iic n` under the
pullback order, then `⋃ n : ℕ, ⋂ i ≥ n, rename (Subtype.val : Set.Iic i → ℕ) '' G' i` is the
reduced monic Gröbner basis of `I`. -/
theorem isReduced_iUnion_iInter_Iic_nat {k : Type*} [Field k] (m : MonomialOrder ℕ)
    {I : Ideal (MvPolynomial ℕ k)} {G' : (n : ℕ) → Set (MvPolynomial (Set.Iic n) k)}
    (hG' : ∀ n,
      (ofInjective m (Subtype.val_injective (p := (· ∈ Set.Iic n)))).IsReducedGroebnerBasis
        (G' n) (I.comap (rename (Subtype.val : Set.Iic n → ℕ)))) :
    m.IsReducedGroebnerBasis
      (⋃ n : ℕ, ⋂ i ≥ n, rename (Subtype.val : Set.Iic i → ℕ) '' G' i) I :=
  IsReducedGroebnerBasis.iUnion_iInter_Iic_nat m hG'

/-! ### 5. Non-vacuity witness on a non-Noetherian infinite-variable ideal -/

/-- Well-ordered monomial order `natOrder` on `ℕ` obtained by pulling back `lex` on `ℕᵒᵈ`. -/
noncomputable abbrev natOrder := _root_.MonomialOrder.natOrder

/-- The infinite family `{X n ^ 2 - X n : n ∈ ℕ}` in `MvPolynomial ℕ ℚ`. -/
noncomputable abbrev infiniteIdempotentBasis := _root_.MonomialOrder.infiniteIdempotentBasis

/-- Finite-variable truncation of `infiniteIdempotentBasis` to `Set.Iic n`. -/
noncomputable abbrev infiniteIdempotentBasisPrefix :=
  _root_.MonomialOrder.infiniteIdempotentBasisPrefix

/-- `infiniteIdempotentBasis` is the reduced monic Gröbner basis of the ideal it generates in
`MvPolynomial ℕ ℚ` under every monomial order `m` on `ℕ`. -/
theorem isReducedGroebnerBasis_infiniteIdempotentBasis (m : MonomialOrder ℕ) :
    m.IsReducedGroebnerBasis infiniteIdempotentBasis (Ideal.span infiniteIdempotentBasis) :=
  _root_.MonomialOrder.isReducedGroebnerBasis_infiniteIdempotentBasis m

/-- The ideal spanned by `infiniteIdempotentBasis` in `MvPolynomial ℕ ℚ` is not finitely
generated. -/
theorem not_fg_ideal_span_infiniteIdempotentBasis :
    ¬ (Ideal.span infiniteIdempotentBasis).FG :=
  _root_.MonomialOrder.not_fg_ideal_span_infiniteIdempotentBasis

/-- On each finite prefix `Set.Iic n`, `infiniteIdempotentBasisPrefix n` is the reduced monic
Gröbner basis of the contraction of `Ideal.span infiniteIdempotentBasis`. -/
theorem isReducedGroebnerBasis_infiniteIdempotentBasisPrefix (m : MonomialOrder ℕ) (n : ℕ) :
    (ofInjective m (Subtype.val_injective (p := (· ∈ Set.Iic n)))).IsReducedGroebnerBasis
      (infiniteIdempotentBasisPrefix n)
      ((Ideal.span infiniteIdempotentBasis).comap (rename (Subtype.val : Set.Iic n → ℕ))) :=
  _root_.MonomialOrder.isReducedGroebnerBasis_infiniteIdempotentBasisPrefix m n

/-- The countable `Filter.cofinite` limit of `infiniteIdempotentBasisPrefix n` recovers
`infiniteIdempotentBasis`. -/
theorem liminf_infiniteIdempotentBasis_eq :
    (⋃ n : ℕ, ⋂ i ≥ n, rename (Subtype.val : Set.Iic i → ℕ) ''
      infiniteIdempotentBasisPrefix i) = infiniteIdempotentBasis :=
  _root_.MonomialOrder.liminf_infiniteIdempotentBasis_eq

/-- Joint non-vacuity witness for Theorem 10 on the non-Noetherian ideal
`I = Ideal.span {X n ^ 2 - X n : n ∈ ℕ}` in `MvPolynomial ℕ ℚ`: `I` is not finitely generated,
each finite-variable contraction admits `infiniteIdempotentBasisPrefix n` as its reduced Gröbner
basis, and their countable limit is the reduced Gröbner basis `infiniteIdempotentBasis` of `I`.
-/
theorem infiniteIdempotentBasis_joint_witness :
    let I := Ideal.span infiniteIdempotentBasis
    ¬ I.FG ∧
      (∀ n,
        (ofInjective natOrder (Subtype.val_injective (p := (· ∈ Set.Iic n)))).IsReducedGroebnerBasis
          (infiniteIdempotentBasisPrefix n) (I.comap (rename (Subtype.val : Set.Iic n → ℕ)))) ∧
      natOrder.IsReducedGroebnerBasis
        (⋃ n : ℕ, ⋂ i ≥ n, rename (Subtype.val : Set.Iic i → ℕ) ''
          infiniteIdempotentBasisPrefix i) I :=
  ⟨not_fg_ideal_span_infiniteIdempotentBasis,
    isReducedGroebnerBasis_infiniteIdempotentBasisPrefix natOrder,
    isReduced_iUnion_iInter_Iic_nat natOrder
      (isReducedGroebnerBasis_infiniteIdempotentBasisPrefix natOrder)⟩

end Papers.arxiv_2602_12772
