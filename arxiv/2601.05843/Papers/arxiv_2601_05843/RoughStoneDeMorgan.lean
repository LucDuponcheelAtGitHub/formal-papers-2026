module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Düntsch, Ewa Orłowska, "Discrete
   dualities for some algebras from rough sets", arXiv:2601.05843 (v1),
   https://arxiv.org/abs/2601.05843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05843.Prerequisites.Logic.NonClassical.DeMorganDuality
public import PaperLib.Order.Lattice.DoubleStoneDuality
public import Papers.arxiv_2601_05843.ApproximationSpace

/-!
# Algebras of Rough Sets, Regular Double Stone Algebras, and De Morgan Dualities

This module formalizes Sections 4, 5, and 6 of Düntsch and Orłowska:

1. The bounded distributive lattice structure on the collection $2^X_\theta$ of rough sets of an
   approximation space $\langle X, \theta \rangle$, together with the discrete duality for bounded
   distributive lattices and ordered frames.
   Characterization of regularity via prime-filter chains, discrete duality, and Comer's
   representation theorem:
   - `RegularDoubleStoneAlgebra` instance on `RoughSet A` (`FullRoughSetAlgebra`
     $\mathcal{P}_\theta(X)$)
   - `SubalgebraRoughSet` and Comer's theorem (`rdsa_iso_algebraOfRoughSets`, Theorem 5.1)
   - Varlet's prime-filter chain characterization (`regular_iff_primeFilter_isRDSAOrder`,
     Lemma 5.2)
   - Discrete duality for regular double Stone algebras and RDSA posets (Theorems 5.3–5.4)
3. De Morgan algebra structure on $2^X_\theta$ via set complementation
   $\neg \langle \underline{Y}, \overline{Y} \rangle$
   $= \langle \underline{-Y}, \overline{-Y} \rangle$, a nontrivial non-Boolean rough-set De Morgan
   algebra witness, and discrete duality for De Morgan algebras and De Morgan frames (Theorem 6.1).

## Main declarations

- `RoughSet.instDistribLattice`, `RoughSet.instBoundedOrder`: bounded distributive lattice
  structure on $2^X_\theta$.
- `stoneBoundedLatticeHom`, `discreteDuality_distribLattice`: discrete duality for bounded
  distributive lattices and ordered frames.
- `RoughSet.pcompl`, `RoughSet.dpcompl`, `RoughSet.instRegularDoubleStoneAlgebra`: the full
  regular double Stone algebra $\mathcal{P}_\theta(X)$ on $2^X_\theta$.
- `SubalgebraRoughSet`, `algebraOfRoughSets_is_rdsa`, `rdsa_iso_algebraOfRoughSets`: algebras of
  rough sets and Comer's representation theorem.
- `regular_iff_primeFilter_isRDSAOrder`, `discreteDuality_rdsa_correspondence`,
  `discreteDuality_rdsa_embeddings`: Varlet's chain characterization and discrete duality for
  regular double Stone algebras.
- `RoughSet.dmNeg`, `RoughSet.instDeMorganAlgebra`,
  `RoughSet.exists_nontrivial_deMorganAlgebra_not_boolean`, `discreteDuality_deMorgan`: De Morgan
  algebra of rough sets and discrete duality for De Morgan algebras.

## Source correspondence

Corresponds to
`DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`
(`arXiv:2601.05843v1`):

- Section 4 (pp. 6–7, eqs. `\label{rJoin}`–`\label{r1}`, Theorem `\label{thm:DDLat}`):
  `RoughSet.instDistribLattice`, `RoughSet.instBoundedOrder`, `stoneBoundedLatticeHom`,
  `orderedFrame_complex_distribLattice`, `distribLattice_stone_embedding`,
  `distribLattice_canonical_poset`, `orderedFrame_frame_embedding`,
  `discreteDuality_distribLattice`.
- Section 5 (`\label{sec:rdsa}`, pp. 7–9, eqs. `\label{c*}`–`\label{rds1}`, Theorem
  `\label{rhm:rsdaalg}`, Lemma `\label{lem:reg}`, Theorems `\label{thm:rdsa1}` and
  `\label{thm:rdsa2}`): `RoughSet.pcompl`, `RoughSet.dpcompl`,
  `RoughSet.instRegularDoubleStoneAlgebra`, `SubalgebraRoughSet`, `algebraOfRoughSets_is_rdsa`,
  `rdsa_iso_algebraOfRoughSets`, `regular_iff_primeFilter_isRDSAOrder`,
  `rdsa_canonical_isRDSAOrder`, `rdsaOrder_complex_is_rdsa`,
  `discreteDuality_rdsa_correspondence`, `rdsa_embed_complex_canonical`,
  `rdsaOrder_embed_canonical_complex`, `discreteDuality_rdsa_embeddings`.
- Section 6 (pp. 9–10, eqs. `(6.1)` and `\label{DeM1}`–`\label{FDeM2}`, Theorem
  `\label{thm: DeM}`): `RoughSet.dmNeg`, `RoughSet.dmNeg_ofSet`, `RoughSet.instDeMorganAlgebra`,
  `RoughSet.exists_nontrivial_deMorganAlgebra_not_boolean`,
  `deMorganFrame_complex_is_deMorganAlgebra`, `deMorganAlgebra_canonical_is_deMorganFrame`,
  `deMorganAlgebra_embed_complex_canonical`, `deMorganFrame_embed_canonical_complex`,
  `discreteDuality_deMorgan`.
-/

namespace Papers.arxiv_2601_05843

@[expose] public section

/-! ### Section 4: Lattice of rough sets and discrete duality for bounded distributive lattices -/

namespace RoughSet

variable {X : Type*} {A : ApproximationSpace X}

/-- Join of two rough sets:
$\langle \underline{Z}, \overline{Z} \rangle \lor \langle \underline{Y}, \overline{Y} \rangle$
$= \langle \underline{Z} \cup \underline{Y}, \overline{Z} \cup \overline{Y} \rangle$. -/
def sup (p q : RoughSet A) : RoughSet A where
  lower := p.lower ∪ q.lower
  upper := p.upper ∪ q.upper
  exists_set := by
    rw [RoughSet.exists_set_iff]
    refine ⟨?_, ?_, Set.union_subset_union p.lower_subset_upper q.lower_subset_upper, ?_⟩
    · rw [A.upperApprox_union, p.upperApprox_lower, q.upperApprox_lower]
    · rw [A.upperApprox_union, p.upperApprox_upper, q.upperApprox_upper]
    · rintro x ⟨hxU | hxU, hxL⟩
      · rw [Set.mem_union, not_or] at hxL
        exact ((RoughSet.exists_set_iff A p.lower p.upper).mp p.exists_set).2.2.2 x ⟨hxU, hxL.1⟩
      · rw [Set.mem_union, not_or] at hxL
        exact ((RoughSet.exists_set_iff A q.lower q.upper).mp q.exists_set).2.2.2 x ⟨hxU, hxL.2⟩

/-- Meet of two rough sets:
$\langle \underline{Z}, \overline{Z} \rangle \land \langle \underline{Y}, \overline{Y} \rangle$
$= \langle \underline{Z} \cap \underline{Y}, \overline{Z} \cap \overline{Y} \rangle$. -/
def inf (p q : RoughSet A) : RoughSet A where
  lower := p.lower ∩ q.lower
  upper := p.upper ∩ q.upper
  exists_set := by
    rw [RoughSet.exists_set_iff]
    refine ⟨?_, ?_, Set.inter_subset_inter p.lower_subset_upper q.lower_subset_upper, ?_⟩
    · rw [A.upperApprox_eq_self_iff_lowerApprox_eq_self, A.lowerApprox_inter,
        p.lowerApprox_lower, q.lowerApprox_lower]
    · rw [A.upperApprox_eq_self_iff_lowerApprox_eq_self, A.lowerApprox_inter,
        p.lowerApprox_upper, q.lowerApprox_upper]
    · rintro x ⟨⟨hxUp, hxUq⟩, hxL⟩
      rw [Set.mem_inter_iff, not_and_or] at hxL
      rcases hxL with hxLp | hxLq
      · exact ((RoughSet.exists_set_iff A p.lower p.upper).mp p.exists_set).2.2.2 x ⟨hxUp, hxLp⟩
      · exact ((RoughSet.exists_set_iff A q.lower q.upper).mp q.exists_set).2.2.2 x ⟨hxUq, hxLq⟩

/-- Bottom rough set $\mathbf{0} = \langle \emptyset, \emptyset \rangle$. -/
def bot (A : ApproximationSpace X) : RoughSet A where
  lower := ∅
  upper := ∅
  exists_set := ⟨∅, A.lowerApprox_empty.symm, A.upperApprox_empty.symm⟩

/-- Top rough set $\mathbf{1} = \langle X, X \rangle$. -/
def top (A : ApproximationSpace X) : RoughSet A where
  lower := Set.univ
  upper := Set.univ
  exists_set := ⟨Set.univ, A.lowerApprox_univ.symm, A.upperApprox_univ.symm⟩

/-- Componentwise order on rough sets: `p ≤ q ↔ p.lower ⊆ q.lower ∧ p.upper ⊆ q.upper`. -/
def le (p q : RoughSet A) : Prop :=
  p.lower ⊆ q.lower ∧ p.upper ⊆ q.upper

/-- Componentwise bounded distributive lattice structure on `RoughSet A`. -/
instance instDistribLattice : DistribLattice (RoughSet A) where
  le := le
  sup := sup
  inf := inf
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁.1 h₂.1) (Set.Subset.antisymm h₁.2 h₂.2)
  le_sup_left _ _ := ⟨Set.subset_union_left, Set.subset_union_left⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, Set.subset_union_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.union_subset h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩
  inf_le_left _ _ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩
  le_sup_inf p q r := by
    refine ⟨?_, ?_⟩
    · change (p.lower ∪ q.lower) ∩ (p.lower ∪ r.lower) ⊆ p.lower ∪ q.lower ∩ r.lower
      rw [← Set.union_inter_distrib_left]
    · change (p.upper ∪ q.upper) ∩ (p.upper ∪ r.upper) ⊆ p.upper ∪ q.upper ∩ r.upper
      rw [← Set.union_inter_distrib_left]

/-- Bounded order structure on `RoughSet A` with `⊥ = ⟨∅, ∅⟩` and `⊤ = ⟨Set.univ, Set.univ⟩`. -/
instance instBoundedOrder : BoundedOrder (RoughSet A) where
  top := top A
  bot := bot A
  le_top p := ⟨Set.subset_univ p.lower, Set.subset_univ p.upper⟩
  bot_le p := ⟨Set.empty_subset p.lower, Set.empty_subset p.upper⟩

/-- Order characterization on `RoughSet A`. -/
lemma le_iff {p q : RoughSet A} : p ≤ q ↔ p.lower ⊆ q.lower ∧ p.upper ⊆ q.upper := Iff.rfl

/-- Lower component of a join of rough sets. -/
@[simp, grind =] lemma lower_sup (p q : RoughSet A) : (p ⊔ q).lower = p.lower ∪ q.lower := rfl

/-- Upper component of a join of rough sets. -/
@[simp, grind =] lemma upper_sup (p q : RoughSet A) : (p ⊔ q).upper = p.upper ∪ q.upper := rfl

/-- Lower component of a meet of rough sets. -/
@[simp, grind =] lemma lower_inf (p q : RoughSet A) : (p ⊓ q).lower = p.lower ∩ q.lower := rfl

/-- Upper component of a meet of rough sets. -/
@[simp, grind =] lemma upper_inf (p q : RoughSet A) : (p ⊓ q).upper = p.upper ∩ q.upper := rfl

/-- Lower component of `⊥ : RoughSet A`. -/
@[simp, grind =] lemma lower_bot : (⊥ : RoughSet A).lower = ∅ := rfl

/-- Upper component of `⊥ : RoughSet A`. -/
@[simp, grind =] lemma upper_bot : (⊥ : RoughSet A).upper = ∅ := rfl

/-- Lower component of `⊤ : RoughSet A`. -/
@[simp, grind =] lemma lower_top : (⊤ : RoughSet A).lower = Set.univ := rfl

/-- Upper component of `⊤ : RoughSet A`. -/
@[simp, grind =] lemma upper_top : (⊤ : RoughSet A).upper = Set.univ := rfl

end RoughSet

/-- Stone representation bounded lattice homomorphism $h : L \to \mathrm{Cm}(\mathrm{Cf}(L))$
for a bounded distributive lattice $L$, sending
$a \mapsto \{F \in \mathrm{PrimeFilter}(L) \mid a \in F\}$. -/
def stoneBoundedLatticeHom (L : Type*) [DistribLattice L] [BoundedOrder L] :
    BoundedLatticeHom L (UpperSet (ModalAlgebra.PrimeFilter L))ᵒᵈ where
  toFun a :=
    OrderDual.toDual
      ⟨{F : ModalAlgebra.PrimeFilter L | a ∈ F.1}, fun _ _ hFG haF ↦ hFG haF⟩
  map_sup' a b := by
    apply OrderDual.ofDual.injective
    ext F
    exact Order.PFilter.sup_mem_iff
  map_inf' a b := by
    apply OrderDual.ofDual.injective
    ext F
    exact F.1.inf_mem_iff
  map_top' := by
    apply OrderDual.ofDual.injective
    ext F
    exact iff_true_intro F.1.top_mem
  map_bot' := by
    apply OrderDual.ofDual.injective
    ext F
    exact iff_false_intro F.1.bot_notMem

/-- `stoneBoundedLatticeHom L` preserves and reflects the lattice order. -/
@[simp, grind =]
theorem stoneBoundedLatticeHom_le_iff {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a b : L} : stoneBoundedLatticeHom L a ≤ stoneBoundedLatticeHom L b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab F haF ↦ F.1.mem_of_le hab haF⟩
  by_contra hnot
  obtain ⟨P₀, hP₀, haP, hbP⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hbP (@hab ⟨P₀, hP₀⟩ haP)

/-- `stoneBoundedLatticeHom L` is injective. -/
theorem stoneBoundedLatticeHom_injective (L : Type*) [DistribLattice L] [BoundedOrder L] :
    Function.Injective (stoneBoundedLatticeHom L) :=
  fun _ _ h ↦
    le_antisymm (stoneBoundedLatticeHom_le_iff.mp h.le) (stoneBoundedLatticeHom_le_iff.mp h.ge)

/-- Theorem 4.1(1a): for every ordered frame `(X, ≤)`, its complex algebra `(UpperSet X)ᵒᵈ` is a
bounded distributive lattice. -/
@[instance_reducible]
def orderedFrame_complex_distribLattice (X : Type*) [PartialOrder X] :
    DistribLattice (UpperSet X)ᵒᵈ :=
  inferInstance

/-- Theorem 4.1(1b): every bounded distributive lattice `L` embeds into
`(UpperSet (PrimeFilter L))ᵒᵈ` via `stoneBoundedLatticeHom L`. -/
theorem distribLattice_stone_embedding (L : Type*) [DistribLattice L] [BoundedOrder L] :
    Function.Injective (stoneBoundedLatticeHom L) ∧
      ∀ a b : L, stoneBoundedLatticeHom L a ≤ stoneBoundedLatticeHom L b ↔ a ≤ b :=
  ⟨stoneBoundedLatticeHom_injective L, fun _ _ ↦ stoneBoundedLatticeHom_le_iff⟩

/-- Theorem 4.1(2a): for every bounded distributive lattice `L`, its canonical prime-filter frame
`ModalAlgebra.PrimeFilter L` ordered by inclusion is a partial order. -/
@[instance_reducible]
def distribLattice_canonical_poset (L : Type*) [DistribLattice L] :
    PartialOrder (ModalAlgebra.PrimeFilter L) :=
  inferInstance

/-- Theorem 4.1(2b): for every ordered frame `(X, ≤)`, the principal prime-filter map
$k(x) = \{A \in \mathrm{Cm}(X) \mid x \in A\}$ is a relational frame embedding into
$\mathrm{Cf}(\mathrm{Cm}(X))$. -/
theorem orderedFrame_frame_embedding (X : Type*) [PartialOrder X] :
    IsFrameEmbedding (· ≤ ·) (· ≤ ·) (IsRDSAOrder.principalPrimeFilterEmbedding X) :=
  ⟨(IsRDSAOrder.principalPrimeFilterEmbedding X).injective,
    fun _ _ ↦ (IsRDSAOrder.principalPrimeFilterEmbedding X).map_rel_iff.symm⟩

/-- Discrete duality for bounded distributive lattices and ordered frames. -/
theorem discreteDuality_distribLattice :
    (∀ (L : Type*) [DistribLattice L] [BoundedOrder L],
      Function.Injective (stoneBoundedLatticeHom L)) ∧
    (∀ (X : Type*) [PartialOrder X],
      IsFrameEmbedding (· ≤ ·) (· ≤ ·) (IsRDSAOrder.principalPrimeFilterEmbedding X)) :=
  ⟨fun L _ _ ↦ stoneBoundedLatticeHom_injective L,
    fun X _ ↦ orderedFrame_frame_embedding X⟩

/-! ### Section 5: Regular double Stone algebras and Comer's representation theorem -/

namespace RoughSet

variable {X : Type*} {A : ApproximationSpace X}

/-- Pseudocomplement on `RoughSet A`:
$\langle \underline{Y}, \overline{Y} \rangle^* =
\langle (\overline{Y})^{\mathrm{c}}, (\overline{Y})^{\mathrm{c}} \rangle$. -/
def pcompl (p : RoughSet A) : RoughSet A where
  lower := p.upperᶜ
  upper := p.upperᶜ
  exists_set :=
    ⟨p.upperᶜ, by rw [A.lowerApprox_compl, p.upperApprox_upper],
      by rw [A.upperApprox_compl, p.lowerApprox_upper]⟩

/-- Dual pseudocomplement on `RoughSet A`:
$\langle \underline{Y}, \overline{Y} \rangle^+ =
\langle (\underline{Y})^{\mathrm{c}}, (\underline{Y})^{\mathrm{c}} \rangle$. -/
def dpcompl (p : RoughSet A) : RoughSet A where
  lower := p.lowerᶜ
  upper := p.lowerᶜ
  exists_set :=
    ⟨p.lowerᶜ, by rw [A.lowerApprox_compl, p.upperApprox_lower],
      by rw [A.upperApprox_compl, p.lowerApprox_lower]⟩

/-- The full algebra of rough sets $\mathcal{P}_\theta(X)$ over an approximation space `A` is a
`RegularDoubleStoneAlgebra`. -/
instance instRegularDoubleStoneAlgebra : RegularDoubleStoneAlgebra (RoughSet A) where
  pcompl := pcompl
  dpcompl := dpcompl
  le_pcompl_iff p q := by
    rw [le_iff, RoughSet.ext_iff]
    refine ⟨fun ⟨_, hu⟩ ↦ ?_, fun ⟨_, hu⟩ ↦ ?_⟩
    · have hu' : q.upper ∩ p.upper = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.subset_compl_iff_disjoint_right.mp hu)
      have hl' : q.lower ∩ p.lower = ∅ :=
        Set.subset_empty_iff.mp
          ((Set.inter_subset_inter q.lower_subset_upper p.lower_subset_upper).trans hu'.subset)
      exact ⟨hl', hu'⟩
    · have hu' : q.upper ⊆ p.upperᶜ :=
        Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr hu)
      exact ⟨q.lower_subset_upper.trans hu', hu'⟩
  dpcompl_le_iff p q := by
    rw [le_iff, RoughSet.ext_iff]
    refine ⟨fun ⟨hl, _⟩ ↦ ?_, fun ⟨hl, _⟩ ↦ ?_⟩
    · have hl' : q.lower ∪ p.lower = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        by_cases hx : x ∈ p.lower
        · exact Or.inr hx
        · exact Or.inl (hl hx)
      have hu' : q.upper ∪ p.upper = Set.univ :=
        Set.eq_univ_of_univ_subset
          (hl' ▸ Set.union_subset_union q.lower_subset_upper p.lower_subset_upper)
      exact ⟨hl', hu'⟩
    · have hl'' : q.lower ∪ p.lower = Set.univ := hl
      have hl' : p.lowerᶜ ⊆ q.lower := by
        intro x hx
        have hmem : x ∈ q.lower ∪ p.lower := hl'' ▸ Set.mem_univ x
        exact hmem.resolve_right hx
      exact ⟨hl', hl'.trans q.lower_subset_upper⟩
  pcompl_sup_pcompl_pcompl p := by
    apply ext
    · change p.upperᶜ ∪ (p.upperᶜ)ᶜ = Set.univ
      rw [compl_compl]
      exact Set.compl_union_self p.upper
    · change p.upperᶜ ∪ (p.upperᶜ)ᶜ = Set.univ
      rw [compl_compl]
      exact Set.compl_union_self p.upper
  dpcompl_inf_dpcompl_dpcompl p := by
    apply ext
    · change p.lowerᶜ ∩ (p.lowerᶜ)ᶜ = ∅
      rw [compl_compl]
      exact Set.compl_inter_self p.lower
    · change p.lowerᶜ ∩ (p.lowerᶜ)ᶜ = ∅
      rw [compl_compl]
      exact Set.compl_inter_self p.lower
  pcompl_eq_and_dpcompl_eq_imp_eq {p q} hp hdp := by
    have hu : p.upperᶜ = q.upperᶜ := congrArg RoughSet.upper hp
    have hl : p.lowerᶜ = q.lowerᶜ := congrArg RoughSet.lower hdp
    exact ext (compl_inj_iff.mp hl) (compl_inj_iff.mp hu)

/-- Lower component of `DoubleStoneAlgebra.pcompl p` in `RoughSet A`. -/
@[simp, grind =]
lemma lower_pcompl (p : RoughSet A) :
    (DoubleStoneAlgebra.pcompl p).lower = p.upperᶜ := rfl

/-- Upper component of `DoubleStoneAlgebra.pcompl p` in `RoughSet A`. -/
@[simp, grind =]
lemma upper_pcompl (p : RoughSet A) :
    (DoubleStoneAlgebra.pcompl p).upper = p.upperᶜ := rfl

/-- Lower component of `DoubleStoneAlgebra.dpcompl p` in `RoughSet A`. -/
@[simp, grind =]
lemma lower_dpcompl (p : RoughSet A) :
    (DoubleStoneAlgebra.dpcompl p).lower = p.lowerᶜ := rfl

/-- Upper component of `DoubleStoneAlgebra.dpcompl p` in `RoughSet A`. -/
@[simp, grind =]
lemma upper_dpcompl (p : RoughSet A) :
    (DoubleStoneAlgebra.dpcompl p).upper = p.lowerᶜ := rfl

end RoughSet

/-- An **algebra of rough sets** over an approximation space `A` is a subalgebra of the full
regular double Stone algebra `RoughSet A`, closed under `⊥`, `⊤`, `⊔`, `⊓`, `pcompl`, and
`dpcompl`. -/
structure SubalgebraRoughSet {X : Type*} (A : ApproximationSpace X) where
  /-- The underlying set of rough sets. -/
  carrier : Set (RoughSet A)
  /-- Closure under `⊥`. -/
  bot_mem' : (⊥ : RoughSet A) ∈ carrier
  /-- Closure under `⊤`. -/
  top_mem' : (⊤ : RoughSet A) ∈ carrier
  /-- Closure under `⊔`. -/
  sup_mem' : ∀ {p q : RoughSet A}, p ∈ carrier → q ∈ carrier → p ⊔ q ∈ carrier
  /-- Closure under `⊓`. -/
  inf_mem' : ∀ {p q : RoughSet A}, p ∈ carrier → q ∈ carrier → p ⊓ q ∈ carrier
  /-- Closure under `DoubleStoneAlgebra.pcompl`. -/
  pcompl_mem' : ∀ {p : RoughSet A}, p ∈ carrier → DoubleStoneAlgebra.pcompl p ∈ carrier
  /-- Closure under `DoubleStoneAlgebra.dpcompl`. -/
  dpcompl_mem' : ∀ {p : RoughSet A}, p ∈ carrier → DoubleStoneAlgebra.dpcompl p ∈ carrier

namespace SubalgebraRoughSet

variable {X : Type*} {A : ApproximationSpace X}

instance instSetLike : SetLike (SubalgebraRoughSet A) (RoughSet A) where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    cases S₁
    cases S₂
    subst h
    rfl

/-- Two subalgebras of rough sets coincide when they have the same underlying set. -/
@[ext]
theorem ext {S₁ S₂ : SubalgebraRoughSet A} (h : ∀ p, p ∈ S₁ ↔ p ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Membership of `⊥` in `S : SubalgebraRoughSet A`. -/
lemma bot_mem (S : SubalgebraRoughSet A) : (⊥ : RoughSet A) ∈ S := S.bot_mem'

/-- Membership of `⊤` in `S : SubalgebraRoughSet A`. -/
lemma top_mem (S : SubalgebraRoughSet A) : (⊤ : RoughSet A) ∈ S := S.top_mem'

/-- Closure of `S : SubalgebraRoughSet A` under `⊔`. -/
lemma sup_mem (S : SubalgebraRoughSet A) {p q : RoughSet A} (hp : p ∈ S) (hq : q ∈ S) :
    p ⊔ q ∈ S :=
  S.sup_mem' hp hq

/-- Closure of `S : SubalgebraRoughSet A` under `⊓`. -/
lemma inf_mem (S : SubalgebraRoughSet A) {p q : RoughSet A} (hp : p ∈ S) (hq : q ∈ S) :
    p ⊓ q ∈ S :=
  S.inf_mem' hp hq

/-- Closure of `S : SubalgebraRoughSet A` under `DoubleStoneAlgebra.pcompl`. -/
lemma pcompl_mem (S : SubalgebraRoughSet A) {p : RoughSet A} (hp : p ∈ S) :
    DoubleStoneAlgebra.pcompl p ∈ S :=
  S.pcompl_mem' hp

/-- Closure of `S : SubalgebraRoughSet A` under `DoubleStoneAlgebra.dpcompl`. -/
lemma dpcompl_mem (S : SubalgebraRoughSet A) {p : RoughSet A} (hp : p ∈ S) :
    DoubleStoneAlgebra.dpcompl p ∈ S :=
  S.dpcompl_mem' hp

/-- Every algebra of rough sets `S : SubalgebraRoughSet A` is a `RegularDoubleStoneAlgebra`. -/
instance instRegularDoubleStoneAlgebra (S : SubalgebraRoughSet A) :
    RegularDoubleStoneAlgebra S where
  le p q := p.1 ≤ q.1
  sup p q := ⟨p.1 ⊔ q.1, S.sup_mem p.2 q.2⟩
  inf p q := ⟨p.1 ⊓ q.1, S.inf_mem p.2 q.2⟩
  top := ⟨⊤, S.top_mem⟩
  bot := ⟨⊥, S.bot_mem⟩
  pcompl p := ⟨DoubleStoneAlgebra.pcompl p.1, S.pcompl_mem p.2⟩
  dpcompl p := ⟨DoubleStoneAlgebra.dpcompl p.1, S.dpcompl_mem p.2⟩
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  le_sup_inf p q r := le_sup_inf (x := p.1) (y := q.1) (z := r.1)
  le_top _ := le_top
  bot_le _ := @bot_le (RoughSet A) _ _ _
  le_pcompl_iff p q := by
    rw [Subtype.ext_iff]
    exact DoubleStoneAlgebra.le_pcompl_iff p.1 q.1
  dpcompl_le_iff p q := by
    rw [Subtype.ext_iff]
    exact DoubleStoneAlgebra.dpcompl_le_iff p.1 q.1
  pcompl_sup_pcompl_pcompl p :=
    Subtype.ext (DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl p.1)
  dpcompl_inf_dpcompl_dpcompl p :=
    Subtype.ext (DoubleStoneAlgebra.dpcompl_inf_dpcompl_dpcompl p.1)
  pcompl_eq_and_dpcompl_eq_imp_eq {p q} hp hdp :=
    Subtype.ext
      (RegularDoubleStoneAlgebra.pcompl_eq_and_dpcompl_eq_imp_eq
        (congrArg Subtype.val hp) (congrArg Subtype.val hdp))

/-- The full algebra `Set.univ` of rough sets as a `SubalgebraRoughSet A`. -/
def topSubalgebra (A : ApproximationSpace X) : SubalgebraRoughSet A where
  carrier := Set.univ
  bot_mem' := trivial
  top_mem' := trivial
  sup_mem' _ _ := trivial
  inf_mem' _ _ := trivial
  pcompl_mem' _ := trivial
  dpcompl_mem' _ := trivial

/-- Image of a double Stone homomorphism `f : DoubleStoneHom L (RoughSet A)` as an algebra of
rough sets. -/
def rangeOfHom {L : Type*} [DoubleStoneAlgebra L] (f : DoubleStoneHom L (RoughSet A)) :
    SubalgebraRoughSet A where
  carrier := Set.range f
  bot_mem' := ⟨⊥, map_bot f⟩
  top_mem' := ⟨⊤, map_top f⟩
  sup_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ⊔ b, map_sup f a b⟩
  inf_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ⊓ b, map_inf f a b⟩
  pcompl_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨DoubleStoneAlgebra.pcompl a, DoubleStoneHomClass.map_pcompl f a⟩
  dpcompl_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨DoubleStoneAlgebra.dpcompl a, DoubleStoneHomClass.map_dpcompl f a⟩

/-- Corestriction of a double Stone homomorphism `f : DoubleStoneHom L (RoughSet A)` to its
image subalgebra `rangeOfHom f`. -/
def rangeRestrictHom {L : Type*} [DoubleStoneAlgebra L] (f : DoubleStoneHom L (RoughSet A)) :
    DoubleStoneHom L (rangeOfHom f) where
  toFun a := ⟨f a, ⟨a, rfl⟩⟩
  map_sup' a b := Subtype.ext (map_sup f a b)
  map_inf' a b := Subtype.ext (map_inf f a b)
  map_top' := Subtype.ext (map_top f)
  map_bot' := Subtype.ext (map_bot f)
  map_pcompl' a := Subtype.ext (DoubleStoneHomClass.map_pcompl f a)
  map_dpcompl' a := Subtype.ext (DoubleStoneHomClass.map_dpcompl f a)

/-- An injective double Stone homomorphism into `RoughSet A` induces a `DoubleStoneEquiv` onto
its image algebra of rough sets. -/
noncomputable def equivRangeOfInjective {L : Type*} [DoubleStoneAlgebra L]
    (f : DoubleStoneHom L (RoughSet A)) (hf : Function.Injective f) :
    DoubleStoneEquiv L (rangeOfHom f) :=
  DoubleStoneEquiv.ofBijective (rangeRestrictHom f)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩

end SubalgebraRoughSet

/-! #### Comer's representation construction for RDSA posets -/

section ComerConstruction

private abbrev ComerUniverse (X : Type*) [PartialOrder X] : Type _ :=
  {p : {x : X // IsMin x} × Bool // IsMax p.1.1 → p.2 = false}

private def comerApproxSpace (X : Type*) [PartialOrder X] :
    ApproximationSpace (ComerUniverse X) where
  rel p q := p.1.1 = q.1.1
  equiv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

private def comerBasePt {X : Type*} [PartialOrder X] (m : X) (hm : IsMin m) :
    ComerUniverse X :=
  ⟨(⟨m, hm⟩, false), fun _ ↦ rfl⟩

private def comerComplexToRough {X : Type*} [PartialOrder X]
    (Y : (UpperSet X)ᵒᵈ) : RoughSet (comerApproxSpace X) where
  lower := {p : ComerUniverse X | ∀ z : X, p.1.1.1 ≤ z → z ∈ (OrderDual.ofDual Y : UpperSet X)}
  upper := {p : ComerUniverse X | ∃ z : X, p.1.1.1 ≤ z ∧ z ∈ (OrderDual.ofDual Y : UpperSet X)}
  exists_set := by
    rw [RoughSet.exists_set_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext p
      refine ⟨fun ⟨q, hq, hpq⟩ z hpz ↦ hq z (hpq ▸ hpz), fun hp ↦ ⟨p, hp, rfl⟩⟩
    · ext p
      refine ⟨fun ⟨q, ⟨z, hqz, hzY⟩, hpq⟩ ↦ ⟨z, hpq ▸ hqz, hzY⟩, fun hp ↦ ⟨p, hp, rfl⟩⟩
    · intro p hp
      exact ⟨p.1.1.1, le_rfl, hp p.1.1.1 le_rfl⟩
    · rintro p ⟨⟨z₁, hpz₁, hz₁Y⟩, hnotL⟩
      simp only [Set.mem_ofPred_eq, not_forall] at hnotL
      obtain ⟨z₂, hpz₂, hz₂Y⟩ := hnotL
      have hnotmax : ¬ IsMax p.1.1.1 := by
        intro hmax
        have heq₁ : z₁ = p.1.1.1 := le_antisymm (hmax hpz₁) hpz₁
        have heq₂ : z₂ = p.1.1.1 := le_antisymm (hmax hpz₂) hpz₂
        exact hz₂Y (heq₂.symm ▸ heq₁ ▸ hz₁Y)
      refine ⟨⟨(p.1.1, !p.1.2), fun hmax ↦ False.elim (hnotmax hmax)⟩, rfl, fun heq ↦ ?_⟩
      have hbool : (!p.1.2) = p.1.2 := congrArg (fun u : ComerUniverse X ↦ u.1.2) heq
      cases hb : p.1.2 <;> simp [hb] at hbool

private theorem comerComplexToRough_le_iff {X : Type*} [PartialOrder X] [IsRDSAOrder X]
    (Y₁ Y₂ : (UpperSet X)ᵒᵈ) :
    comerComplexToRough Y₁ ≤ comerComplexToRough Y₂ ↔ Y₁ ≤ Y₂ := by
  refine ⟨fun hle x hxY₁ ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨m, hm, hmx⟩ := IsRDSAOrder.exists_min_le x
    let p : ComerUniverse X := comerBasePt m hm
    have hpU₁ : p ∈ (comerComplexToRough Y₁).upper := ⟨x, hmx, hxY₁⟩
    obtain ⟨z, hmz, hzY₂⟩ := hle.2 hpU₁
    rcases IsRDSAOrder.chain_le_two m x with hmax | huniq
    · have hmx_eq : m = x := hmax hmx
      have hpL₁ : p ∈ (comerComplexToRough Y₁).lower := by
        intro w hmw
        exact (OrderDual.ofDual Y₁ : UpperSet X).upper (hmx_eq ▸ hmw) hxY₁
      exact hle.1 hpL₁ x hmx
    · by_cases hmz_eq : m = z
      · exact (OrderDual.ofDual Y₂ : UpperSet X).upper (hmz_eq ▸ hmx) hzY₂
      · have hzx : z = x := huniq z (lt_of_le_of_ne hmz hmz_eq)
        exact hzx ▸ hzY₂
  · refine ⟨fun p hp z hpz ↦ hle (hp z hpz), fun p ⟨z, hpz, hzY₁⟩ ↦ ⟨z, hpz, hle hzY₁⟩⟩

private theorem comerComplexToRough_surjective {X : Type*} [PartialOrder X] [IsRDSAOrder X] :
    Function.Surjective (comerComplexToRough (X := X)) := by
  intro r
  let SY : Set X :=
    {x : X | ∀ (m : X) (hm : IsMin m), m ≤ x →
      (x = m → comerBasePt m hm ∈ r.lower) ∧ (x ≠ m → comerBasePt m hm ∈ r.upper)}
  have hSY : IsUpperSet SY := by
    intro x y hxy hx m hm hmy
    by_cases hxy_eq : x = y
    · exact hxy_eq ▸ hx m hm (hxy_eq ▸ hmy)
    · have hx_lt_y : x < y := lt_of_le_of_ne hxy hxy_eq
      have hxmin : IsMin x := by
        intro w hwx
        rcases IsRDSAOrder.eq_or_eq_of_le_of_le hwx hxy with rfl | rfl
        · exact le_rfl
        · exact False.elim (hx_lt_y.ne rfl)
      have hmy_ne : m ≠ y := by
        intro hmy_eq
        subst hmy_eq
        exact hx_lt_y.not_ge (hm hxy)
      have hmx_eq : m = x :=
        IsRDSAOrder.eq_of_lt_of_lt' (lt_of_le_of_ne hmy hmy_ne) hx_lt_y
      subst hmx_eq
      have hpL : comerBasePt m hm ∈ r.lower := (hx m hm le_rfl).1 rfl
      exact ⟨fun _ ↦ hpL, fun _ ↦ r.lower_subset_upper hpL⟩
  let Y : (UpperSet X)ᵒᵈ := OrderDual.toDual ⟨SY, hSY⟩
  refine ⟨Y, RoughSet.ext ?_ ?_⟩
  · ext p
    let m : X := p.1.1.1
    have hm : IsMin m := p.1.1.2
    let p₀ : ComerUniverse X := comerBasePt m hm
    have hp_rel : (comerApproxSpace X).rel p p₀ := rfl
    have hpL_iff : p ∈ r.lower ↔ p₀ ∈ r.lower := by
      refine ⟨fun hp ↦ ?_, fun hp₀ ↦ ?_⟩
      · rw [← r.upperApprox_lower]
        exact ⟨p, hp, hp_rel.symm⟩
      · rw [← r.upperApprox_lower]
        exact ⟨p₀, hp₀, hp_rel⟩
    change (∀ z : X, m ≤ z → z ∈ SY) ↔ p ∈ r.lower
    rw [hpL_iff]
    refine ⟨fun hall ↦ (hall m le_rfl m hm le_rfl).1 rfl, fun hp₀L z hmz m' hm' hm'z ↦ ?_⟩
    by_cases hm'z_eq : m' = z
    · subst hm'z_eq
      have hmm' : m = m' := le_antisymm hmz (hm' hmz)
      subst hmm'
      exact ⟨fun _ ↦ hp₀L, fun hne ↦ False.elim (hne rfl)⟩
    · have hm'z_lt : m' < z := lt_of_le_of_ne hm'z hm'z_eq
      have hmz_ne : m ≠ z := by
        intro hmz_eq
        subst hmz_eq
        exact hm'z_lt.not_ge (hm hm'z)
      have hmm' : m' = m := IsRDSAOrder.eq_of_lt_of_lt' hm'z_lt (lt_of_le_of_ne hmz hmz_ne)
      subst hmm'
      exact ⟨fun h ↦ False.elim (hm'z_eq h.symm), fun _ ↦ r.lower_subset_upper hp₀L⟩
  · ext p
    let m : X := p.1.1.1
    have hm : IsMin m := p.1.1.2
    let p₀ : ComerUniverse X := comerBasePt m hm
    have hp_rel : (comerApproxSpace X).rel p p₀ := rfl
    have hpU_iff : p ∈ r.upper ↔ p₀ ∈ r.upper := by
      refine ⟨fun hp ↦ ?_, fun hp₀ ↦ ?_⟩
      · rw [← r.upperApprox_upper]
        exact ⟨p, hp, hp_rel.symm⟩
      · rw [← r.upperApprox_upper]
        exact ⟨p₀, hp₀, hp_rel⟩
    change (∃ z : X, m ≤ z ∧ z ∈ SY) ↔ p ∈ r.upper
    rw [hpU_iff]
    refine ⟨?_, fun hp₀U ↦ ?_⟩
    · rintro ⟨z, hmz, hzSY⟩
      by_cases hzm : z = m
      · exact r.lower_subset_upper ((hzSY m hm hmz).1 hzm)
      · exact (hzSY m hm hmz).2 hzm
    · by_cases hmax : IsMax m
      · have hp₀L : p₀ ∈ r.lower := by
          by_contra hp₀L
          obtain ⟨q, hp₀q, hqp₀⟩ :=
            ((RoughSet.exists_set_iff (comerApproxSpace X) r.lower r.upper).mp r.exists_set).2.2.2
              p₀ ⟨hp₀U, hp₀L⟩
          apply hqp₀
          apply Subtype.ext
          apply Prod.ext
          · exact hp₀q.symm
          · have hmax_q : IsMax q.1.1.1 := hp₀q ▸ hmax
            exact q.2 hmax_q
        refine ⟨m, le_rfl, fun m' hm' hm'm ↦ ?_⟩
        have hmm' : m' = m := le_antisymm hm'm (hm hm'm)
        subst hmm'
        exact ⟨fun _ ↦ hp₀L, fun hne ↦ False.elim (hne rfl)⟩
      · simp only [IsMax, not_forall] at hmax
        obtain ⟨z, hmz, hzm⟩ := hmax
        have hmz_lt : m < z := lt_of_le_not_ge hmz hzm
        refine ⟨z, hmz, fun m' hm' hm'z ↦ ?_⟩
        have hm'z_ne : m' ≠ z := by
          intro hm'z_eq
          subst hm'z_eq
          exact hmz_lt.not_ge (hm' hmz)
        have hmm' : m' = m :=
          IsRDSAOrder.eq_of_lt_of_lt' (lt_of_le_of_ne hm'z hm'z_ne) hmz_lt
        subst hmm'
        exact ⟨fun h ↦ False.elim (hm'z_ne h.symm), fun _ ↦ hp₀U⟩

private noncomputable def comerComplexDoubleStoneEquiv (X : Type*) [PartialOrder X]
    [IsRDSAOrder X] :
    DoubleStoneEquiv (UpperSet X)ᵒᵈ (RoughSet (comerApproxSpace X)) where
  toEquiv :=
    Equiv.ofBijective comerComplexToRough
      ⟨fun _ _ h ↦
          le_antisymm ((comerComplexToRough_le_iff _ _).mp h.le)
            ((comerComplexToRough_le_iff _ _).mp h.ge),
        comerComplexToRough_surjective⟩
  map_rel_iff' := comerComplexToRough_le_iff _ _
  map_pcompl' Y := by
    apply RoughSet.ext
    · ext p
      change (∀ z : X, p.1.1.1 ≤ z → ∀ w : X, z ≤ w → w ∉ (OrderDual.ofDual Y : UpperSet X)) ↔
        ¬ ∃ w : X, p.1.1.1 ≤ w ∧ w ∈ (OrderDual.ofDual Y : UpperSet X)
      push Not
      exact ⟨fun h w hpw ↦ h w hpw w le_rfl, fun h z hpz w hzw ↦ h w (hpz.trans hzw)⟩
    · ext p
      change (∃ z : X, p.1.1.1 ≤ z ∧ ∀ w : X, z ≤ w → w ∉ (OrderDual.ofDual Y : UpperSet X)) ↔
        ¬ ∃ w : X, p.1.1.1 ≤ w ∧ w ∈ (OrderDual.ofDual Y : UpperSet X)
      push Not
      refine ⟨fun ⟨z, hpz, hz⟩ w hpw ↦ ?_, fun h ↦ ⟨p.1.1.1, le_rfl, h⟩⟩
      rcases IsRDSAOrder.chain_le_two p.1.1.1 z with hmax | huniq
      · have heq : p.1.1.1 = z := hmax hpz
        exact hz w (heq.symm ▸ hpw)
      · by_cases hwp : w = p.1.1.1
        · exact fun hwY ↦
            hz z le_rfl ((OrderDual.ofDual Y : UpperSet X).upper (hwp.symm ▸ hpz) hwY)
        · exact hz w (huniq w (lt_of_le_of_ne hpw (Ne.symm hwp))).ge
  map_dpcompl' Y := by
    apply RoughSet.ext
    · ext p
      change (∀ z : X, p.1.1.1 ≤ z → ∃ u ≤ z, u ∉ (OrderDual.ofDual Y : UpperSet X)) ↔
        ¬ ∀ w : X, p.1.1.1 ≤ w → w ∈ (OrderDual.ofDual Y : UpperSet X)
      push Not
      refine ⟨fun h ↦ ?_, fun ⟨w, hpw, hwY⟩ z hpz ↦ ?_⟩
      · obtain ⟨u, hup, huY⟩ := h p.1.1.1 le_rfl
        have heq : u = p.1.1.1 := le_antisymm hup (p.1.1.2 hup)
        exact ⟨p.1.1.1, le_rfl, heq ▸ huY⟩
      · by_cases hwp : w = p.1.1.1
        · exact ⟨p.1.1.1, hpz, hwp ▸ hwY⟩
        · by_cases hzp : z = p.1.1.1
          · refine ⟨p.1.1.1, hzp.symm.le, fun hpY ↦ hwY ?_⟩
            exact (OrderDual.ofDual Y : UpperSet X).upper hpw hpY
          · have hzw : z = w :=
              IsRDSAOrder.eq_of_lt_of_lt (lt_of_le_of_ne hpz (Ne.symm hzp))
                (lt_of_le_of_ne hpw (Ne.symm hwp))
            exact ⟨w, hzw.ge, hwY⟩
    · ext p
      change (∃ z : X, p.1.1.1 ≤ z ∧ ∃ u ≤ z, u ∉ (OrderDual.ofDual Y : UpperSet X)) ↔
        ¬ ∀ w : X, p.1.1.1 ≤ w → w ∈ (OrderDual.ofDual Y : UpperSet X)
      push Not
      refine ⟨?_, fun ⟨w, hpw, hwY⟩ ↦ ⟨w, hpw, w, le_rfl, hwY⟩⟩
      rintro ⟨z, hpz, u, huz, huY⟩
      by_cases huz_eq : u = z
      · exact ⟨z, hpz, huz_eq ▸ huY⟩
      · have huz_lt : u < z := lt_of_le_of_ne huz huz_eq
        have hpz_ne : p.1.1.1 ≠ z := by
          intro hpz_eq
          subst hpz_eq
          exact huz_lt.not_ge (p.1.1.2 huz)
        have hup : u = p.1.1.1 :=
          IsRDSAOrder.eq_of_lt_of_lt' huz_lt (lt_of_le_of_ne hpz hpz_ne)
        exact ⟨p.1.1.1, le_rfl, hup ▸ huY⟩

end ComerConstruction

/-- Theorem 5.1(1): every algebra of rough sets (`SubalgebraRoughSet A`) is a regular double Stone
algebra. -/
@[instance_reducible]
def algebraOfRoughSets_is_rdsa {X : Type*} {A : ApproximationSpace X} (S : SubalgebraRoughSet A) :
    RegularDoubleStoneAlgebra S :=
  inferInstance

/-- Theorem 5.1(2) (Comer's representation theorem): every regular double Stone algebra `L` is
isomorphic to an algebra of rough subsets of an approximation space. -/
theorem rdsa_iso_algebraOfRoughSets.{u} (L : Type u) [RegularDoubleStoneAlgebra L] :
    ∃ (U : Type u) (A : ApproximationSpace U) (S : SubalgebraRoughSet A),
      Nonempty (DoubleStoneEquiv L S) := by
  let X : Type u := ModalAlgebra.PrimeFilter L
  let A : ApproximationSpace (ComerUniverse X) := comerApproxSpace X
  let e : DoubleStoneEquiv (UpperSet X)ᵒᵈ (RoughSet A) := comerComplexDoubleStoneEquiv X
  let h : DoubleStoneHom L (UpperSet X)ᵒᵈ := RegularDoubleStoneAlgebra.stoneDoubleStoneHom L
  let f : DoubleStoneHom L (RoughSet A) := e.toDoubleStoneHom.comp h
  have hf : Function.Injective f := fun a b hab ↦
    RegularDoubleStoneAlgebra.stoneDoubleStoneHom_injective L (e.injective hab)
  exact ⟨ComerUniverse X, A, SubalgebraRoughSet.rangeOfHom f,
    ⟨SubalgebraRoughSet.equivRangeOfInjective f hf⟩⟩

/-- Lemma 5.2 (Varlet's chain characterization): a double Stone algebra `L` satisfies Moisil's
regularity axiom if and only if its prime filter poset `PrimeFilter L` is an RDSA poset (all
chains have length at most two). -/
theorem regular_iff_primeFilter_isRDSAOrder (L : Type*) [DoubleStoneAlgebra L] :
    (∀ {a b : L}, DoubleStoneAlgebra.pcompl a = DoubleStoneAlgebra.pcompl b →
      DoubleStoneAlgebra.dpcompl a = DoubleStoneAlgebra.dpcompl b → a = b) ↔
      IsRDSAOrder (ModalAlgebra.PrimeFilter L) := by
  refine ⟨fun hreg ↦ ?_, fun h ↦ ?_⟩
  · let inst : RegularDoubleStoneAlgebra L :=
      { pcompl_eq_and_dpcompl_eq_imp_eq := fun hp hdp ↦ hreg hp hdp }
    exact @RegularDoubleStoneAlgebra.isRDSAOrder_primeFilter L inst
  · intro a b hp hdp
    let inst : RegularDoubleStoneAlgebra L :=
      RegularDoubleStoneAlgebra.ofIsRDSAOrderPrimeFilter h
    exact @RegularDoubleStoneAlgebra.pcompl_eq_and_dpcompl_eq_imp_eq L inst a b hp hdp

/-- Theorem 5.3(1): if `L` is a regular double Stone algebra, its canonical prime-filter poset
`ModalAlgebra.PrimeFilter L` is an RDSA frame (`IsRDSAOrder`). -/
theorem rdsa_canonical_isRDSAOrder (L : Type*) [RegularDoubleStoneAlgebra L] :
    IsRDSAOrder (ModalAlgebra.PrimeFilter L) :=
  inferInstance

/-- Theorem 5.3(2): if `(X, ≤)` is an RDSA frame (`IsRDSAOrder X`), its complex algebra
`(UpperSet X)ᵒᵈ` is a regular double Stone algebra. -/
@[instance_reducible]
def rdsaOrder_complex_is_rdsa (X : Type*) [PartialOrder X] [IsRDSAOrder X] :
    RegularDoubleStoneAlgebra (UpperSet X)ᵒᵈ :=
  inferInstance

/-- Theorem 5.3: discrete duality correspondence between regular double Stone algebras and RDSA
frames. -/
theorem discreteDuality_rdsa_correspondence :
    (∀ (L : Type*) [RegularDoubleStoneAlgebra L],
      IsRDSAOrder (ModalAlgebra.PrimeFilter L)) ∧
    (∀ (X : Type*) [PartialOrder X] [IsRDSAOrder X],
      Nonempty (RegularDoubleStoneAlgebra (UpperSet X)ᵒᵈ)) :=
  ⟨fun L _ ↦ rdsa_canonical_isRDSAOrder L, fun X _ _ ↦ ⟨rdsaOrder_complex_is_rdsa X⟩⟩

/-- Theorem 5.4(1): every regular double Stone algebra `L` embeds injectively into the complex
algebra `(UpperSet (PrimeFilter L))ᵒᵈ` of its canonical structure. -/
theorem rdsa_embed_complex_canonical (L : Type*) [RegularDoubleStoneAlgebra L] :
    Function.Injective (RegularDoubleStoneAlgebra.stoneDoubleStoneHom L) :=
  RegularDoubleStoneAlgebra.stoneDoubleStoneHom_injective L

/-- Theorem 5.4(2): every RDSA frame `X` embeds into the canonical prime-filter structure of its
complex algebra `(UpperSet X)ᵒᵈ`. -/
theorem rdsaOrder_embed_canonical_complex (X : Type*) [PartialOrder X] :
    IsFrameEmbedding (· ≤ ·) (· ≤ ·) (IsRDSAOrder.principalPrimeFilterEmbedding X) :=
  orderedFrame_frame_embedding X

/-- Theorem 5.4: discrete duality embeddings for regular double Stone algebras and RDSA frames. -/
theorem discreteDuality_rdsa_embeddings :
    (∀ (L : Type*) [RegularDoubleStoneAlgebra L],
      Function.Injective (RegularDoubleStoneAlgebra.stoneDoubleStoneHom L)) ∧
    (∀ (X : Type*) [PartialOrder X] [IsRDSAOrder X],
      IsFrameEmbedding (· ≤ ·) (· ≤ ·) (IsRDSAOrder.principalPrimeFilterEmbedding X)) :=
  ⟨fun L _ ↦ rdsa_embed_complex_canonical L, fun X _ _ ↦ rdsaOrder_embed_canonical_complex X⟩

/-! ### Section 6: De Morgan algebras of rough sets and discrete duality -/

namespace RoughSet

variable {X : Type*} {A : ApproximationSpace X}

/-- De Morgan negation on `RoughSet A`:
$\neg \langle \underline{Y}, \overline{Y} \rangle =
\langle (\overline{Y})^{\mathrm{c}}, (\underline{Y})^{\mathrm{c}} \rangle$. -/
def dmNeg (p : RoughSet A) : RoughSet A where
  lower := p.upperᶜ
  upper := p.lowerᶜ
  exists_set := by
    obtain ⟨Y, hY₁, hY₂⟩ := p.exists_set
    exact ⟨Yᶜ, by rw [A.lowerApprox_compl, ← hY₂], by rw [A.upperApprox_compl, ← hY₁]⟩

/-- Lower component of `RoughSet.dmNeg p`. -/
@[simp, grind =] lemma lower_dmNeg (p : RoughSet A) : (dmNeg p).lower = p.upperᶜ := rfl

/-- Upper component of `RoughSet.dmNeg p`. -/
@[simp, grind =] lemma upper_dmNeg (p : RoughSet A) : (dmNeg p).upper = p.lowerᶜ := rfl

/-- Equation (6.1):
$\neg \langle \underline{Y}, \overline{Y} \rangle$
$= \langle \underline{-Y}, \overline{-Y} \rangle$. -/
@[simp, grind =]
theorem dmNeg_ofSet (Y : Set X) : dmNeg (ofSet A Y) = ofSet A Yᶜ := by
  ext <;> simp [A.lowerApprox_compl, A.upperApprox_compl]

/-- De Morgan algebra structure on the rough set lattice `RoughSet A`. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra (RoughSet A) where
  inv := dmNeg
  inv_antitone _ _ hpq := ⟨Set.compl_subset_compl.mpr hpq.2, Set.compl_subset_compl.mpr hpq.1⟩
  inv_inv p := by
    apply ext
    · exact compl_compl p.lower
    · exact compl_compl p.upper

/-- Evaluation of `InvolutionLattice.inv` on `RoughSet A`. -/
@[simp, grind =]
lemma inv_eq_dmNeg (p : RoughSet A) : InvolutionLattice.inv p = dmNeg p := rfl

/-- Total approximation space on `Bool` with a single equivalence class (`rel _ _ = True`), whose
rough set algebra is a 3-element non-Boolean De Morgan algebra. -/
def totalBoolApproxSpace : ApproximationSpace Bool where
  rel _ _ := True
  equiv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

private theorem totalBoolApproxSpace_no_booleanAlgebra
    (hBool : BooleanAlgebra (RoughSet totalBoolApproxSpace)) : False := by
  have : BooleanAlgebra (RoughSet totalBoolApproxSpace) := hBool
  let b₀ : RoughSet totalBoolApproxSpace := bot totalBoolApproxSpace
  let m : RoughSet totalBoolApproxSpace := ofSet totalBoolApproxSpace {true}
  let t₀ : RoughSet totalBoolApproxSpace := top totalBoolApproxSpace
  have hnt : Nontrivial (RoughSet totalBoolApproxSpace) :=
    ⟨⟨b₀, t₀, fun h ↦ Set.empty_ne_univ (congrArg RoughSet.lower h)⟩⟩
  have hm_lower : m.lower = ∅ := by
    ext x
    simp only [m, lower_ofSet, ApproximationSpace.mem_lowerApprox_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨false, trivial, Bool.false_ne_true⟩
  have hm_upper : m.upper = Set.univ := by
    ext x
    simp only [m, upper_ofSet, ApproximationSpace.mem_upperApprox_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    exact ⟨true, rfl, trivial⟩
  have htrich : ∀ p : RoughSet totalBoolApproxSpace, p = b₀ ∨ p = m ∨ p = t₀ := by
    intro p
    have hsat : ∀ S : Set Bool,
        totalBoolApproxSpace.upperApprox S = S → S = ∅ ∨ S = Set.univ := by
      intro S hS
      by_cases ht : true ∈ S
      · right
        ext x
        simp only [Set.mem_univ, iff_true]
        rw [← hS]
        exact ⟨true, ht, trivial⟩
      · left
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        apply ht
        rw [← hS]
        exact ⟨x, hx, trivial⟩
    rcases hsat p.lower p.upperApprox_lower with hl | hl <;>
      rcases hsat p.upper p.upperApprox_upper with hu | hu
    · left
      exact ext hl hu
    · right; left
      exact ext (hl.trans hm_lower.symm) (hu.trans hm_upper.symm)
    · exfalso
      have hsub : Set.univ ⊆ (∅ : Set Bool) := hl ▸ hu ▸ p.lower_subset_upper
      exact Set.empty_ne_univ (Set.subset_empty_iff.mp hsub).symm
    · right; right
      exact ext hl hu
  have hfixed : ∃ x : RoughSet totalBoolApproxSpace, xᶜ = x := by
    rcases htrich b₀ᶜ with h0 | h0 | h0
    · exact ⟨b₀, h0⟩
    · have h1 : mᶜ = b₀ := h0 ▸ compl_compl b₀
      rcases htrich t₀ᶜ with h2 | h2 | h2
      · exfalso
        have heq : m = t₀ := compl_injective (h1.trans h2.symm)
        exact Set.empty_ne_univ (hm_lower.symm.trans (congrArg RoughSet.lower heq))
      · exfalso
        have heq : b₀ = t₀ := compl_injective (h0.trans h2.symm)
        exact Set.empty_ne_univ (congrArg RoughSet.lower heq)
      · exact ⟨t₀, h2⟩
    · have h2 : t₀ᶜ = b₀ := h0 ▸ compl_compl b₀
      rcases htrich mᶜ with h1 | h1 | h1
      · exfalso
        have heq : m = t₀ := compl_injective (h1.trans h2.symm)
        exact Set.empty_ne_univ (hm_lower.symm.trans (congrArg RoughSet.lower heq))
      · exact ⟨m, h1⟩
      · exfalso
        have heq : m = b₀ := compl_injective (h1.trans h0.symm)
        exact Set.empty_ne_univ (hm_upper.symm.trans (congrArg RoughSet.upper heq)).symm
  obtain ⟨x, hx⟩ := hfixed
  have htop : x = ⊤ := by
    have hs : x ⊔ xᶜ = ⊤ := sup_compl_eq_top (x := x)
    rw [hx, sup_idem] at hs
    exact hs
  have hbot : x = ⊥ := by
    have hi : x ⊓ xᶜ = ⊥ := inf_compl_eq_bot (a := x)
    rw [hx, inf_idem] at hi
    exact hi
  exact bot_ne_top (hbot.symm.trans htop)

/-- The rough set De Morgan algebra over `totalBoolApproxSpace` is nontrivial and admits no
`BooleanAlgebra` structure (separating rough-set De Morgan algebras from Boolean algebras). -/
theorem exists_nontrivial_deMorganAlgebra_not_boolean :
    ∃ (X : Type) (A : ApproximationSpace X),
      Nontrivial (RoughSet A) ∧ IsEmpty (BooleanAlgebra (RoughSet A)) :=
  ⟨Bool, totalBoolApproxSpace,
    ⟨⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg RoughSet.lower h)⟩⟩,
    ⟨totalBoolApproxSpace_no_booleanAlgebra⟩⟩

end RoughSet

/-- Theorem 6.1(1): the complex algebra `(UpperSet X)ᵒᵈ` of a De Morgan frame `X` is a De Morgan
algebra. -/
@[instance_reducible]
def deMorganFrame_complex_is_deMorganAlgebra (X : Type*) [DeMorganFrame X] :
    InvolutionLattice.DeMorganAlgebra (UpperSet X)ᵒᵈ :=
  inferInstance

/-- Theorem 6.1(2): the canonical prime-filter frame `ModalAlgebra.PrimeFilter L` of a De Morgan
algebra `L` is a De Morgan frame. -/
@[instance_reducible]
def deMorganAlgebra_canonical_is_deMorganFrame (L : Type*) [InvolutionLattice.DeMorganAlgebra L] :
    DeMorganFrame (ModalAlgebra.PrimeFilter L) :=
  inferInstance

/-- Theorem 6.1(3): every De Morgan algebra `L` embeds injectively into the complex De Morgan
algebra `(UpperSet (PrimeFilter L))ᵒᵈ` of its canonical structure. -/
theorem deMorganAlgebra_embed_complex_canonical (L : Type*)
    [InvolutionLattice.DeMorganAlgebra L] :
    Function.Injective (InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom L) :=
  InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom_injective (L := L)

/-- Theorem 6.1(4): every De Morgan frame `X` embeds into the canonical prime-filter De Morgan
frame of its complex algebra `(UpperSet X)ᵒᵈ`. -/
def deMorganFrame_embed_canonical_complex (X : Type*) [DeMorganFrame X] :
    DeMorganFrameEmbedding X (ModalAlgebra.PrimeFilter (UpperSet X)ᵒᵈ) :=
  DeMorganFrame.principalPrimeFilterEmbedding X

/-- Theorem 6.1(4) (frame-embedding predicate form):
`DeMorganFrame.principalPrimeFilterEmbedding X` is a relational frame embedding preserving and
reflecting `≤` and commuting with `negOp`. -/
theorem deMorganFrame_isFrameEmbedding_canonical_complex (X : Type*) [DeMorganFrame X] :
    IsFrameEmbedding (· ≤ ·) (· ≤ ·) (DeMorganFrame.principalPrimeFilterEmbedding X) ∧
      ∀ x : X, DeMorganFrame.principalPrimeFilterEmbedding X (DeMorganFrame.negOp x) =
        DeMorganFrame.negOp (DeMorganFrame.principalPrimeFilterEmbedding X x) :=
  ⟨⟨DeMorganFrame.principalPrimeFilterEmbedding_injective (X := X),
      fun _ _ ↦ (DeMorganFrame.principalPrimeFilterEmbedding X).map_rel_iff.symm⟩,
    fun x ↦ DeMorganFrame.principalPrimeFilterEmbedding X |>.map_negOp x⟩

/-- Theorem 6.1: discrete duality for De Morgan algebras and De Morgan frames. -/
theorem discreteDuality_deMorgan :
    (∀ (L : Type*) [InvolutionLattice.DeMorganAlgebra L],
      Function.Injective (InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom L)) ∧
    (∀ (X : Type*) [DeMorganFrame X],
      Function.Injective (DeMorganFrame.principalPrimeFilterEmbedding X)) :=
  ⟨fun L _ ↦ deMorganAlgebra_embed_complex_canonical L,
    fun X _ ↦ DeMorganFrame.principalPrimeFilterEmbedding_injective (X := X)⟩

end

end Papers.arxiv_2601_05843
