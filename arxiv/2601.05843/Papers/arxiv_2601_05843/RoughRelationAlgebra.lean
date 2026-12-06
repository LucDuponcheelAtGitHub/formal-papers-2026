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

public import PaperLib.Order.Lattice.DoubleStoneDuality
public import Papers.arxiv_2601_05843.RoughStoneDeMorgan

/-!
# Rough Relation Algebras, Rough Relation Frames, and Discrete Duality

This module formalizes product approximation spaces $\langle X^2, \theta^2 \rangle$, rough
relations, the full algebra of rough relations $\mathcal{P}_{\theta^2}(X)$, abstract rough
relation algebras (`RoughRelationAlgebra`), rough relation frames (`RoughRelationFrame`),
complex rough relation algebras on upper sets, canonical rough relation frames on prime filters,
and the four-part discrete duality theorem for rough relation algebras.

## Main declarations

- `ApproximationSpace.prod`, `RoughRelation`, `relComp`, `relConv`, `relId`, `roughComp`,
  `roughConv`, `roughId`: product approximation space $\langle X^2, \theta^2 \rangle$, classical
  relational operations, and rough relational composition, converse, and identity.
- `RoughRelationAlgebra`, `FullRoughRelationAlgebra.ofNonSingletonClasses`: axiomatization
  `R2A_0`–`R2A_8` of rough relation algebras and instantiation on full rough relation algebras.
- `RoughRelationHom`, `RoughRelationFrame`, `IsRoughRelationFrameEmbedding`: homomorphisms of
  rough relation algebras, rough relation frames (`R2FA_0`–`R2FA_{11}`), and frame embeddings.
- `ComplexRoughRelationAlgebra.instRoughRelationAlgebra`: complex rough relation algebra on
  `(UpperSet X)ᵒᵈ` for a rough relation frame `X`.
- `CanonicalRoughRelationFrame.instRoughRelationFrame`: canonical rough relation frame on
  `ModalAlgebra.PrimeFilter L` for a nontrivial rough relation algebra `L`.
- `canonicalFrame_isRoughRelationFrame`, `complexAlgebra_isRoughRelationAlgebra`,
  `stoneRoughRelationHom`, `stoneRoughRelationHom_injective`, `frameRoughRelationEmbedding`,
  `exists_nontrivial_roughRelationAlgebra_and_frame`: the discrete duality theorem and joint
  non-vacuity witness for rough relation algebras and rough relation frames.

## Source correspondence

Corresponds to
`DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`
(`arXiv:2601.05843v1`):

- Section 7 (`\label{def:R2}`, eqs. `(7.2)`–`(7.10)` `R2A_0`–`R2A_8`): `ApproximationSpace.prod`,
  `RoughRelation`, `relComp`, `relConv`, `relId`, `roughComp`, `roughConv`, `roughId`,
  `RoughRelationAlgebra`, `FullRoughRelationAlgebra.ofNonSingletonClasses`.
- Section 7 (eqs. `(7.11)`–`(7.22)` `R2FA_0`–`R2FA_{11}`): `RoughRelationFrame`,
  `ComplexRoughRelationAlgebra.instRoughRelationAlgebra`,
  `CanonicalRoughRelationFrame.instRoughRelationFrame`.
- Section 7 (Theorem at Section 7 end): `canonicalFrame_isRoughRelationFrame`,
  `complexAlgebra_isRoughRelationAlgebra`, `stoneRoughRelationHom`,
  `stoneRoughRelationHom_injective`, `frameRoughRelationEmbedding`.
-/

namespace Papers.arxiv_2601_05843

public section

/-! ### Product approximation space and rough relational operators -/

namespace ApproximationSpace

/-- Product approximation space $\langle X^2, \theta^2 \rangle$ where
$\langle x, y \rangle \mathrel{\theta^2} \langle x', y' \rangle \iff
x \mathrel{\theta} x' \land y \mathrel{\theta} y'$. -/
@[expose]
def prod {X : Type*} (A : ApproximationSpace X) : ApproximationSpace (X × X) where
  rel p q := A.rel p.1 q.1 ∧ A.rel p.2 q.2
  equiv :=
    { refl := fun p ↦ ⟨A.refl p.1, A.refl p.2⟩
      symm := fun h ↦ ⟨A.symm h.1, A.symm h.2⟩
      trans := fun h₁ h₂ ↦ ⟨A.trans h₁.1 h₂.1, A.trans h₁.2 h₂.2⟩ }

/-- Characterization of the product indiscernibility relation $\theta^2$. -/
@[simp, grind =]
lemma prod_rel_iff {X : Type*} (A : ApproximationSpace X) (p q : X × X) :
    A.prod.rel p q ↔ A.rel p.1 q.1 ∧ A.rel p.2 q.2 := Iff.rfl

end ApproximationSpace

/-- The carrier $\mathrm{Rel}_\theta(X) = 2^{X^2}_{\theta^2}$ of rough relations on an
approximation space $\langle X, \theta \rangle$. -/
abbrev RoughRelation {X : Type*} (A : ApproximationSpace X) := RoughSet (ApproximationSpace.prod A)

section ClassicalRelations

variable {X : Type*}

/-- Classical relational composition $R \mathrel{;} S$. -/
@[expose]
def relComp (R S : Set (X × X)) : Set (X × X) :=
  {p : X × X | ∃ z : X, (p.1, z) ∈ R ∧ (z, p.2) ∈ S}

/-- Definitional unfolding of `relComp`. -/
lemma relComp_def (R S : Set (X × X)) :
    relComp R S = {p : X × X | ∃ z : X, (p.1, z) ∈ R ∧ (z, p.2) ∈ S} := rfl

/-- Membership characterization for `relComp`. -/
@[simp, grind =]
lemma mem_relComp_iff {R S : Set (X × X)} {p : X × X} :
    p ∈ relComp R S ↔ ∃ z : X, (p.1, z) ∈ R ∧ (z, p.2) ∈ S := Iff.rfl

/-- Classical relational converse $\breve{R} = \{(x, y) \mid (y, x) \in R\}$. -/
@[expose]
def relConv (R : Set (X × X)) : Set (X × X) := {p : X × X | (p.2, p.1) ∈ R}

/-- Definitional unfolding of `relConv`. -/
lemma relConv_def (R : Set (X × X)) : relConv R = {p : X × X | (p.2, p.1) ∈ R} := rfl

/-- Membership characterization for `relConv`. -/
@[simp, grind =]
lemma mem_relConv_iff {R : Set (X × X)} {p : X × X} :
    p ∈ relConv R ↔ (p.2, p.1) ∈ R := Iff.rfl

/-- Classical identity relation $\mathrm{id}_X = \{(x, x) \mid x \in X\}$. -/
@[expose]
def relId (X : Type*) : Set (X × X) := {p : X × X | p.1 = p.2}

/-- Definitional unfolding of `relId`. -/
lemma relId_def (X : Type*) : relId X = {p : X × X | p.1 = p.2} := rfl

/-- Membership characterization for `relId`. -/
@[simp, grind =]
lemma mem_relId_iff {p : X × X} : p ∈ relId X ↔ p.1 = p.2 := Iff.rfl

end ClassicalRelations

section RoughRelations

variable {X : Type*} {A : ApproximationSpace X}

private lemma upperApprox_prod_relComp {R S : Set (X × X)}
    (hR : A.prod.upperApprox R = R) (hS : A.prod.upperApprox S = S) :
    A.prod.upperApprox (relComp R S) = relComp R S := by
  refine Set.Subset.antisymm (fun p ⟨q, ⟨z, hq1z, hzq2⟩, hpq⟩ ↦ ⟨z, ?_, ?_⟩) ?_
  · rw [← hR]; exact ⟨(q.1, z), hq1z, hpq.1, A.refl z⟩
  · rw [← hS]; exact ⟨(z, q.2), hzq2, A.refl z, hpq.2⟩
  · exact A.prod.subset_upperApprox _

private lemma exists_set_roughComp (hsep : ∀ x : X, ∃ y : X, A.rel x y ∧ y ≠ x)
    (p q : RoughRelation A) :
    ∃ R : Set (X × X), relComp p.lower q.lower = A.prod.lowerApprox R ∧
      relComp p.upper q.upper = A.prod.upperApprox R := by
  rw [RoughSet.exists_set_iff]
  refine ⟨upperApprox_prod_relComp p.upperApprox_lower q.upperApprox_lower,
    upperApprox_prod_relComp p.upperApprox_upper q.upperApprox_upper,
    fun _ ⟨z, hp, hq⟩ ↦ ⟨z, p.lower_subset_upper hp, q.lower_subset_upper hq⟩, ?_⟩
  rintro ⟨x, y⟩ _
  obtain ⟨x', hxx', hx'⟩ := hsep x
  exact ⟨(x', y), ⟨hxx', A.refl y⟩, fun h ↦ hx' (congrArg Prod.fst h)⟩

/-- Rough relational composition
$\langle \underline{R}, \overline{R} \rangle \mathrel{;} \langle \underline{S}, \overline{S} \rangle
= \langle \underline{R} \mathrel{;} \underline{S}, \overline{R} \mathrel{;} \overline{S} \rangle$
when every $\theta$-equivalence class is non-singleton. -/
@[expose]
def roughComp (hsep : ∀ x : X, ∃ y : X, A.rel x y ∧ y ≠ x)
    (p q : RoughRelation A) : RoughRelation A where
  lower := relComp p.lower q.lower
  upper := relComp p.upper q.upper
  exists_set := by exact exists_set_roughComp hsep p q

/-- Lower component of `roughComp hsep p q`. -/
@[simp, grind =] lemma lower_roughComp (hsep : ∀ x : X, ∃ y : X, A.rel x y ∧ y ≠ x)
    (p q : RoughRelation A) :
    (roughComp hsep p q).lower = relComp p.lower q.lower := rfl

/-- Upper component of `roughComp hsep p q`. -/
@[simp, grind =] lemma upper_roughComp (hsep : ∀ x : X, ∃ y : X, A.rel x y ∧ y ≠ x)
    (p q : RoughRelation A) :
    (roughComp hsep p q).upper = relComp p.upper q.upper := rfl

private lemma relConv_lowerApprox_prod (R : Set (X × X)) :
    relConv (A.prod.lowerApprox R) = A.prod.lowerApprox (relConv R) := by
  ext ⟨x, y⟩
  simp only [mem_relConv_iff, ApproximationSpace.mem_lowerApprox_iff,
    ApproximationSpace.prod_rel_iff]
  exact ⟨fun h ⟨u, v⟩ hrel ↦ h (v, u) ⟨hrel.2, hrel.1⟩,
    fun h ⟨u, v⟩ hrel ↦ h (v, u) ⟨hrel.2, hrel.1⟩⟩

private lemma relConv_upperApprox_prod (R : Set (X × X)) :
    relConv (A.prod.upperApprox R) = A.prod.upperApprox (relConv R) := by
  ext ⟨x, y⟩
  simp only [mem_relConv_iff, ApproximationSpace.mem_upperApprox_iff,
    ApproximationSpace.prod_rel_iff]
  exact ⟨fun ⟨⟨u, v⟩, huv, hrel⟩ ↦ ⟨(v, u), huv, hrel.2, hrel.1⟩,
    fun ⟨⟨u, v⟩, huv, hrel⟩ ↦ ⟨(v, u), huv, hrel.2, hrel.1⟩⟩

private lemma exists_set_roughConv (p : RoughRelation A) :
    ∃ R : Set (X × X), relConv p.lower = A.prod.lowerApprox R ∧
      relConv p.upper = A.prod.upperApprox R := by
  obtain ⟨R, hl, hu⟩ := p.exists_set
  exact ⟨relConv R, by rw [hl, relConv_lowerApprox_prod], by rw [hu, relConv_upperApprox_prod]⟩

/-- Rough relational converse $\breve{p} = \langle \breve{\underline{p}}, \breve{\overline{p}}
\rangle$. -/
@[expose]
def roughConv (p : RoughRelation A) : RoughRelation A where
  lower := relConv p.lower
  upper := relConv p.upper
  exists_set := by exact exists_set_roughConv p

/-- Lower component of `roughConv p`. -/
@[simp, grind =] lemma lower_roughConv (p : RoughRelation A) :
    (roughConv p).lower = relConv p.lower := rfl

/-- Upper component of `roughConv p`. -/
@[simp, grind =] lemma upper_roughConv (p : RoughRelation A) :
    (roughConv p).upper = relConv p.upper := rfl

/-- Rough converse commutes with `RoughSet.ofSet A.prod`. -/
theorem roughConv_ofSet (R : Set (X × X)) :
    roughConv (RoughSet.ofSet A.prod R) = RoughSet.ofSet A.prod (relConv R) :=
  RoughSet.ext (relConv_lowerApprox_prod R) (relConv_upperApprox_prod R)

/-- Rough identity relation $1' = \langle \theta, \theta \rangle$. -/
@[expose]
def roughId (A : ApproximationSpace X) : RoughRelation A :=
  RoughSet.ofSet A.prod {p : X × X | A.rel p.1 p.2}

/-- Lower component of `roughId A` is the equivalence relation $\theta$. -/
@[simp, grind =]
lemma roughId_lower (A : ApproximationSpace X) :
    (roughId A).lower = {p : X × X | A.rel p.1 p.2} := by
  ext ⟨x, y⟩
  simp only [roughId, RoughSet.lower_ofSet, ApproximationSpace.mem_lowerApprox_iff,
    ApproximationSpace.prod_rel_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h (x, y) ⟨A.refl x, A.refl y⟩, fun hxy ⟨u, v⟩ hrel ↦ ?_⟩
  exact A.trans (A.symm hrel.1) (A.trans hxy hrel.2)

/-- Upper component of `roughId A` is the equivalence relation $\theta$. -/
@[simp, grind =]
lemma roughId_upper (A : ApproximationSpace X) :
    (roughId A).upper = {p : X × X | A.rel p.1 p.2} := by
  ext ⟨x, y⟩
  simp only [roughId, RoughSet.upper_ofSet, ApproximationSpace.mem_upperApprox_iff,
    ApproximationSpace.prod_rel_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨u, v⟩, huv, hrel⟩ ↦ A.trans hrel.1 (A.trans huv (A.symm hrel.2)), fun hxy ↦ ?_⟩
  exact ⟨(x, y), hxy, A.refl x, A.refl y⟩

end RoughRelations

/-! ### Abstract rough relation algebras (`R2A_0`–`R2A_8`) -/

/-- A **rough relation algebra** (R2A) is a regular double Stone algebra equipped with relational
composition `rcomp`, converse `rconv`, and identity `rid` satisfying axioms `R2A_0`–`R2A_8`. -/
class RoughRelationAlgebra (L : Type*) extends RegularDoubleStoneAlgebra L where
  /-- Relational composition $a \mathrel{;} b$. -/
  rcomp : L → L → L
  /-- Relational converse $\breve{a}$. -/
  rconv : L → L
  /-- Relational identity $1'$. -/
  rid : L
  /-- `R2A_1`: associativity of relational composition. -/
  rcomp_assoc (a b c : L) : rcomp (rcomp a b) c = rcomp a (rcomp b c)
  /-- `R2A_1`: right identity law $a \mathrel{;} 1' = a$. -/
  rcomp_rid (a : L) : rcomp a rid = a
  /-- `R2A_1`: left identity law $1' \mathrel{;} a = a$. -/
  rid_rcomp (a : L) : rcomp rid a = a
  /-- `R2A_2`: left distributivity over join. -/
  rcomp_sup (a b c : L) : rcomp a (b ⊔ c) = rcomp a b ⊔ rcomp a c
  /-- `R2A_2`: right distributivity over join. -/
  sup_rcomp (a b c : L) : rcomp (b ⊔ c) a = rcomp b a ⊔ rcomp c a
  /-- `R2A_3`: involution law for converse $\breve{\breve{a}} = a$. -/
  rconv_rconv (a : L) : rconv (rconv a) = a
  /-- `R2A_4`: converse distributes over join. -/
  rconv_sup (a b : L) : rconv (a ⊔ b) = rconv a ⊔ rconv b
  /-- `R2A_5`: converse anti-distributes over composition. -/
  rconv_rcomp (a b : L) : rconv (rcomp a b) = rcomp (rconv b) (rconv a)
  /-- `R2A_6`: Peircean residual inequality $\breve{a} \mathrel{;} (a \mathrel{;} b)^* \le b^*$. -/
  rconv_rcomp_pcompl_le (a b : L) :
    rcomp (rconv a) (DoubleStoneAlgebra.pcompl (rcomp a b)) ≤ DoubleStoneAlgebra.pcompl b
  /-- `R2A_7`: composition of pseudocomplements is regular (closed). -/
  pcompl_rcomp_pcompl_regular (a b : L) :
    DoubleStoneAlgebra.pcompl
      (DoubleStoneAlgebra.pcompl
        (rcomp (DoubleStoneAlgebra.pcompl a) (DoubleStoneAlgebra.pcompl b))) =
      rcomp (DoubleStoneAlgebra.pcompl a) (DoubleStoneAlgebra.pcompl b)
  /-- `R2A_8`: the identity element is regular (closed), $(1')^{**} = 1'$. -/
  rid_regular : DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl rid) = rid

namespace RoughRelationAlgebra

section Calculus

variable {L : Type*} [RoughRelationAlgebra L]

/-- Left monotonicity of `rcomp`. -/
lemma rcomp_mono_left {a b : L} (c : L) (h : a ≤ b) : rcomp a c ≤ rcomp b c := by
  have hcomp : rcomp a c ⊔ rcomp b c = rcomp b c := by rw [← sup_rcomp, sup_eq_right.mpr h]
  exact sup_eq_right.mp hcomp

/-- Right monotonicity of `rcomp`. -/
lemma rcomp_mono_right (a : L) {b c : L} (h : b ≤ c) : rcomp a b ≤ rcomp a c := by
  have hcomp : rcomp a b ⊔ rcomp a c = rcomp a c := by rw [← rcomp_sup, sup_eq_right.mpr h]
  exact sup_eq_right.mp hcomp

/-- Monotonicity of `rconv`. -/
lemma rconv_mono {a b : L} (h : a ≤ b) : rconv a ≤ rconv b := by
  have hc : rconv a ⊔ rconv b = rconv b := by rw [← rconv_sup, sup_eq_right.mpr h]
  exact sup_eq_right.mp hc

/-- Galois equivalence for `rconv`: $\breve{a} \le b \iff a \le \breve{b}$. -/
lemma rconv_le_iff {a b : L} : rconv a ≤ b ↔ a ≤ rconv b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      a = rconv (rconv a) := (rconv_rconv a).symm
      _ ≤ rconv b := rconv_mono h
  · calc
      rconv a ≤ rconv (rconv b) := rconv_mono h
      _ = b := rconv_rconv b

/-- Converse distributes over meet: $\breve{(a \sqcap b)} = \breve{a} \sqcap \breve{b}$. -/
@[simp, grind =]
lemma rconv_inf (a b : L) : rconv (a ⊓ b) = rconv a ⊓ rconv b := by
  refine le_antisymm (le_inf (rconv_mono inf_le_left) (rconv_mono inf_le_right)) ?_
  have h1 : rconv (rconv a ⊓ rconv b) ≤ a := rconv_le_iff.mpr inf_le_left
  have h2 : rconv (rconv a ⊓ rconv b) ≤ b := rconv_le_iff.mpr inf_le_right
  exact (rconv_le_iff (a := rconv a ⊓ rconv b) (b := a ⊓ b)).mp (le_inf h1 h2)

/-- Converse of `⊥` is `⊥`. -/
@[simp, grind =]
lemma rconv_bot : rconv (⊥ : L) = ⊥ :=
  le_bot_iff.mp (rconv_le_iff.mpr bot_le)

/-- Converse of `⊤` is `⊤`. -/
@[simp, grind =]
lemma rconv_top : rconv (⊤ : L) = ⊤ :=
  top_le_iff.mp (rconv_le_iff.mp le_top)

/-- Right zero law for composition: $a \mathrel{;} \mathbf{0} = \mathbf{0}$. -/
@[simp, grind =]
lemma rcomp_bot (a : L) : rcomp a ⊥ = ⊥ := by
  have h1 : rcomp (rconv (rconv a)) (DoubleStoneAlgebra.pcompl (rcomp (rconv a) ⊤)) ≤
      DoubleStoneAlgebra.pcompl ⊤ := rconv_rcomp_pcompl_le (rconv a) ⊤
  rw [rconv_rconv, DoubleStoneAlgebra.pcompl_top] at h1
  exact le_bot_iff.mp ((rcomp_mono_right a bot_le).trans h1)

/-- Left zero law for composition: $\mathbf{0} \mathrel{;} a = \mathbf{0}$. -/
@[simp, grind =]
lemma bot_rcomp (a : L) : rcomp ⊥ a = ⊥ := by
  have h : rconv (rcomp ⊥ a) = rconv ⊥ := by rw [rconv_rcomp, rconv_bot, rcomp_bot]
  calc
    rcomp ⊥ a = rconv (rconv (rcomp ⊥ a)) := (rconv_rconv _).symm
    _ = rconv (rconv ⊥) := congrArg rconv h
    _ = ⊥ := rconv_rconv ⊥

private lemma rconv_pcompl_le (a : L) :
    rconv (DoubleStoneAlgebra.pcompl a) ≤ DoubleStoneAlgebra.pcompl (rconv a) := by
  rw [DoubleStoneAlgebra.le_pcompl_iff]
  calc
    rconv (DoubleStoneAlgebra.pcompl a) ⊓ rconv a =
        rconv (DoubleStoneAlgebra.pcompl a ⊓ a) := (rconv_inf _ _).symm
    _ = rconv ⊥ := by rw [DoubleStoneAlgebra.pcompl_inf_eq_bot]
    _ = ⊥ := rconv_bot

/-- Converse commutes with pseudocomplement: $\breve{(a^*)} = (\breve{a})^*$. -/
@[simp, grind =]
lemma rconv_pcompl (a : L) :
    rconv (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (rconv a) := by
  refine le_antisymm (rconv_pcompl_le a) ?_
  calc
    DoubleStoneAlgebra.pcompl (rconv a) =
        rconv (rconv (DoubleStoneAlgebra.pcompl (rconv a))) := (rconv_rconv _).symm
    _ ≤ rconv (DoubleStoneAlgebra.pcompl (rconv (rconv a))) :=
        rconv_mono (rconv_pcompl_le (rconv a))
    _ = rconv (DoubleStoneAlgebra.pcompl a) := by rw [rconv_rconv]

private lemma dpcompl_rconv_le (a : L) :
    DoubleStoneAlgebra.dpcompl (rconv a) ≤ rconv (DoubleStoneAlgebra.dpcompl a) := by
  have h1 : rconv (DoubleStoneAlgebra.dpcompl (rconv a)) ≤ DoubleStoneAlgebra.dpcompl a := by
    rw [rconv_le_iff, DoubleStoneAlgebra.dpcompl_le_iff]
    have htop : rconv (DoubleStoneAlgebra.dpcompl a ⊔ a) = rconv ⊤ := by
      rw [DoubleStoneAlgebra.dpcompl_sup_eq_top]
    rw [rconv_sup, rconv_top] at htop
    exact htop
  calc
    DoubleStoneAlgebra.dpcompl (rconv a) =
        rconv (rconv (DoubleStoneAlgebra.dpcompl (rconv a))) := (rconv_rconv _).symm
    _ ≤ rconv (DoubleStoneAlgebra.dpcompl a) := rconv_mono h1

/-- Converse commutes with dual pseudocomplement: $\breve{(a^+)} = (\breve{a})^+$. -/
@[simp, grind =]
lemma rconv_dpcompl (a : L) :
    rconv (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (rconv a) := by
  refine le_antisymm ?_ (dpcompl_rconv_le a)
  calc
    rconv (DoubleStoneAlgebra.dpcompl a) =
        rconv (DoubleStoneAlgebra.dpcompl (rconv (rconv a))) := by rw [rconv_rconv]
    _ ≤ rconv (rconv (DoubleStoneAlgebra.dpcompl (rconv a))) :=
        rconv_mono (dpcompl_rconv_le (rconv a))
    _ = DoubleStoneAlgebra.dpcompl (rconv a) := rconv_rconv _

private lemma dpcompl_pcompl_eq_pcompl_pcompl (x : L) :
    DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) =
      DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) := by
  refine le_antisymm ?_ ?_
  · rw [DoubleStoneAlgebra.dpcompl_le_iff, sup_comm]
    exact DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl x
  · calc
      DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) =
          DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓ ⊤ := (inf_top_eq _).symm
      _ = DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
            (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) ⊔
              DoubleStoneAlgebra.pcompl x) := by
          rw [DoubleStoneAlgebra.dpcompl_sup_eq_top]
      _ = (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
            DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x)) ⊔
          (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
            DoubleStoneAlgebra.pcompl x) := inf_sup_left _ _ _
      _ = (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
            DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x)) ⊔ ⊥ := by
          rw [DoubleStoneAlgebra.pcompl_inf_eq_bot]
      _ = DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
            DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) := sup_bot_eq _
      _ ≤ DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) := inf_le_right

/-- In any double Stone algebra, $a^{**} = a \implies a^{++} = a$. -/
lemma dpcompl_dpcompl_eq_of_pcompl_pcompl_eq {a : L}
    (ha : DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a) = a) :
    DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a) = a := by
  have hdpa : DoubleStoneAlgebra.dpcompl a = DoubleStoneAlgebra.pcompl a := by
    calc
      DoubleStoneAlgebra.dpcompl a =
          DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a)) := by
        rw [ha]
      _ = DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a)) :=
        dpcompl_pcompl_eq_pcompl_pcompl (DoubleStoneAlgebra.pcompl a)
      _ = DoubleStoneAlgebra.pcompl a := DoubleStoneAlgebra.pcompl_pcompl_pcompl a
  rw [hdpa, dpcompl_pcompl_eq_pcompl_pcompl a, ha]

end Calculus

end RoughRelationAlgebra

/-- The full rough relation algebra $\mathcal{P}_{\theta^2}(X)$ on $\mathrm{Rel}_\theta(X)$ when
every $\theta$-equivalence class is non-singleton. -/
@[instance_reducible]
def FullRoughRelationAlgebra.ofNonSingletonClasses {X : Type*} (A : ApproximationSpace X)
    (hsep : ∀ x : X, ∃ y : X, A.rel x y ∧ y ≠ x) :
    RoughRelationAlgebra (RoughRelation A) where
  rcomp := roughComp hsep
  rconv := roughConv
  rid := roughId A
  rcomp_assoc p q r := by
    apply RoughSet.ext <;> ext ⟨x, y⟩ <;>
      simp only [lower_roughComp, upper_roughComp, mem_relComp_iff] <;>
      exact ⟨fun ⟨z, ⟨w, hpw, hqz⟩, hry⟩ ↦ ⟨w, hpw, z, hqz, hry⟩,
        fun ⟨w, hpw, z, hqz, hry⟩ ↦ ⟨z, ⟨w, hpw, hqz⟩, hry⟩⟩
  rcomp_rid p := by
    apply RoughSet.ext
    · ext ⟨x, y⟩
      simp only [lower_roughComp, roughId_lower, mem_relComp_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨z, hxz, hzy⟩ ↦ ?_, fun hxy ↦ ⟨y, hxy, A.refl y⟩⟩
      rw [← p.upperApprox_lower]; exact ⟨(x, z), hxz, A.refl x, A.symm hzy⟩
    · ext ⟨x, y⟩
      simp only [upper_roughComp, roughId_upper, mem_relComp_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨z, hxz, hzy⟩ ↦ ?_, fun hxy ↦ ⟨y, hxy, A.refl y⟩⟩
      rw [← p.upperApprox_upper]; exact ⟨(x, z), hxz, A.refl x, A.symm hzy⟩
  rid_rcomp p := by
    apply RoughSet.ext
    · ext ⟨x, y⟩
      simp only [lower_roughComp, roughId_lower, mem_relComp_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨z, hxz, hzy⟩ ↦ ?_, fun hxy ↦ ⟨x, A.refl x, hxy⟩⟩
      rw [← p.upperApprox_lower]; exact ⟨(z, y), hzy, hxz, A.refl y⟩
    · ext ⟨x, y⟩
      simp only [upper_roughComp, roughId_upper, mem_relComp_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨z, hxz, hzy⟩ ↦ ?_, fun hxy ↦ ⟨x, A.refl x, hxy⟩⟩
      rw [← p.upperApprox_upper]; exact ⟨(z, y), hzy, hxz, A.refl y⟩
  rcomp_sup p q r := by
    apply RoughSet.ext <;> ext ⟨x, y⟩ <;>
      simp only [lower_roughComp, upper_roughComp, RoughSet.lower_sup, RoughSet.upper_sup,
        mem_relComp_iff, Set.mem_union] <;>
      exact ⟨fun ⟨z, hp, hqr⟩ ↦ hqr.elim (fun h ↦ Or.inl ⟨z, hp, h⟩) (fun h ↦ Or.inr ⟨z, hp, h⟩),
        fun h ↦ h.elim (fun ⟨z, hp, hq⟩ ↦ ⟨z, hp, Or.inl hq⟩)
          (fun ⟨z, hp, hr⟩ ↦ ⟨z, hp, Or.inr hr⟩)⟩
  sup_rcomp p q r := by
    apply RoughSet.ext <;> ext ⟨x, y⟩ <;>
      simp only [lower_roughComp, upper_roughComp, RoughSet.lower_sup, RoughSet.upper_sup,
        mem_relComp_iff, Set.mem_union] <;>
      exact ⟨fun ⟨z, hqr, hp⟩ ↦ hqr.elim (fun h ↦ Or.inl ⟨z, h, hp⟩) (fun h ↦ Or.inr ⟨z, h, hp⟩),
        fun h ↦ h.elim (fun ⟨z, hq, hp⟩ ↦ ⟨z, Or.inl hq, hp⟩)
          (fun ⟨z, hr, hp⟩ ↦ ⟨z, Or.inr hr, hp⟩)⟩
  rconv_rconv _ := RoughSet.ext rfl rfl
  rconv_sup _ _ := by apply RoughSet.ext <;> rfl
  rconv_rcomp p q := by
    apply RoughSet.ext <;> ext ⟨x, y⟩ <;>
      simp only [lower_roughConv, upper_roughConv, lower_roughComp, upper_roughComp,
        mem_relConv_iff, mem_relComp_iff] <;>
      exact ⟨fun ⟨z, hyz, hzx⟩ ↦ ⟨z, hzx, hyz⟩, fun ⟨z, hxz, hzy⟩ ↦ ⟨z, hzy, hxz⟩⟩
  rconv_rcomp_pcompl_le p q := by
    have hsubL : relComp (relConv p.lower) (relComp p.upper q.upper)ᶜ ⊆ q.upperᶜ := by
      rintro ⟨x, y⟩ ⟨z, hzx, hnot⟩ hxy
      exact hnot ⟨x, p.lower_subset_upper hzx, hxy⟩
    have hsubU : relComp (relConv p.upper) (relComp p.upper q.upper)ᶜ ⊆ q.upperᶜ := by
      rintro ⟨x, y⟩ ⟨z, hzx, hnot⟩ hxy
      exact hnot ⟨x, hzx, hxy⟩
    rw [RoughSet.le_iff, lower_roughComp, upper_roughComp, lower_roughConv, upper_roughConv,
      RoughSet.lower_pcompl, RoughSet.upper_pcompl]
    exact ⟨hsubL, hsubU⟩
  pcompl_rcomp_pcompl_regular _ _ := by
    apply RoughSet.ext <;> ext ⟨x, y⟩ <;> simp
  rid_regular := by
    apply RoughSet.ext <;> ext ⟨x, y⟩ <;> simp [roughId_lower, roughId_upper]

/-! ### Homomorphisms of rough relation algebras and rough relation frames (`R2FA_0`–`R2FA_{11}`) -/

/-- Typeclass of homomorphisms between rough relation algebras. -/
class RoughRelationHomClass (F L M : Type*) [RoughRelationAlgebra L] [RoughRelationAlgebra M]
    [FunLike F L M] : Prop extends DoubleStoneHomClass F L M where
  /-- Preservation of relational composition. -/
  map_rcomp (f : F) (a b : L) :
    f (RoughRelationAlgebra.rcomp a b) = RoughRelationAlgebra.rcomp (f a) (f b)
  /-- Preservation of relational converse. -/
  map_rconv (f : F) (a : L) :
    f (RoughRelationAlgebra.rconv a) = RoughRelationAlgebra.rconv (f a)
  /-- Preservation of relational identity. -/
  map_rid (f : F) :
    f RoughRelationAlgebra.rid = RoughRelationAlgebra.rid

/-- Bundled homomorphism between rough relation algebras. -/
structure RoughRelationHom (L M : Type*) [RoughRelationAlgebra L] [RoughRelationAlgebra M]
    extends DoubleStoneHom L M where
  /-- Preservation of relational composition. -/
  map_rcomp' : ∀ a b : L,
    toFun (RoughRelationAlgebra.rcomp a b) = RoughRelationAlgebra.rcomp (toFun a) (toFun b)
  /-- Preservation of relational converse. -/
  map_rconv' : ∀ a : L,
    toFun (RoughRelationAlgebra.rconv a) = RoughRelationAlgebra.rconv (toFun a)
  /-- Preservation of relational identity. -/
  map_rid' :
    toFun RoughRelationAlgebra.rid = RoughRelationAlgebra.rid

namespace RoughRelationHom

variable {L M : Type*} [RoughRelationAlgebra L] [RoughRelationAlgebra M]

instance instFunLike : FunLike (RoughRelationHom L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g
    have h' : _ = _ := DoubleStoneHom.ext (fun x ↦ congrFun h x)
    subst h'; rfl

instance instRoughRelationHomClass : RoughRelationHomClass (RoughRelationHom L M) L M where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_pcompl f := f.map_pcompl'
  map_dpcompl f := f.map_dpcompl'
  map_rcomp f := f.map_rcomp'
  map_rconv f := f.map_rconv'
  map_rid f := f.map_rid'

/-- Extensionality for `RoughRelationHom`. -/
@[ext] theorem ext {f g : RoughRelationHom L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Coercion of `RoughRelationHom.mk` to a function. -/
@[simp, grind =] lemma coe_mk (f : DoubleStoneHom L M) (hcomp hconv hid) :
    ⇑(RoughRelationHom.mk f hcomp hconv hid) = f := rfl

end RoughRelationHom

/-- A **rough relation frame** $\mathcal{X} = \langle X, \le, R, f, I \rangle$ is an RDSA poset
equipped with a ternary relation `rel3`, a unary operation `convOp`, and a nonempty subset `idSet`
satisfying axioms `R2FA_0`–`R2FA_{11}` and converse-symmetry `rel3_convOp`. -/
class RoughRelationFrame (X : Type*) extends PartialOrder X, IsRDSAOrder X where
  /-- Ternary composition relation $R(x, y, z)$. -/
  rel3 : X → X → X → Prop
  /-- Unary converse operation $f(x)$. -/
  convOp : X → X
  /-- Identity subset $I \subseteq X$. -/
  idSet : Set X
  /-- Nonemptiness of the identity subset $I \neq \emptyset$. -/
  idSet_nonempty : idSet.Nonempty
  /-- `R2FA_0`: antitone-monotone compatibility of `rel3` with the partial order. -/
  rel3_antitone_mono :
    ∀ {x x' y y' z z' : X}, rel3 x y z → x' ≤ x → y' ≤ y → z ≤ z' → rel3 x' y' z'
  /-- `R2FA_1`: monotonicity of `convOp`. -/
  convOp_mono : Monotone convOp
  /-- `R2FA_2` (upper): `idSet` is upward closed. -/
  idSet_upper : IsUpperSet idSet
  /-- `R2FA_2` (lower): `idSet` is downward closed. -/
  idSet_lower : IsLowerSet idSet
  /-- `R2FA_3`: left associativity of `rel3`. -/
  rel3_assoc_left :
    ∀ {x y z v w : X}, rel3 x y z → rel3 z v w → ∃ u : X, rel3 x u w ∧ rel3 y v u
  /-- `R2FA_4`: right associativity of `rel3`. -/
  rel3_assoc_right :
    ∀ {x y z v w : X}, rel3 x y z → rel3 v z w → ∃ u : X, rel3 u y w ∧ rel3 v x u
  /-- `R2FA_5`: involution law $f(f(x)) = x$. -/
  convOp_convOp (x : X) : convOp (convOp x) = x
  /-- `R2FA_6` (max): $f(\overline{x}) = \overline{f(x)}$. -/
  convOp_maxPt (x : X) : convOp (IsRDSAOrder.maxPt x) = IsRDSAOrder.maxPt (convOp x)
  /-- `R2FA_6` (min): $f(\underline{x}) = \underline{f(x)}$. -/
  convOp_minPt (x : X) : convOp (IsRDSAOrder.minPt x) = IsRDSAOrder.minPt (convOp x)
  /-- `R2FA_7`: left Peircean rotation $R(x, y, z) \implies R(f(x), z, \overline{y})$. -/
  rel3_peirce_left :
    ∀ {x y z : X}, rel3 x y z → rel3 (convOp x) z (IsRDSAOrder.maxPt y)
  /-- `R2FA_8`: right Peircean rotation $R(x, y, z) \implies R(z, f(y), \overline{x})$. -/
  rel3_peirce_right :
    ∀ {x y z : X}, rel3 x y z → rel3 z (convOp y) (IsRDSAOrder.maxPt x)
  /-- `R2FA_9`: preservation of `rel3` under minimalization. -/
  rel3_minPt :
    ∀ {x y z : X}, rel3 x y z →
      rel3 (IsRDSAOrder.minPt x) (IsRDSAOrder.minPt y) (IsRDSAOrder.minPt z)
  /-- `R2FA_{10}`: right identity characterization $x \le y \iff \exists z \in I,\; R(x, z, y)$. -/
  le_iff_exists_idSet_right {x y : X} : x ≤ y ↔ ∃ z ∈ idSet, rel3 x z y
  /-- `R2FA_{11}`: left identity characterization $z \le y \iff \exists x \in I,\; R(x, z, y)$. -/
  le_iff_exists_idSet_left {z y : X} : z ≤ y ↔ ∃ x ∈ idSet, rel3 x z y
  /-- Converse symmetry $R(x, y, z) \implies R(f(y), f(x), f(z))$. -/
  rel3_convOp :
    ∀ {x y z : X}, rel3 x y z → rel3 (convOp y) (convOp x) (convOp z)

/-- A **rough relation frame embedding** $k : X \to Y$ is an injective map preserving and
reflecting `≤`, `rel3`, `convOp`, and `idSet`. -/
@[expose]
def IsRoughRelationFrameEmbedding {X Y : Type*} [RoughRelationFrame X] [RoughRelationFrame Y]
    (k : X → Y) : Prop :=
  Function.Injective k ∧
    (∀ x y : X, x ≤ y ↔ k x ≤ k y) ∧
    (∀ x y z : X,
      RoughRelationFrame.rel3 x y z ↔ RoughRelationFrame.rel3 (k x) (k y) (k z)) ∧
    (∀ x : X, k (RoughRelationFrame.convOp x) = RoughRelationFrame.convOp (k x)) ∧
    (∀ x : X, x ∈ RoughRelationFrame.idSet ↔ k x ∈ RoughRelationFrame.idSet)

/-- Definitional unfolding of `IsRoughRelationFrameEmbedding`. -/
lemma isRoughRelationFrameEmbedding_iff {X Y : Type*} [RoughRelationFrame X]
    [RoughRelationFrame Y] (k : X → Y) :
    IsRoughRelationFrameEmbedding k ↔
      Function.Injective k ∧
        (∀ x y : X, x ≤ y ↔ k x ≤ k y) ∧
        (∀ x y z : X,
          RoughRelationFrame.rel3 x y z ↔ RoughRelationFrame.rel3 (k x) (k y) (k z)) ∧
        (∀ x : X, k (RoughRelationFrame.convOp x) = RoughRelationFrame.convOp (k x)) ∧
        (∀ x : X, x ∈ RoughRelationFrame.idSet ↔ k x ∈ RoughRelationFrame.idSet) :=
  Iff.rfl

/-! ### Complex rough relation algebra on `(UpperSet X)ᵒᵈ` -/

namespace ComplexRoughRelationAlgebra

section ComplexOps

variable {X : Type*} [RoughRelationFrame X]

private lemma minPt_mem_pcompl_of_mem {Y : (UpperSet X)ᵒᵈ} {x : X}
    (hx : x ∈ (OrderDual.ofDual (DoubleStoneAlgebra.pcompl Y) : UpperSet X)) :
    IsRDSAOrder.minPt x ∈ (OrderDual.ofDual (DoubleStoneAlgebra.pcompl Y) : UpperSet X) := by
  have hx' : x ∈ ((OrderDual.ofDual (DoubleStoneAlgebra.pcompl Y) : UpperSet X) : Set X) := hx
  rw [UpperSet.coe_ofDual_pcompl, UpperSet.mem_pcomplSet_iff] at hx'
  change IsRDSAOrder.minPt x ∈
    ((OrderDual.ofDual (DoubleStoneAlgebra.pcompl Y) : UpperSet X) : Set X)
  rw [UpperSet.coe_ofDual_pcompl, UpperSet.mem_pcomplSet_iff]
  intro w hmw hwY
  rcases IsRDSAOrder.chain_le_two (IsRDSAOrder.minPt x) x with hmax | huniq
  · exact hx' w (hmax (IsRDSAOrder.minPt_le x) ▸ hmw) hwY
  · by_cases hwm : w = IsRDSAOrder.minPt x
    · subst hwm
      exact hx' x le_rfl ((OrderDual.ofDual Y : UpperSet X).upper (IsRDSAOrder.minPt_le x) hwY)
    · have hwx : w = x := huniq w (lt_of_le_of_ne hmw (Ne.symm hwm))
      exact hx' x le_rfl (hwx ▸ hwY)

private lemma minPt_maxPt_le (z : X) :
    IsRDSAOrder.minPt (IsRDSAOrder.maxPt z) ≤ z := by
  by_cases hz : z = IsRDSAOrder.maxPt z
  · exact hz ▸ IsRDSAOrder.minPt_le (IsRDSAOrder.maxPt z)
  · by_cases hm : IsRDSAOrder.minPt (IsRDSAOrder.maxPt z) = IsRDSAOrder.maxPt z
    · exact IsRDSAOrder.isMin_minPt (IsRDSAOrder.maxPt z) (hm.symm ▸ IsRDSAOrder.le_maxPt z)
    · exact (IsRDSAOrder.eq_of_lt_of_lt'
        (lt_of_le_of_ne (IsRDSAOrder.minPt_le (IsRDSAOrder.maxPt z)) hm)
        (lt_of_le_of_ne (IsRDSAOrder.le_maxPt z) hz)).le

/-- Complex rough relation algebra structure on `(UpperSet X)ᵒᵈ` for a rough relation frame `X`. -/
instance instRoughRelationAlgebra : RoughRelationAlgebra (UpperSet X)ᵒᵈ where
  toRegularDoubleStoneAlgebra := UpperSet.instRegularDoubleStoneAlgebra
  rcomp Y Z :=
    OrderDual.toDual
      ⟨Set.ofPred fun z : X ↦ ∃ x ∈ (OrderDual.ofDual Y : UpperSet X),
          ∃ y ∈ (OrderDual.ofDual Z : UpperSet X), RoughRelationFrame.rel3 x y z,
        fun _ _ hzz' ⟨x, hx, y, hy, hxyz⟩ ↦
          ⟨x, hx, y, hy, RoughRelationFrame.rel3_antitone_mono hxyz le_rfl le_rfl hzz'⟩⟩
  rconv Y :=
    OrderDual.toDual
      ⟨Set.ofPred fun x : X ↦ RoughRelationFrame.convOp x ∈ (OrderDual.ofDual Y : UpperSet X),
        fun _ _ hxx' hx ↦
          (OrderDual.ofDual Y : UpperSet X).upper (RoughRelationFrame.convOp_mono hxx') hx⟩
  rid := OrderDual.toDual ⟨RoughRelationFrame.idSet, RoughRelationFrame.idSet_upper⟩
  rcomp_assoc Y Z W := by
    apply OrderDual.ofDual.injective
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨x, hx, y, hy, hxyz⟩, v, hv, hzvw⟩
      obtain ⟨u, hxuw, hyvu⟩ := RoughRelationFrame.rel3_assoc_left hxyz hzvw
      exact ⟨x, hx, u, ⟨y, hy, v, hv, hyvu⟩, hxuw⟩
    · rintro ⟨x, hx, u, ⟨y, hy, v, hv, hyvu⟩, hxuw⟩
      obtain ⟨z, hzvw, hxyz⟩ := RoughRelationFrame.rel3_assoc_right hyvu hxuw
      exact ⟨z, ⟨x, hx, y, hy, hxyz⟩, v, hv, hzvw⟩
  rcomp_rid Y := by
    apply OrderDual.ofDual.injective
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, z, hz, hxyz⟩
      exact (OrderDual.ofDual Y : UpperSet X).upper
        (RoughRelationFrame.le_iff_exists_idSet_right.mpr ⟨z, hz, hxyz⟩) hx
    · intro hy
      obtain ⟨z, hz, hyzy⟩ := RoughRelationFrame.le_iff_exists_idSet_right.mp (le_refl y)
      exact ⟨y, hy, z, hz, hyzy⟩
  rid_rcomp Y := by
    apply OrderDual.ofDual.injective
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, z, hz, hxyz⟩
      exact (OrderDual.ofDual Y : UpperSet X).upper
        (RoughRelationFrame.le_iff_exists_idSet_left.mpr ⟨x, hx, hxyz⟩) hz
    · intro hy
      obtain ⟨x, hx, hxyy⟩ := RoughRelationFrame.le_iff_exists_idSet_left.mp (le_refl y)
      exact ⟨x, hx, y, hy, hxyy⟩
  rcomp_sup Y Z W := by
    apply OrderDual.ofDual.injective
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy | hy, hxyu⟩
      · exact Or.inl ⟨x, hx, y, hy, hxyu⟩
      · exact Or.inr ⟨x, hx, y, hy, hxyu⟩
    · rintro (⟨x, hx, y, hy, hxyu⟩ | ⟨x, hx, y, hy, hxyu⟩)
      · exact ⟨x, hx, y, Or.inl hy, hxyu⟩
      · exact ⟨x, hx, y, Or.inr hy, hxyu⟩
  sup_rcomp Y Z W := by
    apply OrderDual.ofDual.injective
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx | hx, y, hy, hxyu⟩
      · exact Or.inl ⟨x, hx, y, hy, hxyu⟩
      · exact Or.inr ⟨x, hx, y, hy, hxyu⟩
    · rintro (⟨x, hx, y, hy, hxyu⟩ | ⟨x, hx, y, hy, hxyu⟩)
      · exact ⟨x, Or.inl hx, y, hy, hxyu⟩
      · exact ⟨x, Or.inr hx, y, hy, hxyu⟩
  rconv_rconv Y := by
    apply OrderDual.ofDual.injective
    ext x
    exact ⟨fun h ↦ (RoughRelationFrame.convOp_convOp x) ▸ h,
      fun h ↦ by
        change RoughRelationFrame.convOp (RoughRelationFrame.convOp x) ∈
          (OrderDual.ofDual Y : UpperSet X)
        rwa [RoughRelationFrame.convOp_convOp]⟩
  rconv_sup _ _ := OrderDual.ofDual.injective (UpperSet.ext rfl)
  rconv_rcomp Y Z := by
    apply OrderDual.ofDual.injective
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, hxyz⟩
      refine ⟨RoughRelationFrame.convOp y, ?_, RoughRelationFrame.convOp x, ?_, ?_⟩
      · change RoughRelationFrame.convOp (RoughRelationFrame.convOp y) ∈
          (OrderDual.ofDual Z : UpperSet X)
        rwa [RoughRelationFrame.convOp_convOp]
      · change RoughRelationFrame.convOp (RoughRelationFrame.convOp x) ∈
          (OrderDual.ofDual Y : UpperSet X)
        rwa [RoughRelationFrame.convOp_convOp]
      · have h := RoughRelationFrame.rel3_convOp hxyz
        rwa [RoughRelationFrame.convOp_convOp] at h
    · rintro ⟨y, hy, x, hx, hyxz⟩
      refine ⟨RoughRelationFrame.convOp x, hx, RoughRelationFrame.convOp y, hy, ?_⟩
      exact RoughRelationFrame.rel3_convOp hyxz
  rconv_rcomp_pcompl_le Y Z := by
    intro z ⟨x', hx', w, hw, hx'wz⟩
    have hw' : w ∈ UpperSet.pcomplSet ((OrderDual.ofDual (OrderDual.toDual
        (⟨Set.ofPred fun u : X ↦ ∃ x ∈ (OrderDual.ofDual Y : UpperSet X),
            ∃ y ∈ (OrderDual.ofDual Z : UpperSet X), RoughRelationFrame.rel3 x y u,
          fun _ _ hzz' ⟨x, hx, y, hy, hxyz⟩ ↦
            ⟨x, hx, y, hy, RoughRelationFrame.rel3_antitone_mono hxyz le_rfl le_rfl hzz'⟩⟩ :
          UpperSet X)) : UpperSet X) : Set X) := hw
    rw [UpperSet.mem_pcomplSet_iff] at hw'
    change z ∈ UpperSet.pcomplSet ((OrderDual.ofDual Z : UpperSet X) : Set X)
    rw [UpperSet.mem_pcomplSet_iff]
    intro z' hzz' hz'Z
    have hx'wz' := RoughRelationFrame.rel3_antitone_mono hx'wz le_rfl le_rfl hzz'
    exact hw' (IsRDSAOrder.maxPt w) (IsRDSAOrder.le_maxPt w)
      ⟨RoughRelationFrame.convOp x', hx', z', hz'Z, RoughRelationFrame.rel3_peirce_left hx'wz'⟩
  pcompl_rcomp_pcompl_regular Y Z := by
    refine le_antisymm ?_ (DoubleStoneAlgebra.le_pcompl_pcompl _)
    intro z hz
    have hz' : z ∈ UpperSet.pcomplSet (UpperSet.pcomplSet ((OrderDual.ofDual (OrderDual.toDual
        (⟨Set.ofPred fun u : X ↦
            ∃ x ∈ (OrderDual.ofDual (DoubleStoneAlgebra.pcompl Y) : UpperSet X),
              ∃ y ∈ (OrderDual.ofDual (DoubleStoneAlgebra.pcompl Z) : UpperSet X),
                RoughRelationFrame.rel3 x y u,
          fun _ _ hzz' ⟨x, hx, y, hy, hxyz⟩ ↦
            ⟨x, hx, y, hy, RoughRelationFrame.rel3_antitone_mono hxyz le_rfl le_rfl hzz'⟩⟩ :
          UpperSet X)) : UpperSet X) : Set X)) := hz
    rw [UpperSet.mem_pcomplSet_iff] at hz'
    have hnot := hz' (IsRDSAOrder.maxPt z) (IsRDSAOrder.le_maxPt z)
    rw [UpperSet.mem_pcomplSet_iff] at hnot
    push Not at hnot
    obtain ⟨v, hmv, hv_comp⟩ := hnot
    rw [le_antisymm (IsRDSAOrder.isMax_maxPt z hmv) hmv] at hv_comp
    obtain ⟨x, hx, y, hy, hxy_max⟩ := hv_comp
    refine ⟨IsRDSAOrder.minPt x, minPt_mem_pcompl_of_mem hx,
      IsRDSAOrder.minPt y, minPt_mem_pcompl_of_mem hy, ?_⟩
    exact RoughRelationFrame.rel3_antitone_mono (RoughRelationFrame.rel3_minPt hxy_max)
      le_rfl le_rfl (minPt_maxPt_le z)
  rid_regular := by
    refine le_antisymm ?_ (DoubleStoneAlgebra.le_pcompl_pcompl _)
    intro z hz
    have hz' : z ∈ UpperSet.pcomplSet (UpperSet.pcomplSet RoughRelationFrame.idSet) := hz
    rw [UpperSet.mem_pcomplSet_iff] at hz'
    have hnot := hz' z le_rfl
    rw [UpperSet.mem_pcomplSet_iff] at hnot
    push Not at hnot
    obtain ⟨v, hzv, hv_id⟩ := hnot
    exact RoughRelationFrame.idSet_lower hzv hv_id

/-- Membership characterization for `rcomp` in `(UpperSet X)ᵒᵈ`. -/
@[simp, grind =]
lemma mem_ofDual_rcomp_iff (Y Z : (UpperSet X)ᵒᵈ) (z : X) :
    z ∈ (OrderDual.ofDual (RoughRelationAlgebra.rcomp Y Z) : UpperSet X) ↔
      ∃ x ∈ (OrderDual.ofDual Y : UpperSet X),
        ∃ y ∈ (OrderDual.ofDual Z : UpperSet X), RoughRelationFrame.rel3 x y z :=
  Iff.rfl

/-- Membership characterization for `rconv` in `(UpperSet X)ᵒᵈ`. -/
@[simp, grind =]
lemma mem_ofDual_rconv_iff (Y : (UpperSet X)ᵒᵈ) (x : X) :
    x ∈ (OrderDual.ofDual (RoughRelationAlgebra.rconv Y) : UpperSet X) ↔
      RoughRelationFrame.convOp x ∈ (OrderDual.ofDual Y : UpperSet X) :=
  Iff.rfl

/-- Membership characterization for `rid` in `(UpperSet X)ᵒᵈ`. -/
@[simp, grind =]
lemma mem_ofDual_rid_iff (x : X) :
    x ∈ (OrderDual.ofDual (RoughRelationAlgebra.rid (L := (UpperSet X)ᵒᵈ)) : UpperSet X) ↔
      x ∈ RoughRelationFrame.idSet :=
  Iff.rfl

end ComplexOps

end ComplexRoughRelationAlgebra

/-! ### Canonical rough relation frame on `ModalAlgebra.PrimeFilter L` -/

namespace CanonicalRoughRelationFrame

section CanonicalOps

variable {L : Type*} [RoughRelationAlgebra L]

/-- Canonical ternary relation on `ModalAlgebra.PrimeFilter L`:
$R_L(F, G, H) \iff \forall a \in F,\; \forall b \in G,\; a \mathrel{;} b \in H$. -/
@[expose]
def rel3 (F G H : ModalAlgebra.PrimeFilter L) : Prop :=
  ∀ a ∈ F.1, ∀ b ∈ G.1, RoughRelationAlgebra.rcomp a b ∈ H.1

/-- Canonical converse prime filter $f_L(F) = \{a \in L \mid \breve{a} \in F\}$. -/
@[expose]
def convOp (F : ModalAlgebra.PrimeFilter L) : ModalAlgebra.PrimeFilter L where
  val :=
    { dual :=
        { carrier := OrderDual.ofDual ⁻¹' {a : L | RoughRelationAlgebra.rconv a ∈ F.1}
          lower' := fun {a b} hab ha ↦
            F.1.mem_of_le (RoughRelationAlgebra.rconv_mono (OrderDual.ofDual_le_ofDual.mpr hab)) ha
          nonempty' :=
            ⟨OrderDual.toDual ⊤, by
              change RoughRelationAlgebra.rconv (⊤ : L) ∈ F.1
              rw [RoughRelationAlgebra.rconv_top]
              exact F.1.top_mem⟩
          directed' := fun a ha b hb ↦ by
            refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
            change RoughRelationAlgebra.rconv (OrderDual.ofDual a ⊓ OrderDual.ofDual b) ∈ F.1
            rw [RoughRelationAlgebra.rconv_inf]
            exact F.1.inf_mem ha hb } }
  property := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun x y hxy hx hy ↦ hx (F.1.mem_of_le (RoughRelationAlgebra.rconv_mono hxy) hy), ?_, ?_⟩
    · refine ⟨⊥, ?_⟩
      change ¬ RoughRelationAlgebra.rconv (⊥ : L) ∈ F.1
      rw [RoughRelationAlgebra.rconv_bot]
      exact F.1.bot_notMem
    · intro x hx y hy
      refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
      change ¬ RoughRelationAlgebra.rconv (x ⊔ y) ∈ F.1
      rw [RoughRelationAlgebra.rconv_sup, Order.PFilter.sup_mem_iff]
      push Not
      exact ⟨hx, hy⟩

variable (L) in
/-- Canonical identity subset $I_L = \{F \in \mathrm{Prim}(L) \mid 1' \in F\}$. -/
@[expose]
def idSet : Set (ModalAlgebra.PrimeFilter L) :=
  {F : ModalAlgebra.PrimeFilter L | RoughRelationAlgebra.rid ∈ F.1}

/-- Characterization of canonical `rel3`. -/
@[simp, grind =]
lemma rel3_iff {F G H : ModalAlgebra.PrimeFilter L} :
    rel3 F G H ↔ ∀ a ∈ F.1, ∀ b ∈ G.1, RoughRelationAlgebra.rcomp a b ∈ H.1 := Iff.rfl

/-- Membership characterization for canonical `convOp`. -/
@[simp, grind =]
lemma mem_convOp_iff {F : ModalAlgebra.PrimeFilter L} {a : L} :
    a ∈ (convOp F).1 ↔ RoughRelationAlgebra.rconv a ∈ F.1 := Iff.rfl

/-- Membership characterization for canonical `idSet`. -/
@[simp, grind =]
lemma mem_idSet_iff {F : ModalAlgebra.PrimeFilter L} :
    F ∈ idSet L ↔ RoughRelationAlgebra.rid ∈ F.1 := Iff.rfl

/-- On `ModalAlgebra.PrimeFilter L`, `IsRDSAOrder.maxPt F` coincides with
`DoubleStoneAlgebra.pfilterMax F`. -/
lemma maxPt_eq_pfilterMax (F : ModalAlgebra.PrimeFilter L) :
    IsRDSAOrder.maxPt F = DoubleStoneAlgebra.pfilterMax F :=
  le_antisymm (DoubleStoneAlgebra.le_pfilterMax_of_le (IsRDSAOrder.le_maxPt F))
    (IsRDSAOrder.isMax_maxPt F (DoubleStoneAlgebra.le_pfilterMax_of_le (IsRDSAOrder.le_maxPt F)))

/-- On `ModalAlgebra.PrimeFilter L`, `IsRDSAOrder.minPt F` coincides with
`DoubleStoneAlgebra.pfilterMin F`. -/
lemma minPt_eq_pfilterMin (F : ModalAlgebra.PrimeFilter L) :
    IsRDSAOrder.minPt F = DoubleStoneAlgebra.pfilterMin F :=
  le_antisymm
    (IsRDSAOrder.isMin_minPt F (DoubleStoneAlgebra.pfilterMin_le_of_le (IsRDSAOrder.minPt_le F)))
    (DoubleStoneAlgebra.pfilterMin_le_of_le (IsRDSAOrder.minPt_le F))

private def leftCompFilter (G K : ModalAlgebra.PrimeFilter L) : Order.PFilter L :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {u : L | ∃ b ∈ G.1, ∃ c ∈ K.1, RoughRelationAlgebra.rcomp b c ≤ u})
      ⟨⊤, ⊤, G.1.top_mem, ⊤, K.1.top_mem, le_top⟩
      (fun u₁ ⟨b₁, hb₁, c₁, hc₁, h₁⟩ u₂ ⟨b₂, hb₂, c₂, hc₂, h₂⟩ ↦
        ⟨u₁ ⊓ u₂,
          ⟨b₁ ⊓ b₂, G.1.inf_mem hb₁ hb₂, c₁ ⊓ c₂, K.1.inf_mem hc₁ hc₂,
            le_inf
              ((RoughRelationAlgebra.rcomp_mono_right (b₁ ⊓ b₂) inf_le_left).trans
                ((RoughRelationAlgebra.rcomp_mono_left c₁ inf_le_left).trans h₁))
              ((RoughRelationAlgebra.rcomp_mono_right (b₁ ⊓ b₂) inf_le_right).trans
                ((RoughRelationAlgebra.rcomp_mono_left c₂ inf_le_right).trans h₂))⟩,
          inf_le_left, inf_le_right⟩)
      (fun hu ⟨b, hb, c, hc, hbc⟩ ↦ ⟨b, hb, c, hc, hbc.trans hu⟩)

private lemma mem_leftCompFilter_iff {G K : ModalAlgebra.PrimeFilter L} {u : L} :
    u ∈ (leftCompFilter G K : Set L) ↔
      ∃ b ∈ G.1, ∃ c ∈ K.1, RoughRelationAlgebra.rcomp b c ≤ u := Iff.rfl

private def leftCompAvoidIdeal (F M : ModalAlgebra.PrimeFilter L) : Order.Ideal L where
  carrier := Set.ofPred fun u : L ↦ ∃ a ∈ F.1, RoughRelationAlgebra.rcomp a u ∉ M.1
  lower' := fun _ _ hu ⟨a, ha, hnot⟩ ↦
    ⟨a, ha, fun hmem ↦ hnot (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right a hu) hmem)⟩
  nonempty' := ⟨⊥, ⊤, F.1.top_mem, by rw [RoughRelationAlgebra.rcomp_bot]; exact M.1.bot_notMem⟩
  directed' := fun u₁ ⟨a₁, ha₁, h₁⟩ u₂ ⟨a₂, ha₂, h₂⟩ ↦
    ⟨u₁ ⊔ u₂,
      ⟨a₁ ⊓ a₂, F.1.inf_mem ha₁ ha₂, fun hmem ↦ by
        rw [RoughRelationAlgebra.rcomp_sup, Order.PFilter.sup_mem_iff] at hmem
        rcases hmem with hm₁ | hm₂
        · exact h₁ (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left u₁ inf_le_left) hm₁)
        · exact h₂ (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left u₂ inf_le_right) hm₂)⟩,
      le_sup_left, le_sup_right⟩

private lemma mem_leftCompAvoidIdeal_iff {F M : ModalAlgebra.PrimeFilter L} {u : L} :
    u ∈ (leftCompAvoidIdeal F M : Set L) ↔
      ∃ a ∈ F.1, RoughRelationAlgebra.rcomp a u ∉ M.1 := Iff.rfl

private def rightCompAvoidIdeal (G M : ModalAlgebra.PrimeFilter L) : Order.Ideal L where
  carrier := Set.ofPred fun u : L ↦ ∃ b ∈ G.1, RoughRelationAlgebra.rcomp u b ∉ M.1
  lower' := fun _ _ hu ⟨b, hb, hnot⟩ ↦
    ⟨b, hb, fun hmem ↦ hnot (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left b hu) hmem)⟩
  nonempty' := ⟨⊥, ⊤, G.1.top_mem, by rw [RoughRelationAlgebra.bot_rcomp]; exact M.1.bot_notMem⟩
  directed' := fun u₁ ⟨b₁, hb₁, h₁⟩ u₂ ⟨b₂, hb₂, h₂⟩ ↦
    ⟨u₁ ⊔ u₂,
      ⟨b₁ ⊓ b₂, G.1.inf_mem hb₁ hb₂, fun hmem ↦ by
        rw [RoughRelationAlgebra.sup_rcomp, Order.PFilter.sup_mem_iff] at hmem
        rcases hmem with hm₁ | hm₂
        · exact h₁ (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right u₁ inf_le_left) hm₁)
        · exact h₂ (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right u₂ inf_le_right) hm₂)⟩,
      le_sup_left, le_sup_right⟩

private lemma mem_rightCompAvoidIdeal_iff {G M : ModalAlgebra.PrimeFilter L} {u : L} :
    u ∈ (rightCompAvoidIdeal G M : Set L) ↔
      ∃ b ∈ G.1, RoughRelationAlgebra.rcomp u b ∉ M.1 := Iff.rfl

private lemma rid_ne_bot [Nontrivial L] : (RoughRelationAlgebra.rid : L) ≠ ⊥ := by
  intro hrid
  have htop : (⊤ : L) = ⊥ := by
    calc
      (⊤ : L) = RoughRelationAlgebra.rcomp ⊤ RoughRelationAlgebra.rid :=
        (RoughRelationAlgebra.rcomp_rid ⊤).symm
      _ = RoughRelationAlgebra.rcomp ⊤ ⊥ := by rw [hrid]
      _ = ⊥ := RoughRelationAlgebra.rcomp_bot ⊤
  exact top_ne_bot htop

/-- Canonical rough relation frame structure on `ModalAlgebra.PrimeFilter L` for a nontrivial
rough relation algebra `L`. -/
instance instRoughRelationFrame [Nontrivial L] :
    RoughRelationFrame (ModalAlgebra.PrimeFilter L) where
  rel3 := rel3
  convOp := convOp
  idSet := idSet L
  idSet_nonempty := by
    have hnot : ¬ (RoughRelationAlgebra.rid : L) ≤ ⊥ := fun h ↦ rid_ne_bot (le_bot_iff.mp h)
    obtain ⟨F₀, hF₀, hrid, _⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
    exact ⟨⟨F₀, hF₀⟩, hrid⟩
  rel3_antitone_mono h hF hG hH a ha b hb := hH (h a (hF ha) b (hG hb))
  convOp_mono _ _ hFG _ ha := hFG ha
  idSet_upper _ _ hFG hF := hFG hF
  idSet_lower {G F} hGF hF := by
    have hmin : DoubleStoneAlgebra.pfilterMin G ≤ F := DoubleStoneAlgebra.pfilterMin_le_of_le hGF
    have hrid : RoughRelationAlgebra.rid ∈ (DoubleStoneAlgebra.pfilterMin G).1 := by
      rw [DoubleStoneAlgebra.mem_pfilterMin_iff,
        RoughRelationAlgebra.dpcompl_dpcompl_eq_of_pcompl_pcompl_eq
          RoughRelationAlgebra.rid_regular]
      exact hF
    exact hmin hrid
  rel3_assoc_left {F G H K M} hFGH hHKM := by
    have hdisj : Disjoint (leftCompFilter G K : Set L) (leftCompAvoidIdeal F M : Set L) := by
      rw [Set.disjoint_left]
      intro u huF huI
      obtain ⟨b, hb, c, hc, hbcu⟩ := mem_leftCompFilter_iff.mp huF
      obtain ⟨a, ha, hnot⟩ := mem_leftCompAvoidIdeal_iff.mp huI
      have habc : RoughRelationAlgebra.rcomp a (RoughRelationAlgebra.rcomp b c) ∈ M.1 := by
        rw [← RoughRelationAlgebra.rcomp_assoc]
        exact hHKM _ (hFGH a ha b hb) c hc
      exact hnot (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right a hbcu) habc)
    obtain ⟨U₀, hU₀, hle, hUdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨U₀, hU₀⟩, fun a ha u hu ↦ ?_, fun b hb c hc ↦
      hle (mem_leftCompFilter_iff.mpr ⟨b, hb, c, hc, le_rfl⟩)⟩
    by_contra hnot
    exact Set.disjoint_left.mp hUdisj hu (mem_leftCompAvoidIdeal_iff.mpr ⟨a, ha, hnot⟩)
  rel3_assoc_right {F G H K M} hFGH hKHM := by
    have hdisj : Disjoint (leftCompFilter K F : Set L) (rightCompAvoidIdeal G M : Set L) := by
      rw [Set.disjoint_left]
      intro u huF huI
      obtain ⟨c, hc, a, ha, hcau⟩ := mem_leftCompFilter_iff.mp huF
      obtain ⟨b, hb, hnot⟩ := mem_rightCompAvoidIdeal_iff.mp huI
      have hcab : RoughRelationAlgebra.rcomp (RoughRelationAlgebra.rcomp c a) b ∈ M.1 := by
        rw [RoughRelationAlgebra.rcomp_assoc]
        exact hKHM c hc _ (hFGH a ha b hb)
      exact hnot (M.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left b hcau) hcab)
    obtain ⟨U₀, hU₀, hle, hUdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨U₀, hU₀⟩, fun u hu b hb ↦ ?_, fun c hc a ha ↦
      hle (mem_leftCompFilter_iff.mpr ⟨c, hc, a, ha, le_rfl⟩)⟩
    by_contra hnot
    exact Set.disjoint_left.mp hUdisj hu (mem_rightCompAvoidIdeal_iff.mpr ⟨b, hb, hnot⟩)
  convOp_convOp F := by
    apply Subtype.ext; apply Order.PFilter.ext; ext a
    exact ⟨fun h ↦ (RoughRelationAlgebra.rconv_rconv a) ▸ h,
      fun h ↦ by
        change RoughRelationAlgebra.rconv (RoughRelationAlgebra.rconv a) ∈ F.1
        rwa [RoughRelationAlgebra.rconv_rconv]⟩
  convOp_maxPt F := by
    rw [maxPt_eq_pfilterMax, maxPt_eq_pfilterMax]
    apply Subtype.ext; apply Order.PFilter.ext; ext a
    change DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rconv a)) ∈
        F.1 ↔
      RoughRelationAlgebra.rconv (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a)) ∈ F.1
    rw [RoughRelationAlgebra.rconv_pcompl, RoughRelationAlgebra.rconv_pcompl]
  convOp_minPt F := by
    rw [minPt_eq_pfilterMin, minPt_eq_pfilterMin]
    apply Subtype.ext; apply Order.PFilter.ext; ext a
    change DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl (RoughRelationAlgebra.rconv a)) ∈
        F.1 ↔
      RoughRelationAlgebra.rconv (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a)) ∈ F.1
    rw [RoughRelationAlgebra.rconv_dpcompl, RoughRelationAlgebra.rconv_dpcompl]
  rel3_peirce_left {F G H} hFGH u hu c hc := by
    rw [maxPt_eq_pfilterMax, DoubleStoneAlgebra.mem_pfilterMax_iff]
    have hnot : DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp u c) ∉ G.1 := by
      intro hpG
      have hmem := hFGH (RoughRelationAlgebra.rconv u) hu
        (DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp u c)) hpG
      have hle := RoughRelationAlgebra.rconv_rcomp_pcompl_le u c
      have hbot : c ⊓ DoubleStoneAlgebra.pcompl c ∈ H.1 := H.1.inf_mem hc (H.1.mem_of_le hle hmem)
      rw [DoubleStoneAlgebra.inf_pcompl_eq_bot] at hbot
      exact H.1.bot_notMem hbot
    have htop : DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp u c) ⊔
        DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp u c)) ∈
        G.1 := by
      rw [DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl]; exact G.1.top_mem
    exact (Order.PFilter.sup_mem_iff.mp htop).resolve_left hnot
  rel3_peirce_right {F G H} hFGH c hc v hv := by
    rw [maxPt_eq_pfilterMax, DoubleStoneAlgebra.mem_pfilterMax_iff]
    have hnot : DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp c v) ∉ F.1 := by
      intro hpF
      have hmem := hFGH (DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp c v)) hpF
        (RoughRelationAlgebra.rconv v) hv
      have hle : RoughRelationAlgebra.rcomp
          (DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp c v))
          (RoughRelationAlgebra.rconv v) ≤ DoubleStoneAlgebra.pcompl c := by
        rw [← RoughRelationAlgebra.rconv_rconv (DoubleStoneAlgebra.pcompl c),
          ← RoughRelationAlgebra.rconv_le_iff, RoughRelationAlgebra.rconv_rcomp,
          RoughRelationAlgebra.rconv_rconv, RoughRelationAlgebra.rconv_pcompl,
          RoughRelationAlgebra.rconv_rcomp, RoughRelationAlgebra.rconv_pcompl]
        have h' := RoughRelationAlgebra.rconv_rcomp_pcompl_le
          (RoughRelationAlgebra.rconv v) (RoughRelationAlgebra.rconv c)
        rwa [RoughRelationAlgebra.rconv_rconv] at h'
      have hbot : c ⊓ DoubleStoneAlgebra.pcompl c ∈ H.1 := H.1.inf_mem hc (H.1.mem_of_le hle hmem)
      rw [DoubleStoneAlgebra.inf_pcompl_eq_bot] at hbot
      exact H.1.bot_notMem hbot
    have htop : DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp c v) ⊔
        DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (RoughRelationAlgebra.rcomp c v)) ∈
        F.1 := by
      rw [DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl]; exact F.1.top_mem
    exact (Order.PFilter.sup_mem_iff.mp htop).resolve_left hnot
  rel3_minPt {F G H} hFGH a ha b hb := by
    rw [minPt_eq_pfilterMin, DoubleStoneAlgebra.mem_pfilterMin_iff] at ha hb ⊢
    have hreg : DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl
        (RoughRelationAlgebra.rcomp
          (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a))
          (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl b)))) =
        RoughRelationAlgebra.rcomp
          (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a))
          (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl b)) := by
      rw [DoubleStoneAlgebra.dpcompl_dpcompl_eq_pcompl_dpcompl,
        DoubleStoneAlgebra.dpcompl_dpcompl_eq_pcompl_dpcompl]
      exact RoughRelationAlgebra.pcompl_rcomp_pcompl_regular _ _
    have hle : RoughRelationAlgebra.rcomp
        (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a))
        (DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl b)) ≤
        DoubleStoneAlgebra.dpcompl
          (DoubleStoneAlgebra.dpcompl (RoughRelationAlgebra.rcomp a b)) := by
      rw [← RoughRelationAlgebra.dpcompl_dpcompl_eq_of_pcompl_pcompl_eq hreg]
      exact DoubleStoneAlgebra.dpcompl_dpcompl_mono
        ((RoughRelationAlgebra.rcomp_mono_left _ (DoubleStoneAlgebra.dpcompl_dpcompl_le a)).trans
          (RoughRelationAlgebra.rcomp_mono_right _ (DoubleStoneAlgebra.dpcompl_dpcompl_le b)))
    exact H.1.mem_of_le hle (hFGH _ ha _ hb)
  le_iff_exists_idSet_right {F G} := by
    refine ⟨fun hFG ↦ ?_, fun ⟨K, hKid, hFKG⟩ a haF ↦ ?_⟩
    · have hdisj : Disjoint
          ((Order.PFilter.principal RoughRelationAlgebra.rid : Order.PFilter L) : Set L)
          (leftCompAvoidIdeal F G : Set L) := by
        rw [Set.disjoint_left]
        intro k hk huI
        have hk' : RoughRelationAlgebra.rid ≤ k :=
          Order.PFilter.mem_principal.mp (SetLike.mem_coe.mp hk)
        obtain ⟨a, haF, hnot⟩ := mem_leftCompAvoidIdeal_iff.mp huI
        have haG : RoughRelationAlgebra.rcomp a RoughRelationAlgebra.rid ∈ G.1 := by
          rw [RoughRelationAlgebra.rcomp_rid]; exact hFG haF
        exact hnot (G.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right a hk') haG)
      obtain ⟨K₀, hK₀, hle, hKdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
      refine ⟨⟨K₀, hK₀⟩, hle (Order.PFilter.mem_principal.mpr le_rfl), fun a haF k hkK ↦ ?_⟩
      by_contra hnot
      exact Set.disjoint_left.mp hKdisj hkK (mem_leftCompAvoidIdeal_iff.mpr ⟨a, haF, hnot⟩)
    · rw [← RoughRelationAlgebra.rcomp_rid a]
      exact hFKG a haF RoughRelationAlgebra.rid hKid
  le_iff_exists_idSet_left {G H} := by
    refine ⟨fun hGH ↦ ?_, fun ⟨F, hFid, hFGH⟩ b hbG ↦ ?_⟩
    · have hdisj : Disjoint
          ((Order.PFilter.principal RoughRelationAlgebra.rid : Order.PFilter L) : Set L)
          (rightCompAvoidIdeal G H : Set L) := by
        rw [Set.disjoint_left]
        intro f hf huI
        have hf' : RoughRelationAlgebra.rid ≤ f :=
          Order.PFilter.mem_principal.mp (SetLike.mem_coe.mp hf)
        obtain ⟨b, hbG, hnot⟩ := mem_rightCompAvoidIdeal_iff.mp huI
        have hbH : RoughRelationAlgebra.rcomp RoughRelationAlgebra.rid b ∈ H.1 := by
          rw [RoughRelationAlgebra.rid_rcomp]; exact hGH hbG
        exact hnot (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left b hf') hbH)
      obtain ⟨F₀, hF₀, hle, hFdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
      refine ⟨⟨F₀, hF₀⟩, hle (Order.PFilter.mem_principal.mpr le_rfl), fun f hfF b hbG ↦ ?_⟩
      by_contra hnot
      exact Set.disjoint_left.mp hFdisj hfF (mem_rightCompAvoidIdeal_iff.mpr ⟨b, hbG, hnot⟩)
    · rw [← RoughRelationAlgebra.rid_rcomp b]
      exact hFGH RoughRelationAlgebra.rid hFid b hbG
  rel3_convOp {F G H} hFGH b hb a ha := by
    change RoughRelationAlgebra.rconv (RoughRelationAlgebra.rcomp b a) ∈ H.1
    rw [RoughRelationAlgebra.rconv_rcomp]
    exact hFGH _ ha _ hb

end CanonicalOps

end CanonicalRoughRelationFrame

/-! ### Discrete duality theorem for rough relation algebras -/

section DiscreteDuality

/-- **Discrete Duality for Rough Relation Algebras (Part 1)**: The canonical frame of a
nontrivial rough relation algebra `L` is a `RoughRelationFrame`. -/
theorem canonicalFrame_isRoughRelationFrame (L : Type*) [RoughRelationAlgebra L] [Nontrivial L] :
    Nonempty (RoughRelationFrame (ModalAlgebra.PrimeFilter L)) :=
  ⟨CanonicalRoughRelationFrame.instRoughRelationFrame⟩

/-- **Discrete Duality for Rough Relation Algebras (Part 2)**: The complex algebra of a rough
relation frame `X` is a `RoughRelationAlgebra`. -/
theorem complexAlgebra_isRoughRelationAlgebra (X : Type*) [RoughRelationFrame X] :
    Nonempty (RoughRelationAlgebra (UpperSet X)ᵒᵈ) :=
  ⟨ComplexRoughRelationAlgebra.instRoughRelationAlgebra⟩

private def stoneRightIdeal {L : Type*} [RoughRelationAlgebra L]
    (b : L) (H : ModalAlgebra.PrimeFilter L) : Order.Ideal L where
  carrier := Set.ofPred fun x : L ↦ RoughRelationAlgebra.rcomp x b ∉ H.1
  lower' := fun _ _ hx' hx hmem ↦
    hx (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left b hx') hmem)
  nonempty' :=
    ⟨⊥, by
      change RoughRelationAlgebra.rcomp (⊥ : L) b ∉ H.1
      rw [RoughRelationAlgebra.bot_rcomp]
      exact H.1.bot_notMem⟩
  directed' := fun x₁ hx₁ x₂ hx₂ ↦
    ⟨x₁ ⊔ x₂,
      fun hmem ↦ by
        change RoughRelationAlgebra.rcomp (x₁ ⊔ x₂) b ∈ H.1 at hmem
        rw [RoughRelationAlgebra.sup_rcomp, Order.PFilter.sup_mem_iff] at hmem
        exact hmem.elim hx₁ hx₂,
      le_sup_left, le_sup_right⟩

private lemma mem_stoneRightIdeal_iff {L : Type*} [RoughRelationAlgebra L]
    {b : L} {H : ModalAlgebra.PrimeFilter L} {x : L} :
    x ∈ (stoneRightIdeal b H : Set L) ↔ RoughRelationAlgebra.rcomp x b ∉ H.1 := Iff.rfl

private def stoneLeftIdeal {L : Type*} [RoughRelationAlgebra L]
    (F H : ModalAlgebra.PrimeFilter L) : Order.Ideal L where
  carrier := Set.ofPred fun y : L ↦ ∃ x ∈ F.1, RoughRelationAlgebra.rcomp x y ∉ H.1
  lower' := fun _ _ hy ⟨x, hx, hnot⟩ ↦
    ⟨x, hx, fun hmem ↦ hnot (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right x hy) hmem)⟩
  nonempty' := ⟨⊥, ⊤, F.1.top_mem, by rw [RoughRelationAlgebra.rcomp_bot]; exact H.1.bot_notMem⟩
  directed' := fun y₁ ⟨x₁, hx₁, h₁⟩ y₂ ⟨x₂, hx₂, h₂⟩ ↦
    ⟨y₁ ⊔ y₂,
      ⟨x₁ ⊓ x₂, F.1.inf_mem hx₁ hx₂, fun hmem ↦ by
        rw [RoughRelationAlgebra.rcomp_sup, Order.PFilter.sup_mem_iff] at hmem
        rcases hmem with hm₁ | hm₂
        · exact h₁ (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left y₁ inf_le_left) hm₁)
        · exact h₂ (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left y₂ inf_le_right) hm₂)⟩,
      le_sup_left, le_sup_right⟩

private lemma mem_stoneLeftIdeal_iff {L : Type*} [RoughRelationAlgebra L]
    {F H : ModalAlgebra.PrimeFilter L} {y : L} :
    y ∈ (stoneLeftIdeal F H : Set L) ↔ ∃ x ∈ F.1, RoughRelationAlgebra.rcomp x y ∉ H.1 := Iff.rfl

/-- **Discrete Duality for Rough Relation Algebras (Part 3a)**: Stone representation
homomorphism $h : L \to \mathsf{Cm}(\mathsf{Cs}(L))$ defined by
$h(a) = \{F \in \mathrm{Prim}(L) \mid a \in F\}$. -/
@[expose]
def stoneRoughRelationHom (L : Type*) [RoughRelationAlgebra L] [Nontrivial L] :
    RoughRelationHom L (UpperSet (ModalAlgebra.PrimeFilter L))ᵒᵈ where
  toDoubleStoneHom := RegularDoubleStoneAlgebra.stoneDoubleStoneHom L
  map_rcomp' a b := by
    apply OrderDual.ofDual.injective
    ext H
    change RoughRelationAlgebra.rcomp a b ∈ H.1 ↔
      ∃ F : ModalAlgebra.PrimeFilter L, a ∈ F.1 ∧
        ∃ G : ModalAlgebra.PrimeFilter L, b ∈ G.1 ∧ CanonicalRoughRelationFrame.rel3 F G H
    refine ⟨fun habH ↦ ?_, fun ⟨F, haF, G, hbG, hFGH⟩ ↦ hFGH a haF b hbG⟩
    have hdisjF : Disjoint ((Order.PFilter.principal a : Order.PFilter L) : Set L)
        (stoneRightIdeal b H : Set L) := by
      rw [Set.disjoint_left]
      intro x hx hxI
      have hx' : a ≤ x := Order.PFilter.mem_principal.mp (SetLike.mem_coe.mp hx)
      exact mem_stoneRightIdeal_iff.mp hxI
        (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_left b hx') habH)
    obtain ⟨F₀, hF₀, hleF, hFdisj⟩ :=
      DistribLattice.prime_filter_of_disjoint_filter_ideal hdisjF
    let F : ModalAlgebra.PrimeFilter L := ⟨F₀, hF₀⟩
    have hF_step : ∀ x ∈ F.1, RoughRelationAlgebra.rcomp x b ∈ H.1 := by
      intro x hxF
      by_contra hnot
      exact Set.disjoint_left.mp hFdisj hxF (mem_stoneRightIdeal_iff.mpr hnot)
    have hdisjG : Disjoint ((Order.PFilter.principal b : Order.PFilter L) : Set L)
        (stoneLeftIdeal F H : Set L) := by
      rw [Set.disjoint_left]
      intro y hy hyI
      have hy' : b ≤ y := Order.PFilter.mem_principal.mp (SetLike.mem_coe.mp hy)
      obtain ⟨x, hxF, hnot⟩ := mem_stoneLeftIdeal_iff.mp hyI
      exact hnot (H.1.mem_of_le (RoughRelationAlgebra.rcomp_mono_right x hy') (hF_step x hxF))
    obtain ⟨G₀, hG₀, hleG, hGdisj⟩ :=
      DistribLattice.prime_filter_of_disjoint_filter_ideal hdisjG
    refine ⟨F, hleF (Order.PFilter.mem_principal.mpr le_rfl),
      ⟨G₀, hG₀⟩, hleG (Order.PFilter.mem_principal.mpr le_rfl), fun x hxF y hyG ↦ ?_⟩
    by_contra hnot
    exact Set.disjoint_left.mp hGdisj hyG (mem_stoneLeftIdeal_iff.mpr ⟨x, hxF, hnot⟩)
  map_rconv' _ := OrderDual.ofDual.injective (UpperSet.ext rfl)
  map_rid' := OrderDual.ofDual.injective (UpperSet.ext rfl)

/-- Explicit evaluation of `stoneRoughRelationHom L a`. -/
lemma stoneRoughRelationHom_apply {L : Type*} [RoughRelationAlgebra L] [Nontrivial L] (a : L) :
    stoneRoughRelationHom L a = RegularDoubleStoneAlgebra.stoneDoubleStoneHom L a := rfl

/-- **Discrete Duality for Rough Relation Algebras (Part 3b)**: The Stone representation
homomorphism `stoneRoughRelationHom L` is injective. -/
theorem stoneRoughRelationHom_injective (L : Type*) [RoughRelationAlgebra L] [Nontrivial L] :
    Function.Injective (stoneRoughRelationHom L) :=
  RegularDoubleStoneAlgebra.stoneDoubleStoneHom_injective L

local instance instNontrivialComplex (X : Type*) [RoughRelationFrame X] :
    Nontrivial (UpperSet X)ᵒᵈ :=
  let ⟨x₀, _⟩ := RoughRelationFrame.idSet_nonempty (X := X)
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hx₀ : x₀ ∈ (OrderDual.ofDual (⊤ : (UpperSet X)ᵒᵈ) : UpperSet X) := trivial
    rw [← h] at hx₀; exact hx₀⟩⟩

/-- **Discrete Duality for Rough Relation Algebras (Part 4)**: The principal prime-filter map
$k : X \to \mathsf{Cs}(\mathsf{Cm}(X))$ defined by $k(x) = \{A \in L_X \mid x \in A\}$ is a
rough relation frame embedding. -/
theorem frameRoughRelationEmbedding (X : Type*) [RoughRelationFrame X] :
    IsRoughRelationFrameEmbedding (IsRDSAOrder.principalPrimeFilterEmbedding X) := by
  let k := IsRDSAOrder.principalPrimeFilterEmbedding X
  refine ⟨k.injective, fun x y ↦ k.map_rel_iff.symm, fun x y z ↦ ?_, fun x ↦ ?_, fun x ↦ Iff.rfl⟩
  · refine ⟨fun hxyz A hA B hB ↦ ⟨x, hA, y, hB, hxyz⟩, fun hrel ↦ ?_⟩
    obtain ⟨x', hx', y', hy', hx'y'z⟩ :=
      hrel (OrderDual.toDual (UpperSet.Ici x)) le_rfl (OrderDual.toDual (UpperSet.Ici y)) le_rfl
    exact RoughRelationFrame.rel3_antitone_mono hx'y'z hx' hy' le_rfl
  · apply Subtype.ext; apply Order.PFilter.ext; ext A; rfl

/-- Joint non-vacuity witness: the full rough relation algebra over the indiscrete approximation
space on `Bool` is a nontrivial `RoughRelationAlgebra` whose canonical prime-filter frame is a
nonempty `RoughRelationFrame` with nontrivial complex algebra. -/
theorem exists_nontrivial_roughRelationAlgebra_and_frame :
    ∃ (L : Type) (_ : RoughRelationAlgebra L) (_ : Nontrivial L)
      (X : Type) (_ : RoughRelationFrame X) (_ : Nonempty X),
      Nontrivial (UpperSet X)ᵒᵈ := by
  let hsep : ∀ x : Bool, ∃ y : Bool, RoughSet.totalBoolApproxSpace.rel x y ∧ y ≠ x :=
    fun x ↦ ⟨!x, trivial, by cases x <;> decide⟩
  let instAlg : RoughRelationAlgebra (RoughRelation RoughSet.totalBoolApproxSpace) :=
    FullRoughRelationAlgebra.ofNonSingletonClasses RoughSet.totalBoolApproxSpace hsep
  have hntL : Nontrivial (RoughRelation RoughSet.totalBoolApproxSpace) :=
    ⟨⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg RoughSet.lower h)⟩⟩
  let instFrm : RoughRelationFrame
      (ModalAlgebra.PrimeFilter (RoughRelation RoughSet.totalBoolApproxSpace)) :=
    @CanonicalRoughRelationFrame.instRoughRelationFrame
      (RoughRelation RoughSet.totalBoolApproxSpace) instAlg hntL
  obtain ⟨F₀, _⟩ := instFrm.idSet_nonempty
  exact ⟨RoughRelation RoughSet.totalBoolApproxSpace, instAlg, hntL,
    ModalAlgebra.PrimeFilter (RoughRelation RoughSet.totalBoolApproxSpace),
    instFrm, ⟨F₀⟩, @instNontrivialComplex _ instFrm⟩

end DiscreteDuality

end

end Papers.arxiv_2601_05843
