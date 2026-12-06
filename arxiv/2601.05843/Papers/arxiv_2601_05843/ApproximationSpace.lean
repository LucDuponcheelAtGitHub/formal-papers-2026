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

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import PaperLib.Order.Lattice.DoubleStoneDuality

/-!
# Approximation Spaces, Rough Sets, and Frame Embeddings

This module formalizes Pawlak's approximation spaces $\langle X, \theta \rangle$, the lower and
upper rough approximation operators $\underline{Y}_\theta$ and $\overline{Y}_\theta$, relational
frame embeddings, and the carrier $2^X_\theta$ of rough set approximation pairs together with an
exact characterization of realizable rough set pairs via equivalence-class separation.

## Main declarations

- `ApproximationSpace`: a carrier type $X$ equipped with an equivalence relation $\theta$.
- `ApproximationSpace.upperApprox`, `ApproximationSpace.lowerApprox`: Pawlak upper and lower
  approximations $\overline{Y}_\theta = \{x \in X \mid \exists y \in Y,\; x \mathrel{\theta} y\}$
  and $\underline{Y}_\theta = \{x \in X \mid \forall y \in X,\; x \mathrel{\theta} y \to y \in Y\}$.
- `IsFrameEmbedding`: relational frame embeddings preserving and reflecting accessibility.
- `RoughSet`, `RoughSet.ofSet`, `RoughSet.exists_set_iff`: the carrier $2^X_\theta$ of rough sets
  $\langle \underline{Y}_\theta, \overline{Y}_\theta \rangle$ and its saturation–separation
  characterization.

## Source correspondence

Corresponds to
`DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`
(`arXiv:2601.05843v1`):

- Section 1 (p. 2, eq. `(1.1)`): `IsFrameEmbedding`.
- Section 2 (`\label{sec:modal}`, eqs. `(Up)` `\label{Yp}`, `(Low)` `\label{Low}`, `\label{possR}`):
  `ApproximationSpace`, `ApproximationSpace.upperApprox`, `ApproximationSpace.lowerApprox`.
- Section 4 (p. 6): `RoughSet`, `RoughSet.ofSet`, `RoughSet.exists_set_iff`.
-/

namespace Papers.arxiv_2601_05843

@[expose] public section

/-! ### Approximation spaces and Pawlak approximation operators -/

/-- A Pawlak **approximation space** $\langle X, \theta \rangle$ consists of a universe `X` and an
equivalence relation `rel` on `X`. -/
structure ApproximationSpace (X : Type*) where
  /-- The indiscernibility equivalence relation $\theta$ on `X`. -/
  rel : X → X → Prop
  /-- Proof that `rel` is an equivalence relation. -/
  equiv : Equivalence rel

namespace ApproximationSpace

variable {X : Type*} (A : ApproximationSpace X)

/-- Two approximation spaces on `X` coincide when their equivalence relations agree pointwise. -/
@[ext]
theorem ext {A₁ A₂ : ApproximationSpace X} (h : ∀ x y : X, A₁.rel x y ↔ A₂.rel x y) :
    A₁ = A₂ := by
  cases A₁ with
  | mk r₁ e₁ =>
    cases A₂ with
    | mk r₂ e₂ =>
      have hr : r₁ = r₂ := funext fun x ↦ funext fun y ↦ propext (h x y)
      subst hr
      rfl

/-- Reflexivity of `A.rel`. -/
lemma refl (x : X) : A.rel x x := A.equiv.refl x

/-- Symmetry of `A.rel`. -/
lemma symm {x y : X} (h : A.rel x y) : A.rel y x := A.equiv.symm h

/-- Transitivity of `A.rel`. -/
lemma trans {x y z : X} (h₁ : A.rel x y) (h₂ : A.rel y z) : A.rel x z := A.equiv.trans h₁ h₂

/-- The $\theta$-equivalence class $\theta(x) = \{y \in X \mid x \mathrel{\theta} y\}$. -/
def classOf (x : X) : Set X := {y : X | A.rel x y}

/-- Definitional unfolding of `ApproximationSpace.classOf`. -/
lemma classOf_def (x : X) : A.classOf x = {y : X | A.rel x y} := rfl

/-- Membership characterization for `ApproximationSpace.classOf`. -/
@[simp, grind =]
lemma mem_classOf_iff {x y : X} : y ∈ A.classOf x ↔ A.rel x y := Iff.rfl

/-- The Pawlak **upper approximation**
$\overline{Y}_\theta = \{x \in X \mid \exists y \in Y,\; x \mathrel{\theta} y\}$. -/
def upperApprox (Y : Set X) : Set X := {x : X | ∃ y ∈ Y, A.rel x y}

/-- Definitional unfolding of `ApproximationSpace.upperApprox`. -/
lemma upperApprox_def (Y : Set X) : A.upperApprox Y = {x : X | ∃ y ∈ Y, A.rel x y} := rfl

/-- Membership characterization for `ApproximationSpace.upperApprox`. -/
@[simp, grind =]
lemma mem_upperApprox_iff {Y : Set X} {x : X} :
    x ∈ A.upperApprox Y ↔ ∃ y ∈ Y, A.rel x y := Iff.rfl

/-- The Pawlak **lower approximation**
$\underline{Y}_\theta = \{x \in X \mid \forall y \in X,\; x \mathrel{\theta} y \to y \in Y\}$. -/
def lowerApprox (Y : Set X) : Set X := {x : X | ∀ y : X, A.rel x y → y ∈ Y}

/-- Definitional unfolding of `ApproximationSpace.lowerApprox`. -/
lemma lowerApprox_def (Y : Set X) :
    A.lowerApprox Y = {x : X | ∀ y : X, A.rel x y → y ∈ Y} := rfl

/-- Membership characterization for `ApproximationSpace.lowerApprox`. -/
@[simp, grind =]
lemma mem_lowerApprox_iff {Y : Set X} {x : X} :
    x ∈ A.lowerApprox Y ↔ ∀ y : X, A.rel x y → y ∈ Y := Iff.rfl

/-- Every set is contained in its upper approximation: $Y \subseteq \overline{Y}_\theta$. -/
lemma subset_upperApprox (Y : Set X) : Y ⊆ A.upperApprox Y :=
  fun x hx ↦ ⟨x, hx, A.refl x⟩

/-- Every lower approximation is contained in the original set:
$\underline{Y}_\theta \subseteq Y$. -/
lemma lowerApprox_subset (Y : Set X) : A.lowerApprox Y ⊆ Y :=
  fun x hx ↦ hx x (A.refl x)

/-- The lower approximation is always contained in the upper approximation:
$\underline{Y}_\theta \subseteq \overline{Y}_\theta$. -/
lemma lowerApprox_subset_upperApprox (Y : Set X) : A.lowerApprox Y ⊆ A.upperApprox Y :=
  (A.lowerApprox_subset Y).trans (A.subset_upperApprox Y)

/-- Monotonicity of `ApproximationSpace.upperApprox`. -/
lemma upperApprox_mono {Y Z : Set X} (h : Y ⊆ Z) : A.upperApprox Y ⊆ A.upperApprox Z :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, h hy, hxy⟩

/-- Monotonicity of `ApproximationSpace.lowerApprox`. -/
lemma lowerApprox_mono {Y Z : Set X} (h : Y ⊆ Z) : A.lowerApprox Y ⊆ A.lowerApprox Z :=
  fun _ hx y hxy ↦ h (hx y hxy)

/-- Upper approximation of the empty set is empty. -/
@[simp, grind =]
lemma upperApprox_empty : A.upperApprox ∅ = ∅ := by
  ext x; simp

/-- Upper approximation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma upperApprox_univ : A.upperApprox Set.univ = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, A.refl x⟩⟩

/-- Lower approximation of the empty set is empty. -/
@[simp, grind =]
lemma lowerApprox_empty : A.lowerApprox ∅ = ∅ := by
  ext x; exact ⟨fun h ↦ h x (A.refl x), False.elim⟩

/-- Lower approximation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma lowerApprox_univ : A.lowerApprox Set.univ = Set.univ := by
  ext x; simp

/-- Upper approximation distributes over binary unions. -/
@[simp, grind =]
lemma upperApprox_union (Y Z : Set X) :
    A.upperApprox (Y ∪ Z) = A.upperApprox Y ∪ A.upperApprox Z := by
  ext x
  simp only [mem_upperApprox_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy | hy, hxy⟩
    · exact Or.inl ⟨y, hy, hxy⟩
    · exact Or.inr ⟨y, hy, hxy⟩
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · exact ⟨y, Or.inl hy, hxy⟩
    · exact ⟨y, Or.inr hy, hxy⟩

/-- Lower approximation distributes over binary intersections. -/
@[simp, grind =]
lemma lowerApprox_inter (Y Z : Set X) :
    A.lowerApprox (Y ∩ Z) = A.lowerApprox Y ∩ A.lowerApprox Z := by
  ext x
  simp only [mem_lowerApprox_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hxy ↦ (h y hxy).1, fun y hxy ↦ (h y hxy).2⟩,
    fun ⟨h₁, h₂⟩ y hxy ↦ ⟨h₁ y hxy, h₂ y hxy⟩⟩

/-- Complement duality for `upperApprox`: $\overline{Y^{\mathrm{c}}}_\theta =
(\underline{Y}_\theta)^{\mathrm{c}}$. -/
@[simp, grind =]
lemma upperApprox_compl (Y : Set X) : A.upperApprox Yᶜ = (A.lowerApprox Y)ᶜ := by
  ext x
  simp only [mem_upperApprox_iff, Set.mem_compl_iff, mem_lowerApprox_iff, not_forall]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y, hxy, hy⟩, fun ⟨y, hxy, hy⟩ ↦ ⟨y, hy, hxy⟩⟩

/-- Complement duality for `lowerApprox`: $\underline{Y^{\mathrm{c}}}_\theta =
(\overline{Y}_\theta)^{\mathrm{c}}$. -/
@[simp, grind =]
lemma lowerApprox_compl (Y : Set X) : A.lowerApprox Yᶜ = (A.upperApprox Y)ᶜ := by
  ext x
  simp only [mem_lowerApprox_iff, Set.mem_compl_iff, mem_upperApprox_iff, not_exists, not_and]
  exact ⟨fun h y hy hxy ↦ h y hxy hy, fun h y hxy hy ↦ h y hy hxy⟩

/-- Galois adjunction between upper and lower approximations:
$\overline{Z}_\theta \subseteq Y \iff Z \subseteq \underline{Y}_\theta$. -/
lemma upperApprox_subset_iff_subset_lowerApprox (Z Y : Set X) :
    A.upperApprox Z ⊆ Y ↔ Z ⊆ A.lowerApprox Y := by
  refine ⟨fun h z hz y hzy ↦ h ⟨z, hz, A.symm hzy⟩, fun h x ⟨z, hz, hxz⟩ ↦ h hz x (A.symm hxz)⟩

/-- Idempotence of upper approximation: $\overline{\overline{Y}_\theta}_\theta =
\overline{Y}_\theta$. -/
@[simp, grind =]
lemma upperApprox_upperApprox (Y : Set X) : A.upperApprox (A.upperApprox Y) = A.upperApprox Y := by
  refine Set.Subset.antisymm (fun x ⟨y, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨z, hz, A.trans hxy hyz⟩) ?_
  exact A.subset_upperApprox _

/-- Idempotence of lower approximation: $\underline{\underline{Y}_\theta}_\theta =
\underline{Y}_\theta$. -/
@[simp, grind =]
lemma lowerApprox_lowerApprox (Y : Set X) : A.lowerApprox (A.lowerApprox Y) = A.lowerApprox Y := by
  refine Set.Subset.antisymm (A.lowerApprox_subset _) (fun x hx y hxy z hyz ↦ ?_)
  exact hx z (A.trans hxy hyz)

/-- Upper approximation of a lower approximation is unchanged:
$\overline{\underline{Y}_\theta}_\theta = \underline{Y}_\theta$. -/
@[simp, grind =]
lemma upperApprox_lowerApprox (Y : Set X) : A.upperApprox (A.lowerApprox Y) = A.lowerApprox Y := by
  refine Set.Subset.antisymm (fun x ⟨y, hy, hxy⟩ z hxz ↦ ?_) (A.subset_upperApprox _)
  exact hy z (A.trans (A.symm hxy) hxz)

/-- Lower approximation of an upper approximation is unchanged:
$\underline{\overline{Y}_\theta}_\theta = \overline{Y}_\theta$. -/
@[simp, grind =]
lemma lowerApprox_upperApprox (Y : Set X) : A.lowerApprox (A.upperApprox Y) = A.upperApprox Y := by
  refine Set.Subset.antisymm (A.lowerApprox_subset _) (fun x ⟨z, hz, hxz⟩ y hxy ↦ ?_)
  exact ⟨z, hz, A.trans (A.symm hxy) hxz⟩

/-- A set is `upperApprox`-fixed if and only if it is `lowerApprox`-fixed. -/
lemma upperApprox_eq_self_iff_lowerApprox_eq_self (Y : Set X) :
    A.upperApprox Y = Y ↔ A.lowerApprox Y = Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, A.lowerApprox_upperApprox]
  · rw [← h, A.upperApprox_lowerApprox]

/-- If `A.upperApprox Y = Y`, then `A.upperApprox Yᶜ = Yᶜ`. -/
lemma upperApprox_compl_of_upperApprox_eq_self {Y : Set X} (h : A.upperApprox Y = Y) :
    A.upperApprox Yᶜ = Yᶜ := by
  rw [A.upperApprox_compl, (A.upperApprox_eq_self_iff_lowerApprox_eq_self Y).mp h]

end ApproximationSpace

/-! ### Frame embeddings -/

/-- A **frame embedding** $k : X \to Y$ between relational frames $\langle X, R \rangle$ and
$\langle Y, S \rangle$ is an injective map that preserves and reflects the accessibility relation:
$x \mathrel{R} y \iff k(x) \mathrel{S} k(y)$ for all $x, y \in X$. -/
def IsFrameEmbedding {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop) (k : X → Y) : Prop :=
  Function.Injective k ∧ ∀ x y : X, R x y ↔ S (k x) (k y)

/-- Definitional unfolding of `IsFrameEmbedding`. -/
lemma isFrameEmbedding_iff {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop) (k : X → Y) :
    IsFrameEmbedding R S k ↔ Function.Injective k ∧ ∀ x y : X, R x y ↔ S (k x) (k y) := Iff.rfl

/-! ### Rough sets of an approximation space -/

/-- The carrier $2^X_\theta$ of **rough sets** of an approximation space `A`: pairs
$\langle \underline{Y}_\theta, \overline{Y}_\theta \rangle$ arising as the lower and upper
approximations of some subset $Y \subseteq X$. -/
structure RoughSet {X : Type*} (A : ApproximationSpace X) where
  /-- The lower approximation component $\underline{Y}_\theta$. -/
  lower : Set X
  /-- The upper approximation component $\overline{Y}_\theta$. -/
  upper : Set X
  /-- Realizability witness $Y \subseteq X$ with `lower = A.lowerApprox Y` and
  `upper = A.upperApprox Y`. -/
  exists_set : ∃ Y : Set X, lower = A.lowerApprox Y ∧ upper = A.upperApprox Y

namespace RoughSet

variable {X : Type*} {A : ApproximationSpace X}

/-- Two rough sets coincide when their lower and upper approximation components are equal. -/
@[ext]
theorem ext {p q : RoughSet A} (hl : p.lower = q.lower) (hu : p.upper = q.upper) : p = q := by
  cases p
  cases q
  subst hl
  subst hu
  rfl

/-- The rough set $\langle \underline{Y}_\theta, \overline{Y}_\theta \rangle$ determined by
$Y \subseteq X$. -/
def ofSet (A : ApproximationSpace X) (Y : Set X) : RoughSet A where
  lower := A.lowerApprox Y
  upper := A.upperApprox Y
  exists_set := ⟨Y, rfl, rfl⟩

/-- Lower component of `RoughSet.ofSet A Y`. -/
@[simp, grind =]
lemma lower_ofSet (Y : Set X) : (ofSet A Y).lower = A.lowerApprox Y := rfl

/-- Upper component of `RoughSet.ofSet A Y`. -/
@[simp, grind =]
lemma upper_ofSet (Y : Set X) : (ofSet A Y).upper = A.upperApprox Y := rfl

/-- Every rough set `p` equals `RoughSet.ofSet A Y` for its witnessing subset `Y`. -/
lemma eq_ofSet (p : RoughSet A) : ∃ Y : Set X, p = ofSet A Y := by
  obtain ⟨Y, hl, hu⟩ := p.exists_set
  exact ⟨Y, ext hl hu⟩

/-- Lower component of a rough set is contained in its upper component. -/
lemma lower_subset_upper (p : RoughSet A) : p.lower ⊆ p.upper := by
  obtain ⟨Y, hl, hu⟩ := p.exists_set
  rw [hl, hu]
  exact A.lowerApprox_subset_upperApprox Y

/-- Upper approximation of `p.lower` equals `p.lower`. -/
@[simp, grind =]
lemma upperApprox_lower (p : RoughSet A) : A.upperApprox p.lower = p.lower := by
  obtain ⟨Y, hl, _⟩ := p.exists_set
  rw [hl, A.upperApprox_lowerApprox]

/-- Lower approximation of `p.lower` equals `p.lower`. -/
@[simp, grind =]
lemma lowerApprox_lower (p : RoughSet A) : A.lowerApprox p.lower = p.lower := by
  obtain ⟨Y, hl, _⟩ := p.exists_set
  rw [hl, A.lowerApprox_lowerApprox]

/-- Upper approximation of `p.upper` equals `p.upper`. -/
@[simp, grind =]
lemma upperApprox_upper (p : RoughSet A) : A.upperApprox p.upper = p.upper := by
  obtain ⟨Y, _, hu⟩ := p.exists_set
  rw [hu, A.upperApprox_upperApprox]

/-- Lower approximation of `p.upper` equals `p.upper`. -/
@[simp, grind =]
lemma lowerApprox_upper (p : RoughSet A) : A.lowerApprox p.upper = p.upper := by
  obtain ⟨Y, _, hu⟩ := p.exists_set
  rw [hu, A.lowerApprox_upperApprox]

/-- Exact characterization of pairs `(L, U)` realized as
`⟨A.lowerApprox Y, A.upperApprox Y⟩` for some `Y : Set X`: both `L` and `U` are $\theta$-saturated,
`L ⊆ U`, and every $\theta$-equivalence class in `U \ L` contains at least two elements. -/
theorem exists_set_iff (A : ApproximationSpace X) (L U : Set X) :
    (∃ Y : Set X, L = A.lowerApprox Y ∧ U = A.upperApprox Y) ↔
      A.upperApprox L = L ∧ A.upperApprox U = U ∧ L ⊆ U ∧
        ∀ x ∈ U \ L, ∃ y : X, A.rel x y ∧ y ≠ x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, rfl, rfl⟩
    refine ⟨A.upperApprox_lowerApprox Y, A.upperApprox_upperApprox Y,
      A.lowerApprox_subset_upperApprox Y, fun x ⟨hxU, hxL⟩ ↦ ?_⟩
    obtain ⟨y₁, hy₁Y, hxy₁⟩ := hxU
    rw [ApproximationSpace.mem_lowerApprox_iff, not_forall] at hxL
    obtain ⟨y₂, hxy₂⟩ := hxL
    rw [Classical.not_imp] at hxy₂
    by_cases hy₁x : y₁ = x
    · subst hy₁x
      exact ⟨y₂, hxy₂.1, fun h ↦ hxy₂.2 (h ▸ hy₁Y)⟩
    · exact ⟨y₁, hxy₁, hy₁x⟩
  · rintro ⟨hL, hU, hLU, hsep⟩
    let s : Setoid X := ⟨A.rel, A.equiv⟩
    let Y : Set X := L ∪ {x : X | x ∈ U \ L ∧ x = (Quotient.mk s x).out}
    refine ⟨Y, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
    · intro x hxL y hxy
      apply Or.inl
      rw [← hL]
      exact ⟨x, hxL, A.symm hxy⟩
    · intro x hx
      by_contra hxL
      by_cases hxU : x ∈ U
      · let c : Quotient s := Quotient.mk s x
        have hc_rel : A.rel x c.out := Quotient.exact (Quotient.out_eq c).symm
        have hcU : c.out ∈ U := by
          rw [← hU]
          exact ⟨x, hxU, A.symm hc_rel⟩
        have hcL : c.out ∉ L := by
          intro hcL
          apply hxL
          rw [← hL]
          exact ⟨c.out, hcL, hc_rel⟩
        obtain ⟨y, hcy, hy_ne⟩ := hsep c.out ⟨hcU, hcL⟩
        have hxy : A.rel x y := A.trans hc_rel hcy
        have hyY : y ∈ Y := hx y hxy
        rcases hyY with hyL | ⟨_, hy_out⟩
        · apply hcL
          rw [← hL]
          exact ⟨y, hyL, hcy⟩
        · have hquot : Quotient.mk s y = c := Quotient.sound (A.symm hxy)
          rw [hquot] at hy_out
          exact hy_ne hy_out
      · have hxY : x ∈ Y := hx x (A.refl x)
        rcases hxY with hxL' | ⟨⟨hxU', _⟩, _⟩
        · exact hxL hxL'
        · exact hxU hxU'
    · intro x hxU
      by_cases hxL : x ∈ L
      · exact ⟨x, Or.inl hxL, A.refl x⟩
      · let c : Quotient s := Quotient.mk s x
        have hc_rel : A.rel x c.out := Quotient.exact (Quotient.out_eq c).symm
        have hcU : c.out ∈ U := by
          rw [← hU]
          exact ⟨x, hxU, A.symm hc_rel⟩
        have hcL : c.out ∉ L := by
          intro hcL
          apply hxL
          rw [← hL]
          exact ⟨c.out, hcL, hc_rel⟩
        have hcout_out : c.out = (Quotient.mk s c.out).out := by
          rw [Quotient.out_eq c]
        exact ⟨c.out, Or.inr ⟨⟨hcU, hcL⟩, hcout_out⟩, hc_rel⟩
    · intro x hx
      obtain ⟨y, hyY, hxy⟩ := hx
      rcases hyY with hyL | ⟨⟨hyU, _⟩, _⟩
      · apply hLU
        rw [← hL]
        exact ⟨y, hyL, hxy⟩
      · rw [← hU]
        exact ⟨y, hyU, hxy⟩

end RoughSet

end

end Papers.arxiv_2601_05843
