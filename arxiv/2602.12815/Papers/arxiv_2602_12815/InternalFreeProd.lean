module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "Subgroup measures and
   profinite rigidity in free groups", arXiv:2602.12815 (v2), https://arxiv.org/abs/2602.12815v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.FreeFactorSplitting
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import TauCeti.GroupTheory.CoprodI

/-!
# Internal Free-Product API for `arXiv:2602.12815v2`

Lightweight internal binary and indexed free-product predicates and `MulEquiv` API on Mathlib's
canonical `Monoid.Coprod` and `Monoid.CoprodI` carriers in `namespace Papers.arxiv_2602_12815`.
-/

public section

namespace Papers.arxiv_2602_12815

/-- Binary internal free-product decomposition `G = A * B` on canonical `Monoid.Coprod`. -/
@[expose]
def IsInternalFreeProd {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  Function.Bijective (Monoid.Coprod.lift A.subtype B.subtype)

@[simp]
theorem isInternalFreeProd_iff {G : Type*} [Group G] (A B : Subgroup G) :
    IsInternalFreeProd A B ↔ Function.Bijective (Monoid.Coprod.lift A.subtype B.subtype) :=
  Iff.rfl

/-- Canonical group isomorphism `A * B ≃* G` for a binary internal free product. -/
@[expose]
noncomputable def IsInternalFreeProd.mulEquiv {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) : Monoid.Coprod A B ≃* G :=
  MulEquiv.ofBijective (Monoid.Coprod.lift A.subtype B.subtype) h

@[simp]
theorem IsInternalFreeProd.mulEquiv_apply_inl {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) (a : A) : h.mulEquiv (Monoid.Coprod.inl a) = a :=
  Monoid.Coprod.lift_apply_inl A.subtype B.subtype a

@[simp]
theorem IsInternalFreeProd.mulEquiv_apply_inr {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) (b : B) : h.mulEquiv (Monoid.Coprod.inr b) = b :=
  Monoid.Coprod.lift_apply_inr A.subtype B.subtype b

@[simp]
theorem IsInternalFreeProd.mulEquiv_symm_apply_coe_left {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) (a : A) :
    h.mulEquiv.symm (a : G) = Monoid.Coprod.inl a :=
  h.mulEquiv.injective (by simp)

@[simp]
theorem IsInternalFreeProd.mulEquiv_symm_apply_coe_right {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) (b : B) :
    h.mulEquiv.symm (b : G) = Monoid.Coprod.inr b :=
  h.mulEquiv.injective (by simp)

theorem IsInternalFreeProd.sup_eq_top {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) : A ⊔ B = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, rfl⟩ := h.2 g
  have hmem : ∀ w : Monoid.Coprod A B, Monoid.Coprod.lift A.subtype B.subtype w ∈ A ⊔ B := by
    intro w
    induction w using Monoid.Coprod.induction_on with
    | inl a =>
      rw [Monoid.Coprod.lift_apply_inl]
      exact (le_sup_left : A ≤ A ⊔ B) a.2
    | inr b =>
      rw [Monoid.Coprod.lift_apply_inr]
      exact (le_sup_right : B ≤ A ⊔ B) b.2
    | mul x y hx hy =>
      rw [map_mul]
      exact Subgroup.mul_mem _ hx hy
  exact hmem w

theorem IsInternalFreeProd.comm {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsInternalFreeProd A B) : IsInternalFreeProd B A := by
  let sw : Monoid.Coprod B A ≃* Monoid.Coprod A B :=
    MonoidHom.toMulEquiv
      (Monoid.Coprod.lift Monoid.Coprod.inr Monoid.Coprod.inl)
      (Monoid.Coprod.lift Monoid.Coprod.inr Monoid.Coprod.inl)
      (Monoid.Coprod.hom_ext (by ext b; simp) (by ext a; simp))
      (Monoid.Coprod.hom_ext (by ext a; simp) (by ext b; simp))
  have hcomp : Monoid.Coprod.lift B.subtype A.subtype =
      (Monoid.Coprod.lift A.subtype B.subtype).comp sw.toMonoidHom :=
    Monoid.Coprod.hom_ext (by ext b; simp [sw]) (by ext a; simp [sw])
  rw [IsInternalFreeProd, hcomp]
  exact h.comp sw.bijective

/-- Indexed internal free-product decomposition `G = *_{i ∈ ι} A_i` on canonical
`Monoid.CoprodI`. -/
@[expose]
def IsInternalFreeProdI {ι G : Type*} [Group G] (A : ι → Subgroup G) : Prop :=
  Function.Bijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype)

@[simp]
theorem isInternalFreeProdI_iff {ι G : Type*} [Group G] (A : ι → Subgroup G) :
    IsInternalFreeProdI A ↔ Function.Bijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype) :=
  Iff.rfl

/-- Canonical group isomorphism `(*_i A_i) ≃* G` for an indexed internal free product. -/
@[expose]
noncomputable def IsInternalFreeProdI.mulEquiv {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternalFreeProdI A) : Monoid.CoprodI (fun i ↦ ↥(A i)) ≃* G :=
  MulEquiv.ofBijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype) h

@[simp]
theorem IsInternalFreeProdI.mulEquiv_apply_of {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternalFreeProdI A) {i : ι} (x : A i) :
    h.mulEquiv (Monoid.CoprodI.of (M := fun j ↦ ↥(A j)) (i := i) x) = x :=
  Monoid.CoprodI.lift_of (fun j ↦ (A j).subtype) x

@[simp]
theorem IsInternalFreeProdI.mulEquiv_symm_apply_coe {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternalFreeProdI A) {i : ι} (x : A i) :
    h.mulEquiv.symm (x : G) = Monoid.CoprodI.of (M := fun j ↦ ↥(A j)) (i := i) x :=
  h.mulEquiv.injective (by simp)

theorem IsInternalFreeProdI.iSup_eq_top {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternalFreeProdI A) : ⨆ i, A i = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, rfl⟩ := h.2 g
  have hmem : ∀ w : Monoid.CoprodI (fun i ↦ ↥(A i)),
      Monoid.CoprodI.lift (fun i ↦ (A i).subtype) w ∈ ⨆ i, A i := by
    intro w
    induction w using Monoid.CoprodI.induction_on with
    | one =>
      rw [map_one]
      exact Subgroup.one_mem _
    | of i x =>
      rw [Monoid.CoprodI.lift_of]
      exact le_iSup A i x.2
    | mul x y hx hy =>
      rw [map_mul]
      exact Subgroup.mul_mem _ hx hy
  exact hmem w

theorem IsInternalFreeProdI.of_mulEquiv {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (e : Monoid.CoprodI (fun i ↦ ↥(A i)) ≃* G)
    (he : ∀ (i : ι) (x : A i), e (Monoid.CoprodI.of x) = x) : IsInternalFreeProdI A := by
  have heq : Monoid.CoprodI.lift (fun i ↦ (A i).subtype) = e.toMonoidHom :=
    Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Monoid.CoprodI.lift_of]
      exact (he i x).symm
  rw [IsInternalFreeProdI, heq]
  exact e.bijective

theorem IsInternalFreeProdI.of_mulEquiv_congr {ι G : Type*} [Group G] {A : ι → Subgroup G}
    {M : ι → Type*} [∀ i, Group (M i)] (e : Monoid.CoprodI M ≃* G)
    (eM : ∀ i, M i ≃* A i) (he : ∀ (i : ι) (x : M i), e (Monoid.CoprodI.of x) = eM i x) :
    IsInternalFreeProdI A := by
  let toM : Monoid.CoprodI (fun i ↦ ↥(A i)) →* Monoid.CoprodI M :=
    Monoid.CoprodI.lift fun i ↦ (Monoid.CoprodI.of (M := M) (i := i)).comp (eM i).symm.toMonoidHom
  let fromM : Monoid.CoprodI M →* Monoid.CoprodI (fun i ↦ ↥(A i)) :=
    Monoid.CoprodI.lift fun i ↦
      (Monoid.CoprodI.of (M := fun j ↦ ↥(A j)) (i := i)).comp (eM i).toMonoidHom
  let mapE : Monoid.CoprodI (fun i ↦ ↥(A i)) ≃* Monoid.CoprodI M :=
    MonoidHom.toMulEquiv toM fromM
      (Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
        simp [toM, fromM])
      (Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
        simp [toM, fromM])
  refine IsInternalFreeProdI.of_mulEquiv (mapE.trans e) fun i x ↦ ?_
  change e (toM (Monoid.CoprodI.of x)) = x
  simp [toM, he]

theorem IsInternalFreeProdI.splitSingle {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternalFreeProdI A) (i₀ : ι) :
    IsInternalFreeProd (A i₀) (⨆ j : {j : ι // j ≠ i₀}, A j.1) :=
  Monoid.CoprodI.bijective_splitSingle h i₀

theorem IsInternalFreeProdI.map_mulEquiv {ι G G' : Type*} [Group G] [Group G']
    {A : ι → Subgroup G} (h : IsInternalFreeProdI A) (e : G ≃* G') :
    IsInternalFreeProdI (fun i ↦ (A i).map e.toMonoidHom) :=
  IsInternalFreeProdI.of_mulEquiv_congr (h.mulEquiv.trans e)
    (fun i ↦ e.subgroupMap (A i))
    fun i x ↦ by
      change e (h.mulEquiv (Monoid.CoprodI.of x)) = e x.1
      rw [h.mulEquiv_apply_of]

theorem isInternalFreeProdI_range_of {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)] :
    IsInternalFreeProdI (fun i ↦ (Monoid.CoprodI.of (M := H) (i := i)).range) :=
  IsInternalFreeProdI.of_mulEquiv_congr (MulEquiv.refl _)
    (fun i ↦ MulEquiv.ofBijective
      ((Monoid.CoprodI.of (M := H) (i := i)).rangeRestrict)
      ⟨fun _ _ hab ↦ Monoid.CoprodI.of_injective i (congrArg Subtype.val hab),
       MonoidHom.rangeRestrict_surjective _⟩)
    fun _ _ ↦ rfl

theorem IsInternalFreeProdI.subgroupOf_iSup {ι κ G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternalFreeProdI A) {f : κ → ι} (hf : Function.Injective f) :
    IsInternalFreeProdI (fun k : κ ↦ (A (f k)).subgroupOf (⨆ k' : κ, A (f k'))) :=
  Monoid.CoprodI.bijective_subgroupOf_iSup h hf

/-- Functorial homomorphism on `Monoid.CoprodI` induced by a family of monoid homomorphisms. -/
def coprodIMap {ι : Type*} {M N : ι → Type*} [∀ i, Group (M i)] [∀ i, Group (N i)]
    (f : ∀ i, M i →* N i) : Monoid.CoprodI M →* Monoid.CoprodI N :=
  Monoid.CoprodI.lift fun i ↦ (Monoid.CoprodI.of (M := N) (i := i)).comp (f i)

@[simp]
theorem coprodIMap_of {ι : Type*} {M N : ι → Type*} [∀ i, Group (M i)] [∀ i, Group (N i)]
    (f : ∀ i, M i →* N i) {i : ι} (x : M i) :
    coprodIMap f (Monoid.CoprodI.of x) = Monoid.CoprodI.of (f i x) :=
  Monoid.CoprodI.lift_of _ x

/-- Componentwise injective homomorphisms induce an injective homomorphism on `Monoid.CoprodI`. -/
theorem coprodIMap_injective {ι : Type*} {M N : ι → Type*} [∀ i, Group (M i)] [∀ i, Group (N i)]
    {f : ∀ i, M i →* N i} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (coprodIMap f) := by
  classical
  have hchain : ∀ l : List (Σ i, M i),
      l.IsChain (fun a b ↦ a.1 ≠ b.1) →
      (l.map fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, N i)).IsChain (fun a b ↦ a.1 ≠ b.1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      cases l with
      | nil => intro _; simp
      | cons b t =>
        intro hch
        simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
        exact ⟨hch.1, ih hch.2⟩
  let mapW : Monoid.CoprodI.Word M → Monoid.CoprodI.Word N := fun w ↦
    { toList := w.toList.map fun p ↦ ⟨p.1, f p.1 p.2⟩
      ne_one := fun p hp h1 ↦ by
        rcases List.mem_map.mp hp with ⟨⟨j, y⟩, hy, hEq⟩
        cases hEq
        exact w.ne_one ⟨j, y⟩ hy (hf j (h1.trans (map_one (f j)).symm))
      chain_ne := hchain w.toList w.chain_ne }
  have hprod : ∀ w : Monoid.CoprodI.Word M, coprodIMap f w.prod = (mapW w).prod := fun w ↦ by
    rcases w with ⟨l, hne, hch⟩
    change coprodIMap f (l.map fun p ↦ Monoid.CoprodI.of p.2).prod =
      ((l.map fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, N i)).map fun p ↦ Monoid.CoprodI.of p.2).prod
    rw [map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun p _ ↦ coprodIMap_of f p.2)
  have hmap_inj : Function.Injective (fun p : Σ i, M i ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, N i)) := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp h
    exact congrArg (Sigma.mk i₁) (hf i₁ (eq_of_heq hx))
  intro x y hxy
  obtain ⟨w₁, rfl⟩ := Monoid.CoprodI.Word.equiv.symm.surjective x
  obtain ⟨w₂, rfl⟩ := Monoid.CoprodI.Word.equiv.symm.surjective y
  change coprodIMap f w₁.prod = coprodIMap f w₂.prod at hxy
  rw [hprod, hprod] at hxy
  have hw : mapW w₁ = mapW w₂ := Monoid.CoprodI.Word.equiv.symm.injective hxy
  have hlist : w₁.toList.map (fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, N i)) =
      w₂.toList.map (fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, N i)) :=
    congrArg Monoid.CoprodI.Word.toList hw
  have hl : w₁.toList = w₂.toList := List.map_injective_iff.mpr hmap_inj hlist
  have hweq : w₁ = w₂ := by
    cases w₁; cases w₂; cases hl; rfl
  rw [hweq]

end Papers.arxiv_2602_12815

end
