module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Subgroup.Center
public import Papers.arxiv_2609_00499.OrderedSchreierSims

/-!
# Polynomially Bounded Colour-Class Graphs (`sec:col_graph_aut`, §5.1–5.2)

Formalizes the coloured-graph signature `{E, ⪯, Φ}`, total-preorder colour classes and their `FP`
colour-rank formula, local and global permutation-group products, `oPBCG_k` (`def:pbcg`), Babai's
colour-pair subgroup tower (`eqn:subgroup_tower_for_colored_graphs`), its polynomial index bound
(`lem_pbcg_poly_index`), the `FPC` parameter-reindexing reduction (`rem_pcbgkk`), and the
centraliser / abelian-automorphism corollary (`corol_opbcg_abelian`) from Section 5.1–5.2
(`ColouredAut.tex:28-165`, `appendix.tex:272-282`) of Anatole Dahan, *Subgroup Accessibility in
Group Order Logic* (`arXiv:2609.00499`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u

/-! ### `oPBCG_k` Signature and Total-Preorder Colour Classes (`ColouredAut.tex:32-45, 98-101`) -/

/-- Relation symbols `{E, ⪯, Φ}` of the `oPBCG_k` signature (`def:pbcg`, `ColouredAut.tex:100`). -/
inductive PBCGRel (k : ℕ) : List VarSort → Type
  /-- Binary graph relation `E` of sort `[.elem, .elem]`. -/
  | edge : PBCGRel k [.elem, .elem]
  /-- Total preorder `⪯` of sort `[.elem, .elem]` defining the ordered vertex colouring. -/
  | preord : PBCGRel k [.elem, .elem]
  /-- Ordered local-group generator relation `Φ` of sort `numb^(k + 1) · elem^2`. -/
  | phi : PBCGRel k (List.replicate (k + 1) .numb ++ [.elem, .elem])

/-- Typed relational signature `{E, ⪯, Φ}` of `oPBCG_k` (`ColouredAut.tex:100`). -/
abbrev pbcgSig (k : ℕ) : TypedRelSig.{0} where
  Rel := PBCGRel k

/-- Edge relation `E^A(x, y)` on a `pbcgSig k`-structure `A`. -/
@[expose]
def pbcgEdge (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A] (x y : A) : Prop :=
  TypedStructure.interp (sig := pbcgSig k) (PBCGRel.edge (k := k))
    (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple))

/-- Total-preorder relation `x ⪯^A y` on a `pbcgSig k`-structure `A`. -/
@[expose]
def pbcgPreord (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A] (x y : A) : Prop :=
  TypedStructure.interp (sig := pbcgSig k) (PBCGRel.preord (k := k))
    (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple))

/-- Local generator relation `Φ^A(μ, ν, x, y)` on a `pbcgSig k`-structure `A`. -/
@[expose]
def pbcgPhi (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (μ : SortVal A .numb) (ν : Tuple A (List.replicate k .numb)) (x y : A) : Prop :=
  TypedStructure.interp (sig := pbcgSig k) (PBCGRel.phi (k := k))
    (appendTuple (consTuple μ ν) (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple)))

lemma pbcgPhi_iff (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (μ : SortVal A .numb) (ν : Tuple A (List.replicate k .numb)) (x y : A) :
    pbcgPhi k A μ ν x y ↔
      TypedStructure.interp (sig := pbcgSig k) (PBCGRel.phi (k := k))
        (appendTuple (consTuple μ ν)
          (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple))) := Iff.rfl

/-- Predicate asserting that a binary relation `R` on `A` is a total preorder
(`ColouredAut.tex:8, 32`). -/
structure IsTotalPreorder {A : Type u} (R : A → A → Prop) : Prop where
  /-- Reflexivity `x ⪯ x`. -/
  refl : ∀ x, R x x
  /-- Transitivity `x ⪯ y → y ⪯ z → x ⪯ z`. -/
  trans : ∀ {x y z}, R x y → R y z → R x z
  /-- Totality `x ⪯ y ∨ y ⪯ x`. -/
  total : ∀ x y, R x y ∨ R y x

private noncomputable def preordDownset {A : Type u} [Fintype A] (R : A → A → Prop) (x : A) :
    Finset A := by
  classical
  exact Finset.univ.filter fun z ↦ R z x

private lemma preordDownset_subset_iff {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) (x y : A) :
    preordDownset R x ⊆ preordDownset R y ↔ R x y := by
  classical
  simp only [preordDownset, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h (hR.refl x), fun hxy z hzx ↦ hR.trans hzx hxy⟩

/-- Number of distinct equivalence classes (colours) of a binary relation `R` on finite `A`
(`m` in `ColouredAut.tex:32`). -/
noncomputable def numColours {A : Type u} [Fintype A] (R : A → A → Prop) : ℕ := by
  classical
  exact (Finset.univ.image (preordDownset R)).card

/-- Zero-indexed colour rank `c(x) ∈ {0, ..., m - 1}` of `x ∈ A` with respect to `R`
(`ColouredAut.tex:32`). -/
noncomputable def colourRank {A : Type u} [Fintype A] (R : A → A → Prop) (x : A) : ℕ := by
  classical
  exact ((Finset.univ.filter fun y ↦ R y x ∧ ¬ R x y).image (preordDownset R)).card

/-- The `i`-th colour class `c⁻¹(i) ⊆ A` of a `pbcgSig k`-structure `A` (`ColouredAut.tex:32`). -/
@[expose] def colourClass (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (i : ℕ) : Set A :=
  {x : A | colourRank (pbcgPreord k A) x = i}

lemma numColours_le_card {A : Type u} [Fintype A] (R : A → A → Prop) :
    numColours R ≤ Fintype.card A := by
  classical
  simpa [numColours] using Finset.card_image_le (f := preordDownset R) (s := Finset.univ)

lemma numColours_pos_iff {A : Type u} [Fintype A] (R : A → A → Prop) :
    0 < numColours R ↔ Nonempty A := by
  classical
  simp [numColours, Finset.card_pos, Finset.univ_nonempty_iff]

lemma colourRank_lt_numColours {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) (x : A) :
    colourRank R x < numColours R := by
  classical
  dsimp only [colourRank, numColours]
  refine Finset.card_lt_card ⟨Finset.image_subset_image (Finset.filter_subset _ _), fun hsub ↦ ?_⟩
  have hmem : preordDownset R x ∈ Finset.univ.image (preordDownset R) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hsub hmem)
  have hyx := (Finset.mem_filter.mp hy).2
  have hxy : R x y := (preordDownset_subset_iff hR x y).mp (heq ▸ Finset.Subset.rfl)
  exact hyx.2 hxy

lemma colourRank_le_iff {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) (x y : A) :
    colourRank R x ≤ colourRank R y ↔ R x y := by
  classical
  constructor
  · intro hle
    rcases hR.total x y with hxy | hyx
    · exact hxy
    · by_cases hxy' : R x y
      · exact hxy'
      · exfalso
        have hssub : (Finset.univ.filter fun z ↦ R z y ∧ ¬ R y z).image (preordDownset R) ⊂
            (Finset.univ.filter fun z ↦ R z x ∧ ¬ R x z).image (preordDownset R) := by
          refine ⟨Finset.image_subset_image fun z hz ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact ⟨hR.trans hz.1 hyx, fun hxz ↦ hz.2 (hR.trans hyx hxz)⟩
          · have hmem : preordDownset R y ∈
                (Finset.univ.filter fun z ↦ R z x ∧ ¬ R x z).image (preordDownset R) :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx, hxy'⟩)
            obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (hsub hmem)
            have hwy := (Finset.mem_filter.mp hw).2
            have hyw : R y w := (preordDownset_subset_iff hR y w).mp (heq ▸ Finset.Subset.rfl)
            exact hwy.2 hyw
        exact Nat.not_lt_of_ge hle (Finset.card_lt_card hssub)
  · intro hxy
    dsimp only [colourRank]
    refine Finset.card_le_card (Finset.image_subset_image fun z hz ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hR.trans hz.1 hxy, fun hyz ↦ hz.2 (hR.trans hxy hyz)⟩

lemma colourRank_lt_iff {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) (x y : A) :
    colourRank R x < colourRank R y ↔ R x y ∧ ¬ R y x := by
  rw [← not_le, colourRank_le_iff hR]
  exact ⟨fun hnyx ↦ ⟨(hR.total x y).resolve_right hnyx, hnyx⟩, fun h ↦ h.2⟩

lemma colourRank_eq_iff {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) (x y : A) :
    colourRank R x = colourRank R y ↔ R x y ∧ R y x := by
  rw [Nat.eq_iff_le_and_ge, colourRank_le_iff hR, colourRank_le_iff hR]

lemma exists_colourRank_eq {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) {i : ℕ} (hi : i < numColours R) :
    ∃ x : A, colourRank R x = i := by
  classical
  by_contra hno
  push Not at hno
  let S_lt := (Finset.univ.image (colourRank R)).filter (· < i)
  let S_gt := (Finset.univ.image (colourRank R)).filter (i < ·)
  have hunion : Finset.univ.image (colourRank R) = S_lt ∪ S_gt := by
    ext a; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ (lt_or_gt_of_ne (hx ▸ hno x)).imp (fun h ↦ ⟨⟨x, hx⟩, h⟩)
      (fun h ↦ ⟨⟨x, hx⟩, h⟩), fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
  have hbij : (Finset.univ.image (colourRank R)).card = numColours R := by
    dsimp only [numColours]
    refine Finset.card_bij (fun c hc ↦ preordDownset R (Finset.mem_image.mp hc).choose)
      (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
      (fun D hD ↦ ?_)
    · have hx₁ := (Finset.mem_image.mp hc₁).choose_spec
      have hx₂ := (Finset.mem_image.mp hc₂).choose_spec
      rw [← hx₁.2, ← hx₂.2, colourRank_eq_iff hR]
      exact ⟨(preordDownset_subset_iff hR _ _).mp (heq ▸ Finset.Subset.rfl),
        (preordDownset_subset_iff hR _ _).mp (heq.symm ▸ Finset.Subset.rfl)⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
      refine ⟨colourRank R x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      have hx := (Finset.mem_image.mp
        (Finset.mem_image_of_mem (colourRank R) (Finset.mem_univ x))).choose_spec
      obtain ⟨h1, h2⟩ := (colourRank_eq_iff hR _ x).mp hx.2
      exact Finset.Subset.antisymm ((preordDownset_subset_iff hR _ _).mpr h1)
        ((preordDownset_subset_iff hR _ _).mpr h2)
  have hgt_nonempty : S_gt.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.union_empty] at hunion
    have hle : S_lt.card ≤ (Finset.range i).card :=
      Finset.card_le_card fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    rw [Finset.card_range, ← hunion, hbij] at hle; omega
  let c_min := S_gt.min' hgt_nonempty
  obtain ⟨hc_mem, hi_lt⟩ := Finset.mem_filter.mp (Finset.min'_mem S_gt hgt_nonempty)
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hc_mem
  have hlt_i : colourRank R x₀ ≤ i := by
    dsimp only [colourRank]
    have hle : ((Finset.univ.filter fun y ↦ R y x₀ ∧ ¬ R x₀ y).image (preordDownset R)).card ≤
        S_lt.card := by
      refine Finset.card_le_card_of_injOn
        (fun D ↦ if h : ∃ y, D = preordDownset R y then colourRank R h.choose else 0)
        (fun D hD ↦ ?_)
        (fun D₁ hD₁ D₂ hD₂ heq ↦ ?_)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hD
        have hex : ∃ y', preordDownset R y = preordDownset R y' := ⟨y, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hy_eq : colourRank R hex.choose = colourRank R y := by
          have hspec : preordDownset R y = preordDownset R hex.choose := hex.choose_spec
          rw [colourRank_eq_iff hR]
          exact ⟨(preordDownset_subset_iff hR _ _).mp
              (Finset.subset_iff.mpr fun z hz ↦ Eq.mp (congrArg (z ∈ ·) hspec.symm) hz),
            (preordDownset_subset_iff hR _ _).mp
              (Finset.subset_iff.mpr fun z hz ↦ Eq.mp (congrArg (z ∈ ·) hspec) hz)⟩
        rw [hy_eq]
        have hlt_c : colourRank R y < c_min := by
          dsimp only [c_min]
          rw [← hx₀, colourRank_lt_iff hR]; exact (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
        by_contra hge_i
        have hgt_i : i < colourRank R y := lt_of_le_of_ne (Nat.le_of_not_lt hge_i) (hno y).symm
        exact Nat.not_le_of_lt hlt_c (Finset.min'_le S_gt _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ y), hgt_i⟩))
      · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hD₁
        obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hD₂
        have hex₁ : ∃ y', preordDownset R y₁ = preordDownset R y' := ⟨y₁, rfl⟩
        have hex₂ : ∃ y', preordDownset R y₂ = preordDownset R y' := ⟨y₂, rfl⟩
        simp only [hex₁, hex₂, ↓reduceDIte] at heq
        obtain ⟨h1, h2⟩ := (colourRank_eq_iff hR _ _).mp heq
        rw [hex₁.choose_spec, hex₂.choose_spec]
        exact Finset.Subset.antisymm ((preordDownset_subset_iff hR _ _).mpr h1)
          ((preordDownset_subset_iff hR _ _).mpr h2)
    calc ((Finset.univ.filter fun y ↦ R y x₀ ∧ ¬ R x₀ y).image (preordDownset R)).card
        ≤ S_lt.card := hle
      _ ≤ (Finset.range i).card :=
          Finset.card_le_card fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      _ = i := Finset.card_range i
  omega

lemma colourRank_step_succ {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) {y x : A} :
    ((R y x ∧ ¬ R x y) ∧ ¬ ∃ z : A, (R y z ∧ ¬ R z y) ∧ (R z x ∧ ¬ R x z)) ↔
      colourRank R y + 1 = colourRank R x := by
  simp only [← colourRank_lt_iff hR]
  refine ⟨fun ⟨hlt, hno⟩ ↦ ?_, fun hsucc ↦ ⟨by omega, fun ⟨_, h1, h2⟩ ↦ by omega⟩⟩
  by_contra hne
  have hmid : colourRank R y + 1 < colourRank R x := by omega
  obtain ⟨z, hz⟩ := exists_colourRank_eq hR (lt_trans hmid (colourRank_lt_numColours hR x))
  exact hno ⟨z, by omega, by omega⟩

lemma colourRank_zero_iff_min {A : Type u} [Fintype A] {R : A → A → Prop}
    (hR : IsTotalPreorder R) (x : A) :
    colourRank R x = 0 ↔ ∀ y : A, R x y := by
  refine ⟨fun h0 y ↦ by rw [← colourRank_le_iff hR, h0]; exact Nat.zero_le _, fun hall ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hz⟩ := exists_colourRank_eq hR
    (lt_of_le_of_lt (Nat.zero_le 0) (lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
      (Nat.le_of_lt (colourRank_lt_numColours hR x))))
  have hle := (colourRank_le_iff hR x z).mpr (hall z)
  omega

/-! ### `FP` Colour-Rank Formula (`colourRankFormula`) -/

section ColourFormulas

private def preordAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i₁ i₂ : Fin Γ.length) (h₁ : Γ[i₁] = .elem) (h₂ : Γ[i₂] = .elem) :
    FPOrdFormula (pbcgSig k) Δ Γ :=
  .rel ((PBCGRel.preord (k := k)) : (pbcgSig k).Rel [.elem, .elem]) fun ⟨j, _⟩ ↦
    match j with
    | 0 => varAt i₁ h₁
    | 1 => varAt i₂ h₂

private lemma preordAt_isFO {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i₁ i₂ : Fin Γ.length) (h₁ : Γ[i₁] = .elem) (h₂ : Γ[i₂] = .elem) :
    IsFO (preordAt (k := k) (Δ := Δ) i₁ i₂ h₁ h₂) :=
  rel_isFO _ fun ⟨j,
    _⟩ ↦ by match j with | 0 => exact varAt_isFrag _ _ | 1 => exact varAt_isFrag _ _

private lemma eval_preordAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (i₁ i₂ : Fin Γ.length) (h₁ : Γ[i₁] = .elem) (h₂ : Γ[i₂] = .elem)
    (v : Tuple A Γ) (x₁ x₂ : A) (hx₁ : HEq (v i₁) x₁) (hx₂ : HEq (v i₂) x₂) :
    evalFormula A I (preordAt (k := k) i₁ i₂ h₁ h₂) v ↔ pbcgPreord k A x₁ x₂ := by
  rw [preordAt, evalFormula_rel, pbcgPreord]
  apply iff_of_eq; congr 1
  ext ⟨j, _⟩
  match j with
  | 0 => exact evalTerm_varAt_heq (sig := pbcgSig k) A I i₁ h₁ v hx₁
  | 1 => exact evalTerm_varAt_heq (sig := pbcgSig k) A I i₂ h₂ v hx₂

private def strictPreordAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i₁ i₂ : Fin Γ.length) (h₁ : Γ[i₁] = .elem) (h₂ : Γ[i₂] = .elem) :
    FPOrdFormula (pbcgSig k) Δ Γ :=
  .and (preordAt i₁ i₂ h₁ h₂) (.not (preordAt i₂ i₁ h₂ h₁))

private lemma strictPreordAt_isFO {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i₁ i₂ : Fin Γ.length) (h₁ : Γ[i₁] = .elem) (h₂ : Γ[i₂] = .elem) :
    IsFO (strictPreordAt (k := k) (Δ := Δ) i₁ i₂ h₁ h₂) :=
  and_isFO (preordAt_isFO i₁ i₂ h₁ h₂) (not_isFO (preordAt_isFO i₂ i₁ h₂ h₁))

private lemma eval_strictPreordAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (i₁ i₂ : Fin Γ.length) (h₁ : Γ[i₁] = .elem) (h₂ : Γ[i₂] = .elem)
    (v : Tuple A Γ) (x₁ x₂ : A) (hx₁ : HEq (v i₁) x₁) (hx₂ : HEq (v i₂) x₂) :
    evalFormula A I (strictPreordAt (k := k) i₁ i₂ h₁ h₂) v ↔
      pbcgPreord k A x₁ x₂ ∧ ¬ pbcgPreord k A x₂ x₁ := by
  rw [strictPreordAt, evalFormula_and, evalFormula_not,
    eval_preordAt (k := k) I i₁ i₂ h₁ h₂ v x₁ x₂ hx₁ hx₂,
    eval_preordAt (k := k) I i₂ i₁ h₂ h₁ v x₂ x₁ hx₂ hx₁]

private def colourRankBaseF (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ([.numb, .elem] :: Δ) ([.numb, .elem] ++ [.numb, .elem]) :=
  .and (atNumbIdx zeroNumb ⟨0, by decide⟩ rfl)
    (.all .elem (preordAt ⟨2, by decide⟩ ⟨0, by decide⟩ rfl rfl))

private def colourRankSuccF (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ([.numb, .elem] :: Δ) [.elem, .numb, .numb, .elem, .numb, .elem] :=
  .and (ltNumb (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩))
    (.not (.ex .numb (.and
      (ltNumb (.var ⟨2, by decide⟩) (.var ⟨0, by decide⟩))
      (ltNumb (.var ⟨0, by decide⟩) (.var ⟨3, by decide⟩)))))

private def colourRankImmF (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ([.numb, .elem] :: Δ) [.elem, .numb, .numb, .elem, .numb, .elem] :=
  .and (strictPreordAt ⟨0, by decide⟩ ⟨3, by decide⟩ rfl rfl)
    (.not (.ex .elem (.and
      (strictPreordAt ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl)
      (strictPreordAt ⟨0, by decide⟩ ⟨4, by decide⟩ rfl rfl))))

private def colourRankPvF (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ([.numb, .elem] :: Δ) [.elem, .numb, .numb, .elem, .numb, .elem] :=
  .predVar ⟨0, by simp⟩ fun ⟨j, _⟩ ↦
    match j with
    | 0 => .var ⟨1, by decide⟩
    | 1 => .var ⟨0, by decide⟩

private def colourRankStepRecF (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ([.numb, .elem] :: Δ) ([.numb, .elem] ++ [.numb, .elem]) :=
  .ex .numb (.ex .elem (conjList [
    colourRankPvF k,
    colourRankSuccF k,
    colourRankImmF k
  ]))

/-- `FP` formula `colourRankFormula(μ, x)` over `[.numb, .elem]` asserting that `(numbFin μ).val`
equals `colourRank (pbcgPreord k A) x` (`ColouredAut.tex:32`). -/
def colourRankFormula (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) Δ [.numb, .elem] :=
  .ifp [.numb, .elem] (.or (colourRankBaseF k) (colourRankStepRecF k)) (fun i ↦ .var i)

lemma colourRankFormula_isFP (k : ℕ) {Δ : List (List VarSort)} :
    IsFP (colourRankFormula k (Δ := Δ)) :=
  ifp_isFP (or_isFP
    (and_isFO (mapVarFormula_isFO _ _ zeroNumb_isFO)
      (all_isFO (preordAt_isFO _ _ rfl rfl))).toIsFP
    (ex_isFO (ex_isFO (conjList_isFO fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact predVar_isFO _ fun ⟨j, _⟩ ↦ by
          match j with | 0 => exact var_isFrag _ | 1 => exact var_isFrag _
      · exact and_isFO (ltNumb_isFO (var_isFrag _) (var_isFrag _))
          (not_isFO (ex_isFO (and_isFO (ltNumb_isFO (var_isFrag _) (var_isFrag _))
            (ltNumb_isFO (var_isFrag _) (var_isFrag _)))))
      · exact and_isFO (strictPreordAt_isFO _ _ rfl rfl)
          (not_isFO (ex_isFO (and_isFO (strictPreordAt_isFO _ _ rfl rfl)
            (strictPreordAt_isFO _ _ rfl rfl))))))).toIsFP)
    (fun _ ↦ var_isFrag _)

lemma colourRankFormula_isFPC (k : ℕ) {Δ : List (List VarSort)} :
    IsFPC (colourRankFormula k (Δ := Δ)) :=
  (colourRankFormula_isFP k).toIsFPC

theorem evalFormula_colourRankFormula {k : ℕ} (A : Type u) [Fintype A]
    [TypedStructure (pbcgSig k) A] {Δ : List (List VarSort)} (I : PredAssign A Δ)
    (hR : IsTotalPreorder (pbcgPreord k A)) (μ : SortVal A .numb) (x : A) :
    evalFormula A I (colourRankFormula k)
        (consTuple μ (consTuple (s := .elem) x nilTuple)) ↔
      (numbFin μ).val = colourRank (pbcgPreord k A) x := by
  let W : List VarSort := [.numb, .elem]
  let v₀ := consTuple μ (consTuple (s := .elem) x nilTuple)
  rw [colourRankFormula, evalFormula_ifp]
  have hts : (fun i ↦ evalTerm A I (.var i) v₀) = v₀ :=
    funext fun i ↦ evalTerm_var (sig := pbcgSig k) A I i v₀
  rw [hts]
  let stepOp : (Tuple A W → Prop) → Tuple A W → Prop := fun X a ↦
    evalFormula A (PredAssign.cons X I) (.or (colourRankBaseF k) (colourRankStepRecF k))
      (appendTuple a v₀)
  have hiter : ∀ (t : ℕ) (μ' : SortVal A .numb) (x' : A),
      ifpIter stepOp t (consTuple μ' (consTuple (s := .elem) x' nilTuple)) ↔
        (numbFin μ').val < t ∧ (numbFin μ').val = colourRank (pbcgPreord k A) x' := by
    intro t
    induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro μ' x'
      let a' := consTuple μ' (consTuple (s := .elem) x' nilTuple)
      have ha0 : HEq (appendTuple a' v₀ ⟨0, by decide⟩) μ' :=
        appendTuple_get_left_heq a' v₀ (j := ⟨0, by decide⟩) rfl
      have ha1 : HEq (appendTuple a' v₀ ⟨1, by decide⟩) x' :=
        appendTuple_get_left_heq a' v₀ (j := ⟨1, by decide⟩) rfl
      let X_t := ifpIter stepOp t
      rw [ifpIter_succ stepOp t a', ih μ' x']
      dsimp only [stepOp]
      rw [evalFormula_or]
      have hm0 : (numbFin (appendTuple a' v₀ ⟨0, by decide⟩)).val = (numbFin μ').val :=
        congrArg (fun z ↦ (numbFin z).val) (eq_of_heq ha0)
      have hbase : evalFormula A (PredAssign.cons X_t I) (colourRankBaseF k)
          (appendTuple a' v₀) ↔
          (numbFin μ').val = 0 ∧ (numbFin μ').val = colourRank (pbcgPreord k A) x' := by
        rw [colourRankBaseF, evalFormula_and]
        refine Iff.trans (and_congr ?_ ?_)
          ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.trans h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm.trans h1⟩⟩
        · rw [evalFormula_atNumbIdx, evalFormula_zeroNumb]
          exact iff_of_eq (congrArg (· = 0) hm0)
        · rw [evalFormula_all]
          refine Iff.trans (forall_congr' fun (y : A) ↦ ?_) (colourRank_zero_iff_min hR x').symm
          exact eval_preordAt (k := k) (PredAssign.cons X_t I) ⟨2, by decide⟩ ⟨0, by decide⟩
            rfl rfl (consTuple (s := .elem) y (appendTuple a' v₀)) x' y ha1 HEq.rfl
      have hrec : evalFormula A (PredAssign.cons X_t I) (colourRankStepRecF k)
          (appendTuple a' v₀) ↔
          ∃ (μ_p : SortVal A .numb) (y : A),
            ((numbFin μ_p).val < t ∧ (numbFin μ_p).val = colourRank (pbcgPreord k A) y) ∧
            (numbFin μ_p).val + 1 = (numbFin μ').val ∧
            colourRank (pbcgPreord k A) y + 1 = colourRank (pbcgPreord k A) x' := by
        rw [colourRankStepRecF, evalFormula_ex]; refine exists_congr fun μ_p ↦ ?_
        rw [evalFormula_ex]; refine exists_congr fun (y : A) ↦ ?_
        let u : Tuple A [.elem, .numb, .numb, .elem, .numb, .elem] :=
          consTuple (s := .elem) y (consTuple μ_p (appendTuple a' v₀))
        simp only [evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        have hpv_iff : evalFormula A (PredAssign.cons X_t I) (colourRankPvF k) u ↔
            ifpIter stepOp t (consTuple μ_p (consTuple (s := .elem) y nilTuple)) := by
          rw [colourRankPvF, evalFormula_predVar]
          refine iff_of_eq (congrArg X_t (funext fun ⟨j, hj⟩ ↦ ?_))
          match j with
          | 0 => rfl
          | 1 => rfl
        have hsucc : evalFormula A (PredAssign.cons X_t I) (colourRankSuccF k) u ↔
            (numbFin μ_p).val + 1 = (numbFin μ').val := by
          rw [colourRankSuccF, evalFormula_and, evalFormula_ltNumb, evalFormula_not, evalFormula_ex]
          trans ((numbFin μ_p).val < (numbFin μ').val ∧
            ¬ ∃ ρ : SortVal A .numb,
              (numbFin μ_p).val < (numbFin ρ).val ∧ (numbFin ρ).val < (numbFin μ').val)
          · refine and_congr ?_ (not_congr (exists_congr fun ρ ↦ ?_))
            · exact iff_of_eq (congrArg ((numbFin μ_p).val < ·) hm0)
            · rw [evalFormula_and, evalFormula_ltNumb, evalFormula_ltNumb]
              exact and_congr Iff.rfl (iff_of_eq (congrArg ((numbFin ρ).val < ·) hm0))
          · constructor
            · rintro ⟨hlt, hno⟩
              by_contra hne
              have hlt2 : (numbFin μ_p).val + 1 < (numbFin μ').val := by omega
              have hbound := (numbFin μ').isLt
              exact hno ⟨mkNumb ⟨(numbFin μ_p).val + 1, by omega⟩, by simp, by simp [hlt2]⟩
            · intro heq; exact ⟨by omega, fun ⟨ρ, h1, h2⟩ ↦ by omega⟩
        have himm : evalFormula A (PredAssign.cons X_t I) (colourRankImmF k) u ↔
            colourRank (pbcgPreord k A) y + 1 = colourRank (pbcgPreord k A) x' := by
          have hu3 : HEq (u ⟨3, by decide⟩) x' := ha1
          rw [colourRankImmF, evalFormula_and]
          refine Iff.trans (and_congr ?_ ?_) (colourRank_step_succ hR)
          · exact eval_strictPreordAt (k := k)
              (Γ := [.elem, .numb, .numb, .elem, .numb, .elem])
              (PredAssign.cons X_t I) ⟨0, by decide⟩ ⟨3, by decide⟩ rfl rfl u y x' HEq.rfl hu3
          · rw [evalFormula_not, evalFormula_ex]
            refine not_congr (exists_congr fun (z : A) ↦ ?_)
            let uz : Tuple A [.elem, .elem, .numb, .numb, .elem, .numb, .elem] :=
              consTuple (s := .elem) z u
            have huz4 : HEq (uz ⟨4, by decide⟩) x' := ha1
            rw [evalFormula_and]
            exact and_congr
              (eval_strictPreordAt (k := k)
                (Γ := [.elem, .elem, .numb, .numb, .elem, .numb, .elem])
                (PredAssign.cons X_t I) ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl uz y z
                HEq.rfl HEq.rfl)
              (eval_strictPreordAt (k := k)
                (Γ := [.elem, .elem, .numb, .numb, .elem, .numb, .elem])
                (PredAssign.cons X_t I) ⟨0, by decide⟩ ⟨4, by decide⟩ rfl rfl uz z x'
                HEq.rfl huz4)
        exact and_congr hpv_iff (and_congr hsucc himm) |>.trans
          (and_congr (ih μ_p y) Iff.rfl)
      rw [hbase, hrec]
      constructor
      · rintro (⟨hlt, heq⟩ | ⟨h0, heq⟩ | ⟨μ_p, y, ⟨hlt, heq⟩, hs1, hs2⟩)
        · exact ⟨by omega, heq⟩
        · exact ⟨by omega, heq⟩
        · exact ⟨by omega, by omega⟩
      · rintro ⟨hlt, heq⟩
        rcases Nat.eq_zero_or_pos (numbFin μ').val with h0 | hpos
        · exact Or.inr (Or.inl ⟨h0, heq⟩)
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          have hr_lt_m : r < numColours (pbcgPreord k A) :=
            lt_trans (by omega) (colourRank_lt_numColours hR x')
          obtain ⟨y, hy⟩ := exists_colourRank_eq hR hr_lt_m
          have hr_lt_n : r < Fintype.card A + 1 :=
            lt_of_lt_of_le hr_lt_m ((numColours_le_card _).trans (Nat.le_succ _))
          let μ_p : SortVal A .numb := mkNumb ⟨r, hr_lt_n⟩
          exact Or.inr (Or.inr ⟨μ_p, y, ⟨by simp [μ_p]; omega, by simp [μ_p, hy]⟩,
            by simp [μ_p, hr], by omega⟩)
  have hA_ne : Nonempty A := ⟨x⟩
  have hcard_W : Fintype.card (Tuple A W) = (Fintype.card A + 1) * Fintype.card A := by
    have h1 := Fintype.card_congr (tupleAppendEquiv A [.numb] [.elem])
    have h2 : Fintype.card (Tuple A [.numb]) = Fintype.card A + 1 :=
      (card_tuple_replicate_numb A 1).trans (pow_one _)
    have h3 : Fintype.card (Tuple A [.elem]) = Fintype.card A :=
      (card_tuple_replicate_elem A 1).trans (pow_one _)
    rw [Fintype.card_prod, h2, h3] at h1
    exact h1
  have hμ_lt_W : (numbFin μ).val < Fintype.card (Tuple A W) := by
    rw [hcard_W]
    exact lt_of_lt_of_le (numbFin μ).isLt (Nat.le_mul_of_pos_right _ (@Fintype.card_pos A _ hA_ne))
  exact (hiter (Fintype.card (Tuple A W)) μ x).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hμ_lt_W, h⟩⟩

end ColourFormulas

/-! ### Subgroup Centres, Direct Products of Local Groups, and `oPBCG_k` (§5.1–5.2) -/

/-- Centre `Z(H) = {g ∈ H | ∀ h ∈ H, h * g = g * h} ≤ G` of a subgroup `H ≤ G`, viewed inside the
ambient group `G` (`ColouredAut.tex:145`). -/
@[expose] def subgroupCentre {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  (Subgroup.center H).map H.subtype

lemma mem_subgroupCentre_iff {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    g ∈ subgroupCentre H ↔ g ∈ H ∧ ∀ h ∈ H, h * g = g * h := by
  rw [subgroupCentre, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x, hxH⟩, hxc, rfl⟩
    rw [Subgroup.mem_center_iff] at hxc
    exact ⟨hxH, fun h hh ↦ congrArg Subtype.val (hxc ⟨h, hh⟩)⟩
  · rintro ⟨hgH, hcomm⟩
    refine ⟨⟨g, hgH⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨h, hh⟩; exact Subtype.ext (hcomm h hh)

lemma subgroupCentre_le {G : Type*} [Group G] (H : Subgroup G) : subgroupCentre H ≤ H :=
  fun _ h ↦ (mem_subgroupCentre_iff.mp h).1

lemma natCard_subgroupCentre_le {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    Nat.card (subgroupCentre H) ≤ Nat.card H :=
  Nat.card_le_card_of_injective
    (fun x : ↥(subgroupCentre H) ↦ (⟨x.1, subgroupCentre_le H x.2⟩ : ↥H))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

lemma commute_of_mem_subgroupCentre {G : Type*} [Group G] {H : Subgroup G}
    {g h : G} (hg : g ∈ subgroupCentre H) (hh : h ∈ H) : Commute g h :=
  ((mem_subgroupCentre_iff.mp hg).2 h hh).symm

lemma apply_perm_congr {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {m : ℕ} (γ : ∀ i : Fin m, Equiv.Perm ↥(colourClass k A i.val))
    {j₁ j₂ : Fin m} (hj : j₁ = j₂)
    (y₁ : ↥(colourClass k A j₁.val)) (y₂ : ↥(colourClass k A j₂.val))
    (hy : y₁.val = y₂.val) :
    (γ j₁ y₁).val = (γ j₂ y₂).val := by
  subst hj
  have hy' : y₁ = y₂ := Subtype.ext hy
  rw [hy']

/-- Combine a family of permutations `γ i : Equiv.Perm ↥(colourClass k A i.val)` across all
colour classes `i : Fin m` into a colour-preserving permutation of `A`. -/
@[expose]
noncomputable def prodLocalPerm {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A)) :
    (∀ i : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A i.val)) →*
      Equiv.Perm A where
  toFun γ :=
    { toFun := fun x ↦
        (γ ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩ ⟨x, rfl⟩).val
      invFun := fun x ↦
        ((γ ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩)⁻¹ ⟨x, rfl⟩).val
      left_inv := fun x ↦ by
        let i : Fin (numColours (pbcgPreord k A)) :=
          ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩
        let y := γ i ⟨x, rfl⟩
        have hi_eq : (⟨colourRank (pbcgPreord k A) y.val,
            colourRank_lt_numColours hR y.val⟩ : Fin _) = i := Fin.ext y.2
        dsimp only
        exact (apply_perm_congr (fun j ↦ (γ j)⁻¹) hi_eq ⟨y.val, rfl⟩ y rfl).trans
          (congrArg Subtype.val ((γ i).symm_apply_apply ⟨x, rfl⟩))
      right_inv := fun x ↦ by
        let i : Fin (numColours (pbcgPreord k A)) :=
          ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩
        let y := (γ i)⁻¹ ⟨x, rfl⟩
        have hi_eq : (⟨colourRank (pbcgPreord k A) y.val,
            colourRank_lt_numColours hR y.val⟩ : Fin _) = i := Fin.ext y.2
        dsimp only
        exact (apply_perm_congr γ hi_eq ⟨y.val, rfl⟩ y rfl).trans
          (congrArg Subtype.val ((γ i).apply_symm_apply ⟨x, rfl⟩)) }
  map_one' := Equiv.ext fun _ ↦ rfl
  map_mul' γ₁ γ₂ := Equiv.ext fun x ↦ by
    let i : Fin (numColours (pbcgPreord k A)) :=
      ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩
    let y := γ₂ i ⟨x, rfl⟩
    have hi_eq : (⟨colourRank (pbcgPreord k A) y.val,
        colourRank_lt_numColours hR y.val⟩ : Fin _) = i := Fin.ext y.2
    change (γ₁ i y).val = (γ₁ ⟨colourRank (pbcgPreord k A) y.val, _⟩ ⟨y.val, rfl⟩).val
    exact apply_perm_congr γ₁ hi_eq.symm y ⟨y.val, rfl⟩ rfl

lemma prodLocalPerm_apply_at {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (γ : ∀ i : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A i.val)) (x : A) :
    prodLocalPerm hR γ x =
      (γ ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩ ⟨x, rfl⟩).val := by rfl

lemma prodLocalPerm_apply {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (γ : ∀ i : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A i.val))
    (i : Fin (numColours (pbcgPreord k A))) (x : ↥(colourClass k A i.val)) :
    prodLocalPerm hR γ x.val = (γ i x).val := by
  change (γ ⟨colourRank (pbcgPreord k A) x.val, _⟩ ⟨x.val, rfl⟩).val = (γ i x).val
  have hi_eq : (⟨colourRank (pbcgPreord k A) x.val,
      colourRank_lt_numColours hR x.val⟩ : Fin _) = i := Fin.ext x.2
  exact apply_perm_congr γ hi_eq ⟨x.val, rfl⟩ x rfl

lemma colourRank_prodLocalPerm {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (γ : ∀ i : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A i.val)) (x : A) :
    colourRank (pbcgPreord k A) (prodLocalPerm hR γ x) = colourRank (pbcgPreord k A) x :=
  (γ ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩ ⟨x, rfl⟩).2

lemma prodLocalPerm_injective {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A)) :
    Function.Injective (prodLocalPerm hR) := by
  intro γ₁ γ₂ h
  funext i; apply Equiv.ext; intro x; apply Subtype.ext
  have hx := Equiv.Perm.ext_iff.mp h x.val
  rwa [prodLocalPerm_apply hR γ₁ i x, prodLocalPerm_apply hR γ₂ i x] at hx

/-- Restrict a colour-preserving permutation `σ : Equiv.Perm A` to the `i`-th colour class. -/
@[expose]
def restrictColourPerm {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (σ : Equiv.Perm A)
    (hσ : ∀ x : A, colourRank (pbcgPreord k A) (σ x) = colourRank (pbcgPreord k A) x)
    (i : Fin (numColours (pbcgPreord k A))) :
    Equiv.Perm ↥(colourClass k A i.val) where
  toFun x := ⟨σ x.val, (hσ x.val).trans x.2⟩
  invFun x := ⟨σ⁻¹ x.val, by
    have h1 := hσ (σ⁻¹ x.val); simp at h1; exact h1.symm.trans x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.val)

lemma prodLocalPerm_restrictColourPerm {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (σ : Equiv.Perm A)
    (hσ : ∀ x : A, colourRank (pbcgPreord k A) (σ x) = colourRank (pbcgPreord k A) x) :
    prodLocalPerm hR (restrictColourPerm σ hσ) = σ := by
  apply Equiv.ext; intro x
  let i : Fin (numColours (pbcgPreord k A)) :=
    ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩
  exact prodLocalPerm_apply hR (restrictColourPerm σ hσ) i ⟨x, rfl⟩

/-- Single-factor embedding `Equiv.Perm ↥(colourClass k A i.val) →* Equiv.Perm A` acting as the
identity on all other colour classes. -/
@[expose]
noncomputable def singleColourPerm {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A)) (i : Fin (numColours (pbcgPreord k A))) :
    Equiv.Perm ↥(colourClass k A i.val) →* Equiv.Perm A where
  toFun γ :=
    prodLocalPerm hR (Function.update
      (1 : ∀ j : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A j.val)) i γ)
  map_one' := by
    have h1 : Function.update
        (1 : ∀ j : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A j.val)) i 1 =
        1 :=
      Function.update_eq_self i 1
    rw [h1, map_one]
  map_mul' γ₁ γ₂ := by
    let oneFam : ∀ j : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A j.val) := 1
    have hm : Function.update oneFam i (γ₁ * γ₂) =
        Function.update oneFam i γ₁ * Function.update oneFam i γ₂ := by
      funext j; by_cases hj : j = i
      · subst hj; simp [oneFam]
      · simp [hj, oneFam]
    rw [hm, map_mul]

lemma singleColourPerm_apply_same {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A)) (i : Fin (numColours (pbcgPreord k A)))
    (γ : Equiv.Perm ↥(colourClass k A i.val)) (x : ↥(colourClass k A i.val)) :
    singleColourPerm hR i γ x.val = (γ x).val := by
  dsimp only [singleColourPerm, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [prodLocalPerm_apply hR _ i x, Function.update_self]

lemma singleColourPerm_apply_ne {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A)) (i : Fin (numColours (pbcgPreord k A)))
    (γ : Equiv.Perm ↥(colourClass k A i.val)) {x : A} (hx : x ∉ colourClass k A i.val) :
    singleColourPerm hR i γ x = x := by
  let j : Fin (numColours (pbcgPreord k A)) :=
    ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours hR x⟩
  have hji : j ≠ i := fun heq ↦ hx (congrArg Fin.val heq)
  dsimp only [singleColourPerm, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [prodLocalPerm_apply hR _ j ⟨x, rfl⟩, Function.update_of_ne hji]; rfl

lemma singleColourPerm_injective {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A)) (i : Fin (numColours (pbcgPreord k A))) :
    Function.Injective (singleColourPerm hR i) := by
  intro γ₁ γ₂ h
  apply Equiv.ext; intro x; apply Subtype.ext
  have hx := Equiv.Perm.ext_iff.mp h x.val
  rwa [singleColourPerm_apply_same hR, singleColourPerm_apply_same hR] at hx

/-- Automorphism group `Aut(A_i) ≤ Sym(A_i)` of the substructure induced by the `i`-th colour class
(`ColouredAut.tex:32-33, 161`). -/
@[expose]
def localAutSubgroup (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (i : Fin (numColours (pbcgPreord k A))) :
    Subgroup (Equiv.Perm ↥(colourClass k A i.val)) where
  carrier := {π |
    (∀ x y : ↥(colourClass k A i.val),
      pbcgEdge k A (π x).val (π y).val ↔ pbcgEdge k A x.val y.val) ∧
    (∀ (ν : Tuple A (List.replicate k .numb)) (x y : ↥(colourClass k A i.val)),
      pbcgPhi k A (mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans
        (Nat.le_succ _))⟩) ν (π x).val (π y).val ↔
      pbcgPhi k A (mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans
        (Nat.le_succ _))⟩) ν x.val y.val)}
  mul_mem' h₁ h₂ := ⟨fun x y ↦ (h₁.1 _ _).trans (h₂.1 x y),
    fun ν x y ↦ (h₁.2 ν _ _).trans (h₂.2 ν x y)⟩
  one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩
  inv_mem' {π} h :=
    ⟨fun x y ↦ by simpa using (h.1 (π⁻¹ x) (π⁻¹ y)).symm,
     fun ν x y ↦ by simpa using (h.2 ν (π⁻¹ x) (π⁻¹ y)).symm⟩

/-- Local generator set on colour class `i` defined by restricting `Φ^A(i, ν, ·, ·)` to `A_i × A_i`
(`def:pbcg`, `ColouredAut.tex:100`). -/
@[expose]
def localPhiGenSet (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (i : Fin (numColours (pbcgPreord k A))) :
    Set (Equiv.Perm ↥(colourClass k A i.val)) :=
  {γ | ∃ ν : Tuple A (List.replicate k .numb),
    ∀ x y : ↥(colourClass k A i.val),
      pbcgPhi k A (mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans
        (Nat.le_succ _))⟩) ν x.val y.val ↔ γ x = y}

/-- Local group `Γ_i := ⟨Φ(A, i)⟩ ≤ Sym(A_i)` generated by `Φ^A(i, ·)` on colour class `i`
(`def:pbcg`, `ColouredAut.tex:100`). -/
@[expose]
def localPhiGroup (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (i : Fin (numColours (pbcgPreord k A))) :
    Subgroup (Equiv.Perm ↥(colourClass k A i.val)) :=
  Subgroup.closure (localPhiGenSet k A i)

lemma localPhiGroup_eq_closure (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A]
    (i : Fin (numColours (pbcgPreord k A))) :
    localPhiGroup k A i = Subgroup.closure (localPhiGenSet k A i) := by rfl

/-- **Definition (`def:pbcg`, `ColouredAut.tex:98-101`)**: `IsOPBCG k A` holds when `A` is a
`pbcgSig k`-structure whose relation `⪯^A` is a total preorder, each slice `Φ^A(μ, ν)` is either
empty or presents a permutation `γ` of colour class `A_μ` (either supported on `A_μ × A_μ` or
extended by the identity on `A \ A_μ`), and the generated local groups `Γ_i = localPhiGroup k A i`
satisfy `Aut(A_i) ≤ Γ_i` and `|Γ_i| < |A|^k`. -/
structure IsOPBCG (k : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A] : Prop where
  /-- `⪯^A` is a total preorder on `A`. -/
  isTotalPreord : IsTotalPreorder (pbcgPreord k A)
  /-- Every local group `Γ_i` contains the local automorphism group `Aut(A_i)`. -/
  aut_le_local : ∀ i : Fin (numColours (pbcgPreord k A)),
    localAutSubgroup k A i ≤ localPhiGroup k A i
  /-- Every local group satisfies `|Γ_i| < |A|^k`. -/
  card_local_lt : ∀ i : Fin (numColours (pbcgPreord k A)),
    Nat.card (localPhiGroup k A i) < (Fintype.card A) ^ k
  /-- Each slice `Φ^A(μ, ν)` is either empty or presents a permutation `γ` of colour class `A_μ`
  (uniformly either supported on `A_μ × A_μ` or extended by the identity on `A \ A_μ`). -/
  phi_well_formed :
    (∀ (μ : SortVal A .numb) (ν : Tuple A (List.replicate k .numb)),
      (∀ s t : A, ¬ pbcgPhi k A μ ν s t) ∨
      ∃ (_hμ : (numbFin μ).val < numColours (pbcgPreord k A))
        (γ : Equiv.Perm ↥(colourClass k A (numbFin μ).val)),
        ∀ s t : A, pbcgPhi k A μ ν s t ↔
          ∃ (hs : s ∈ colourClass k A (numbFin μ).val), (γ ⟨s, hs⟩).val = t) ∨
    (∀ (μ : SortVal A .numb) (ν : Tuple A (List.replicate k .numb)),
      (∀ s t : A, ¬ pbcgPhi k A μ ν s t) ∨
      ∃ (hμ : (numbFin μ).val < numColours (pbcgPreord k A))
        (γ : Equiv.Perm ↥(colourClass k A (numbFin μ).val)),
        ∀ s t : A, pbcgPhi k A μ ν s t ↔
          singleColourPerm isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ s = t)

/-- Direct product `∏_{i < m} Γ_i ≤ Sym(A)` of a family of local subgroups `(Γ_i)_{i < m}`
(`ColouredAut.tex:48, 150`). -/
@[expose] noncomputable def prodLocalSubgroup {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val))) :
    Subgroup (Equiv.Perm A) :=
  (Subgroup.pi Set.univ Γ).map (prodLocalPerm hR)

/-- Ambient direct-product group `G(A) = ∏_{i < m} Γ_i ≤ Sym(A)` (`ColouredAut.tex:150`). -/
@[expose] noncomputable def pbcgGlobalGroup {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A)) :
    Subgroup (Equiv.Perm A) :=
  prodLocalSubgroup hR (localPhiGroup k A)

lemma pbcgGlobalGroup_eq {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A)) :
    pbcgGlobalGroup hR = prodLocalSubgroup hR (localPhiGroup k A) := by rfl

/-- Direct product of centres `Z(A) = ∏_{i < m} Z(Γ_i) ≤ Sym(A)` (`ColouredAut.tex:184, 199`). -/
@[expose] noncomputable def pbcgCentreGroup {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A)) :
    Subgroup (Equiv.Perm A) :=
  prodLocalSubgroup hR (fun i ↦ subgroupCentre (localPhiGroup k A i))

lemma pbcgCentreGroup_eq {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A)) :
    pbcgCentreGroup hR =
      prodLocalSubgroup hR (fun i ↦ subgroupCentre (localPhiGroup k A i)) := by rfl

lemma mem_prodLocalSubgroup_iff {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val)))
    (σ : Equiv.Perm A) :
    σ ∈ prodLocalSubgroup hR Γ ↔
      ∃ hσ : ∀ x : A, colourRank (pbcgPreord k A) (σ x) = colourRank (pbcgPreord k A) x,
        ∀ i : Fin (numColours (pbcgPreord k A)), restrictColourPerm σ hσ i ∈ Γ i := by
  rw [prodLocalSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨colourRank_prodLocalPerm hR γ, fun i ↦ ?_⟩
    have heq : restrictColourPerm (prodLocalPerm hR γ) (colourRank_prodLocalPerm hR γ) = γ :=
      prodLocalPerm_injective hR (prodLocalPerm_restrictColourPerm hR _ _)
    rw [heq]; exact hγ i trivial
  · rintro ⟨hσ, hall⟩
    exact ⟨restrictColourPerm σ hσ, fun i _ ↦ hall i, prodLocalPerm_restrictColourPerm hR σ hσ⟩

lemma singleColourPerm_mem_prodLocalSubgroup {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val)))
    (i : Fin (numColours (pbcgPreord k A))) {γ : Equiv.Perm ↥(colourClass k A i.val)}
    (hγ : γ ∈ Γ i) :
    singleColourPerm hR i γ ∈ prodLocalSubgroup hR Γ := by
  rw [prodLocalSubgroup, Subgroup.mem_map]
  refine ⟨Function.update
    (1 : ∀ j : Fin (numColours (pbcgPreord k A)), Equiv.Perm ↥(colourClass k A j.val)) i γ,
    fun j _ ↦ ?_, rfl⟩
  by_cases hj : j = i
  · subst hj; simpa using hγ
  · simp [hj, one_mem]

lemma subgroupCentre_prodLocalSubgroup {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val))) :
    subgroupCentre (prodLocalSubgroup hR Γ) =
      prodLocalSubgroup hR (fun i ↦ subgroupCentre (Γ i)) := by
  ext σ
  rw [mem_subgroupCentre_iff, mem_prodLocalSubgroup_iff, mem_prodLocalSubgroup_iff]
  constructor
  · rintro ⟨⟨hσ, hmem⟩, hcomm⟩
    refine ⟨hσ, fun i ↦ mem_subgroupCentre_iff.mpr ⟨hmem i, fun δ hδ ↦ ?_⟩⟩
    have hδP : singleColourPerm hR i δ ∈ prodLocalSubgroup hR Γ :=
      singleColourPerm_mem_prodLocalSubgroup hR Γ i hδ
    have hc := hcomm (singleColourPerm hR i δ) hδP
    apply Equiv.ext; intro x; apply Subtype.ext
    have hx := Equiv.Perm.ext_iff.mp hc x.val
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hx
    have h1 : singleColourPerm hR i δ (σ x.val) = (δ (restrictColourPerm σ hσ i x)).val :=
      singleColourPerm_apply_same hR i δ (restrictColourPerm σ hσ i x)
    have h2 : σ (singleColourPerm hR i δ x.val) = (restrictColourPerm σ hσ i (δ x)).val := by
      rw [singleColourPerm_apply_same hR i δ x]; rfl
    rwa [h1, h2] at hx
  · rintro ⟨hσ, hcent⟩
    refine ⟨⟨hσ, fun i ↦ (mem_subgroupCentre_iff.mp (hcent i)).1⟩, fun τ hτ ↦ ?_⟩
    rcases (mem_prodLocalSubgroup_iff hR Γ τ).mp hτ with ⟨hτ_c, hτ_mem⟩
    rw [← prodLocalPerm_restrictColourPerm hR σ hσ, ← prodLocalPerm_restrictColourPerm hR τ hτ_c,
      ← map_mul, ← map_mul]
    congr 1; funext i
    exact (mem_subgroupCentre_iff.mp (hcent i)).2 _ (hτ_mem i)

/-! ### Babai's Colour-Pair Tower and Polynomial Index Bound (`lem:pbcg_poly_index`) -/

/-- Set of unordered colour pairs `{(i, j) : Fin m × Fin m | i ≤ j}` (`ColouredAut.tex:43`). -/
@[expose] def colourPairFinset (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 ≤ p.2

/-- Lexicographic rank `λ < |I|` of an unordered colour pair `(i, j)` (`i ≤ j < m`,
`ColouredAut.tex:43-44`). -/
@[expose] def colourPairIdx {m : ℕ} (i j : Fin m) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin m ↦
    p.1 ≤ p.2 ∧ (p.1 < i ∨ (p.1 = i ∧ p.2 < j))).card

lemma colourPairIdx_eq_card {m : ℕ} (i j : Fin m) :
    colourPairIdx i j =
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 ≤ p.2 ∧ (p.1 < i ∨ (p.1 = i ∧ p.2 < j))).card := by rfl

lemma colourPairIdx_lt_card {m : ℕ} {i j : Fin m} (hij : i ≤ j) :
    colourPairIdx i j < (colourPairFinset m).card := by
  dsimp only [colourPairIdx, colourPairFinset]
  refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
  · have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2) := by simp [hij]
    have hin := (Finset.mem_filter.mp (hsub hmem)).2.2
    rcases hin with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

lemma colourPairIdx_strictMono {m : ℕ} {p q : Fin m × Fin m}
    (hp : p.1 ≤ p.2) (hlt : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) :
    colourPairIdx p.1 p.2 < colourPairIdx q.1 q.2 := by
  dsimp only [colourPairIdx]
  refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with h1 | ⟨heq1, h2⟩ <;> rcases hlt with h3 | ⟨h4, h5⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h4 ▸ h1)
    · exact Or.inl (heq1.symm ▸ h3)
    · exact Or.inr ⟨heq1.trans h4, lt_trans h2 h5⟩
  · have hmem : p ∈ Finset.univ.filter (fun r : Fin m × Fin m ↦
        r.1 ≤ r.2 ∧ (r.1 < q.1 ∨ (r.1 = q.1 ∧ r.2 < q.2))) := by simp [hp, hlt]
    rcases (Finset.mem_filter.mp (hsub hmem)).2.2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

lemma exists_unique_colourPairIdx {m : ℕ} {lam : ℕ} (hlam : lam < (colourPairFinset m).card) :
    ∃ p : Fin m × Fin m, p.1 ≤ p.2 ∧ colourPairIdx p.1 p.2 = lam ∧
      ∀ q : Fin m × Fin m, q.1 ≤ q.2 → colourPairIdx q.1 q.2 = lam → q = p := by
  have hinj : Set.InjOn (fun p : ↥(colourPairFinset m) ↦
      (⟨colourPairIdx p.1.1 p.1.2,
        colourPairIdx_lt_card (Finset.mem_filter.mp p.2).2⟩ : Fin (colourPairFinset m).card))
      Set.univ := by
    rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
    have heq' : colourPairIdx p.1 p.2 = colourPairIdx q.1 q.2 := congrArg Fin.val heq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Subtype.ext
    rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact False.elim (Nat.ne_of_lt (colourPairIdx_strictMono hp' (Or.inl h1)) heq')
    · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
      · exact False.elim (Nat.ne_of_lt (colourPairIdx_strictMono hp' (Or.inr ⟨h1, h2⟩)) heq')
      · exact Prod.ext h1 h2
      · exact False.elim (Nat.ne_of_gt (colourPairIdx_strictMono hq' (Or.inr ⟨h1.symm, h2⟩)) heq')
    · exact False.elim (Nat.ne_of_gt (colourPairIdx_strictMono hq' (Or.inl h1)) heq')
  have hbij : Function.Bijective (fun p : ↥(colourPairFinset m) ↦
      (⟨colourPairIdx p.1.1 p.1.2,
        colourPairIdx_lt_card (Finset.mem_filter.mp p.2).2⟩ : Fin (colourPairFinset m).card)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Set.injOn_univ.mp hinj, by simp⟩
  obtain ⟨⟨p, hp⟩, hpeq⟩ := hbij.2 ⟨lam, hlam⟩
  have hp_le := (Finset.mem_filter.mp hp).2
  refine ⟨p, hp_le, congrArg Fin.val hpeq, fun q hq_le hqeq ↦ ?_⟩
  have hq_mem : q ∈ colourPairFinset m := by simp [colourPairFinset, hq_le]
  have hinj_eq : (⟨q, hq_mem⟩ : ↥(colourPairFinset m)) = ⟨p, hp⟩ :=
    hbij.1 (Fin.ext (hqeq.trans (congrArg Fin.val hpeq).symm))
  exact congrArg Subtype.val hinj_eq

/-- Predicate stating that `σ : Equiv.Perm A` preserves the edge relation `E^A` on `A_i ∪ A_j`
(`ColouredAut.tex:50, 225-234`). -/
@[expose]
def respectsEdgeOnPair {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (i j : Fin (numColours (pbcgPreord k A))) (σ : Equiv.Perm A) : Prop :=
  ∀ x y : A,
    (x ∈ colourClass k A i.val ∨ x ∈ colourClass k A j.val) →
    (y ∈ colourClass k A i.val ∨ y ∈ colourClass k A j.val) →
      (pbcgEdge k A (σ x) (σ y) ↔ pbcgEdge k A x y)

/-- Babai's colour-pair subgroup tower `(G_λ)_{λ ≤ |I|}` (`eqn:subgroup_tower_for_colored_graphs`,
`ColouredAut.tex:48-51`). -/
@[expose]
noncomputable def pbcgTower {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val)))
    (lam : ℕ) : Subgroup (Equiv.Perm A) where
  carrier := {σ ∈ prodLocalSubgroup hR Γ |
    ∀ i j : Fin (numColours (pbcgPreord k A)), i ≤ j → colourPairIdx i j < lam →
      respectsEdgeOnPair i j σ}
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    refine ⟨(prodLocalSubgroup hR Γ).mul_mem h₁.1 h₂.1, fun i j hij hlt x y hx hy ↦ ?_⟩
    rcases (mem_prodLocalSubgroup_iff hR Γ σ₂).mp h₂.1 with ⟨hσ₂_c, _⟩
    have hx' : σ₂ x ∈ colourClass k A i.val ∨ σ₂ x ∈ colourClass k A j.val :=
      hx.imp (fun h ↦ (hσ₂_c x).trans h) (fun h ↦ (hσ₂_c x).trans h)
    have hy' : σ₂ y ∈ colourClass k A i.val ∨ σ₂ y ∈ colourClass k A j.val :=
      hy.imp (fun h ↦ (hσ₂_c y).trans h) (fun h ↦ (hσ₂_c y).trans h)
    exact (h₁.2 i j hij hlt (σ₂ x) (σ₂ y) hx' hy').trans (h₂.2 i j hij hlt x y hx hy)
  one_mem' := ⟨one_mem _, fun _ _ _ _ _ _ _ _ ↦ Iff.rfl⟩
  inv_mem' {σ} h := by
    refine ⟨(prodLocalSubgroup hR Γ).inv_mem h.1, fun i j hij hlt x y hx hy ↦ ?_⟩
    rcases (mem_prodLocalSubgroup_iff hR Γ σ⁻¹).mp
      ((prodLocalSubgroup hR Γ).inv_mem h.1) with ⟨hinv_c, _⟩
    have hx' : σ⁻¹ x ∈ colourClass k A i.val ∨ σ⁻¹ x ∈ colourClass k A j.val :=
      hx.imp (fun h0 ↦ (hinv_c x).trans h0) (fun h0 ↦ (hinv_c x).trans h0)
    have hy' : σ⁻¹ y ∈ colourClass k A i.val ∨ σ⁻¹ y ∈ colourClass k A j.val :=
      hy.imp (fun h0 ↦ (hinv_c y).trans h0) (fun h0 ↦ (hinv_c y).trans h0)
    simpa using (h.2 i j hij hlt (σ⁻¹ x) (σ⁻¹ y) hx' hy').symm

lemma pbcgTower_zero {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val))) :
    pbcgTower hR Γ 0 = prodLocalSubgroup hR Γ := by
  ext σ; have _ := hR; simp [pbcgTower]

lemma pbcgTower_antitone {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val))) :
    Antitone (pbcgTower hR Γ) :=
  fun _ _ hab _ hσ ↦ ⟨hσ.1, fun i j hij hlt ↦ hσ.2 i j hij (lt_of_lt_of_le hlt hab)⟩

/-- **Lemma (`lem:pbcg_poly_index`, `ColouredAut.tex:103-118`)**: for any family of local groups
`(Γ_i)` with `|Γ_i| < |A|^k`, the colour-pair index set satisfies `|I| ≤ |A|^2` and every step of
Babai's tower satisfies `[G_λ : G_{λ + 1}] < |A|^{2k}`. -/
theorem lem_pbcg_poly_index {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val)))
    (hcard : ∀ i : Fin (numColours (pbcgPreord k A)), Nat.card (Γ i) < (Fintype.card A) ^ k) :
    let m := numColours (pbcgPreord k A)
    (colourPairFinset m).card ≤ (Fintype.card A) ^ 2 ∧
      ∀ lam < (colourPairFinset m).card,
        (pbcgTower hR Γ (lam + 1)).relIndex (pbcgTower hR Γ lam) < (Fintype.card A) ^ (2 * k) := by
  classical
  let m := numColours (pbcgPreord k A)
  refine ⟨?_, fun lam hlam ↦ ?_⟩
  · calc (colourPairFinset m).card
        ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
      _ = m ^ 2 := by simp [sq]
      _ ≤ (Fintype.card A) ^ 2 := Nat.pow_le_pow_left (numColours_le_card _) 2
  · obtain ⟨⟨i, j⟩, hij, hidx, huniq⟩ := exists_unique_colourPairIdx hlam
    let G₀ := pbcgTower hR Γ lam
    let G₁ := pbcgTower hR Γ (lam + 1)
    let proj : ↥G₀ ⧸ G₁.subgroupOf G₀ → ↥(Γ i) × ↥(Γ j) := fun q ↦
      let σ : ↥G₀ := Quotient.out q
      let hmem := (mem_prodLocalSubgroup_iff hR Γ σ.1).mp σ.2.1
      (⟨restrictColourPerm σ.1 hmem.1 i, hmem.2 i⟩, ⟨restrictColourPerm σ.1 hmem.1 j, hmem.2 j⟩)
    have hinj : Function.Injective proj := by
      intro q₁ q₂ hpeq
      let σ₁ : ↥G₀ := Quotient.out q₁
      let σ₂ : ↥G₀ := Quotient.out q₂
      have hm₁ := (mem_prodLocalSubgroup_iff hR Γ σ₁.1).mp σ₁.2.1
      have hm₂ := (mem_prodLocalSubgroup_iff hR Γ σ₂.1).mp σ₂.2.1
      have heq_i : restrictColourPerm σ₁.1 hm₁.1 i = restrictColourPerm σ₂.1 hm₂.1 i :=
        congrArg Subtype.val (congrArg Prod.fst hpeq)
      have hfix : ∀ x : A, (x ∈ colourClass k A i.val ∨ x ∈ colourClass k A j.val) →
          (σ₁.1⁻¹ * σ₂.1) x = x := by
        rintro x (hxi | hxj)
        · have hx_eq : σ₁.1 x = σ₂.1 x :=
            congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq_i ⟨x, hxi⟩)
          simp [Equiv.Perm.coe_mul, ← hx_eq]
        · have heq_j' : restrictColourPerm σ₁.1 hm₁.1 j = restrictColourPerm σ₂.1 hm₂.1 j :=
            congrArg Subtype.val (congrArg Prod.snd hpeq)
          have hx_eq : σ₁.1 x = σ₂.1 x :=
            congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq_j' ⟨x, hxj⟩)
          simp [Equiv.Perm.coe_mul, ← hx_eq]
      have hquo_G0 : σ₁.1⁻¹ * σ₂.1 ∈ G₀ := G₀.mul_mem (G₀.inv_mem σ₁.2) σ₂.2
      have hquo_G1 : σ₁.1⁻¹ * σ₂.1 ∈ G₁ := by
        refine ⟨hquo_G0.1, fun i' j' hij' hlt' ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with hlt_old | heq_lam
        · exact hquo_G0.2 i' j' hij' hlt_old
        · have hpair : (i', j') = (i, j) := huniq (i', j') hij' heq_lam
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          intro x y hx hy
          rw [hfix x hx, hfix y hy]
      have hrel : Quotient.mk'' σ₁ = (Quotient.mk'' σ₂ : ↥G₀ ⧸ G₁.subgroupOf G₀) :=
        Quotient.sound' (by rw [QuotientGroup.leftRel_apply,
          Subgroup.mem_subgroupOf]; exact hquo_G1)
      simpa [σ₁, σ₂, Quotient.out_eq] using hrel
    calc G₁.relIndex G₀
        = Nat.card (↥G₀ ⧸ G₁.subgroupOf G₀) := rfl
      _ ≤ Nat.card (↥(Γ i) × ↥(Γ j)) := Nat.card_le_card_of_injective proj hinj
      _ = Nat.card (Γ i) * Nat.card (Γ j) := Nat.card_prod _ _
      _ < (Fintype.card A) ^ k * (Fintype.card A) ^ k := Nat.mul_lt_mul'' (hcard i) (hcard j)
      _ = (Fintype.card A) ^ (2 * k) := by rw [two_mul, pow_add]

/-! ### Centraliser and Abelian Automorphism Corollary (`corol:opbcg_abelian`) -/

lemma autSubgroup_preserves_colourRank {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    {π : Equiv.Perm A} (hπ : π ∈ autSubgroup (pbcgSig k) A) (x : A) :
    colourRank (pbcgPreord k A) (π x) = colourRank (pbcgPreord k A) x := by
  let μ_x : SortVal A .numb :=
    mkNumb ⟨colourRank (pbcgPreord k A) x,
      lt_of_lt_of_le (colourRank_lt_numColours hR x) ((numColours_le_card _).trans
        (Nat.le_succ _))⟩
  have h1 := evalFormula_equiv (autToTypedEquiv ⟨π, hπ⟩) PredAssign.nil (colourRankFormula k)
    (consTuple μ_x (consTuple (s := .elem) x nilTuple))
  simp only [mapPredAssign_nil] at h1
  have hm : mapTuple (autToTypedEquiv ⟨π, hπ⟩).toEquiv
      (consTuple μ_x (consTuple (s := .elem) x nilTuple)) =
      consTuple μ_x (consTuple (s := .elem) (π x) nilTuple) := by
    ext ⟨j, _⟩
    match j with
    | 0 => apply numbFin_injective; ext; rfl
    | 1 => rfl
  rw [hm, evalFormula_colourRankFormula A PredAssign.nil hR,
    evalFormula_colourRankFormula A PredAssign.nil hR] at h1
  exact (h1.mpr rfl).symm

lemma restrictColourPerm_mem_localAut {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    {π : Equiv.Perm A} (hπ : π ∈ autSubgroup (pbcgSig k) A)
    (i : Fin (numColours (pbcgPreord k A))) :
    restrictColourPerm π (autSubgroup_preserves_colourRank hR hπ) i ∈ localAutSubgroup k A i := by
  refine ⟨fun x y ↦ ?_, fun ν x y ↦ ?_⟩
  · have h := (mem_autSubgroup_iff.mp hπ) PBCGRel.edge
      (consTuple (s := .elem) x.val (consTuple (s := .elem) y.val nilTuple))
    have hm : mapTuple π (consTuple (s := .elem) x.val (consTuple (s := .elem) y.val nilTuple)) =
        consTuple (s := .elem) (π x.val) (consTuple (s := .elem) (π y.val) nilTuple) := by
      ext ⟨j, _⟩; match j with | 0 => rfl | 1 => rfl
    rwa [hm] at h
  · let μ_i : SortVal A .numb :=
      mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
    have h := (mem_autSubgroup_iff.mp hπ) PBCGRel.phi
      (appendTuple (consTuple μ_i ν)
        (consTuple (s := .elem) x.val (consTuple (s := .elem) y.val nilTuple)))
    have hm : mapTuple π (appendTuple (consTuple μ_i ν)
        (consTuple (s := .elem) x.val (consTuple (s := .elem) y.val nilTuple))) =
        appendTuple (consTuple μ_i ν)
          (consTuple (s := .elem) (π x.val) (consTuple (s := .elem) (π y.val) nilTuple)) := by
      rw [mapTuple_append]
      congr 1
      · exact mapTuple_replicate_numb_self (k := k + 1) π (consTuple μ_i ν)
      · ext ⟨j, _⟩; match j with | 0 => rfl | 1 => rfl
    rwa [hm] at h

/-- **Corollary (`corol:opbcg_abelian`, `ColouredAut.tex:148-164`)**: for every `A ∈ oPBCG_k`:
1. `Aut(A_i) ≤ Z(Γ_i)` for every colour `i < m` (`eqn:local_centre`),
2. `Aut(A) ≤ Z(G(A)) = ∏_{i < m} Z(Γ_i)` (`eqn:global_centre`), and
3. `Aut(A)` is abelian. -/
theorem corol_opbcg_abelian {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (h : IsOPBCG k A) :
    (∀ i : Fin (numColours (pbcgPreord k A)),
      localAutSubgroup k A i ≤ subgroupCentre (localPhiGroup k A i)) ∧
    autSubgroup (pbcgSig k) A ≤ subgroupCentre (pbcgGlobalGroup h.isTotalPreord) ∧
    subgroupCentre (pbcgGlobalGroup h.isTotalPreord) = pbcgCentreGroup h.isTotalPreord ∧
    ∀ σ ∈ autSubgroup (pbcgSig k) A, ∀ τ ∈ autSubgroup (pbcgSig k) A, Commute σ τ := by
  have hloc : ∀ i : Fin (numColours (pbcgPreord k A)),
      localAutSubgroup k A i ≤ subgroupCentre (localPhiGroup k A i) := fun i π hπ ↦ by
    rw [mem_subgroupCentre_iff]
    refine ⟨h.aut_le_local i hπ, fun γ hγ ↦ ?_⟩
    refine Subgroup.closure_induction (p := fun g _ ↦ g * π = π * g)
      ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
      (fun a _ ha ↦ by
        calc a⁻¹ * π = a⁻¹ * (π * a) * a⁻¹ := by simp [mul_assoc]
          _ = a⁻¹ * (a * π) * a⁻¹ := by rw [← ha]
          _ = π * a⁻¹ := by simp)
      hγ
    rintro g ⟨ν, hg⟩
    apply Equiv.ext; intro x
    have hφ := (hπ.2 ν x (g x)).mpr ((hg x (g x)).mpr rfl)
    exact (hg (π x) (π (g x))).mp hφ
  have hglob_eq : subgroupCentre (pbcgGlobalGroup h.isTotalPreord) =
      pbcgCentreGroup h.isTotalPreord :=
    subgroupCentre_prodLocalSubgroup h.isTotalPreord (localPhiGroup k A)
  have haut_le : autSubgroup (pbcgSig k) A ≤ subgroupCentre (pbcgGlobalGroup h.isTotalPreord) := by
    rw [hglob_eq]
    intro π hπ
    rw [pbcgCentreGroup, mem_prodLocalSubgroup_iff]
    exact ⟨autSubgroup_preserves_colourRank h.isTotalPreord hπ,
      fun i ↦ hloc i (restrictColourPerm_mem_localAut h.isTotalPreord hπ i)⟩
  refine ⟨hloc, haut_le, hglob_eq, fun σ hσ τ hτ ↦ ?_⟩
  exact commute_of_mem_subgroupCentre (haut_le hσ)
    (subgroupCentre_le _ (haut_le hτ))

lemma mem_autSubgroup_pbcg_iff {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (h : IsOPBCG k A) (σ : Equiv.Perm A) :
    σ ∈ autSubgroup (pbcgSig k) A ↔
      σ ∈ pbcgCentreGroup h.isTotalPreord ∧
      ∀ i j : Fin (numColours (pbcgPreord k A)), i ≤ j → respectsEdgeOnPair i j σ := by
  obtain ⟨_, haut_le, hglob_eq, _⟩ := corol_opbcg_abelian h
  constructor
  · intro hσ
    refine ⟨hglob_eq ▸ haut_le hσ, fun _ _ _ x y _ _ ↦ ?_⟩
    have he := (mem_autSubgroup_iff.mp hσ) PBCGRel.edge
      (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple))
    have hm : mapTuple σ (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple)) =
        consTuple (s := .elem) (σ x) (consTuple (s := .elem) (σ y) nilTuple) := by
      ext ⟨j, _⟩; match j with | 0 => rfl | 1 => rfl
    rwa [hm] at he
  · rintro ⟨hσZ, hedge_pairs⟩
    rcases (mem_prodLocalSubgroup_iff h.isTotalPreord _ σ).mp hσZ with ⟨hσ_c, hσ_cent⟩
    rw [mem_autSubgroup_iff]
    intro w R xs
    cases R with
    | edge =>
      let x : A := xs ⟨0, by decide⟩; let y : A := xs ⟨1, by decide⟩
      have hxs : xs = consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple) := by
        ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      have hm : mapTuple σ xs =
          consTuple (s := .elem) (σ x) (consTuple (s := .elem) (σ y) nilTuple) := by
        rw [hxs]; ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      rw [hm, hxs]
      let ix : Fin (numColours (pbcgPreord k A)) :=
        ⟨colourRank (pbcgPreord k A) x, colourRank_lt_numColours h.isTotalPreord x⟩
      let iy : Fin (numColours (pbcgPreord k A)) :=
        ⟨colourRank (pbcgPreord k A) y, colourRank_lt_numColours h.isTotalPreord y⟩
      rcases le_total ix iy with hle | hle
      · exact hedge_pairs ix iy hle x y (Or.inl rfl) (Or.inr rfl)
      · exact hedge_pairs iy ix hle x y (Or.inr rfl) (Or.inl rfl)
    | preord =>
      let x : A := xs ⟨0, by decide⟩; let y : A := xs ⟨1, by decide⟩
      have hxs : xs = consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple) := by
        ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      have hm : mapTuple σ xs =
          consTuple (s := .elem) (σ x) (consTuple (s := .elem) (σ y) nilTuple) := by
        rw [hxs]; ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      rw [hm, hxs]; change pbcgPreord k A (σ x) (σ y) ↔ pbcgPreord k A x y
      rw [← colourRank_le_iff h.isTotalPreord, ← colourRank_le_iff h.isTotalPreord, hσ_c x, hσ_c y]
    | phi =>
      let μ_ν := splitTupleLeft (w₁ := List.replicate (k + 1) .numb) xs
      let xy := splitTupleRight (w₁ := List.replicate (k + 1) .numb) xs
      let μ : SortVal A .numb := μ_ν ⟨0, by simp⟩
      let ν : Tuple A (List.replicate k .numb) := fun i ↦ μ_ν i.succ
      let x : A := xy ⟨0, by decide⟩
      let y : A := xy ⟨1, by decide⟩
      have hxs : xs =
          appendTuple (consTuple μ ν)
            (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple)) := by
        rw [← appendTuple_splitTuple xs]
        congr 1
        · ext ⟨j, hj⟩; cases j <;> rfl
        · ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      have hm : mapTuple σ xs =
          appendTuple (consTuple μ ν)
            (consTuple (s := .elem) (σ x) (consTuple (s := .elem) (σ y) nilTuple)) := by
        rw [hxs, mapTuple_append]
        congr 1
        · exact mapTuple_replicate_numb_self (k := k + 1) σ (consTuple μ ν)
        · ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      rw [hm, hxs]
      change pbcgPhi k A μ ν (σ x) (σ y) ↔ pbcgPhi k A μ ν x y
      rcases h.phi_well_formed with hwf_supp | hwf_ext
      · rcases hwf_supp μ ν with hemp | ⟨hμ, γ, hsupp⟩
        · simp [hemp]
        · have hμ_eq : mkNumb ⟨(numbFin μ).val, lt_of_lt_of_le hμ
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = μ :=
            numbFin_injective (Fin.ext rfl)
          have hγ_mem : γ ∈ localPhiGroup k A ⟨(numbFin μ).val, hμ⟩ :=
            Subgroup.subset_closure ⟨ν, fun a b ↦ by
              rw [hμ_eq, hsupp a.val b.val]
              exact ⟨fun ⟨_, heq⟩ ↦ Subtype.ext heq, fun heq ↦ ⟨a.2, congrArg Subtype.val heq⟩⟩⟩
          have hcomm := (mem_subgroupCentre_iff.mp (hσ_cent ⟨(numbFin μ).val, hμ⟩)).2 γ hγ_mem
          rw [hsupp, hsupp]
          constructor
          · rintro ⟨hσx, heq⟩
            have hx : x ∈ colourClass k A (numbFin μ).val := (hσ_c x).symm.trans hσx
            refine ⟨hx, ?_⟩
            have hc := congrArg Subtype.val (Equiv.Perm.ext_iff.mp hcomm ⟨x, hx⟩)
            dsimp only [Equiv.Perm.coe_mul, Function.comp_apply, restrictColourPerm] at hc
            exact σ.injective (hc.symm.trans heq)
          · rintro ⟨hx, heq⟩
            have hσx : σ x ∈ colourClass k A (numbFin μ).val := (hσ_c x).trans hx
            refine ⟨hσx, ?_⟩
            have hc := congrArg Subtype.val (Equiv.Perm.ext_iff.mp hcomm ⟨x, hx⟩)
            dsimp only [Equiv.Perm.coe_mul, Function.comp_apply, restrictColourPerm] at hc
            exact hc.trans (congrArg σ heq)
      · rcases hwf_ext μ ν with hemp | ⟨hμ, γ, hext⟩
        · simp [hemp]
        · have hμ_eq : mkNumb ⟨(numbFin μ).val, lt_of_lt_of_le hμ
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = μ :=
            numbFin_injective (Fin.ext rfl)
          have hγ_mem : γ ∈ localPhiGroup k A ⟨(numbFin μ).val, hμ⟩ :=
            Subgroup.subset_closure ⟨ν, fun a b ↦ by
              rw [hμ_eq, hext a.val b.val, singleColourPerm_apply_same]
              exact Subtype.ext_iff.symm⟩
          have hcomm := (mem_subgroupCentre_iff.mp (hσ_cent ⟨(numbFin μ).val, hμ⟩)).2 γ hγ_mem
          rw [hext, hext]
          by_cases hx : x ∈ colourClass k A (numbFin μ).val
          · have hσx : σ x ∈ colourClass k A (numbFin μ).val := (hσ_c x).trans hx
            rw [singleColourPerm_apply_same h.isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ ⟨σ x, hσx⟩,
              singleColourPerm_apply_same h.isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ ⟨x, hx⟩]
            have hc := congrArg Subtype.val (Equiv.Perm.ext_iff.mp hcomm ⟨x, hx⟩)
            dsimp only [Equiv.Perm.coe_mul, Function.comp_apply, restrictColourPerm] at hc
            rw [show (γ ⟨σ x, hσx⟩).val = σ (γ ⟨x, hx⟩).val from hc]
            exact σ.injective.eq_iff
          · have hσx : σ x ∉ colourClass k A (numbFin μ).val :=
              fun hs ↦ hx ((hσ_c x).symm.trans hs)
            rw [singleColourPerm_apply_ne h.isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ hσx,
              singleColourPerm_apply_ne h.isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ hx]
            exact σ.injective.eq_iff

end Papers.arxiv_2609_00499
