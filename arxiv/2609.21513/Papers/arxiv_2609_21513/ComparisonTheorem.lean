module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_21513.SimplicialCylinder

/-!
# Continuous Comparison Theorem, Constant Corollary, and Cogroup Structure

This module formalizes the Continuous Comparison Theorem (Theorem 4.2) from Section 4
and the constant-resolution corollary (Corollary 5.1), cogroup structure on `F(S)`, and
simplicial kernel decomposition from Section 5 of `arXiv:2609.21513v2`:

* Theorem 4.2 (`continuous_comparison_exists`,
  `continuous_comparison_cylinder_homotopy`, `continuous_comparison_homotopy`,
  `continuous_comparison_equiv`): existence and simplicial homotopy uniqueness of extensions from
  an augmented based free simplicial object into a resolution, explicit simplicial homotopy
  operators `simplicialHomotopyOp` satisfying the standard face/degeneracy/augmentation identities,
  and simplicial homotopy equivalence between any two based free resolutions of isomorphic groups.
* Corollary 5.1 (`basedFree_resolution_homotopy_equiv_const`): any based free
  resolution `P_• → F(S)` is simplicially homotopy equivalent over `F(S)` to `Const(F(S))`.
* Section 5 cogroup structure on `F(S)` (`FreeObjCogroup`), the induced group structure on
  `F(S) ⟶ U` (`FreeObjCogroup.homGroup`), and the kernel decomposition
  `ker b_{n+1} = N_{n+1} Y ∩ ker d_{n+1}` (`ker_matchingMap_succ`).

## Main definitions

* `Papers.arxiv_2609_21513.stepCutHom` and `Papers.arxiv_2609_21513.simplicialHomotopyOp`:
  explicit simplicial homotopy operators `h_i^n = H_{n+1, τ_i} s_i : X_n ⟶ Y_{n+1}` extracted from
  a cylinder homotopy `H : C(X) ⟶ Y`.
* `Papers.arxiv_2609_21513.IsSimpliciallyHomotopicOver` and
  `Papers.arxiv_2609_21513.IsSimpliciallyHomotopyEquivOver`.
* `Papers.arxiv_2609_21513.constFreeAug`, `Papers.arxiv_2609_21513.constFreeGenFamily`, and
  `Papers.arxiv_2609_21513.constFreeBasisEquiv`: the constant simplicial resolution `Const(F(S))`.
* `Papers.arxiv_2609_21513.freeObjCounit`, `Papers.arxiv_2609_21513.FreeObjCogroup`, and
  `Papers.arxiv_2609_21513.FreeObjCogroup.homGroup`: cogroup structure on `F(S)` and induced
  group structure on `F(S) ⟶ U`.

## Main results

* `Papers.arxiv_2609_21513.continuous_comparison_exists`,
  `Papers.arxiv_2609_21513.continuous_comparison_cylinder_homotopy`,
  `Papers.arxiv_2609_21513.continuous_comparison_homotopy`, and
  `Papers.arxiv_2609_21513.continuous_comparison_equiv`: the continuous comparison theorem
  (Theorem 4.2).
* `Papers.arxiv_2609_21513.basedFree_resolution_homotopy_equiv_const`: simplicial homotopy
  equivalence of any based free resolution `P_• → F(S)` with `Const(F(S))` (Corollary 5.1).
* `Papers.arxiv_2609_21513.freeObjComul_coassoc`,
  `Papers.arxiv_2609_21513.freeObjComul_counit_left`,
  `Papers.arxiv_2609_21513.freeObjComul_counit_right`,
  `Papers.arxiv_2609_21513.freeObjComul_coinv_left`, and
  `Papers.arxiv_2609_21513.freeObjComul_coinv_right`: cogroup axioms for `F(S)`.
* `Papers.arxiv_2609_21513.ker_matchingMap_succ`: `ker b_{n+1} = N_{n+1} Y ∩ ker d_{n+1}`.

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 4 (Theorem 4.2):
    `continuous_comparison_exists`, `continuous_comparison_cylinder_homotopy`,
    `simplicialHomotopyOp`, `continuous_comparison_homotopy`, `continuous_comparison_equiv`.
  - Section 5 (Corollary 5.1, cogroup structure on `F(S)`, `ker b_n`):
    `constFreeAug`, `basedFree_resolution_homotopy_equiv_const`, `FreeObjCogroup`,
    `ker_matchingMap_succ`.
-/

public section

open CategoryTheory Simplicial Opposite

namespace Papers.arxiv_2609_21513

universe u v w

section ComparisonTheorem

variable {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)

/-- **Theorem 4.2 (Existence):**
Let `X_• → G` be an augmented based free simplicial object in `C`, `Y_• → H` a resolution, and
`α : G ⟶ H` a morphism. Then `α` extends to a morphism `f : X ⟶ Y` of augmented simplicial
objects. -/
theorem continuous_comparison_exists {X Y : SimplicialObject.Augmented C}
    (hX : BasedFreeSimplicialObj CStr X.left)
    (hY : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y))
    (α : X.right ⟶ Y.right) :
    ∃ f : X ⟶ Y, f.right = α := by
  obtain ⟨u, hright, _⟩ := simplicial_extension CStr (hX.toRelativeFreeExtension CStr) hY α
    (constTerminalTo CStr Y.left) (CStr.isInitial.hom_ext _ _)
  exact ⟨u, hright⟩

/-- **Theorem 4.2 (Cylinder homotopy):**
Any two extensions `f₀, f₁ : X ⟶ Y` over `α : X.right ⟶ Y.right` from an augmented based free
simplicial object `X` into a resolution `Y` are connected by a cylinder homotopy `H : C(X) ⟶ Y`
over `α` satisfying `H i_0 = f_0` and `H i_1 = f_1`. -/
theorem continuous_comparison_cylinder_homotopy {X Y : SimplicialObject.Augmented C}
    (hX : BasedFreeSimplicialObj CStr X.left)
    (hY : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y))
    (α : X.right ⟶ Y.right) (f₀ f₁ : X ⟶ Y) (hf₀ : f₀.right = α) (hf₁ : f₁.right = α) :
    ∃ H : cylinderAug CStr X ⟶ Y,
      H.right = α ∧
      cylinderInl CStr X.left ≫ H.left = f₀.left ∧
      cylinderInr CStr X.left ≫ H.left = f₁.left := by
  let a : coprodSimplicial CStr X.left X.left ⟶ Y.left :=
    coprodSimplicialDesc CStr f₀.left f₁.left
  have ha_aug : a.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌) =
      (cylinderEndpoints CStr X.left).app (op ⦋0⦌) ≫
        (cylinderAug CStr X).hom.app (op ⦋0⦌) ≫ α := by
    apply CStr.coprod_hom_ext
    · calc
        CStr.coprodInl (X.left _⦋0⦌) (X.left _⦋0⦌) ≫ a.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌)
          = (CStr.coprodInl (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
              CStr.coprodDesc (f₀.left.app (op ⦋0⦌)) (f₁.left.app (op ⦋0⦌))) ≫
              Y.hom.app (op ⦋0⦌) := (Category.assoc _ _ _).symm
        _ = f₀.left.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌) := by rw [CStr.coprodInl_desc]
        _ = X.hom.app (op ⦋0⦌) ≫ f₀.right := SimplicialObject.Augmented.w₀ f₀
        _ = X.hom.app (op ⦋0⦌) ≫ α := by rw [hf₀]
        _ = ((cylinderInl CStr X.left ≫ cylinderFold CStr X.left).app (op ⦋0⦌) ≫
              X.hom.app (op ⦋0⦌)) ≫ α := by
            rw [cylinderInl_comp_cylinderFold, NatTrans.id_app, Category.id_comp]
        _ = (CStr.coprodInl (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
              (cylinderEndpoints CStr X.left).app (op ⦋0⦌)) ≫
              (cylinderAug CStr X).hom.app (op ⦋0⦌) ≫ α := by
            have h1 : CStr.coprodInl (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
                (cylinderEndpoints CStr X.left).app (op ⦋0⦌) =
                (cylinderInl CStr X.left).app (op ⦋0⦌) := CStr.coprodInl_desc _ _
            rw [h1, cylinderAug_hom, NatTrans.comp_app, NatTrans.comp_app,
              Category.assoc, Category.assoc]
            exact congrArg ((cylinderInl CStr X.left).app (op ⦋0⦌) ≫ ·)
              (Category.assoc ((cylinderFold CStr X.left).app (op ⦋0⦌))
                (X.hom.app (op ⦋0⦌)) α).symm
        _ = CStr.coprodInl (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
              (cylinderEndpoints CStr X.left).app (op ⦋0⦌) ≫
              (cylinderAug CStr X).hom.app (op ⦋0⦌) ≫ α := Category.assoc _ _ _
    · calc
        CStr.coprodInr (X.left _⦋0⦌) (X.left _⦋0⦌) ≫ a.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌)
          = (CStr.coprodInr (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
              CStr.coprodDesc (f₀.left.app (op ⦋0⦌)) (f₁.left.app (op ⦋0⦌))) ≫
              Y.hom.app (op ⦋0⦌) := (Category.assoc _ _ _).symm
        _ = f₁.left.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌) := by rw [CStr.coprodInr_desc]
        _ = X.hom.app (op ⦋0⦌) ≫ f₁.right := SimplicialObject.Augmented.w₀ f₁
        _ = X.hom.app (op ⦋0⦌) ≫ α := by rw [hf₁]
        _ = ((cylinderInr CStr X.left ≫ cylinderFold CStr X.left).app (op ⦋0⦌) ≫
              X.hom.app (op ⦋0⦌)) ≫ α := by
            rw [cylinderInr_comp_cylinderFold, NatTrans.id_app, Category.id_comp]
        _ = (CStr.coprodInr (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
              (cylinderEndpoints CStr X.left).app (op ⦋0⦌)) ≫
              (cylinderAug CStr X).hom.app (op ⦋0⦌) ≫ α := by
            have h1 : CStr.coprodInr (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
                (cylinderEndpoints CStr X.left).app (op ⦋0⦌) =
                (cylinderInr CStr X.left).app (op ⦋0⦌) := CStr.coprodInr_desc _ _
            rw [h1, cylinderAug_hom, NatTrans.comp_app, NatTrans.comp_app,
              Category.assoc, Category.assoc]
            exact congrArg ((cylinderInr CStr X.left).app (op ⦋0⦌) ≫ ·)
              (Category.assoc ((cylinderFold CStr X.left).app (op ⦋0⦌))
                (X.hom.app (op ⦋0⦌)) α).symm
        _ = CStr.coprodInr (X.left _⦋0⦌) (X.left _⦋0⦌) ≫
              (cylinderEndpoints CStr X.left).app (op ⦋0⦌) ≫
              (cylinderAug CStr X).hom.app (op ⦋0⦌) ≫ α := Category.assoc _ _ _
  obtain ⟨H, hHright, hHext⟩ := simplicial_extension (B := cylinderAug CStr X) CStr
    (cylinderRelativeFreeExtension CStr hX) hY α a ha_aug
  refine ⟨H, hHright, ?_, ?_⟩
  · calc
      cylinderInl CStr X.left ≫ H.left =
          (coprodSimplicialInl CStr X.left X.left ≫ cylinderEndpoints CStr X.left) ≫ H.left := by
        rw [coprodSimplicialInl_comp_cylinderEndpoints]
      _ = coprodSimplicialInl CStr X.left X.left ≫
            (cylinderEndpoints CStr X.left ≫ H.left) := Category.assoc _ _ _
      _ = coprodSimplicialInl CStr X.left X.left ≫ a :=
            congrArg (coprodSimplicialInl CStr X.left X.left ≫ ·) hHext
      _ = f₀.left := coprodSimplicialInl_desc CStr f₀.left f₁.left
  · calc
      cylinderInr CStr X.left ≫ H.left =
          (coprodSimplicialInr CStr X.left X.left ≫ cylinderEndpoints CStr X.left) ≫ H.left := by
        rw [coprodSimplicialInr_comp_cylinderEndpoints]
      _ = coprodSimplicialInr CStr X.left X.left ≫
            (cylinderEndpoints CStr X.left ≫ H.left) := Category.assoc _ _ _
      _ = coprodSimplicialInr CStr X.left X.left ≫ a :=
            congrArg (coprodSimplicialInr CStr X.left X.left ≫ ·) hHext
      _ = f₁.left := coprodSimplicialInr_desc CStr f₀.left f₁.left

/-- The step-cut operator `τ_i : [n + 1] → [1]` taking value `0` on `0, …, i` and `1` on
`i + 1, …, n + 1`. -/
@[expose]
def stepCutHom (n : ℕ) (i : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun k ↦ if k.val ≤ i.val then 0 else 1
      monotone' := fun a b hab ↦ by
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le 1
        · exact absurd (le_trans (Fin.le_iff_val_le_val.mp hab) hb) ha
        · exact le_rfl }

/-- Canonical coproduct inclusion `X_n ⟶ C(X)_n` indexed by `τ : [n] → [1]`. -/
abbrev cylinderCoprodι {X : SimplicialObject.Augmented C} (n : ℕ)
    (τ : ⦋n⦌ ⟶ ⦋1⦌) : X.left _⦋n⦌ ⟶ (cylinderAug CStr X).left _⦋n⦌ :=
  CStr.finCoprodι (fun _ : CylinderIdx n ↦ X.left _⦋n⦌) (CylinderIdx.mk τ)

private lemma cylinderCoprodι_map {X : SimplicialObject.Augmented C} {n k : ℕ}
    (τ : ⦋n⦌ ⟶ ⦋1⦌) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    cylinderCoprodι CStr n τ ≫ (cylinderAug CStr X).left.map θ.op =
      X.left.map θ.op ≫ cylinderCoprodι CStr k (θ ≫ τ) :=
  CStr.finCoprodι_desc _ _

private lemma cylinderCoprodι_hom {X : SimplicialObject.Augmented C} (n : ℕ)
    (τ : ⦋n⦌ ⟶ ⦋1⦌) :
    cylinderCoprodι CStr n τ ≫ (cylinderAug CStr X).hom.app (op ⦋n⦌) =
      X.hom.app (op ⦋n⦌) := by
  simp only [cylinderAug_hom, cylinderAug_left, cylinderAug_right, NatTrans.comp_app,
    cylinderFold_app, ← Category.assoc, CStr.finCoprodι_desc, Category.id_comp]

/-- Explicit simplicial homotopy operator `h_i^n = H_{n+1, τ_i} ∘ s_i : X_n ⟶ Y_{n+1}` in `C`
extracted from a cylinder homotopy `H : C(X) ⟶ Y`. -/
@[expose]
def simplicialHomotopyOp {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (n : ℕ) (i : Fin (n + 1)) :
    X.left _⦋n⦌ ⟶ Y.left _⦋n + 1⦌ :=
  X.left.σ i ≫ cylinderCoprodι CStr (n + 1) (stepCutHom n i) ≫ H.left.app (op ⦋n + 1⦌)

private lemma simplicialHomotopyOp_comp_map {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (n k : ℕ) (i : Fin (n + 1)) (θ : ⦋k⦌ ⟶ ⦋n + 1⦌) :
    simplicialHomotopyOp CStr H n i ≫ Y.left.map θ.op =
      X.left.σ i ≫ X.left.map θ.op ≫
        cylinderCoprodι CStr k (θ ≫ stepCutHom n i) ≫
        H.left.app (op ⦋k⦌) := by
  dsimp only [simplicialHomotopyOp]
  rw [Category.assoc (X.left.σ i), Category.assoc (cylinderCoprodι CStr _ _),
    ← H.left.naturality θ.op, ← Category.assoc (cylinderCoprodι CStr _ _),
    cylinderCoprodι_map, Category.assoc]

/-- Simplicial homotopy identity `d_0 h_0 = f_1`. -/
theorem simplicialHomotopyOp_zero_face_zero {X Y : SimplicialObject.Augmented C}
    {f₁ : X ⟶ Y} {H : cylinderAug CStr X ⟶ Y}
    (hf₁ : cylinderInr CStr X.left ≫ H.left = f₁.left) (n : ℕ) :
    simplicialHomotopyOp CStr H n ⟨0, Nat.zero_lt_succ n⟩ ≫ Y.left.δ (n := n) 0 =
      f₁.left.app (op ⦋n⦌) := by
  have hτ : SimplexCategory.δ (n := n) 0 ≫ stepCutHom n ⟨0, Nat.zero_lt_succ n⟩ =
      constOneHom n := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    simp [stepCutHom, constOneHom_apply, SimplexCategory.δ]
  change simplicialHomotopyOp CStr H n ⟨0, Nat.zero_lt_succ n⟩ ≫
    Y.left.map (SimplexCategory.δ (n := n) 0).op = f₁.left.app (op ⦋n⦌)
  rw [simplicialHomotopyOp_comp_map, hτ, ← Category.assoc]
  have hσδ : X.left.σ ⟨0, Nat.zero_lt_succ n⟩ ≫ X.left.δ (n := n) 0 = 𝟙 (X.left _⦋n⦌) :=
    X.left.δ_comp_σ_self (i := ⟨0, Nat.zero_lt_succ n⟩)
  change X.left.σ ⟨0, Nat.zero_lt_succ n⟩ ≫ X.left.map (SimplexCategory.δ (n := n) 0).op =
    𝟙 (X.left _⦋n⦌) at hσδ
  rw [hσδ, Category.id_comp]
  exact congrFun (congrArg NatTrans.app hf₁) (op ⦋n⦌)

/-- Simplicial homotopy identity `d_{n+1} h_n = f_0`. -/
theorem simplicialHomotopyOp_last_face_last {X Y : SimplicialObject.Augmented C}
    {f₀ : X ⟶ Y} {H : cylinderAug CStr X ⟶ Y}
    (hf₀ : cylinderInl CStr X.left ≫ H.left = f₀.left) (n : ℕ) :
    simplicialHomotopyOp CStr H n (Fin.last n) ≫ Y.left.δ (n := n) (Fin.last (n + 1)) =
      f₀.left.app (op ⦋n⦌) := by
  have hτ : SimplexCategory.δ (n := n) (Fin.last (n + 1)) ≫ stepCutHom n (Fin.last n) =
      constZeroHom n := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    simp [stepCutHom, constZeroHom_apply, SimplexCategory.δ, hk]
  change simplicialHomotopyOp CStr H n (Fin.last n) ≫
    Y.left.map (SimplexCategory.δ (n := n) (Fin.last (n + 1))).op = f₀.left.app (op ⦋n⦌)
  rw [simplicialHomotopyOp_comp_map, hτ, ← Category.assoc]
  have hσδ : X.left.σ (Fin.last n) ≫ X.left.δ (n := n) (Fin.last (n + 1)) = 𝟙 (X.left _⦋n⦌) :=
    X.left.δ_comp_σ_succ (i := Fin.last n)
  change X.left.σ (Fin.last n) ≫ X.left.map (SimplexCategory.δ (n := n) (Fin.last (n + 1))).op =
    𝟙 (X.left _⦋n⦌) at hσδ
  rw [hσδ, Category.id_comp]
  exact congrFun (congrArg NatTrans.app hf₀) (op ⦋n⦌)

/-- Simplicial homotopy identity `d_j h_i = h_{i-1} d_j` for `j < i`. -/
theorem simplicialHomotopyOp_face_lt {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (m : ℕ) (i j : Fin (m + 2)) (hij : j < i) :
    simplicialHomotopyOp CStr H (m + 1) i ≫ Y.left.δ (n := m + 1) j.castSucc =
      X.left.δ (n := m) j ≫ simplicialHomotopyOp CStr H m ⟨i.val - 1, by omega⟩ := by
  have hτ : SimplexCategory.δ (n := m + 1) j.castSucc ≫ stepCutHom (m + 1) i =
      stepCutHom m ⟨i.val - 1, by omega⟩ := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    change (if (j.castSucc.succAbove k).val ≤ i.val then (0 : Fin 2) else 1) =
      (if k.val ≤ i.val - 1 then (0 : Fin 2) else 1)
    have hij_val : j.val < i.val := Fin.lt_def.mp hij
    by_cases hk : k.castSucc < j.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
      have hk_val : k.val < j.val := Fin.lt_def.mp hk
      dsimp only [Fin.val_castSucc]
      split_ifs <;> omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hk)]
      have hk_val : j.val ≤ k.val := Fin.le_iff_val_le_val.mp (le_of_not_gt hk)
      dsimp only [Fin.val_succ]
      split_ifs <;> omega
  change simplicialHomotopyOp CStr H (m + 1) i ≫
    Y.left.map (SimplexCategory.δ (n := m + 1) j.castSucc).op = _
  rw [simplicialHomotopyOp_comp_map, hτ, ← Category.assoc]
  have hle : j ≤ (⟨i.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by
    simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]; have := Fin.lt_def.mp hij; omega
  have hσδ : X.left.σ i ≫ X.left.δ (n := m + 1) j.castSucc =
      X.left.δ (n := m) j ≫ X.left.σ ⟨i.val - 1, by omega⟩ := by
    have h := X.left.δ_comp_σ_of_le (n := m) hle
    have hi_eq : (⟨i.val - 1, by omega⟩ : Fin (m + 1)).succ = i := by
      ext; simp; have := Fin.lt_def.mp hij; omega
    rwa [hi_eq] at h
  change X.left.σ i ≫ X.left.map (SimplexCategory.δ (n := m + 1) j.castSucc).op =
    X.left.δ (n := m) j ≫ X.left.σ ⟨i.val - 1, by omega⟩ at hσδ
  rw [hσδ, Category.assoc]
  dsimp only [simplicialHomotopyOp]

/-- Simplicial homotopy identity `d_{j+1} h_i = h_i d_j` for `i < j`. -/
theorem simplicialHomotopyOp_face_gt {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (m : ℕ) (i : Fin (m + 1)) (j : Fin (m + 2))
    (hij : i.castSucc < j) :
    simplicialHomotopyOp CStr H (m + 1) i.castSucc ≫ Y.left.δ (n := m + 1) j.succ =
      X.left.δ (n := m) j ≫ simplicialHomotopyOp CStr H m i := by
  have hτ : SimplexCategory.δ (n := m + 1) j.succ ≫ stepCutHom (m + 1) i.castSucc =
      stepCutHom m i := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    change (if (j.succ.succAbove k).val ≤ i.castSucc.val then (0 : Fin 2) else 1) =
      (if k.val ≤ i.val then (0 : Fin 2) else 1)
    have hij_val : i.val < j.val := Fin.lt_def.mp hij
    by_cases hk : k.castSucc < j.succ
    · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
      have hk_val : k.val < j.val + 1 := Fin.lt_def.mp hk
      dsimp only [Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hk)]
      have hk_val : j.val + 1 ≤ k.val := Fin.le_iff_val_le_val.mp (le_of_not_gt hk)
      dsimp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  change simplicialHomotopyOp CStr H (m + 1) i.castSucc ≫
    Y.left.map (SimplexCategory.δ (n := m + 1) j.succ).op = _
  rw [simplicialHomotopyOp_comp_map, hτ, ← Category.assoc]
  have hσδ : X.left.σ i.castSucc ≫ X.left.δ (n := m + 1) j.succ =
      X.left.δ (n := m) j ≫ X.left.σ i :=
    X.left.δ_comp_σ_of_gt (n := m) hij
  change X.left.σ i.castSucc ≫ X.left.map (SimplexCategory.δ (n := m + 1) j.succ).op =
    X.left.δ (n := m) j ≫ X.left.σ i at hσδ
  rw [hσδ, Category.assoc]
  dsimp only [simplicialHomotopyOp]

/-- Simplicial homotopy identity `d_{i+1} h_i = d_{i+1} h_{i+1}` for `i < n`. -/
theorem simplicialHomotopyOp_face_eq {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (n : ℕ) (i : Fin (n + 1)) (hi : i.val < n) :
    simplicialHomotopyOp CStr H n i ≫ Y.left.δ (n := n) i.succ =
      simplicialHomotopyOp CStr H n ⟨i.val + 1, by omega⟩ ≫ Y.left.δ (n := n) i.succ := by
  have hτ : SimplexCategory.δ (n := n) i.succ ≫ stepCutHom n i =
      SimplexCategory.δ (n := n) i.succ ≫ stepCutHom n ⟨i.val + 1, by omega⟩ := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    change (if (i.succ.succAbove k).val ≤ i.val then (0 : Fin 2) else 1) =
      (if (i.succ.succAbove k).val ≤ i.val + 1 then (0 : Fin 2) else 1)
    by_cases hk : k.castSucc < i.succ
    · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
      have hk_val : k.val < i.val + 1 := Fin.lt_def.mp hk
      dsimp only [Fin.val_castSucc]
      split_ifs <;> omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hk)]
      have hk_val : i.val + 1 ≤ k.val := Fin.le_iff_val_le_val.mp (le_of_not_gt hk)
      dsimp only [Fin.val_succ]
      split_ifs <;> omega
  have hσδ₁ : X.left.σ i ≫ X.left.δ (n := n) i.succ = 𝟙 (X.left _⦋n⦌) :=
    X.left.δ_comp_σ_succ (i := i)
  have hi_cast : (⟨i.val + 1, by omega⟩ : Fin (n + 1)).castSucc = i.succ := by
    ext; simp
  have hσδ₂ : X.left.σ ⟨i.val + 1, by omega⟩ ≫ X.left.δ (n := n) i.succ = 𝟙 (X.left _⦋n⦌) := by
    rw [← hi_cast]
    exact X.left.δ_comp_σ_self (i := ⟨i.val + 1, by omega⟩)
  change X.left.σ i ≫ X.left.map (SimplexCategory.δ (n := n) i.succ).op =
    𝟙 (X.left _⦋n⦌) at hσδ₁
  change X.left.σ ⟨i.val + 1, by omega⟩ ≫ X.left.map (SimplexCategory.δ (n := n) i.succ).op =
    𝟙 (X.left _⦋n⦌) at hσδ₂
  change simplicialHomotopyOp CStr H n i ≫ Y.left.map (SimplexCategory.δ (n := n) i.succ).op =
    simplicialHomotopyOp CStr H n ⟨i.val + 1, by omega⟩ ≫
      Y.left.map (SimplexCategory.δ (n := n) i.succ).op
  rw [simplicialHomotopyOp_comp_map, hτ, simplicialHomotopyOp_comp_map]
  conv_lhs => rw [← Category.assoc, hσδ₁]
  conv_rhs => rw [← Category.assoc, hσδ₂]

/-- Simplicial homotopy identity `s_j h_i = h_{i+1} s_j` for `j ≤ i`. -/
theorem simplicialHomotopyOp_degen_le {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (n : ℕ) (i j : Fin (n + 1)) (hij : j ≤ i) :
    simplicialHomotopyOp CStr H n i ≫ Y.left.σ (n := n + 1) j.castSucc =
      X.left.σ (n := n) j ≫ simplicialHomotopyOp CStr H (n + 1) i.succ := by
  have hτ : SimplexCategory.σ (n := n + 1) j.castSucc ≫ stepCutHom n i =
      stepCutHom (n + 1) i.succ := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    change (if (j.castSucc.predAbove k).val ≤ i.val then (0 : Fin 2) else 1) =
      (if k.val ≤ i.succ.val then (0 : Fin 2) else 1)
    have hji : j.val ≤ i.val := Fin.le_iff_val_le_val.mp hij
    by_cases hk : k ≤ j.castSucc.castSucc
    · rw [Fin.predAbove_of_le_castSucc _ _ hk]
      have hk_val : k.val ≤ j.val := Fin.le_iff_val_le_val.mp hk
      change (if k.val ≤ i.val then (0 : Fin 2) else 1) =
        (if k.val ≤ i.val + 1 then (0 : Fin 2) else 1)
      split_ifs <;> omega
    · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hk)]
      have hk_val : j.val < k.val := Fin.lt_def.mp (lt_of_not_ge hk)
      rcases k with ⟨_ | kv, hkv⟩
      · dsimp only at hk_val; omega
      · dsimp only at hk_val
        change (if kv ≤ i.val then (0 : Fin 2) else 1) =
          (if kv + 1 ≤ i.val + 1 then (0 : Fin 2) else 1)
        split_ifs <;> omega
  change simplicialHomotopyOp CStr H n i ≫
    Y.left.map (SimplexCategory.σ (n := n + 1) j.castSucc).op = _
  rw [simplicialHomotopyOp_comp_map, hτ, ← Category.assoc]
  have hσσ : X.left.σ i ≫ X.left.σ (n := n + 1) j.castSucc =
      X.left.σ (n := n) j ≫ X.left.σ i.succ :=
    X.left.σ_comp_σ (n := n) hij
  change X.left.σ i ≫ X.left.map (SimplexCategory.σ (n := n + 1) j.castSucc).op =
    X.left.σ (n := n) j ≫ X.left.σ i.succ at hσσ
  rw [hσσ, Category.assoc]
  dsimp only [simplicialHomotopyOp]

/-- Simplicial homotopy identity `s_{j+1} h_i = h_i s_j` for `i ≤ j`. -/
theorem simplicialHomotopyOp_degen_gt {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    simplicialHomotopyOp CStr H n i ≫ Y.left.σ (n := n + 1) j.succ =
      X.left.σ (n := n) j ≫ simplicialHomotopyOp CStr H (n + 1) i.castSucc := by
  have hτ : SimplexCategory.σ (n := n + 1) j.succ ≫ stepCutHom n i =
      stepCutHom (n + 1) i.castSucc := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k
    change (if (j.succ.predAbove k).val ≤ i.val then (0 : Fin 2) else 1) =
      (if k.val ≤ i.castSucc.val then (0 : Fin 2) else 1)
    have hji : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
    by_cases hk : k ≤ j.succ.castSucc
    · rw [Fin.predAbove_of_le_castSucc _ _ hk]
      have hk_val : k.val ≤ j.val + 1 := Fin.le_iff_val_le_val.mp hk
      change (if k.val ≤ i.val then (0 : Fin 2) else 1) =
        (if k.val ≤ i.val then (0 : Fin 2) else 1)
      rfl
    · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hk)]
      have hk_val : j.val + 1 < k.val := Fin.lt_def.mp (lt_of_not_ge hk)
      rcases k with ⟨_ | kv, hkv⟩
      · dsimp only at hk_val; omega
      · dsimp only at hk_val
        change (if kv ≤ i.val then (0 : Fin 2) else 1) =
          (if kv + 1 ≤ i.val then (0 : Fin 2) else 1)
        split_ifs <;> omega
  change simplicialHomotopyOp CStr H n i ≫
    Y.left.map (SimplexCategory.σ (n := n + 1) j.succ).op = _
  rw [simplicialHomotopyOp_comp_map, hτ, ← Category.assoc]
  have hσσ : X.left.σ i ≫ X.left.σ (n := n + 1) j.succ =
      X.left.σ (n := n) j ≫ X.left.σ i.castSucc :=
    (X.left.σ_comp_σ (n := n) hij).symm
  change X.left.σ i ≫ X.left.map (SimplexCategory.σ (n := n + 1) j.succ).op =
    X.left.σ (n := n) j ≫ X.left.σ i.castSucc at hσσ
  rw [hσσ, Category.assoc]
  dsimp only [simplicialHomotopyOp]

/-- Augmentation compatibility `ε_Y ∘ h_0^0 = α ∘ ε_X` of the simplicial homotopy operator. -/
theorem simplicialHomotopyOp_zero_comp_hom {X Y : SimplicialObject.Augmented C}
    (H : cylinderAug CStr X ⟶ Y) :
    simplicialHomotopyOp CStr H 0 0 ≫ Y.hom.app (op ⦋1⦌) = X.hom.app (op ⦋0⦌) ≫ H.right := by
  have hnat : X.left.σ (0 : Fin 1) ≫ X.hom.app (op ⦋1⦌) = X.hom.app (op ⦋0⦌) := by
    have h := X.hom.naturality (SimplexCategory.σ (0 : Fin 1)).op
    simp only [Functor.id_obj, Functor.const_obj_obj, Functor.const_obj_map,
      Category.comp_id] at h
    exact h
  have hw : H.left.app (op ⦋1⦌) ≫ Y.hom.app (op ⦋1⦌) =
      (cylinderAug CStr X).hom.app (op ⦋1⦌) ≫ H.right := by
    have h := NatTrans.congr_app H.w (op ⦋1⦌)
    simp only [NatTrans.comp_app, Functor.id_obj, Functor.id_map, Functor.const_obj_obj] at h
    exact h
  calc
    simplicialHomotopyOp CStr H 0 0 ≫ Y.hom.app (op ⦋1⦌)
      = X.left.σ (0 : Fin 1) ≫ cylinderCoprodι CStr 1 (stepCutHom 0 0) ≫
          (H.left.app (op ⦋1⦌) ≫ Y.hom.app (op ⦋1⦌)) := by
        dsimp only [simplicialHomotopyOp]; rw [Category.assoc, Category.assoc]
    _ = X.left.σ (0 : Fin 1) ≫
          (cylinderCoprodι CStr 1 (stepCutHom 0 0) ≫
            (cylinderAug CStr X).hom.app (op ⦋1⦌)) ≫ H.right := by
        rw [hw, Category.assoc]
    _ = (X.left.σ (0 : Fin 1) ≫ X.hom.app (op ⦋1⦌)) ≫ H.right := by
        rw [cylinderCoprodι_hom]
        exact (Category.assoc (X.left.σ (0 : Fin 1)) (X.hom.app (op ⦋1⦌)) H.right).symm
    _ = X.hom.app (op ⦋0⦌) ≫ H.right := by
        rw [hnat]

/-- Two morphisms `f₀, f₁ : X ⟶ Y` of augmented simplicial objects in `C` are simplicially
homotopic over `α : X.right ⟶ Y.right` if both lie over `α` and admit a cylinder homotopy
`H : C(X) ⟶ Y` over `α` restricting to `f₀` and `f₁` at the endpoints. -/
@[expose]
def IsSimpliciallyHomotopicOver {X Y : SimplicialObject.Augmented C}
    (f₀ f₁ : X ⟶ Y) (α : X.right ⟶ Y.right) : Prop :=
  f₀.right = α ∧ f₁.right = α ∧
    ∃ H : cylinderAug CStr X ⟶ Y,
      H.right = α ∧
      cylinderInl CStr X.left ≫ H.left = f₀.left ∧
      cylinderInr CStr X.left ≫ H.left = f₁.left

/-- Two augmented simplicial objects `X, Y` in `C` are simplicially homotopy equivalent over an
isomorphism `hα : X.right ≅ Y.right` if there exist inverse morphisms `f : X ⟶ Y` and `g : Y ⟶ X`
over `hα` whose composites are simplicially homotopic to the identities. -/
@[expose]
def IsSimpliciallyHomotopyEquivOver {X Y : SimplicialObject.Augmented C}
    (hα : X.right ≅ Y.right) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X),
    f.right = hα.hom ∧ g.right = hα.inv ∧
    IsSimpliciallyHomotopicOver CStr (f ≫ g) (𝟙 X) (𝟙 X.right) ∧
    IsSimpliciallyHomotopicOver CStr (g ≫ f) (𝟙 Y) (𝟙 Y.right)

/-- **Theorem 4.2 (Simplicial homotopy):**
Any two extensions `f₀, f₁ : X ⟶ Y` over `α` from an augmented based free simplicial object `X`
into a resolution `Y` are simplicially homotopic over `α`, with explicit homotopy operators
in `C`. -/
theorem continuous_comparison_homotopy {X Y : SimplicialObject.Augmented C}
    (hX : BasedFreeSimplicialObj CStr X.left)
    (hY : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y))
    (α : X.right ⟶ Y.right) (f₀ f₁ : X ⟶ Y) (hf₀ : f₀.right = α) (hf₁ : f₁.right = α) :
    IsSimpliciallyHomotopicOver CStr f₀ f₁ α :=
  ⟨hf₀, hf₁, continuous_comparison_cylinder_homotopy CStr hX hY α f₀ f₁ hf₀ hf₁⟩

/-- **Theorem 4.2 (Simplicial homotopy equivalence):**
Any two augmented based free resolutions `X, Y` of isomorphic groups `hα : X.right ≅ Y.right`
(in particular, of the same group `G` via `Iso.refl G`) are simplicially homotopy equivalent
over `hα`. -/
theorem continuous_comparison_equiv {X Y : SimplicialObject.Augmented C}
    (hX : BasedFreeSimplicialObj CStr X.left)
    (hXres : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj X))
    (hY : BasedFreeSimplicialObj CStr Y.left)
    (hYres : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y))
    (hα : X.right ≅ Y.right) :
    IsSimpliciallyHomotopyEquivOver CStr hα := by
  obtain ⟨f, hf⟩ := continuous_comparison_exists CStr hX hYres hα.hom
  obtain ⟨g, hg⟩ := continuous_comparison_exists CStr hY hXres hα.inv
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · exact continuous_comparison_homotopy CStr hX hXres (𝟙 X.right) (f ≫ g) (𝟙 X)
      (by simp [hf, hg]) rfl
  · exact continuous_comparison_homotopy CStr hY hYres (𝟙 Y.right) (g ≫ f) (𝟙 Y)
      (by simp [hg, hf]) rfl

end ComparisonTheorem

section ConstantCorollary

variable {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)

/-- The constant augmented simplicial object `Const(F(S))` with identity augmentation. -/
@[expose]
def constFreeAug (S : Type w) : SimplicialObject.Augmented C where
  left := (SimplicialObject.const C).obj (CStr.freeObj S)
  right := CStr.freeObj S
  hom := 𝟙 ((SimplicialObject.const C).obj (CStr.freeObj S))

/-- Nondegenerate generator family `(S, ∅, ∅, …)` of `Const(F(S))`. -/
@[expose]
def constFreeGenFamily (S : Type w) : ℕ → Type w
  | 0 => S
  | _ + 1 => PEmpty

/-- Canonical basis equivalence `FreeBasisIdx (constFreeGenFamily S) n ≃ S`. -/
@[expose]
def constFreeBasisEquiv (S : Type w) (n : ℕ) :
    FreeBasisIdx (constFreeGenFamily S) n ≃ S where
  toFun
    | ⟨⟨0, _⟩, _, s⟩ => s
    | ⟨⟨_ + 1, _⟩, _, e⟩ => PEmpty.elim e
  invFun s :=
    ⟨⟨0, Nat.zero_le n⟩,
      ⟨SimplexCategory.const ⦋n⦌ ⦋0⦌ 0, fun y ↦ ⟨0, by
        rcases y with ⟨val, hval⟩
        ext
        dsimp only [SimplexCategory.len_mk] at hval ⊢
        omega⟩⟩, s⟩
  left_inv
    | ⟨⟨0, hm⟩, σ, s⟩ => by
      have hσ : σ = ⟨SimplexCategory.const ⦋n⦌ ⦋0⦌ 0, fun y ↦ ⟨0, by
          rcases y with ⟨val, hval⟩
          ext
          dsimp only [SimplexCategory.len_mk] at hval ⊢
          omega⟩⟩ := by
        apply SimplexSurj.ext; apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
        have hi := (σ.1.toOrderHom i).isLt
        simp only [SimplexCategory.len_mk] at hi
        ext; dsimp [SimplexCategory.const]; omega
      subst hσ; rfl
    | ⟨⟨_ + 1, _⟩, _, e⟩ => PEmpty.elim e
  right_inv _ := rfl

/-- `Const(F(S))` is a based free simplicial object with `S_0 = S` and `S_n = ∅` for `n > 0`. -/
@[expose]
def constFreeAugBasedFree (S : Type w) :
    BasedFreeSimplicialObj CStr (constFreeAug CStr S).left where
  S := constFreeGenFamily S
  basisIso n := (CStr.freeObjCongr (constFreeBasisEquiv S n)).symm
  map_basisGen {k n m q} hm σ e θ ρ ι hfac := by
    cases m with
    | zero =>
      obtain rfl : q = 0 := Nat.eq_zero_of_le_zero ι.le
      have hid_map : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b),
          CStr.forgetGrp.map ((constFreeAug CStr S).left.map f) =
            𝟙 (CStr.forgetGrp.obj (CStr.freeObj S)) :=
        fun _ ↦ CStr.forgetGrp.map_id (CStr.freeObj S)
      rw [hid_map θ.op, hid_map ι.1.op, hid_map ρ.1.op]
      exact congrArg (ConcreteCategory.hom (𝟙 (CStr.forgetGrp.obj (CStr.freeObj S))))
        ((CStr.freeObjCongr_gen (constFreeBasisEquiv S n) ⟨⟨0, hm⟩, ⟨σ, e⟩⟩).trans
          (CStr.freeObjCongr_gen (constFreeBasisEquiv S 0)
            ⟨⟨0, Nat.zero_le 0⟩, ⟨SimplexSurj.id 0, e⟩⟩).symm)
    | succ m' => exact PEmpty.elim e

/-- Every matching map of `Const(F(S))` is an isomorphism, so `Const(F(S))` is a resolution. -/
theorem constFreeAug_isResolution (S : Type w) :
    IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj
        (constFreeAug CStr S)) := by
  have hface : ∀ (n : ℕ) (i : Fin (n + 2)) (z :
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj
        (constFreeAug CStr S)).left _⦋n + 1⦌),
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj
        (constFreeAug CStr S)).left.δ i z = z := by
    intro n i z
    have hid_δ : CStr.forgetGrp.map ((constFreeAug CStr S).left.δ i) =
        𝟙 (CStr.forgetGrp.obj (CStr.freeObj S)) :=
      CStr.forgetGrp.map_id (CStr.freeObj S)
    change CStr.forgetGrp.map ((constFreeAug CStr S).left.δ i) z = z
    rw [hid_δ]
    rfl
  have hid_aug : CStr.forgetGrp.map ((constFreeAug CStr S).hom.app (op ⦋0⦌)) =
      𝟙 (CStr.forgetGrp.obj (CStr.freeObj S)) :=
    CStr.forgetGrp.map_id (CStr.freeObj S)
  refine ⟨fun y ↦ ⟨y, by
    rw [augHom_def]
    change CStr.forgetGrp.map ((constFreeAug CStr S).hom.app (op ⦋0⦌)) y = y
    rw [hid_aug]
    rfl⟩, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rintro ⟨y, hy⟩
    refine ⟨y 0, Subtype.ext (funext fun i ↦ ?_)⟩
    change (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj
      (constFreeAug CStr S)).left.δ i (y 0) = y i
    rw [hface 0 i (y 0)]
    fin_cases i
    · rfl
    · have hy0 : CStr.forgetGrp.map ((constFreeAug CStr S).hom.app (op ⦋0⦌)) (y 0) =
          CStr.forgetGrp.map ((constFreeAug CStr S).hom.app (op ⦋0⦌)) (y 1) := hy
      rw [hid_aug] at hy0
      exact hy0
  | succ k =>
    rintro ⟨y, hy⟩
    refine ⟨y 0, Subtype.ext (funext fun i ↦ ?_)⟩
    change (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj
      (constFreeAug CStr S)).left.δ i (y 0) = y i
    rw [hface (k + 1) i (y 0)]
    by_cases hi : i = 0
    · subst hi; rfl
    · have hpos : (0 : Fin (k + 3)) < i := Fin.pos_iff_ne_zero.mpr hi
      have h := hy 0 i hpos
      rw [hface k _ (y i), hface k _ (y 0)] at h
      exact h.symm

/-- **Corollary 5.1:** Every augmented based free resolution `P_• → F(S)` in `C`
is simplicially homotopy equivalent over `F(S)` to `Const(F(S))`. -/
theorem basedFree_resolution_homotopy_equiv_const (S : Type w)
    {P : SimplicialObject.Augmented C} (hP : BasedFreeSimplicialObj CStr P.left)
    (hPres : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj P))
    (hEq : P.right = CStr.freeObj S) :
    IsSimpliciallyHomotopyEquivOver CStr
      (eqToIso (show P.right = (constFreeAug CStr S).right from hEq)) :=
  continuous_comparison_equiv CStr hP hPres
    (constFreeAugBasedFree CStr S) (constFreeAug_isResolution CStr S)
    (eqToIso (show P.right = (constFreeAug CStr S).right from hEq))

end ConstantCorollary

section CogroupAndKernel

/-- Counit `F(S) ⟶ 1` of the free object `F(S)`. -/
@[expose]
def freeObjCounit {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)
    (S : Type w) : CStr.freeObj S ⟶ CStr.terminalObj :=
  CStr.isTerminal.from (CStr.freeObj S)

/-- Cogroup structure on `F(S)` (`g_s ↦ j_1(g_s) j_2(g_s)` and `g_s ↦ g_s⁻¹`, Section 5). -/
structure FreeObjCogroup {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (S : Type w) : Type v where
  /-- Comultiplication `F(S) ⟶ F(S) ⨿ F(S)` sending `g_s ↦ j_1(g_s) j_2(g_s)`. -/
  comul : CStr.freeObj S ⟶ CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S)
  /-- Coinverse `F(S) ⟶ F(S)` sending `g_s ↦ g_s⁻¹`. -/
  coinv : CStr.freeObj S ⟶ CStr.freeObj S
  /-- Generator formula for `comul`. -/
  comul_gen : ∀ s : S,
    CStr.forgetGrp.map comul (CStr.freeGen s) =
      CStr.forgetGrp.map (CStr.coprodInl (CStr.freeObj S) (CStr.freeObj S)) (CStr.freeGen s) *
      CStr.forgetGrp.map (CStr.coprodInr (CStr.freeObj S) (CStr.freeObj S)) (CStr.freeGen s)
  /-- Generator formula for `coinv`. -/
  coinv_gen : ∀ s : S,
    CStr.forgetGrp.map coinv (CStr.freeGen s) = (CStr.freeGen s)⁻¹

private lemma forgetGrp_freeObjCounit_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (S : Type w) (s : S) :
    CStr.forgetGrp.map (freeObjCounit CStr S) (CStr.freeGen s) = 1 :=
  @Subsingleton.elim _ CStr.subsingleton_forgetGrp_terminalObj _ _

/-- Coassociativity of `comul` on `F(S)`, verified on generators. -/
theorem freeObjComul_coassoc {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S) :
    cg.comul ≫
        CStr.coprodDesc
          (CStr.coprodInl (CStr.freeObj S) (CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S)))
          (cg.comul ≫
            CStr.coprodInr (CStr.freeObj S) (CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S))) ≫
        (CStr.coprodAssocIso (CStr.freeObj S) (CStr.freeObj S) (CStr.freeObj S)).hom =
      cg.comul ≫
        CStr.coprodDesc
          (cg.comul ≫
            CStr.coprodInl (CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S)) (CStr.freeObj S))
          (CStr.coprodInr (CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S)) (CStr.freeObj S)) := by
  let F := CStr.freeObj S
  let FF := CStr.coprodObj F F
  let FFF := CStr.coprodObj FF F
  let ψ : FF ⟶ FFF :=
    CStr.coprodDesc (CStr.coprodInl F (CStr.coprodObj F F))
      (cg.comul ≫ CStr.coprodInr F (CStr.coprodObj F F)) ≫
      (CStr.coprodAssocIso F F F).hom
  have hψ_inl : CStr.coprodInl F F ≫ ψ = CStr.coprodInl F F ≫ CStr.coprodInl FF F := by
    dsimp only [ψ]
    rw [← Category.assoc, CStr.coprodInl_desc, ContinuousResolutionCat.coprodAssocIso_hom,
      CStr.coprodInl_desc]
  have hψ_inr : CStr.coprodInr F F ≫ ψ =
      cg.comul ≫
        CStr.coprodDesc (CStr.coprodInr F F ≫ CStr.coprodInl FF F) (CStr.coprodInr FF F) := by
    dsimp only [ψ]
    rw [← Category.assoc, CStr.coprodInr_desc, ContinuousResolutionCat.coprodAssocIso_hom,
      Category.assoc, CStr.coprodInr_desc]
  apply CStr.freeObj_hom_ext
  intro s
  have hlhs : CStr.forgetGrp.map (cg.comul ≫ ψ) (CStr.freeGen s) =
      CStr.forgetGrp.map (CStr.coprodInl FF F)
        (CStr.forgetGrp.map (CStr.coprodInl F F) (CStr.freeGen s)) *
      (CStr.forgetGrp.map (CStr.coprodInr F F ≫ CStr.coprodInl FF F) (CStr.freeGen s) *
       CStr.forgetGrp.map (CStr.coprodInr FF F) (CStr.freeGen s)) := by
    rw [CStr.forgetGrp.map_comp cg.comul, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, hψ_inl,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, hψ_inr,
      CStr.forgetGrp.map_comp cg.comul, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply]
  have hrhs : CStr.forgetGrp.map
      (cg.comul ≫
        CStr.coprodDesc
          (cg.comul ≫
            CStr.coprodInl (CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S)) (CStr.freeObj S))
          (CStr.coprodInr
            (CStr.coprodObj (CStr.freeObj S) (CStr.freeObj S)) (CStr.freeObj S)))
      (CStr.freeGen s) =
      (CStr.forgetGrp.map (CStr.coprodInl FF F)
        (CStr.forgetGrp.map (CStr.coprodInl F F) (CStr.freeGen s)) *
       CStr.forgetGrp.map (CStr.coprodInr F F ≫ CStr.coprodInl FF F) (CStr.freeGen s)) *
      CStr.forgetGrp.map (CStr.coprodInr FF F) (CStr.freeGen s) := by
    dsimp only [F, FF, FFF]
    rw [CStr.forgetGrp.map_comp cg.comul, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
      CStr.forgetGrp.map_comp cg.comul, GrpCat.comp_apply, cg.comul_gen, map_mul]
    congr 2
    rw [← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp]
  change CStr.forgetGrp.map (cg.comul ≫ ψ) (CStr.freeGen s) = _
  rw [hlhs, hrhs, mul_assoc]

private lemma freeObjComul_desc_eq_id_of_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S)
    {f g : CStr.freeObj S ⟶ CStr.freeObj S}
    (h : ∀ s : S,
      CStr.forgetGrp.map f (CStr.freeGen s) * CStr.forgetGrp.map g (CStr.freeGen s) =
        CStr.freeGen s) :
    cg.comul ≫ CStr.coprodDesc f g = 𝟙 (CStr.freeObj S) := by
  apply CStr.freeObj_hom_ext
  intro s
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, cg.comul_gen, map_mul,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
    CStr.forgetGrp.map_id, GrpCat.id_apply]
  exact h s

private lemma freeObjComul_desc_eq_counit_of_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S)
    {f g : CStr.freeObj S ⟶ CStr.freeObj S}
    (h : ∀ s : S,
      CStr.forgetGrp.map f (CStr.freeGen s) * CStr.forgetGrp.map g (CStr.freeGen s) = 1) :
    cg.comul ≫ CStr.coprodDesc f g =
      freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S) := by
  apply CStr.freeObj_hom_ext
  intro s
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, cg.comul_gen, map_mul,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
    CStr.forgetGrp.map_comp, GrpCat.comp_apply, forgetGrp_freeObjCounit_gen, map_one]
  exact h s

/-- Left counit identity `(ε ⨿ id) ∘ Δ = id` on `F(S)`. -/
theorem freeObjComul_counit_left {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S) :
    cg.comul ≫
        CStr.coprodDesc (freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S))
          (𝟙 (CStr.freeObj S)) =
      𝟙 (CStr.freeObj S) :=
  freeObjComul_desc_eq_id_of_gen CStr cg fun s ↦ by
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, forgetGrp_freeObjCounit_gen, map_one,
      CStr.forgetGrp.map_id, GrpCat.id_apply, one_mul]

/-- Right counit identity `(id ⨿ ε) ∘ Δ = id` on `F(S)`. -/
theorem freeObjComul_counit_right {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S) :
    cg.comul ≫
        CStr.coprodDesc (𝟙 (CStr.freeObj S))
          (freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S)) =
      𝟙 (CStr.freeObj S) :=
  freeObjComul_desc_eq_id_of_gen CStr cg fun s ↦ by
    rw [CStr.forgetGrp.map_id, GrpCat.id_apply,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, forgetGrp_freeObjCounit_gen, map_one, mul_one]

/-- Left coinverse identity `(ι ⨿ id) ∘ Δ = η ∘ ε` on `F(S)`. -/
theorem freeObjComul_coinv_left {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S) :
    cg.comul ≫ CStr.coprodDesc cg.coinv (𝟙 (CStr.freeObj S)) =
      freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S) :=
  freeObjComul_desc_eq_counit_of_gen CStr cg fun s ↦ by
    rw [cg.coinv_gen, CStr.forgetGrp.map_id, GrpCat.id_apply, inv_mul_cancel]

/-- Right coinverse identity `(id ⨿ ι) ∘ Δ = η ∘ ε` on `F(S)`. -/
theorem freeObjComul_coinv_right {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S) :
    cg.comul ≫ CStr.coprodDesc (𝟙 (CStr.freeObj S)) cg.coinv =
      freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S) :=
  freeObjComul_desc_eq_counit_of_gen CStr cg fun s ↦ by
    rw [CStr.forgetGrp.map_id, GrpCat.id_apply, cg.coinv_gen, mul_inv_cancel]

/-- Induced `Group (CStr.freeObj S ⟶ U)` structure from the cogroup structure on `F(S)`
(Section 5). -/
@[expose, instance_reducible]
def FreeObjCogroup.homGroup {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {S : Type w} (cg : FreeObjCogroup CStr S) (U : C) :
    Group (CStr.freeObj S ⟶ U) where
  mul f g := cg.comul ≫ CStr.coprodDesc f g
  one := freeObjCounit CStr S ≫ CStr.isInitial.to U
  inv f := cg.coinv ≫ f
  mul_assoc f g h := by
    apply CStr.freeObj_hom_ext
    intro s
    change CStr.forgetGrp.map (cg.comul ≫ CStr.coprodDesc (cg.comul ≫ CStr.coprodDesc f g) h)
        (CStr.freeGen s) =
      CStr.forgetGrp.map (cg.comul ≫ CStr.coprodDesc f (cg.comul ≫ CStr.coprodDesc g h))
        (CStr.freeGen s)
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, cg.comul_gen, map_mul,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInl_desc,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.coprodInr_desc,
      mul_assoc]
  one_mul f := by
    have h := congrArg (· ≫ f) (freeObjComul_counit_left CStr cg)
    rw [Category.assoc, Category.id_comp] at h
    have hdesc :
        CStr.coprodDesc (freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S))
          (𝟙 (CStr.freeObj S)) ≫ f =
        CStr.coprodDesc (freeObjCounit CStr S ≫ CStr.isInitial.to U) f :=
      CStr.coprod_hom_ext
        (by rw [← Category.assoc, CStr.coprodInl_desc, CStr.coprodInl_desc, Category.assoc,
          CStr.isInitial.hom_ext (CStr.isInitial.to _ ≫ f) (CStr.isInitial.to U)])
        (by rw [← Category.assoc, CStr.coprodInr_desc, CStr.coprodInr_desc, Category.id_comp])
    rwa [hdesc] at h
  mul_one f := by
    have h := congrArg (· ≫ f) (freeObjComul_counit_right CStr cg)
    rw [Category.assoc, Category.id_comp] at h
    have hdesc :
        CStr.coprodDesc (𝟙 (CStr.freeObj S))
          (freeObjCounit CStr S ≫ CStr.isInitial.to (CStr.freeObj S)) ≫ f =
        CStr.coprodDesc f (freeObjCounit CStr S ≫ CStr.isInitial.to U) :=
      CStr.coprod_hom_ext
        (by rw [← Category.assoc, CStr.coprodInl_desc, CStr.coprodInl_desc, Category.id_comp])
        (by rw [← Category.assoc, CStr.coprodInr_desc, CStr.coprodInr_desc, Category.assoc,
          CStr.isInitial.hom_ext (CStr.isInitial.to _ ≫ f) (CStr.isInitial.to U)])
    rwa [hdesc] at h
  inv_mul_cancel f := by
    have h := congrArg (· ≫ f) (freeObjComul_coinv_left CStr cg)
    rw [Category.assoc, Category.assoc] at h
    have hdesc :
        CStr.coprodDesc cg.coinv (𝟙 (CStr.freeObj S)) ≫ f =
        CStr.coprodDesc (cg.coinv ≫ f) f :=
      CStr.coprod_hom_ext
        (by rw [← Category.assoc, CStr.coprodInl_desc, CStr.coprodInl_desc])
        (by rw [← Category.assoc, CStr.coprodInr_desc, CStr.coprodInr_desc, Category.id_comp])
    rw [hdesc, CStr.isInitial.hom_ext (CStr.isInitial.to _ ≫ f) (CStr.isInitial.to U)] at h
    exact h

/-- **Section 5 kernel identity (lines 660–664):**
With `N_{n+1} Y = ⋂_{i=0}^n ker d_i`, the kernel of the full boundary map
`b_{n+1} : Y_{n+1} ⟶ M_{n+1} Y` is `ker b_{n+1} = N_{n+1} Y ∩ ker d_{n+1}`
(and not `N_{n+1} Y` in general). -/
theorem ker_matchingMap_succ (Y : SimplicialObject.Augmented GrpCat.{u}) (n : ℕ) :
    (matchingMap Y (n + 1)).hom.ker =
      mooreChain Y n ⊓ (Y.left.δ (Fin.last (n + 1))).hom.ker := by
  ext x
  simp only [MonoidHom.mem_ker, Subgroup.mem_inf, mem_mooreChain_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hchain, hlast⟩ ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · exact congrFun (congrArg Subtype.val hx) i.castSucc
  · exact congrFun (congrArg Subtype.val hx) (Fin.last (n + 1))
  · by_cases hi : i = Fin.last (n + 1)
    · rw [hi]; exact hlast
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      exact hchain j

end CogroupAndKernel

end Papers.arxiv_2609_21513
