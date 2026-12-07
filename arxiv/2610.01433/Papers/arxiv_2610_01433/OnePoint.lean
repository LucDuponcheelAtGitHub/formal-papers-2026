module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Closure Semantics for Weak
   Modal Logics: Completeness and Representations", arXiv:2610.01433,
   https://arxiv.org/abs/2610.01433v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01433.Logics

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# One-Point Completeness and the Finite Model Property without Modal Inference Rules

This module formalizes the one-point canonical countermodel construction, strong completeness, and
the finite model property for weak modal logics $L_\Lambda$ with
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$ from Subsection 3.1 (`main.tex:314-471`) of Yuki
Nishimura, *Closure Semantics for Weak Modal Logics: Completeness and Representations*
(`arXiv:2610.01433v2`), under standard Lean axioms.

## Main declarations

- `Formula.subList`, `Formula.subSet`, `Formula.subBoxSet`, `Formula.subStarSet`, `subSetOfSet`,
  `subBoxSetOfSet`, `subStarSetOfSet`: subformula closures $\mathsf{Sub}$, $\mathsf{Sub}^\Box$,
  and $\mathsf{Sub}^*$ for formulas and sets of formulas.
- `IsSubStarMaxConsistent`, `exists_subStarMaxConsistent_superset`: $\mathsf{Sub}^*(\Delta)$-maximal
  $L_\Lambda$-consistency and relativized Lindenbaum extension.
- `onePointStep`, `onePointStage`, `onePointCl`, `OnePointWorld`, `onePointGen`,
  `onePointModelOfSet`, `chosenSubStarMCS`, `onePointModel`: iterative closure $\mathrm{cl}_\Lambda$
  and the singleton countermodel $\mathcal{M}^\Gamma_\Lambda$.
- `onePointStage_derives_box`, `reflection_onepoint`, `truth_lemma_onepoint`,
  `corresponding_lemma_onepoint`, `completeness_onepoint_univ`, `completeness_onepoint`,
  `entails_iff_derives_ml0`, `exists_finite_countermodel_of_notMem_logic`, `fmp_onepoint`:
  reflection, truth lemma, frame correspondence, strong completeness, and finite model property.

## Source correspondence

- Subsection 3.1 (`\label{subsec:completeness-onepoint}`, `main.tex:323-345`): `Formula.subSet`,
  `Formula.subBoxSet`, `Formula.subStarSet`, `subSetOfSet`, `subBoxSetOfSet`, `subStarSetOfSet`,
  `IsSubStarMaxConsistent`, `exists_subStarMaxConsistent_superset`.
- Definition 3.7 (`\label{def:closure-onepoint}`, `main.tex:347-360`): `onePointStep`,
  `onePointStage`, `onePointCl`.
- Definition 3.8 (`\label{def:countermodel-onepoint}`, `main.tex:363-372`): `OnePointWorld`,
  `onePointGen`, `onePointModelOfSet`, `chosenSubStarMCS`, `onePointModel`.
- Lemma 3.9 (`\label{lem:reflection-onepoint}`, `main.tex:376-397`): `onePointStage_derives_box`,
  `reflection_onepoint`.
- Lemma 3.10 (`\label{lem:truth-lemma-onepoint}`, `main.tex:426-435`): `truth_lemma_onepoint`.
- Lemma 3.11 (`\label{lem:corresponding-lemma-onepoint}`, `main.tex:437-446`):
  `satisfiesProp_of_cl_eq_onePointCl`, `satisfiesAll_of_cl_eq_onePointCl`,
  `corresponding_lemma_onepoint`.
- Theorem 3.12 (`\label{thm:completeness-onepoint}`, `main.tex:448-455`):
  `completeness_onepoint_univ`, `completeness_onepoint`, `derives_iff_entailsMod_onepoint`,
  `entails_iff_derives_ml0`, `mem_logicML0_iff_isValid`.
- Corollary 3.13 (`\label{cor:fmp}`, `main.tex:462-470`):
  `exists_finite_countermodel_of_notMem_logic`, `fmp_onepoint`, `mem_logic_iff_valid_finite_models`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u w

/-! ### Subformula Sets $\mathsf{Sub}$, $\mathsf{Sub}^\Box$, and $\mathsf{Sub}^*$ -/

namespace Formula

variable {K : Type u}

/-- List of all syntactic subformulas of $\varphi$ (including $\varphi$ itself), defined
structurally without decidable equality on `K`. -/
def subList : Formula K → List (Formula K)
  | .var p => [.var p]
  | .top => [.top]
  | .neg φ => .neg φ :: φ.subList
  | .imp φ ψ => .imp φ ψ :: (φ.subList ++ ψ.subList)
  | .box φ => .box φ :: φ.subList

lemma subList_def (φ : Formula K) :
    φ.subList = match φ with
      | .var p => [.var p] | .top => [.top] | .neg ψ => .neg ψ :: ψ.subList
      | .imp ψ χ => .imp ψ χ :: (ψ.subList ++ χ.subList) | .box ψ => .box ψ :: ψ.subList := by
  cases φ <;> rfl

@[simp, grind =] theorem subList_var (p : K) : (var p).subList = [.var p] := by rfl
@[simp, grind =] theorem subList_top : (top : Formula K).subList = [.top] := by rfl
@[simp, grind =] theorem subList_neg (φ : Formula K) :
    φ.neg.subList = φ.neg :: φ.subList := by rfl
@[simp, grind =] theorem subList_imp (φ ψ : Formula K) :
    (φ.imp ψ).subList = φ.imp ψ :: (φ.subList ++ ψ.subList) := by rfl
@[simp, grind =] theorem subList_box (φ : Formula K) :
    φ.box.subList = φ.box :: φ.subList := by rfl

@[simp] theorem self_mem_subList (φ : Formula K) : φ ∈ φ.subList := by cases φ <;> simp

theorem subList_subset_of_mem_subList {φ ψ : Formula K} (h : ψ ∈ φ.subList) :
    ψ.subList ⊆ φ.subList := by
  induction φ with
  | var _ | top => simp only [subList_var, subList_top, List.mem_singleton] at h; subst h; rfl
  | neg _ ih | box _ ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.Subset.refl _
    · exact List.Subset.trans (ih hm) (List.subset_cons_of_subset _ (List.Subset.refl _))
  | imp _ _ ih₁ ih₂ =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.Subset.refl _
    · rcases List.mem_append.mp hm with h₁ | h₂
      · exact List.Subset.trans (ih₁ h₁)
          (List.subset_cons_of_subset _ (List.subset_append_left _ _))
      · exact List.Subset.trans (ih₂ h₂)
          (List.subset_cons_of_subset _ (List.subset_append_right _ _))

/-- The set $\mathsf{Sub}(\varphi)$ of all subformulas of $\varphi$. -/
def subSet (φ : Formula K) : Set (Formula K) := {ψ : Formula K | ψ ∈ φ.subList}

lemma subSet_def (φ : Formula K) : φ.subSet = {ψ : Formula K | ψ ∈ φ.subList} := by rfl
@[simp, grind =] theorem mem_subSet_iff {φ ψ : Formula K} : ψ ∈ φ.subSet ↔ ψ ∈ φ.subList := by rfl
theorem self_mem_subSet (φ : Formula K) : φ ∈ φ.subSet := φ.self_mem_subList

theorem subSet_trans {φ ψ χ : Formula K} (h₁ : ψ ∈ φ.subSet) (h₂ : χ ∈ ψ.subSet) : χ ∈ φ.subSet :=
  φ.subList_subset_of_mem_subList h₁ h₂

theorem subSet_subset_of_mem_subSet {φ ψ : Formula K} (h : ψ ∈ φ.subSet) : ψ.subSet ⊆ φ.subSet :=
  fun _ h₂ ↦ subSet_trans h h₂

theorem mem_subSet_of_neg_mem_subSet {φ χ : Formula K} (h : φ.neg ∈ χ.subSet) : φ ∈ χ.subSet :=
  subSet_trans h (by simp [self_mem_subList])
theorem mem_subSet_of_imp_mem_subSet {φ ψ χ : Formula K} (h : φ.imp ψ ∈ χ.subSet) :
    φ ∈ χ.subSet ∧ ψ ∈ χ.subSet :=
  ⟨subSet_trans h (by simp [self_mem_subList]), subSet_trans h (by simp [self_mem_subList])⟩
theorem mem_subSet_of_box_mem_subSet {φ χ : Formula K} (h : φ.box ∈ χ.subSet) : φ ∈ χ.subSet :=
  subSet_trans h (by simp [self_mem_subList])

theorem mem_subSet_of_and_mem_subSet {φ ψ χ : Formula K} (h : φ.and ψ ∈ χ.subSet) :
    φ ∈ χ.subSet ∧ ψ ∈ χ.subSet := by
  rw [and_def] at h
  rcases mem_subSet_of_imp_mem_subSet (mem_subSet_of_neg_mem_subSet h) with ⟨hφ, hnegψ⟩
  exact ⟨hφ, mem_subSet_of_neg_mem_subSet hnegψ⟩

/-- $\mathsf{Sub}(\varphi)$ is finite for every modal formula $\varphi$. -/
theorem finite_subSet (φ : Formula K) : φ.subSet.Finite := φ.subList.finite_toSet

/-- The boxed subformula set $\mathsf{Sub}^\Box(\varphi) = \mathsf{Sub}(\varphi) \cup
\{\Box \psi \mid \psi \in \mathsf{Sub}(\varphi)\} \cup \{\top, \Box \top\}$. -/
def subBoxSet (φ : Formula K) : Set (Formula K) :=
  φ.subSet ∪ (Formula.box '' φ.subSet) ∪ {.top, Formula.top.box}

lemma subBoxSet_def (φ : Formula K) :
    φ.subBoxSet = φ.subSet ∪ (Formula.box '' φ.subSet) ∪ {.top, Formula.top.box} := by rfl
theorem subSet_subset_subBoxSet (φ : Formula K) : φ.subSet ⊆ φ.subBoxSet :=
  fun _ h ↦ Or.inl (Or.inl h)
theorem box_mem_subBoxSet_of_mem_subSet {φ ψ : Formula K} (h : ψ ∈ φ.subSet) :
    ψ.box ∈ φ.subBoxSet := Or.inl (Or.inr ⟨ψ, h, rfl⟩)
theorem top_mem_subBoxSet (φ : Formula K) : .top ∈ φ.subBoxSet := Or.inr (Set.mem_insert _ _)
theorem box_top_mem_subBoxSet (φ : Formula K) : Formula.top.box ∈ φ.subBoxSet :=
  Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- $\mathsf{Sub}^\Box(\varphi)$ is finite for every modal formula $\varphi$. -/
theorem finite_subBoxSet (φ : Formula K) : φ.subBoxSet.Finite :=
  (φ.finite_subSet.union (φ.finite_subSet.image Formula.box)).union
    ((Set.finite_singleton Formula.top.box).insert .top)

/-- The extended subformula set $\mathsf{Sub}^*(\varphi) = \mathsf{Sub}^\Box(\varphi) \cup
\{\sim \psi \mid \psi \in \mathsf{Sub}^\Box(\varphi)\}$. -/
def subStarSet (φ : Formula K) : Set (Formula K) :=
  φ.subBoxSet ∪ (Formula.negSim '' φ.subBoxSet)

lemma subStarSet_def (φ : Formula K) :
    φ.subStarSet = φ.subBoxSet ∪ (Formula.negSim '' φ.subBoxSet) := by rfl
theorem subBoxSet_subset_subStarSet (φ : Formula K) : φ.subBoxSet ⊆ φ.subStarSet :=
  Set.subset_union_left
theorem subSet_subset_subStarSet (φ : Formula K) : φ.subSet ⊆ φ.subStarSet :=
  φ.subSet_subset_subBoxSet.trans φ.subBoxSet_subset_subStarSet
theorem self_mem_subStarSet (φ : Formula K) : φ ∈ φ.subStarSet :=
  φ.subSet_subset_subStarSet φ.self_mem_subSet
theorem top_mem_subStarSet (φ : Formula K) : .top ∈ φ.subStarSet :=
  φ.subBoxSet_subset_subStarSet φ.top_mem_subBoxSet
theorem box_top_mem_subStarSet (φ : Formula K) : Formula.top.box ∈ φ.subStarSet :=
  φ.subBoxSet_subset_subStarSet φ.box_top_mem_subBoxSet

/-- $\mathsf{Sub}^*(\varphi)$ is finite for every modal formula $\varphi$. -/
theorem finite_subStarSet (φ : Formula K) : φ.subStarSet.Finite :=
  φ.finite_subBoxSet.union (φ.finite_subBoxSet.image Formula.negSim)

private lemma neg_mem_subBoxSet_imp_mem_subSet {γ χ : Formula K} (h : χ.neg ∈ γ.subBoxSet) :
    χ.neg ∈ γ.subSet := by
  rcases h with (hsub | ⟨_, _, ⟨⟩⟩) | htop
  · exact hsub
  · simp at htop

private lemma imp_mem_subBoxSet_imp_mem_subSet {γ ψ₁ ψ₂ : Formula K}
    (h : ψ₁.imp ψ₂ ∈ γ.subBoxSet) : ψ₁.imp ψ₂ ∈ γ.subSet := by
  rcases h with (hsub | ⟨_, _, ⟨⟩⟩) | htop
  · exact hsub
  · simp at htop

/-- $\mathsf{Sub}^*(\gamma)$ is closed under pseudo-negation $\sim$. -/
theorem negSim_mem_subStarSet {γ ψ : Formula K} (h : ψ ∈ γ.subStarSet) :
    ψ.negSim ∈ γ.subStarSet := by
  rcases h with hbox | ⟨θ, hθ, rfl⟩
  · exact Or.inr ⟨ψ, hbox, rfl⟩
  · cases θ with
    | neg χ =>
      rw [negSim_neg]
      exact Or.inr ⟨χ, γ.subSet_subset_subBoxSet
        (mem_subSet_of_neg_mem_subSet (neg_mem_subBoxSet_imp_mem_subSet hθ)), rfl⟩
    | var _ | top | imp _ _ | box _ => simpa using γ.subBoxSet_subset_subStarSet hθ

theorem mem_subStarSet_of_neg_mem {γ ψ : Formula K} (h : ψ.neg ∈ γ.subStarSet) :
    ψ ∈ γ.subStarSet := by simpa using negSim_mem_subStarSet h

theorem mem_subStarSet_of_imp_mem {γ ψ₁ ψ₂ : Formula K} (h : ψ₁.imp ψ₂ ∈ γ.subStarSet) :
    ψ₁ ∈ γ.subStarSet ∧ ψ₂ ∈ γ.subStarSet := by
  have himp : ψ₁.imp ψ₂ ∈ γ.subSet := by
    rcases h with hbox | ⟨θ, hθ, hEq⟩
    · exact imp_mem_subBoxSet_imp_mem_subSet hbox
    · cases θ with
      | neg χ =>
        rw [negSim_neg] at hEq; subst hEq
        exact mem_subSet_of_neg_mem_subSet (neg_mem_subBoxSet_imp_mem_subSet hθ)
      | var _ | top | imp _ _ | box _ => simp at hEq
  rcases mem_subSet_of_imp_mem_subSet himp with ⟨h₁, h₂⟩
  exact ⟨γ.subSet_subset_subStarSet h₁, γ.subSet_subset_subStarSet h₂⟩

theorem mem_subStarSet_of_box_mem {γ ψ : Formula K} (h : ψ.box ∈ γ.subStarSet) :
    ψ ∈ γ.subStarSet := by
  rcases h with hbox | ⟨θ, hθ, hEq⟩
  · rcases hbox with (hsub | ⟨α, hα, ⟨⟩⟩) | htop
    · exact γ.subSet_subset_subStarSet (mem_subSet_of_box_mem_subSet hsub)
    · exact γ.subSet_subset_subStarSet hα
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htop
      rcases htop with hEq | hEq
      · cases hEq
      · cases hEq; exact γ.top_mem_subStarSet
  · cases θ with
    | neg χ =>
      rw [negSim_neg] at hEq; subst hEq
      exact γ.subSet_subset_subStarSet (mem_subSet_of_box_mem_subSet
        (mem_subSet_of_neg_mem_subSet (neg_mem_subBoxSet_imp_mem_subSet hθ)))
    | var _ | top | imp _ _ | box _ => simp at hEq

end Formula

/-- Set of all subformulas $\mathsf{Sub}(\Gamma) = \bigcup_{\gamma \in \Gamma}
\mathsf{Sub}(\gamma)$ of $\Gamma$. -/
def subSetOfSet {K : Type u} (Γ : Set (Formula K)) : Set (Formula K) := ⋃ γ ∈ Γ, γ.subSet

lemma subSetOfSet_def {K : Type u} (Γ : Set (Formula K)) :
    subSetOfSet Γ = ⋃ γ ∈ Γ, γ.subSet := by rfl
@[simp, grind =] theorem mem_subSetOfSet_iff {K : Type u} {Γ : Set (Formula K)} {ψ : Formula K} :
    ψ ∈ subSetOfSet Γ ↔ ∃ γ ∈ Γ, ψ ∈ γ.subSet := by simp [subSetOfSet_def]

/-- Boxed subformula set $\mathsf{Sub}^\Box(\Gamma) = \bigcup_{\gamma \in \Gamma}
\mathsf{Sub}^\Box(\gamma)$ of $\Gamma$. -/
def subBoxSetOfSet {K : Type u} (Γ : Set (Formula K)) : Set (Formula K) := ⋃ γ ∈ Γ, γ.subBoxSet

lemma subBoxSetOfSet_def {K : Type u} (Γ : Set (Formula K)) :
    subBoxSetOfSet Γ = ⋃ γ ∈ Γ, γ.subBoxSet := by rfl
@[simp, grind =]
theorem mem_subBoxSetOfSet_iff {K : Type u} {Γ : Set (Formula K)} {ψ : Formula K} :
    ψ ∈ subBoxSetOfSet Γ ↔ ∃ γ ∈ Γ, ψ ∈ γ.subBoxSet := by simp [subBoxSetOfSet_def]

/-- Extended subformula set $\mathsf{Sub}^*(\Gamma) = \bigcup_{\gamma \in \Gamma}
\mathsf{Sub}^*(\gamma)$ of $\Gamma$. -/
def subStarSetOfSet {K : Type u} (Γ : Set (Formula K)) : Set (Formula K) := ⋃ γ ∈ Γ, γ.subStarSet

lemma subStarSetOfSet_def {K : Type u} (Γ : Set (Formula K)) :
    subStarSetOfSet Γ = ⋃ γ ∈ Γ, γ.subStarSet := by rfl
@[simp, grind =]
theorem mem_subStarSetOfSet_iff {K : Type u} {Γ : Set (Formula K)} {ψ : Formula K} :
    ψ ∈ subStarSetOfSet Γ ↔ ∃ γ ∈ Γ, ψ ∈ γ.subStarSet := by simp [subStarSetOfSet_def]
@[simp] theorem subStarSetOfSet_singleton {K : Type u} (φ : Formula K) :
    subStarSetOfSet {φ} = φ.subStarSet := by simp [subStarSetOfSet_def]
theorem subset_subStarSetOfSet {K : Type u} (Γ : Set (Formula K)) : Γ ⊆ subStarSetOfSet Γ :=
  fun γ hγ ↦ mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, γ.self_mem_subStarSet⟩
theorem finite_subStarSetOfSet {K : Type u} {Γ : Set (Formula K)} (hΓ : Γ.Finite) :
    (subStarSetOfSet Γ).Finite := hΓ.biUnion fun γ _ ↦ γ.finite_subStarSet
theorem negSim_mem_subStarSetOfSet {K : Type u} {Γ : Set (Formula K)} {ψ : Formula K}
    (h : ψ ∈ subStarSetOfSet Γ) : ψ.negSim ∈ subStarSetOfSet Γ := by
  rcases mem_subStarSetOfSet_iff.mp h with ⟨γ, hγ, hψ⟩
  exact mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, Formula.negSim_mem_subStarSet hψ⟩
theorem top_mem_subStarSetOfSet {K : Type u} {Γ : Set (Formula K)} (hΓ : Γ.Nonempty) :
    .top ∈ subStarSetOfSet Γ := by
  rcases hΓ with ⟨γ, hγ⟩; exact mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, γ.top_mem_subStarSet⟩
theorem box_top_mem_subStarSetOfSet {K : Type u} {Γ : Set (Formula K)} (hΓ : Γ.Nonempty) :
    Formula.top.box ∈ subStarSetOfSet Γ := by
  rcases hΓ with ⟨γ, hγ⟩; exact mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, γ.box_top_mem_subStarSet⟩
theorem mem_subStarSetOfSet_of_neg_mem {K : Type u} {Γ : Set (Formula K)} {ψ : Formula K}
    (h : ψ.neg ∈ subStarSetOfSet Γ) : ψ ∈ subStarSetOfSet Γ := by
  rcases mem_subStarSetOfSet_iff.mp h with ⟨γ, hγ, hψ⟩
  exact mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, Formula.mem_subStarSet_of_neg_mem hψ⟩
theorem mem_subStarSetOfSet_of_imp_mem {K : Type u} {Γ : Set (Formula K)} {ψ₁ ψ₂ : Formula K}
    (h : ψ₁.imp ψ₂ ∈ subStarSetOfSet Γ) :
    ψ₁ ∈ subStarSetOfSet Γ ∧ ψ₂ ∈ subStarSetOfSet Γ := by
  rcases mem_subStarSetOfSet_iff.mp h with ⟨γ, hγ, hψ⟩
  rcases Formula.mem_subStarSet_of_imp_mem hψ with ⟨h₁, h₂⟩
  exact ⟨mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, h₁⟩, mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, h₂⟩⟩
theorem mem_subStarSetOfSet_of_box_mem {K : Type u} {Γ : Set (Formula K)} {ψ : Formula K}
    (h : ψ.box ∈ subStarSetOfSet Γ) : ψ ∈ subStarSetOfSet Γ := by
  rcases mem_subStarSetOfSet_iff.mp h with ⟨γ, hγ, hψ⟩
  exact mem_subStarSetOfSet_iff.mpr ⟨γ, hγ, Formula.mem_subStarSet_of_box_mem hψ⟩

/-! ### $\mathsf{Sub}^*(\Delta)$-Maximal Consistency and Relativized Lindenbaum Extension -/

/-- A set $\Gamma$ is $\mathsf{Sub}^*(\Delta)$-maximally $L_\Lambda$-consistent if $\Gamma$ is
$L_\Lambda$-consistent and contains $\psi$ or $\sim \psi$ for every
$\psi \in \mathsf{Sub}^*(\Delta)$. -/
def IsSubStarMaxConsistent {K : Type u} (Λ : Set ModalPrinciple) (Δ Γ : Set (Formula K)) : Prop :=
  IsConsistent Λ Γ ∧ ∀ ψ ∈ subStarSetOfSet Δ, ψ ∈ Γ ∨ ψ.negSim ∈ Γ

lemma isSubStarMaxConsistent_def {K : Type u} (Λ : Set ModalPrinciple) (Δ Γ : Set (Formula K)) :
    IsSubStarMaxConsistent Λ Δ Γ =
      (IsConsistent Λ Γ ∧ ∀ ψ ∈ subStarSetOfSet Δ, ψ ∈ Γ ∨ ψ.negSim ∈ Γ) := by rfl
@[simp, grind =] theorem isSubStarMaxConsistent_iff {K : Type u} {Λ : Set ModalPrinciple}
    {Δ Γ : Set (Formula K)} :
    IsSubStarMaxConsistent Λ Δ Γ ↔
      IsConsistent Λ Γ ∧ ∀ ψ ∈ subStarSetOfSet Δ, ψ ∈ Γ ∨ ψ.negSim ∈ Γ := by rfl

/-- Relativized Lindenbaum's lemma for $\mathsf{Sub}^*(\Gamma)$: every $L_\Lambda$-consistent set
$\Gamma$ extends to a $\mathsf{Sub}^*(\Gamma)$-maximally $L_\Lambda$-consistent set $\Delta$
satisfying $\Gamma \subseteq \Delta \subseteq \mathsf{Sub}^*(\Gamma)$. -/
theorem exists_subStarMaxConsistent_superset {K : Type u} {Λ : Set ModalPrinciple}
    {Γ : Set (Formula K)} (hcons : IsConsistent Λ Γ) :
    ∃ Δ : Set (Formula K), Γ ⊆ Δ ∧ Δ ⊆ subStarSetOfSet Γ ∧ IsSubStarMaxConsistent Λ Γ Δ := by
  obtain ⟨Δ, hΓΔ, hΔU, hΔcons, htot⟩ := exists_relMaxConsistent_superset
    (subset_subStarSetOfSet Γ) (fun _ h ↦ negSim_mem_subStarSetOfSet h) hcons
  exact ⟨Δ, hΓΔ, hΔU, hΔcons, htot⟩

namespace IsSubStarMaxConsistent

variable {K : Type u} {Λ : Set ModalPrinciple} {Γ Δ : Set (Formula K)}

theorem mem_of_derives (hΔ : IsSubStarMaxConsistent Λ Γ Δ) {ψ : Formula K}
    (hψ : ψ ∈ subStarSetOfSet Γ) (hd : Derives Λ Δ ψ) : ψ ∈ Δ :=
  (hΔ.2 ψ hψ).elim id fun hneg ↦ False.elim <| (isConsistent_iff.mp hΔ.1)
    (((derives_of_mem_logic
      (mem_logic_iff.mpr (.taut (Formula.taut_imp_negSim_imp_bot ψ)))).mp hd).mp
        (derives_of_mem hneg))
theorem mem_of_mem_logic (hΔ : IsSubStarMaxConsistent Λ Γ Δ) {ψ : Formula K}
    (hψ : ψ ∈ subStarSetOfSet Γ) (hL : ψ ∈ logic Λ) : ψ ∈ Δ :=
  hΔ.mem_of_derives hψ (derives_of_mem_logic hL)
theorem bot_notMem (hΔ : IsSubStarMaxConsistent Λ Γ Δ) : .bot ∉ Δ :=
  fun hbot ↦ (isConsistent_iff.mp hΔ.1) (derives_of_mem hbot)
theorem top_mem (hΔ : IsSubStarMaxConsistent Λ Γ Δ) (hne : Γ.Nonempty) : .top ∈ Δ :=
  hΔ.mem_of_mem_logic (top_mem_subStarSetOfSet hne)
    (mem_logic_iff.mpr (.taut Formula.isTautology_top))

theorem neg_mem_iff (hΔ : IsSubStarMaxConsistent Λ Γ Δ) {ψ : Formula K}
    (hnegψ : ψ.neg ∈ subStarSetOfSet Γ) : ψ.neg ∈ Δ ↔ ψ ∉ Δ := by
  refine ⟨fun hneg hpos ↦ ?_, fun hnot ↦ (hΔ.2 ψ.neg hnegψ).elim id fun hp ↦
    False.elim (hnot (Formula.negSim_neg ψ ▸ hp))⟩
  have ht : (ψ.imp (ψ.neg.imp .bot)).IsTautology := Formula.isTautology_iff.mpr fun v b ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
    cases ψ.propEval v b <;> rfl
  exact (isConsistent_iff.mp hΔ.1)
    (((derives_of_mem_logic (mem_logic_iff.mpr (.taut ht))).mp (derives_of_mem hpos)).mp
      (derives_of_mem hneg))

theorem imp_mem_iff (hΔ : IsSubStarMaxConsistent Λ Γ Δ) {ψ₁ ψ₂ : Formula K}
    (himp : ψ₁.imp ψ₂ ∈ subStarSetOfSet Γ) : ψ₁.imp ψ₂ ∈ Δ ↔ (ψ₁ ∈ Δ → ψ₂ ∈ Δ) := by
  rcases mem_subStarSetOfSet_of_imp_mem himp with ⟨h₁, h₂⟩
  refine ⟨fun hmem hψ₁ ↦ hΔ.mem_of_derives h₂ ((derives_of_mem hmem).mp (derives_of_mem hψ₁)),
    fun h ↦ ?_⟩
  by_cases hψ₁ : ψ₁ ∈ Δ
  · have ht : (ψ₂.imp (ψ₁.imp ψ₂)).IsTautology := Formula.isTautology_iff.mpr fun v b ↦ by
      simp only [Formula.propEval_imp]; cases ψ₁.propEval v b <;> cases ψ₂.propEval v b <;> rfl
    exact hΔ.mem_of_derives himp
      ((derives_of_mem_logic (mem_logic_iff.mpr (.taut ht))).mp (derives_of_mem (h hψ₁)))
  · rcases hΔ.2 ψ₁ h₁ with hpos | hnegSim
    · exact False.elim (hψ₁ hpos)
    · have ht : (ψ₁.negSim.imp (ψ₁.imp ψ₂)).IsTautology := Formula.isTautology_iff.mpr fun v b ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_negSim]
        cases ψ₁.propEval v b <;> cases ψ₂.propEval v b <;> rfl
      exact hΔ.mem_of_derives himp
        ((derives_of_mem_logic (mem_logic_iff.mpr (.taut ht))).mp (derives_of_mem hnegSim))

end IsSubStarMaxConsistent

/-! ### Iterative Closure $\mathrm{cl}_\Lambda$ and Singleton Countermodel
$\mathcal{M}^\Gamma_\Lambda$ -/

/-- One-step closure operator generating $\Gamma^\Lambda_{n+1}$ from $\Gamma^\Lambda_n$ via the
clauses for $\mathsf{M}$, $\mathsf{C}$, and $\mathsf{K}$ present in $\Lambda$. -/
def onePointStep {K : Type u} (Λ : Set ModalPrinciple) (S : Set (Formula K)) : Set (Formula K) :=
  S ∪ {φ | .M ∈ Λ ∧ ∃ χ : Formula K, φ.and χ ∈ S ∨ χ.and φ ∈ S}
    ∪ {θ | .C ∈ Λ ∧ ∃ ψ χ : Formula K, ψ ∈ S ∧ χ ∈ S ∧ θ = ψ.and χ}
    ∪ {χ | .K ∈ Λ ∧ ∃ ψ : Formula K, ψ ∈ S ∧ ψ.imp χ ∈ S}

lemma onePointStep_def {K : Type u} (Λ : Set ModalPrinciple) (S : Set (Formula K)) :
    onePointStep Λ S =
      S ∪ {φ | .M ∈ Λ ∧ ∃ χ : Formula K, φ.and χ ∈ S ∨ χ.and φ ∈ S}
        ∪ {θ | .C ∈ Λ ∧ ∃ ψ χ : Formula K, ψ ∈ S ∧ χ ∈ S ∧ θ = ψ.and χ}
        ∪ {χ | .K ∈ Λ ∧ ∃ ψ : Formula K, ψ ∈ S ∧ ψ.imp χ ∈ S} := by rfl

theorem subset_onePointStep {K : Type u} (Λ : Set ModalPrinciple) (S : Set (Formula K)) :
    S ⊆ onePointStep Λ S := fun _ h ↦ Or.inl (Or.inl (Or.inl h))

theorem onePointStep_mono {K : Type u} (Λ : Set ModalPrinciple) {S₁ S₂ : Set (Formula K)}
    (h : S₁ ⊆ S₂) : onePointStep Λ S₁ ⊆ onePointStep Λ S₂ := by
  rintro φ (((hS | ⟨hM, χ, h₁ | h₂⟩) | ⟨hC, ψ, χ, h₁, h₂, rfl⟩) | ⟨hK, ψ, h₁, h₂⟩)
  · exact Or.inl (Or.inl (Or.inl (h hS)))
  · exact Or.inl (Or.inl (Or.inr ⟨hM, χ, Or.inl (h h₁)⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hM, χ, Or.inr (h h₂)⟩))
  · exact Or.inl (Or.inr ⟨hC, ψ, χ, h h₁, h h₂, rfl⟩)
  · exact Or.inr ⟨hK, ψ, h h₁, h h₂⟩

/-- Stage sequence $(\Gamma^\Lambda_n)_{n \in \mathbb{N}}$ used to construct
$\mathrm{cl}_\Lambda(\Gamma)$. -/
def onePointStage {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    ℕ → Set (Formula K)
  | 0 => Γ ∪ {φ | .N ∈ Λ ∧ φ = .top}
  | n + 1 => onePointStep Λ (onePointStage Λ Γ n)

lemma onePointStage_zero {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    onePointStage Λ Γ 0 = Γ ∪ {φ | .N ∈ Λ ∧ φ = .top} := by rfl
lemma onePointStage_succ {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) (n : ℕ) :
    onePointStage Λ Γ (n + 1) = onePointStep Λ (onePointStage Λ Γ n) := by rfl
theorem onePointStage_zero_of_mem_N {K : Type u} {Λ : Set ModalPrinciple} (hN : .N ∈ Λ)
    (Γ : Set (Formula K)) : onePointStage Λ Γ 0 = Γ ∪ {.top} := by
  ext φ; simp [onePointStage_zero, hN]
theorem onePointStage_zero_of_notMem_N {K : Type u} {Λ : Set ModalPrinciple} (hN : .N ∉ Λ)
    (Γ : Set (Formula K)) : onePointStage Λ Γ 0 = Γ := by ext φ; simp [onePointStage_zero, hN]
theorem subset_onePointStage_zero {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    Γ ⊆ onePointStage Λ Γ 0 := Set.subset_union_left
theorem onePointStage_succ_subset {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    (n : ℕ) : onePointStage Λ Γ n ⊆ onePointStage Λ Γ (n + 1) := subset_onePointStep Λ _

theorem onePointStage_mono_nat {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    {m n : ℕ} (h : m ≤ n) : onePointStage Λ Γ m ⊆ onePointStage Λ Γ n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (onePointStage_succ_subset Λ Γ _)

/-- The one-point closure operator $\mathrm{cl}_\Lambda(\Gamma) = \bigcup_{n \in \mathbb{N}}
\Gamma^\Lambda_n$. -/
def onePointCl {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) : Set (Formula K) :=
  ⋃ n : ℕ, onePointStage Λ Γ n

lemma onePointCl_def {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    onePointCl Λ Γ = ⋃ n : ℕ, onePointStage Λ Γ n := by rfl
@[simp, grind =]
theorem mem_onePointCl_iff {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    {φ : Formula K} :
    φ ∈ onePointCl Λ Γ ↔ ∃ n : ℕ, φ ∈ onePointStage Λ Γ n := by simp [onePointCl_def]
theorem subset_onePointCl {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K)) :
    Γ ⊆ onePointCl Λ Γ :=
  fun _ h ↦ mem_onePointCl_iff.mpr ⟨0, subset_onePointStage_zero Λ Γ h⟩

/-- Singleton world type $\{\Delta\}$ associated with a formula set $\Delta$. -/
abbrev OnePointWorld {K : Type u} (Δ : Set (Formula K)) : Type u :=
  {W : Set (Formula K) // W = Δ}

/-- The unique world $\Delta$ of `OnePointWorld Δ`. -/
def onePointElem {K : Type u} (Δ : Set (Formula K)) : OnePointWorld Δ := ⟨Δ, rfl⟩

@[simp] lemma onePointElem_val {K : Type u} (Δ : Set (Formula K)) : (onePointElem Δ).1 = Δ := by rfl
instance instInhabitedOnePointWorld {K : Type u} (Δ : Set (Formula K)) :
    Inhabited (OnePointWorld Δ) := ⟨onePointElem Δ⟩
instance instUniqueOnePointWorld {K : Type u} (Δ : Set (Formula K)) :
    Unique (OnePointWorld Δ) where
  default := onePointElem Δ
  uniq w := Subtype.ext (w.2.trans (onePointElem_val Δ).symm)
instance instFiniteOnePointWorld {K : Type u} (Δ : Set (Formula K)) :
    Finite (OnePointWorld Δ) := Finite.of_subsingleton

/-- Generator $G(\Delta) = \{\varphi \in \mathsf{Sub}^*(\Gamma) \mid \Box \varphi \in \Delta\}$
of the one-point model. -/
def onePointGen {K : Type u} (Γ Δ : Set (Formula K)) : Set (Formula K) :=
  {φ ∈ subStarSetOfSet Γ | φ.box ∈ Δ}

lemma onePointGen_def {K : Type u} (Γ Δ : Set (Formula K)) :
    onePointGen Γ Δ = {φ ∈ subStarSetOfSet Γ | φ.box ∈ Δ} := by rfl
@[simp, grind =]
theorem mem_onePointGen_iff {K : Type u} {Γ Δ : Set (Formula K)} {φ : Formula K} :
    φ ∈ onePointGen Γ Δ ↔ φ ∈ subStarSetOfSet Γ ∧ φ.box ∈ Δ := by rfl
theorem finite_onePointGen {K : Type u} {Γ Δ : Set (Formula K)} (hΓ : Γ.Finite) :
    (onePointGen Γ Δ).Finite := (finite_subStarSetOfSet hΓ).subset fun _ h ↦ h.1

/-- Singleton closure model $(W, G, \mathrm{cl}_\Lambda, V)$ on world $\{\Delta\}$ with generator
`onePointGen Γ Δ` and atomic valuation $V(p) = \{\Delta \mid p \in \Delta\}$. -/
def onePointModelOfSet {K : Type u} (Λ : Set ModalPrinciple) (Γ Δ : Set (Formula K)) :
    ClosureModel K (OnePointWorld Δ) where
  nonempty := ⟨onePointElem Δ⟩
  gen _ := onePointGen Γ Δ
  cl := onePointCl Λ
  val p := {_w | .var p ∈ Δ}

lemma onePointModelOfSet_gen {K : Type u} (Λ : Set ModalPrinciple) (Γ Δ : Set (Formula K))
    (w : OnePointWorld Δ) : (onePointModelOfSet Λ Γ Δ).gen w = onePointGen Γ Δ := by rfl
lemma onePointModelOfSet_cl {K : Type u} (Λ : Set ModalPrinciple) (Γ Δ : Set (Formula K)) :
    (onePointModelOfSet Λ Γ Δ).cl = onePointCl Λ := by rfl
lemma onePointModelOfSet_val {K : Type u} (Λ : Set ModalPrinciple) (Γ Δ : Set (Formula K))
    (p : K) : (onePointModelOfSet Λ Γ Δ).val p = {_w | .var p ∈ Δ} := by rfl
theorem isFinite_onePointModelOfSet {K : Type u} (Λ : Set ModalPrinciple)
    {Γ : Set (Formula K)} (hΓ : Γ.Finite) (Δ : Set (Formula K)) :
    (onePointModelOfSet Λ Γ Δ).IsFinite :=
  ClosureModel.isFinite_iff.mpr ⟨instFiniteOnePointWorld Δ, fun _ ↦ finite_onePointGen hΓ⟩

/-- Chosen $\mathsf{Sub}^*(\Gamma)$-maximally $L_\Lambda$-consistent extension $\Delta_\Gamma$ of
an $L_\Lambda$-consistent set $\Gamma$. -/
noncomputable def chosenSubStarMCS {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    (hcons : IsConsistent Λ Γ) : Set (Formula K) :=
  (exists_subStarMaxConsistent_superset hcons).choose

theorem subset_chosenSubStarMCS {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    (hcons : IsConsistent Λ Γ) : Γ ⊆ chosenSubStarMCS Λ Γ hcons :=
  (exists_subStarMaxConsistent_superset hcons).choose_spec.1
theorem chosenSubStarMCS_subset_subStarSetOfSet {K : Type u} {Λ : Set ModalPrinciple}
    {Γ : Set (Formula K)} (hcons : IsConsistent Λ Γ) :
    chosenSubStarMCS Λ Γ hcons ⊆ subStarSetOfSet Γ :=
  (exists_subStarMaxConsistent_superset hcons).choose_spec.2.1
theorem isSubStarMaxConsistent_chosenSubStarMCS {K : Type u} {Λ : Set ModalPrinciple}
    {Γ : Set (Formula K)} (hcons : IsConsistent Λ Γ) :
    IsSubStarMaxConsistent Λ Γ (chosenSubStarMCS Λ Γ hcons) :=
  (exists_subStarMaxConsistent_superset hcons).choose_spec.2.2

/-- The one-point countermodel $\mathcal{M}^\Gamma_\Lambda$ associated with an
$L_\Lambda$-consistent set $\Gamma$. -/
noncomputable abbrev onePointModel {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    (hcons : IsConsistent Λ Γ) :
    ClosureModel K (OnePointWorld (chosenSubStarMCS Λ Γ hcons)) :=
  onePointModelOfSet Λ Γ (chosenSubStarMCS Λ Γ hcons)

/-! ### Reflection Lemma, Truth Lemma, and Frame-Property Correspondence -/

/-- Every formula generated at stage $n$ from `onePointGen Γ Δ` has its necessitation $\Box \varphi$
derivable from $\Delta$ in $L_\Lambda$. -/
theorem onePointStage_derives_box {K : Type u} {Λ : Set ModalPrinciple} {Γ Δ : Set (Formula K)}
    {n : ℕ} {φ : Formula K} (h : φ ∈ onePointStage Λ (onePointGen Γ Δ) n) :
    Derives Λ Δ φ.box := by
  have haxL : ∀ {X : ModalPrinciple} {θ : Formula K}, X ∈ Λ → X ∈ axiomPrinciples →
      θ ∈ axiomSchema K X → Derives Λ Δ θ :=
    fun hXΛ hX hθ ↦ derives_of_mem_logic (mem_logic_iff.mpr (.ax hXΛ hX hθ))
  have htL : ∀ {θ : Formula K}, θ.IsTautology → Derives Λ Δ θ :=
    fun ht ↦ derives_of_mem_logic (mem_logic_iff.mpr (.taut ht))
  induction n generalizing φ with
  | zero =>
    rcases h with hgen | ⟨hN, rfl⟩
    · exact derives_of_mem hgen.2
    · rw [← Formula.axN_def]
      exact haxL hN (by rw [axiomPrinciples_def]; simp) (mem_axiomSchema_N.mpr rfl)
  | succ _ ih =>
    rcases h with (((hprev | ⟨hM, χ, h₁ | h₂⟩) | ⟨hC, ψ, χ, h₁, h₂, rfl⟩) | ⟨hK, ψ, h₁, h₂⟩)
    · exact ih hprev
    · have hm := haxL hM (by rw [axiomPrinciples_def]; simp) (mem_axiomSchema_M.mpr ⟨φ, χ, rfl⟩)
      rw [Formula.axM_def] at hm
      refine (htL (Formula.isTautology_iff.mpr fun v b ↦ ?_)).mp (hm.mp (ih h₁))
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases φ.box.propEval v b <;> cases χ.box.propEval v b <;> rfl
    · have hm := haxL hM (by rw [axiomPrinciples_def]; simp) (mem_axiomSchema_M.mpr ⟨χ, φ, rfl⟩)
      rw [Formula.axM_def] at hm
      refine (htL (Formula.isTautology_iff.mpr fun v b ↦ ?_)).mp (hm.mp (ih h₂))
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases χ.box.propEval v b <;> cases φ.box.propEval v b <;> rfl
    · have hc := haxL hC (by rw [axiomPrinciples_def]; simp) (mem_axiomSchema_C.mpr ⟨ψ, χ, rfl⟩)
      rw [Formula.axC_def] at hc
      refine hc.mp (((htL (Formula.isTautology_iff.mpr fun v b ↦ ?_)).mp (ih h₁)).mp (ih h₂))
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases ψ.box.propEval v b <;> cases χ.box.propEval v b <;> rfl
    · have hk := haxL hK (by rw [axiomPrinciples_def]; simp) (mem_axiomSchema_K.mpr ⟨ψ, φ, rfl⟩)
      rw [Formula.axK_def] at hk
      exact (hk.mp (ih h₂)).mp (ih h₁)

/-- Reflection lemma for the one-point closure: for any $\Box \varphi \in \mathsf{Sub}^*(\Gamma)$,
if $\varphi \in \mathrm{cl}_\Lambda(G(\Delta))$ for a $\mathsf{Sub}^*(\Gamma)$-maximally
$L_\Lambda$-consistent set $\Delta$, then $\Box \varphi \in \Delta$. -/
theorem reflection_onepoint {K : Type u} {Λ : Set ModalPrinciple} {Γ Δ : Set (Formula K)}
    (hΔ : IsSubStarMaxConsistent Λ Γ Δ) {φ : Formula K} (hbox : φ.box ∈ subStarSetOfSet Γ)
    (hcl : φ ∈ onePointCl Λ (onePointGen Γ Δ)) : φ.box ∈ Δ := by
  rcases mem_onePointCl_iff.mp hcl with ⟨n, hn⟩
  exact hΔ.mem_of_derives hbox (onePointStage_derives_box hn)

/-- Truth lemma for the one-point model: for any $\varphi \in \mathsf{Sub}^*(\Gamma)$ and any
$\mathsf{Sub}^*(\Gamma)$-maximally $L_\Lambda$-consistent set $\Delta$,
`(onePointModelOfSet Λ Γ Δ).Satisfies w φ ↔ φ ∈ Δ`. -/
theorem truth_lemma_onepoint {K : Type u} {Λ : Set ModalPrinciple} {Γ Δ : Set (Formula K)}
    (hΔ : IsSubStarMaxConsistent Λ Γ Δ) (w : OnePointWorld Δ) {φ : Formula K}
    (hφ : φ ∈ subStarSetOfSet Γ) :
    (onePointModelOfSet Λ Γ Δ).Satisfies w φ ↔ φ ∈ Δ := by
  induction φ with
  | var p => rw [ClosureModel.satisfies_var, onePointModelOfSet_val]; rfl
  | top => rcases mem_subStarSetOfSet_iff.mp hφ with ⟨γ, hγ, -⟩; simp [hΔ.top_mem ⟨γ, hγ⟩]
  | neg ψ ih =>
    rw [ClosureModel.satisfies_neg, ih (mem_subStarSetOfSet_of_neg_mem hφ),
      (hΔ.neg_mem_iff hφ).symm]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rcases mem_subStarSetOfSet_of_imp_mem hφ with ⟨h₁, h₂⟩
    rw [ClosureModel.satisfies_imp, ih₁ h₁, ih₂ h₂, (hΔ.imp_mem_iff hφ).symm]
  | box ψ _ =>
    rw [ClosureModel.satisfies_box, onePointModelOfSet_cl, onePointModelOfSet_gen]
    exact ⟨reflection_onepoint hΔ hφ,
      fun hbox ↦ subset_onePointCl Λ _ ⟨mem_subStarSetOfSet_of_box_mem hφ, hbox⟩⟩

/-- Any closure frame with closure operator `onePointCl Λ` satisfies frame property $\mathsf{(X)}$
for every $\mathsf{X} \in \Lambda \cap \{\mathsf{M, C, N, K}\}$. -/
theorem satisfiesProp_of_cl_eq_onePointCl {K : Type u} {W : Type w} {Λ : Set ModalPrinciple}
    (F : ClosureFrame K W) (hcl : F.cl = onePointCl Λ) {X : ModalPrinciple}
    (hXΛ : X ∈ Λ) (hX : X ∈ axiomPrinciples) : F.SatisfiesProp X := by
  rw [axiomPrinciples_def] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · rw [ClosureFrame.satisfiesProp_M, ClosureFrame.satisfiesM_iff]
    intro w φ ψ hmem; simp only [hcl, mem_onePointCl_iff] at hmem ⊢
    rcases hmem with ⟨n, hn⟩
    exact ⟨⟨n + 1, Or.inl (Or.inl (Or.inr ⟨hXΛ, ψ, Or.inl hn⟩))⟩,
      ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨hXΛ, φ, Or.inr hn⟩))⟩⟩
  · rw [ClosureFrame.satisfiesProp_C, ClosureFrame.satisfiesC_iff]
    intro w φ ψ h₁ h₂; simp only [hcl, mem_onePointCl_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨n₁, hn₁⟩; rcases h₂ with ⟨n₂, hn₂⟩
    exact ⟨max n₁ n₂ + 1, Or.inl (Or.inr ⟨hXΛ, φ, ψ,
      onePointStage_mono_nat Λ _ (Nat.le_max_left n₁ n₂) hn₁,
      onePointStage_mono_nat Λ _ (Nat.le_max_right n₁ n₂) hn₂, rfl⟩)⟩
  · rw [ClosureFrame.satisfiesProp_N, ClosureFrame.satisfiesN_iff]
    intro w; rw [hcl, mem_onePointCl_iff]; exact ⟨0, Or.inr ⟨hXΛ, rfl⟩⟩
  · rw [ClosureFrame.satisfiesProp_K, ClosureFrame.satisfiesK_iff]
    intro w φ ψ h₁ h₂; simp only [hcl, mem_onePointCl_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨n₁, hn₁⟩; rcases h₂ with ⟨n₂, hn₂⟩
    exact ⟨max n₁ n₂ + 1, Or.inr ⟨hXΛ, φ,
      onePointStage_mono_nat Λ _ (Nat.le_max_left n₁ n₂) hn₁,
      onePointStage_mono_nat Λ _ (Nat.le_max_right n₁ n₂) hn₂⟩⟩

/-- Any closure frame with closure operator `onePointCl Λ` belongs to $\mathbf{CF}_\Lambda$
whenever $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$. -/
theorem satisfiesAll_of_cl_eq_onePointCl {K : Type u} {W : Type w} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) (F : ClosureFrame K W) (hcl : F.cl = onePointCl Λ) :
    F.SatisfiesAll Λ :=
  ClosureFrame.satisfiesAll_iff.mpr fun _ hX ↦ satisfiesProp_of_cl_eq_onePointCl F hcl hX (hΛ hX)

/-- Frame-property correspondence for `onePointModelOfSet`: whenever
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$, `(onePointModelOfSet Λ Γ Δ).toClosureFrame` belongs
to $\mathbf{CF}_\Lambda$. -/
theorem corresponding_lemma_onepoint {K : Type u} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) (Γ Δ : Set (Formula K)) :
    (onePointModelOfSet Λ Γ Δ).toClosureFrame.SatisfiesAll Λ :=
  satisfiesAll_of_cl_eq_onePointCl hΛ _ (onePointModelOfSet_cl Λ Γ Δ)

/-! ### Strong Completeness and the Finite Model Property -/

private lemma satisfies_punit_lift_iff {K : Type u} {Λ : Set ModalPrinciple}
    {Γ Δ : Set (Formula K)} (ψ : Formula K) :
    (({ nonempty := ⟨PUnit.unit⟩, gen := fun _ ↦ onePointGen Γ Δ,
        cl := onePointCl Λ } : ClosureFrame K PUnit.{w + 1}).withVal
      (fun p ↦ {_u | .var p ∈ Δ})).Satisfies PUnit.unit ψ ↔
      (onePointModelOfSet Λ Γ Δ).Satisfies (onePointElem Δ) ψ := by
  induction ψ with
  | var p =>
    rw [ClosureModel.satisfies_var, ClosureModel.satisfies_var, ClosureFrame.withVal_val,
      onePointModelOfSet_val]; rfl
  | top => simp
  | neg _ ih => rw [ClosureModel.satisfies_neg, ClosureModel.satisfies_neg]; exact not_congr ih
  | imp _ _ ih₁ ih₂ =>
    rw [ClosureModel.satisfies_imp, ClosureModel.satisfies_imp]; exact imp_congr ih₁ ih₂
  | box _ =>
    rw [ClosureModel.satisfies_box, ClosureModel.satisfies_box, ClosureFrame.withVal_cl,
      ClosureFrame.withVal_gen, onePointModelOfSet_cl, onePointModelOfSet_gen]

/-- Universe-polymorphic strong completeness of $L_\Lambda$ over $\mathbf{CF}_\Lambda$ for any
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$: $\Gamma \models_\Lambda \varphi \implies
\Gamma \vdash_\Lambda \varphi$. -/
theorem completeness_onepoint_univ {K : Type u} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) {Γ : Set (Formula K)} {φ : Formula K}
    (hent : EntailsModUniv.{u, w} Λ Γ φ) : Derives Λ Γ φ := by
  by_contra hnotd
  have hcons : IsConsistent Λ (insert φ.neg Γ) :=
    (not_derives_iff_isConsistent_insert_neg Γ φ).mp hnotd
  let S₀ : Set (Formula K) := insert φ.neg Γ
  let Δ := chosenSubStarMCS Λ S₀ hcons
  have hsub : S₀ ⊆ Δ := subset_chosenSubStarMCS hcons
  have hΔ : IsSubStarMaxConsistent Λ S₀ Δ := isSubStarMaxConsistent_chosenSubStarMCS hcons
  let F : ClosureFrame K PUnit.{w + 1} :=
    { nonempty := ⟨PUnit.unit⟩, gen := fun _ ↦ onePointGen S₀ Δ, cl := onePointCl Λ }
  let V : K → Set PUnit.{w + 1} := fun p ↦ {_u | .var p ∈ Δ}
  have hsatΓ : (F.withVal V).SatisfiesSet PUnit.unit Γ := by
    rw [ClosureModel.satisfiesSet_iff]; intro γ hγ; rw [satisfies_punit_lift_iff]
    have hγS : γ ∈ S₀ := Set.mem_insert_of_mem _ hγ
    exact (truth_lemma_onepoint hΔ (onePointElem Δ) (subset_subStarSetOfSet S₀ hγS)).mpr (hsub hγS)
  have hsatφ : (F.withVal V).Satisfies PUnit.unit φ :=
    (entailsModUniv_iff.mp hent) PUnit.{w + 1} F
      (satisfiesAll_of_cl_eq_onePointCl hΛ F rfl) V PUnit.unit hsatΓ
  rw [satisfies_punit_lift_iff] at hsatφ
  have hnegS : φ.neg ∈ subStarSetOfSet S₀ := subset_subStarSetOfSet S₀ (Set.mem_insert φ.neg Γ)
  have hφΔ : φ ∈ Δ :=
    (truth_lemma_onepoint hΔ (onePointElem Δ) (mem_subStarSetOfSet_of_neg_mem hnegS)).mp hsatφ
  exact (hΔ.neg_mem_iff hnegS).mp (hsub (Set.mem_insert φ.neg Γ)) hφΔ

/-- Strong completeness of $L_\Lambda$ with respect to $\mathbf{CF}_\Lambda$ for
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$: $\Gamma \models_\Lambda \varphi \implies
\Gamma \vdash_\Lambda \varphi$. -/
theorem completeness_onepoint {K : Type u} {Λ : Set ModalPrinciple} (hΛ : Λ ⊆ axiomPrinciples)
    {Γ : Set (Formula K)} {φ : Formula K} (hent : EntailsMod Λ Γ φ) : Derives Λ Γ φ :=
  completeness_onepoint_univ.{u, u} hΛ hent

/-- Soundness and strong completeness equivalence for $L_\Lambda$ over $\mathbf{CF}_\Lambda$ when
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$, proved via one-point countermodels. -/
theorem derives_iff_entailsMod_onepoint {K : Type u} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) (Γ : Set (Formula K)) (φ : Formula K) :
    Derives Λ Γ φ ↔ EntailsMod Λ Γ φ :=
  ⟨soundness_closure_frame, completeness_onepoint hΛ⟩

/-- The least modal logic $\mathbf{ML}_0 = L_\emptyset$ is sound and strongly complete with respect
to the class $\mathbf{CF}$ of all closure frames: $\Gamma \models \varphi \iff
\Gamma \vdash_\emptyset \varphi$. -/
theorem entails_iff_derives_ml0 {K : Type u} (Γ : Set (Formula K)) (φ : Formula K) :
    Entails Γ φ ↔ Derives ∅ Γ φ := by
  rw [derives_iff_entailsMod_onepoint (Set.empty_subset axiomPrinciples), entails_iff]
  change (∀ (W : Type u) (M : ClosureModel K W) (w : W), M.SatisfiesSet w Γ → M.Satisfies w φ) ↔
    EntailsModUniv.{u, u} ∅ Γ φ
  rw [entailsModUniv_iff]
  exact ⟨fun h W F _ V w hw ↦ h W (F.withVal V) w hw, fun h W M w hw ↦ by
    simpa [ClosureFrame.withVal_self] using
      h W M.toClosureFrame M.toClosureFrame.satisfiesAll_empty M.val w
        (by simpa [ClosureFrame.withVal_self] using hw)⟩

/-- Formula validity characterization of $\mathbf{ML}_0$: $\varphi \in \mathbf{ML}_0 \iff
\models \varphi$. -/
theorem mem_logicML0_iff_isValid {K : Type u} (φ : Formula K) :
    φ ∈ logicML0 K ↔ IsValid φ := by
  rw [← derives_empty_iff, ← entails_iff_derives_ml0, entails_iff]
  change (∀ (W : Type u) (M : ClosureModel K W) (w : W), M.SatisfiesSet w ∅ → M.Satisfies w φ) ↔
    IsValidUniv.{u, u} φ
  rw [isValidUniv_def]
  exact ⟨fun h W M w ↦ h W M w (ClosureModel.satisfiesSet_iff.mpr fun _ hm ↦ False.elim hm),
    fun h W M w _ ↦ h W M w⟩

/-- Finite countermodel construction: if $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$ and
$\varphi \notin L_\Lambda$, then `{φ.neg}` is $L_\Lambda$-consistent and
$\mathcal{M}^{\{\neg \varphi\}}_\Lambda$ is a finite closure model over $\mathbf{CF}_\Lambda$
falsifying $\varphi$. -/
theorem exists_finite_countermodel_of_notMem_logic {K : Type u} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) {φ : Formula K} (hφ : φ ∉ logic Λ) :
    ∃ (W : Type u) (M : ClosureModel K W),
      M.IsFinite ∧ M.toClosureFrame.SatisfiesAll Λ ∧ ¬ M.Valid φ := by
  have hnotd : ¬ Derives Λ ∅ φ := by rwa [derives_empty_iff]
  have hcons : IsConsistent Λ {φ.neg} := by
    simpa using (not_derives_iff_isConsistent_insert_neg ∅ φ).mp hnotd
  let M := onePointModel Λ {φ.neg} hcons
  have hΔ := isSubStarMaxConsistent_chosenSubStarMCS hcons
  refine ⟨OnePointWorld (chosenSubStarMCS Λ {φ.neg} hcons), M,
    isFinite_onePointModelOfSet Λ (Set.finite_singleton φ.neg) _,
    corresponding_lemma_onepoint hΛ {φ.neg} _, ?_⟩
  rw [ClosureModel.valid_iff]; intro hval
  have hneg_mem : φ.neg ∈ subStarSetOfSet ({φ.neg} : Set (Formula K)) :=
    subset_subStarSetOfSet _ (Set.mem_singleton φ.neg)
  have hφΔ := (truth_lemma_onepoint hΔ (onePointElem _)
    (mem_subStarSetOfSet_of_neg_mem hneg_mem)).mp (hval (onePointElem _))
  exact (hΔ.neg_mem_iff hneg_mem).mp
    (subset_chosenSubStarMCS hcons (Set.mem_singleton φ.neg)) hφΔ

/-- Finite model property for $L_\Lambda$ when $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$:
$\varphi \in L_\Lambda$ if and only if $\varphi$ is valid on every finite closure frame in
$\mathbf{CF}_\Lambda$. -/
theorem fmp_onepoint {K : Type u} {Λ : Set ModalPrinciple} (hΛ : Λ ⊆ axiomPrinciples)
    (φ : Formula K) :
    φ ∈ logic Λ ↔
      ∀ (W : Type u) (F : ClosureFrame K W), F.IsFinite → F.SatisfiesAll Λ → F.Valid φ := by
  refine ⟨fun hφ _ _ _ hF ↦ valid_of_mem_logic hF hφ, fun hfin ↦ ?_⟩
  by_contra hnot
  obtain ⟨W, M, hMfin, hMall, hnotVal⟩ := exists_finite_countermodel_of_notMem_logic hΛ hnot
  have hFval := hfin W M.toClosureFrame (ClosureModel.isFinite_def M ▸ hMfin) hMall
  exact hnotVal (ClosureModel.valid_iff.mpr fun w ↦ by
    simpa [ClosureFrame.withVal_self] using (ClosureFrame.valid_iff.mp hFval) M.val w)

/-- Model-level formulation of the finite model property for $L_\Lambda$ when
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$. -/
theorem mem_logic_iff_valid_finite_models {K : Type u} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) (φ : Formula K) :
    φ ∈ logic Λ ↔
      ∀ (W : Type u) (M : ClosureModel K W),
        M.IsFinite → M.toClosureFrame.SatisfiesAll Λ → M.Valid φ := by
  rw [fmp_onepoint hΛ]
  exact ⟨fun h W M hfin hall ↦ ClosureModel.valid_iff.mpr fun w ↦ by
      simpa [ClosureFrame.withVal_self] using
        (ClosureFrame.valid_iff.mp
          (h W M.toClosureFrame (ClosureModel.isFinite_def M ▸ hfin) hall)) M.val w,
    fun h W F hfin hall ↦ ClosureFrame.valid_iff.mpr fun V w ↦
      (ClosureModel.valid_iff.mp
        (h W (F.withVal V) (by simpa [ClosureModel.isFinite_def] using hfin)
          (by simpa using hall))) w⟩

end Papers.arxiv_2610_01433
