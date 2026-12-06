module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.PlantedTrees

/-!
# Tree Expansion Combinatorics and Backtracking Structures

Backtracking paths of length 3, backtracking stars, the backtracking tree family
$\mathcal{B}^k_i \subseteq \overline{\mathcal{T}}^k_i$, depth-lifting embeddings, tree-family
cardinality bounds, backtracking inheritance lemmas, and $W$-independent bounded tree-expansion
combinators (`HasNodeExpansion`, `HasPairExpansion`, `assembleBranches`, `consFixedChild`).

## Main declarations

- `Papers.arxiv_2604_25535.HasBacktrackingPath3`,
  `Papers.arxiv_2604_25535.HasBacktrackingStar`, `Papers.arxiv_2604_25535.IsBacktracking`,
  `Papers.arxiv_2604_25535.backtrackingTrees`,
  `Papers.arxiv_2604_25535.exists_edgeMult_ge_three_of_backtracking`: backtracking patterns,
  $\mathcal{B}^k_i$, and edge multiplicity $\ge 3$ (`arxiv.tex`, lines 1848--1864, 1877--1880).
- `Papers.arxiv_2604_25535.liftSubtree1`, `Papers.arxiv_2604_25535.liftPlantedTree1`,
  `Papers.arxiv_2604_25535.barTrees_card_le`, `Papers.arxiv_2604_25535.nbtTrees_card_le`,
  `Papers.arxiv_2604_25535.backtrackingTrees_card_le`: depth lifting and cardinality bounds.
- `Papers.arxiv_2604_25535.HasNodeExpansion`, `Papers.arxiv_2604_25535.HasPairExpansion`,
  `Papers.arxiv_2604_25535.assembleBranches`, `Papers.arxiv_2604_25535.consFixedChild`:
  combinators for uniform $W$-independent bounded planted-tree expansions.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3
  (`arxiv.tex`, lines 1848--1864, 1877--1880) and Bayati--Lelarge--Montanari (2015, Lemma 3).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open Matrix
open scoped BigOperators

/-! ### Backtracking paths of length 3 and backtracking stars (`arxiv.tex`, lines 1848--1864) -/

/-- A planted labeled tree `T` contains a backtracking path of length `3` (`arxiv.tex`,
lines 1851--1852): directed edges $a \to b \to c \to d$ with $\ell(a) = \ell(c)$ and
$\ell(b) = \ell(d)$. -/
def HasBacktrackingPath3 {d k n : ℕ} (T : PlantedTree d k n) : Prop :=
  ∃ a b c : T.shape.NonRoot,
    T.shape.parent a = some b ∧
    T.shape.parent b = some c ∧
    T.label (some a) = T.label (some c) ∧
    T.label (some b) = T.label (T.shape.parent c)

theorem hasBacktrackingPath3_iff {d k n : ℕ} (T : PlantedTree d k n) :
    HasBacktrackingPath3 T ↔
      ∃ a b c : T.shape.NonRoot,
        T.shape.parent a = some b ∧
        T.shape.parent b = some c ∧
        T.label (some a) = T.label (some c) ∧
        T.label (some b) = T.label (T.shape.parent c) :=
  by rfl

/-- A planted labeled tree `T` contains a backtracking star (`arxiv.tex`, lines 1853--1854):
distinct vertices $a \neq b$ with $a, b \to c \to d$ and $\ell(a) = \ell(b) = \ell(d)$. -/
def HasBacktrackingStar {d k n : ℕ} (T : PlantedTree d k n) : Prop :=
  ∃ a b c : T.shape.NonRoot,
    a ≠ b ∧
    T.shape.parent a = some c ∧
    T.shape.parent b = some c ∧
    T.label (some a) = T.label (T.shape.parent c) ∧
    T.label (some b) = T.label (T.shape.parent c)

theorem hasBacktrackingStar_iff {d k n : ℕ} (T : PlantedTree d k n) :
    HasBacktrackingStar T ↔
      ∃ a b c : T.shape.NonRoot,
        a ≠ b ∧
        T.shape.parent a = some c ∧
        T.shape.parent b = some c ∧
        T.label (some a) = T.label (T.shape.parent c) ∧
        T.label (some b) = T.label (T.shape.parent c) :=
  by rfl

/-- Predicate expressing that `T` contains either a backtracking path of length `3` or a
backtracking star (`arxiv.tex`, lines 1861--1863). -/
def IsBacktracking {d k n : ℕ} (T : PlantedTree d k n) : Prop :=
  HasBacktrackingPath3 T ∨ HasBacktrackingStar T

theorem isBacktracking_iff {d k n : ℕ} (T : PlantedTree d k n) :
    IsBacktracking T ↔ HasBacktrackingPath3 T ∨ HasBacktrackingStar T :=
  by rfl

/-- Set $\mathcal{B}^k_i \subseteq \overline{\mathcal{T}}^k_i$ of planted labeled trees rooted at
`i` that contain at least one backtracking path of length `3` or backtracking star (`arxiv.tex`,
lines 1861--1863). -/
noncomputable def backtrackingTrees (d k n : ℕ) (i : Fin n) : Finset (PlantedTree d k n) := by
  classical
  exact (barTrees d k n i).filter fun T ↦ HasBacktrackingPath3 T ∨ HasBacktrackingStar T

@[simp]
theorem mem_backtrackingTrees {d k n : ℕ} {i : Fin n} {T : PlantedTree d k n} :
    T ∈ backtrackingTrees d k n i ↔
      T.rootLabel = i ∧ (HasBacktrackingPath3 T ∨ HasBacktrackingStar T) := by
  classical
  simp [backtrackingTrees]

theorem mem_backtrackingTrees_iff_isBacktracking {d k n : ℕ} {i : Fin n}
    {T : PlantedTree d k n} :
    T ∈ backtrackingTrees d k n i ↔ T.rootLabel = i ∧ IsBacktracking T :=
  mem_backtrackingTrees.trans (by rw [isBacktracking_iff])

theorem backtrackingTrees_subset_barTrees (d k n : ℕ) (i : Fin n) :
    backtrackingTrees d k n i ⊆ barTrees d k n i := by
  classical
  exact Finset.filter_subset _ _

/-- Every backtracking tree (`HasBacktrackingPath3` or `HasBacktrackingStar`) contains an
undirected label pair `{j, l}` with `j < l` appearing with multiplicity at least `3`
(`arxiv.tex`, lines 1877--1880). -/
theorem exists_edgeMult_ge_three_of_backtracking {d k n : ℕ} {T : PlantedTree d k n}
    (hbt : HasBacktrackingPath3 T ∨ HasBacktrackingStar T) :
    ∃ j l : Fin n, j < l ∧ 3 ≤ edgeMult T j l := by
  have htriple : ∃ (a b c : T.shape.NonRoot) (x y : Fin n),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧
        s(T.label (some a), T.label (T.shape.parent a)) = s(x, y) ∧
        s(T.label (some b), T.label (T.shape.parent b)) = s(x, y) ∧
        s(T.label (some c), T.label (T.shape.parent c)) = s(x, y) := by
    rcases hbt with ⟨a, b, c, hpa, hpb, hac, hbd⟩ | ⟨a, b, c, hab, hpa, hpb, had, hbd⟩
    · have hda := T.shape.depth_parent_succ a
      have hdb := T.shape.depth_parent_succ b
      rw [hpa] at hda
      rw [hpb] at hdb
      have hab : a ≠ b := fun h ↦ by subst h; omega
      have hac' : a ≠ c := fun h ↦ by subst h; omega
      have hbc : b ≠ c := fun h ↦ by subst h; omega
      refine ⟨a, b, c, T.label (some c), T.label (T.shape.parent c),
        hab, hac', hbc, T.edge_ne c, ?_, ?_, rfl⟩
      · rw [hpa, hac, hbd]
      · rw [hpb, hbd, Sym2.eq_swap]
    · have hda := T.shape.depth_parent_succ a
      have hdb := T.shape.depth_parent_succ b
      rw [hpa] at hda
      rw [hpb] at hdb
      have hac : a ≠ c := fun h ↦ by subst h; omega
      have hbc : b ≠ c := fun h ↦ by subst h; omega
      refine ⟨a, b, c, T.label (some c), T.label (T.shape.parent c),
        hab, hac, hbc, T.edge_ne c, ?_, ?_, rfl⟩
      · rw [hpa, had, Sym2.eq_swap]
      · rw [hpb, hbd, Sym2.eq_swap]
  obtain ⟨a, b, c, x, y, hab, hac, hbc, hxy, ha, hb, hc⟩ := htriple
  have h3 : 3 ≤ edgeMult T x y := by
    rw [edgeMult_def]
    have hsub : ({a, b, c} : Finset T.shape.NonRoot) ⊆
        Finset.univ.filter fun u : T.shape.NonRoot ↦
          s(T.label (some u), T.label (T.shape.parent u)) = s(x, y) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rcases hu with rfl | rfl | rfl <;> assumption
    calc 3 = ({a, b, c} : Finset T.shape.NonRoot).card := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      _ ≤ _ := Finset.card_le_card hsub
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact ⟨x, y, hlt, h3⟩
  · exact absurd rfl hxy
  · exact ⟨y, x, hgt, edgeMult_comm T y x ▸ h3⟩

/-! ### Depth-lifting of planted trees (`k₁ ≤ k₂`) and cardinality bounds -/

/-- Lift an unmarked subtree shape of height bound `h` to height bound `h + 1`. -/
@[expose]
def liftSubtree1 {d : ℕ} : ∀ {h : ℕ}, SubtreeShape d h → SubtreeShape d (h + 1)
  | 0, .leaf _ => .node ⟨0, Nat.zero_lt_succ d⟩ Fin.elim0
  | _ + 1, .node m ch => .node m (fun a ↦ liftSubtree1 (ch a))

/-- Bijection between non-root vertices of `S` and of `liftSubtree1 S`. -/
@[expose]
noncomputable def liftNonRootEquiv {d : ℕ} :
    ∀ {h : ℕ} (S : SubtreeShape d h), S.NonRoot ≃ (liftSubtree1 S).NonRoot
  | 0, .leaf _ =>
      { toFun := fun () ↦ none
        invFun := fun _ ↦ ()
        left_inv := fun () ↦ rfl
        right_inv := fun
          | none => rfl
          | some ⟨a, _⟩ => Fin.elim0 a }
  | _ + 1, .node m ch =>
      Equiv.optionCongr
        { toFun := fun ⟨a, u⟩ ↦ ⟨a, liftNonRootEquiv (ch a) u⟩
          invFun := fun ⟨a, v⟩ ↦ ⟨a, (liftNonRootEquiv (ch a)).symm v⟩
          left_inv := fun ⟨_, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }

@[simp]
theorem liftSubtree1_leaf {d : ℕ} (c : Fin (d + 1)) :
    liftSubtree1 (.leaf c) = .node ⟨0, Nat.zero_lt_succ d⟩ Fin.elim0 := rfl

@[simp]
theorem liftSubtree1_node {d h : ℕ} (m : Fin (d + 1)) (ch : Fin m.1 → SubtreeShape d (h + 1)) :
    liftSubtree1 (.node m ch) = .node m (fun a ↦ liftSubtree1 (ch a)) := rfl

theorem liftNonRootEquiv_rootChild {d : ℕ} :
    ∀ {h : ℕ} (S : SubtreeShape d h),
      liftNonRootEquiv S S.rootChild = (liftSubtree1 S).rootChild
  | 0, .leaf _ => rfl
  | _ + 1, .node _ _ => rfl

theorem liftSubtree1_parent {d : ℕ} :
    ∀ {h : ℕ} (S : SubtreeShape d h) (u : S.NonRoot),
      (liftSubtree1 S).parent (liftNonRootEquiv S u) =
        Option.map (liftNonRootEquiv S) (S.parent u)
  | 0, .leaf c, _ => by
      rw [SubtreeShape.parent_leaf, Option.map_none]
      exact SubtreeShape.parent_node_none ⟨0, Nat.zero_lt_succ d⟩ Fin.elim0
  | _ + 1, .node m ch, u => by
      have hu : ∀ v : Option (Σ a : Fin m.1, (ch a).NonRoot),
          (liftSubtree1 (.node m ch)).parent (liftNonRootEquiv (.node m ch) v) =
            Option.map (liftNonRootEquiv (.node m ch)) ((SubtreeShape.node m ch).parent v) := by
        rintro (_ | ⟨a, v⟩)
        · rw [SubtreeShape.parent_node_none, Option.map_none]
          exact SubtreeShape.parent_node_none m fun a ↦ liftSubtree1 (ch a)
        · rw [SubtreeShape.parent_node_some]
          have hstep : (liftSubtree1 (.node m ch)).parent
              (liftNonRootEquiv (.node m ch) (some ⟨a, v⟩)) =
              embedBranchVertex a ((liftSubtree1 (ch a)).parent (liftNonRootEquiv (ch a) v)) :=
            SubtreeShape.parent_node_some m (fun a ↦ liftSubtree1 (ch a)) a
              (liftNonRootEquiv (ch a) v)
          rw [hstep, liftSubtree1_parent (ch a) v]
          cases (ch a).parent v <;> rfl
      exact hu u

/-- Lift a planted labeled tree of depth bound `h + 1` to depth bound `h + 2`, preserving labels
and matrix weights `treeWeightW`. -/
@[expose]
noncomputable def liftPlantedTree1 {d h n : ℕ} (T : PlantedTree d (h + 1) n) :
    PlantedTree d (h + 2) n where
  shape := liftSubtree1 T.shape
  label := T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm
  edge_ne u' := by
    obtain ⟨u, rfl⟩ := (liftNonRootEquiv T.shape).surjective u'
    have h0 := T.edge_ne u
    have hp : (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm
        (PlantedShape.parent (k := h + 2) (liftSubtree1 T.shape)
          (liftNonRootEquiv T.shape u)) =
        PlantedShape.parent (k := h + 1) T.shape u := by
      rw [PlantedShape.parent_succ, PlantedShape.parent_succ, liftSubtree1_parent]
      have heq : Option.map (liftNonRootEquiv T.shape) (SubtreeShape.parent T.shape u) =
          Equiv.optionCongr (liftNonRootEquiv T.shape) (SubtreeShape.parent T.shape u) := by
        cases SubtreeShape.parent T.shape u <;> rfl
      rw [heq, Equiv.symm_apply_apply]
    have hsome : (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm
        (some (liftNonRootEquiv T.shape u)) = some u := by
      have heq : some (liftNonRootEquiv T.shape u) =
          Equiv.optionCongr (liftNonRootEquiv T.shape) (some u) := rfl
      rw [heq, Equiv.symm_apply_apply]
    simpa [Function.comp_apply, hp, hsome] using h0

theorem liftPlantedTree1_label_map {d h n : ℕ} (T : PlantedTree d (h + 1) n)
    (v : Option T.shape.NonRoot) :
    (liftPlantedTree1 T).label (Option.map (liftNonRootEquiv T.shape) v) = T.label v := by
  have heq : Option.map (liftNonRootEquiv T.shape) v =
      Equiv.optionCongr (liftNonRootEquiv T.shape) v := by cases v <;> rfl
  dsimp only [liftPlantedTree1]
  rw [heq]
  exact congrArg T.label ((Equiv.optionCongr (liftNonRootEquiv T.shape)).symm_apply_apply v)

@[simp]
theorem liftPlantedTree1_rootLabel {d h n : ℕ} (T : PlantedTree d (h + 1) n) :
    (liftPlantedTree1 T).rootLabel = T.rootLabel :=
  liftPlantedTree1_label_map T none

@[simp]
theorem liftPlantedTree1_childLabel {d h n : ℕ} (T : PlantedTree d (h + 1) n) :
    (liftPlantedTree1 T).childLabel = T.childLabel := by
  rw [PlantedTree.childLabel_def, PlantedTree.childLabel_def]
  change (liftPlantedTree1 T).label (some (liftSubtree1 T.shape).rootChild) =
    T.label (some T.shape.rootChild)
  rw [← liftNonRootEquiv_rootChild T.shape]
  exact liftPlantedTree1_label_map T (some T.shape.rootChild)

@[simp]
theorem treeWeightW_liftPlantedTree1 {d h n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (T : PlantedTree d (h + 1) n) :
    treeWeightW W (liftPlantedTree1 T) = treeWeightW W T := by
  rw [treeWeightW_def, treeWeightW_def]
  symm
  refine Fintype.prod_equiv (liftNonRootEquiv T.shape) _ _ fun u ↦ ?_
  have h1 := liftPlantedTree1_label_map T (some u)
  have h2 := liftPlantedTree1_label_map T (SubtreeShape.parent T.shape u)
  have hp : (liftSubtree1 T.shape).parent (liftNonRootEquiv T.shape u) =
      Option.map (liftNonRootEquiv T.shape) (SubtreeShape.parent T.shape u) :=
    liftSubtree1_parent T.shape u
  dsimp only [liftPlantedTree1] at h1 h2 ⊢
  simp only [Option.map_some] at h1
  rw [PlantedShape.parent_succ, PlantedShape.parent_succ, hp, h1, h2]

theorem liftPlantedTree1_bt {d h n : ℕ} {T : PlantedTree d (h + 1) n}
    (hbt : HasBacktrackingPath3 T ∨ HasBacktrackingStar T) :
    HasBacktrackingPath3 (liftPlantedTree1 T) ∨ HasBacktrackingStar (liftPlantedTree1 T) := by
  let e := liftNonRootEquiv T.shape
  have hlbl_map : ∀ v : Option T.shape.NonRoot,
      (liftPlantedTree1 T).label (Option.map e v) = T.label v := fun v ↦
    liftPlantedTree1_label_map T v
  have hp_map : ∀ x : T.shape.NonRoot,
      (liftSubtree1 T.shape).parent (e x) = Option.map e (T.shape.parent x) := fun x ↦
    liftSubtree1_parent T.shape x
  dsimp only [liftPlantedTree1] at hlbl_map ⊢
  have hlbl_some : ∀ x : T.shape.NonRoot,
      (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm) (some (e x)) =
        T.label (some x) := fun x ↦ by
    simpa only [Option.map_some] using hlbl_map (some x)
  rcases hbt with h3 | hs
  · obtain ⟨a, b, c, hpa, hpb, hac, hbd⟩ := h3
    left
    refine ⟨e a, e b, e c, ?_, ?_, ?_, ?_⟩
    · change (liftSubtree1 T.shape).parent (e a) = some (e b)
      rw [hp_map, hpa]; rfl
    · change (liftSubtree1 T.shape).parent (e b) = some (e c)
      rw [hp_map, hpb]; rfl
    · exact (hlbl_some a).trans (hac.trans (hlbl_some c).symm)
    · change (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm) (some (e b)) =
        (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm)
          ((liftSubtree1 T.shape).parent (e c))
      rw [hp_map, hlbl_map]
      exact (hlbl_some b).trans hbd
  · obtain ⟨a, b, c, hab, hpa, hpb, had, hbd⟩ := hs
    right
    refine ⟨e a, e b, e c, e.injective.ne hab, ?_, ?_, ?_, ?_⟩
    · change (liftSubtree1 T.shape).parent (e a) = some (e c)
      rw [hp_map, hpa]; rfl
    · change (liftSubtree1 T.shape).parent (e b) = some (e c)
      rw [hp_map, hpb]; rfl
    · change (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm) (some (e a)) =
        (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm)
          ((liftSubtree1 T.shape).parent (e c))
      rw [hp_map, hlbl_map]
      exact (hlbl_some a).trans had
    · change (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm) (some (e b)) =
        (T.label ∘ (Equiv.optionCongr (liftNonRootEquiv T.shape)).symm)
          ((liftSubtree1 T.shape).parent (e c))
      rw [hp_map, hlbl_map]
      exact (hlbl_some b).trans hbd

private lemma card_fiber_liftPlantedTree1_le {d h n : ℕ} (T' : PlantedTree d (h + 2) n) :
    (Finset.univ.filter (fun T : PlantedTree d (h + 1) n ↦ liftPlantedTree1 T = T')).card ≤
      Fintype.card (PlantedShape d (h + 1)) := by
  classical
  calc (Finset.univ.filter (fun T : PlantedTree d (h + 1) n ↦ liftPlantedTree1 T = T')).card
      = ((Finset.univ.filter (fun T : PlantedTree d (h + 1) n ↦
          liftPlantedTree1 T = T')).image PlantedTree.shape).card := by
        symm
        refine Finset.card_image_of_injOn fun T₁ h₁ T₂ h₂ hS ↦ ?_
        have heq : liftPlantedTree1 T₁ = liftPlantedTree1 T₂ :=
          (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        rcases T₁ with ⟨S₁, ℓ₁, hne₁⟩; rcases T₂ with ⟨S₂, ℓ₂, hne₂⟩
        dsimp at hS; subst hS
        have hlabel_eq : ∀ v : Option (liftSubtree1 S₁).NonRoot,
            (liftPlantedTree1 ⟨S₁, ℓ₁, hne₁⟩).label v =
              (liftPlantedTree1 ⟨S₁, ℓ₂, hne₂⟩).label v := by
          intro v
          have hcast : ∀ (A B : PlantedTree d (h + 2) n) (_ : A = B)
              (x : Option A.shape.NonRoot) (y : Option B.shape.NonRoot),
              HEq x y → A.label x = B.label y := by
            rintro A _ rfl x y hxy
            cases eq_of_heq hxy
            rfl
          exact hcast _ _ heq v v HEq.rfl
        refine plantedTree_eq_of_label_eq (funext fun v ↦ ?_)
        have h1 := liftPlantedTree1_label_map ⟨S₁, ℓ₁, hne₁⟩ v
        have h2 := liftPlantedTree1_label_map ⟨S₁, ℓ₂, hne₂⟩ v
        exact h1.symm.trans ((hlabel_eq (Option.map (liftNonRootEquiv S₁) v)).trans h2)
    _ ≤ (Finset.univ : Finset (PlantedShape d (h + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (PlantedShape d (h + 1)) := Finset.card_univ

/-- Every subtree shape of maximum arity `d` and height bound `h` has at most
$\sum_{t=0}^h d^t$ non-root vertices. -/
theorem subtreeShape_nonRoot_card_le (d : ℕ) :
    ∀ (h : ℕ) (S : SubtreeShape d h),
      Fintype.card S.NonRoot ≤ ∑ t ∈ Finset.range (h + 1), d ^ t
  | 0, .leaf _ => by
      change Fintype.card Unit ≤ ∑ t ∈ Finset.range 1, d ^ t
      simp
  | h + 1, .node m ch => by
      have hm : m.1 ≤ d := Nat.lt_succ_iff.mp m.2
      have hcard : Fintype.card (SubtreeShape.node m ch).NonRoot =
          1 + ∑ a : Fin m.1, Fintype.card (ch a).NonRoot := by
        calc Fintype.card (SubtreeShape.node m ch).NonRoot
            = Fintype.card (Option (Σ a : Fin m.1, (ch a).NonRoot)) :=
              Fintype.card_congr (Equiv.refl _)
          _ = 1 + ∑ a : Fin m.1, Fintype.card (ch a).NonRoot := by
              rw [Fintype.card_option, Fintype.card_sigma]; omega
      rw [hcard]
      have hsum_le : ∑ a : Fin m.1, Fintype.card (ch a).NonRoot ≤
          d * ∑ t ∈ Finset.range (h + 1), d ^ t := by
        calc ∑ a : Fin m.1, Fintype.card (ch a).NonRoot
            ≤ ∑ _a : Fin m.1, ∑ t ∈ Finset.range (h + 1), d ^ t :=
              Finset.sum_le_sum fun a _ ↦ subtreeShape_nonRoot_card_le d h (ch a)
          _ = m.1 * ∑ t ∈ Finset.range (h + 1), d ^ t := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ d * ∑ t ∈ Finset.range (h + 1), d ^ t :=
              Nat.mul_le_mul_right _ hm
      have hrange : 1 + d * ∑ t ∈ Finset.range (h + 1), d ^ t =
          ∑ t ∈ Finset.range (h + 1 + 1), d ^ t := by
        calc 1 + d * ∑ t ∈ Finset.range (h + 1), d ^ t
            = d ^ 0 + ∑ t ∈ Finset.range (h + 1), d ^ (t + 1) := by
                rw [Finset.mul_sum, pow_zero]
                refine congrArg (1 + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
                rw [pow_succ']
          _ = ∑ t ∈ Finset.range (h + 1 + 1), d ^ t := by
                rw [Finset.sum_range_succ' (fun t ↦ d ^ t) (h + 1), add_comm]
      omega

/-- Every planted shape of maximum degree `d` and depth bound `k` has at most
$1 + d + \cdots + d^{k-1}$ non-root vertices (edges), matching `arxiv.tex`, line 1805. -/
theorem plantedShape_nonRoot_card_le (d : ℕ) :
    ∀ (k : ℕ) (S : PlantedShape d k),
      Fintype.card S.NonRoot ≤ ∑ t ∈ Finset.range k, d ^ t
  | 0, s => s.elim
  | h + 1, S => subtreeShape_nonRoot_card_le d h S

/-- Shape-indexed cardinality bound for `barTrees d k n i`. -/
theorem barTrees_card_le_sum_shapes (d k n : ℕ) (i : Fin n) :
    (barTrees d k n i).card ≤ ∑ S : PlantedShape d k, n ^ Fintype.card S.NonRoot := by
  let f : ↥(barTrees d k n i) → Σ S : PlantedShape d k, (S.NonRoot → Fin n) :=
    fun T ↦ ⟨T.1.shape, fun u ↦ T.1.label (some u)⟩
  have hf : Function.Injective f := by
    intro T₁ T₂ heq
    have hS : T₁.1.shape = T₂.1.shape := congrArg Sigma.fst heq
    have hi₁ : T₁.1.rootLabel = i := mem_barTrees.mp T₁.2
    have hi₂ : T₂.1.rootLabel = i := mem_barTrees.mp T₂.2
    rcases T₁ with ⟨⟨S₁, ℓ₁, hne₁⟩, _⟩
    rcases T₂ with ⟨⟨S₂, ℓ₂, hne₂⟩, _⟩
    dsimp [f] at hS heq
    subst hS
    have hrest := eq_of_heq (Sigma.mk.inj heq).2
    refine Subtype.ext (plantedTree_eq_of_label_eq (funext fun v ↦ ?_))
    cases v with
    | none => exact hi₁.trans hi₂.symm
    | some u => exact congrFun hrest u
  calc (barTrees d k n i).card
      = Fintype.card ↥(barTrees d k n i) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Σ S : PlantedShape d k, (S.NonRoot → Fin n)) :=
        Fintype.card_le_of_injective f hf
    _ = ∑ S : PlantedShape d k, n ^ Fintype.card S.NonRoot := by
        simp [Fintype.card_sigma]

/-- Cardinality bound for $\overline{\mathcal{T}}^k_i$ in terms of $n$ and the shape count. -/
theorem barTrees_card_le (d k n : ℕ) (i : Fin n) :
    (barTrees d k n i).card ≤
      Fintype.card (PlantedShape d k) * n ^ (∑ t ∈ Finset.range k, d ^ t) := by
  calc (barTrees d k n i).card
      ≤ ∑ S : PlantedShape d k, n ^ Fintype.card S.NonRoot :=
        barTrees_card_le_sum_shapes d k n i
    _ ≤ ∑ _S : PlantedShape d k, n ^ (∑ t ∈ Finset.range k, d ^ t) :=
        Finset.sum_le_sum fun S _ ↦
          Nat.pow_le_pow_right (Fin.pos i) (plantedShape_nonRoot_card_le d k S)
    _ = Fintype.card (PlantedShape d k) * n ^ (∑ t ∈ Finset.range k, d ^ t) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Cardinality bound for $\mathcal{T}^k_i$ in terms of $n$ and the shape count. -/
theorem nbtTrees_card_le (d k n : ℕ) (i : Fin n) :
    (nbtTrees d k n i).card ≤
      Fintype.card (PlantedShape d k) * n ^ (∑ t ∈ Finset.range k, d ^ t) :=
  (Finset.card_le_card (nbtTrees_subset_barTrees d k n i)).trans (barTrees_card_le d k n i)

/-- Cardinality bound for $\mathcal{B}^k_i$ in terms of $n$ and the shape count. -/
theorem backtrackingTrees_card_le (d k n : ℕ) (i : Fin n) :
    (backtrackingTrees d k n i).card ≤
      Fintype.card (PlantedShape d k) * n ^ (∑ t ∈ Finset.range k, d ^ t) :=
  (Finset.card_le_card (backtrackingTrees_subset_barTrees d k n i)).trans (barTrees_card_le d k n i)

/-! ### Backtracking inheritance and formation under `consPlantedTree` -/

private lemma subtree_parent_rootChild {d : ℕ} :
    ∀ {h : ℕ} (S : SubtreeShape d h), S.parent S.rootChild = none
  | 0, .leaf _ => rfl
  | _ + 1, .node m ch => by
      change (SubtreeShape.node m ch).parent none = none
      rw [SubtreeShape.parent_node_none]

private lemma consPlantedTree_parent_none {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    {m : Fin (d + 1)} {Ts : Fin m.1 → PlantedTree d (h + 1) n}
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    (consPlantedTree i r hr m Ts hroot).shape.parent none = none := by
  change (SubtreeShape.node m fun x ↦ (Ts x).shape).parent none = none
  rw [SubtreeShape.parent_node_none]

private lemma consPlantedTree_parent_some {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    {m : Fin (d + 1)} {Ts : Fin m.1 → PlantedTree d (h + 1) n}
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a₀ : Fin m.1) (u : (Ts a₀).shape.NonRoot) :
    (consPlantedTree i r hr m Ts hroot).shape.parent (some ⟨a₀, u⟩) =
      embedBranchVertex a₀ ((Ts a₀).shape.parent u) := by
  change (SubtreeShape.node m fun x ↦ (Ts x).shape).parent (some ⟨a₀, u⟩) =
    embedBranchVertex a₀ ((Ts a₀).shape.parent u)
  rw [SubtreeShape.parent_node_some, PlantedShape.parent_succ]

private lemma consPlantedTree_label_embed {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    {m : Fin (d + 1)} {Ts : Fin m.1 → PlantedTree d (h + 1) n}
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a : Fin m.1)
    (v : Option (Ts a).shape.NonRoot) :
    (consPlantedTree i r hr m Ts hroot).label (embedBranchVertex a v) = (Ts a).label v := by
  cases v with
  | none =>
      rw [embedBranchVertex_none]
      exact (hroot a).symm
  | some _ =>
      rw [embedBranchVertex_some]
      rfl

/-- Backtracking is inherited from any branch of `consPlantedTree`. -/
theorem consPlantedTree_bt_of_branch {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    {m : Fin (d + 1)} {Ts : Fin m.1 → PlantedTree d (h + 1) n}
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a₀ : Fin m.1)
    (hbt : IsBacktracking (Ts a₀)) :
    IsBacktracking (consPlantedTree i r hr m Ts hroot) := by
  rcases hbt with ⟨a, b, c, hpa, hpb, hac, hbd⟩ | ⟨a, b, c, hab, hpa, hpb, had, hbd⟩
  · left
    refine ⟨some ⟨a₀, a⟩, some ⟨a₀, b⟩, some ⟨a₀, c⟩, ?_, ?_, ?_, ?_⟩
    · rw [consPlantedTree_parent_some, hpa, embedBranchVertex_some]; rfl
    · rw [consPlantedTree_parent_some, hpb, embedBranchVertex_some]; rfl
    · exact hac
    · rw [consPlantedTree_parent_some, consPlantedTree_label_embed]
      exact hbd
  · right
    refine ⟨some ⟨a₀, a⟩, some ⟨a₀, b⟩, some ⟨a₀, c⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; exact hab (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj heq)).2)
    · rw [consPlantedTree_parent_some, hpa, embedBranchVertex_some]; rfl
    · rw [consPlantedTree_parent_some, hpb, embedBranchVertex_some]; rfl
    · rw [consPlantedTree_parent_some, consPlantedTree_label_embed]
      exact had
    · rw [consPlantedTree_parent_some, consPlantedTree_label_embed]
      exact hbd

/-- Two distinct branches whose root-children both have label `i` form a backtracking star at the
planted root edge `(u₁ → ∘)`. -/
theorem consPlantedTree_star_of_two_children {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    {m : Fin (d + 1)} {Ts : Fin m.1 → PlantedTree d (h + 1) n}
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) {a₁ a₂ : Fin m.1} (hne : a₁ ≠ a₂)
    (hc₁ : (Ts a₁).childLabel = i) (hc₂ : (Ts a₂).childLabel = i) :
    IsBacktracking (consPlantedTree i r hr m Ts hroot) := by
  right
  let u₁ : (consPlantedTree i r hr m Ts hroot).shape.NonRoot :=
    some ⟨a₁, (Ts a₁).shape.rootChild⟩
  let u₂ : (consPlantedTree i r hr m Ts hroot).shape.NonRoot :=
    some ⟨a₂, (Ts a₂).shape.rootChild⟩
  let c : (consPlantedTree i r hr m Ts hroot).shape.NonRoot := none
  refine ⟨u₁, u₂, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact hne (Sigma.mk.inj_iff.mp (Option.some.inj heq)).1
  · rw [consPlantedTree_parent_some, PlantedShape.parent_succ, subtree_parent_rootChild,
      embedBranchVertex_none]; rfl
  · rw [consPlantedTree_parent_some, PlantedShape.parent_succ, subtree_parent_rootChild,
      embedBranchVertex_none]; rfl
  · rw [consPlantedTree_parent_none]
    change (Ts a₁).label (some (Ts a₁).shape.rootChild) = i
    rw [← PlantedTree.childLabel_def]
    exact hc₁
  · rw [consPlantedTree_parent_none]
    change (Ts a₂).label (some (Ts a₂).shape.rootChild) = i
    rw [← PlantedTree.childLabel_def]
    exact hc₂

private lemma exists_grandchild_for_path3 {d h n : ℕ} (U : PlantedTree d (h + 2) n)
    (b₀ : Fin U.rootArity.1) :
    ∃ c₀ v₀ : U.shape.NonRoot,
      U.shape.parent v₀ = some c₀ ∧
      U.shape.parent c₀ = none ∧
      U.label (some c₀) = U.childLabel ∧
      U.label (some v₀) = (U.branch b₀).childLabel := by
  rcases U with ⟨S₀, ℓ, hne⟩
  cases S₀ with
  | node p ch =>
      let b' : Fin p.1 := ⟨b₀.1, b₀.2⟩
      refine ⟨none, some ⟨b', (ch b').rootChild⟩, ?_, ?_, ?_, ?_⟩
      · change (SubtreeShape.node p ch).parent (some ⟨b', (ch b').rootChild⟩) = some none
        rw [SubtreeShape.parent_node_some, subtree_parent_rootChild, embedBranchVertex_none]
      · change (SubtreeShape.node p ch).parent none = none
        rw [SubtreeShape.parent_node_none]
      · rw [PlantedTree.childLabel_def, SubtreeShape.rootChild_node]
      · rw [PlantedTree.childLabel_def]
        exact (PlantedTree.branch_label_apply p ch ℓ hne b' (some (ch b').rootChild)).symm

/-- A branch with root-child `i` and a grandchild of label `r` forms a backtracking path of length
`3` back to the root `i`. -/
theorem consPlantedTree_path3_of_grandchild {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    {m : Fin (d + 1)} {Ts : Fin m.1 → PlantedTree d (h + 2) n}
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a₀ : Fin m.1)
    (hc : (Ts a₀).childLabel = i) (b₀ : Fin (Ts a₀).rootArity.1)
    (hgc : ((Ts a₀).branch b₀).childLabel = r) :
    IsBacktracking (consPlantedTree i r hr m Ts hroot) := by
  left
  obtain ⟨c₀, v₀, hpv, hpc, hlc, hlv⟩ := exists_grandchild_for_path3 (Ts a₀) b₀
  refine ⟨some ⟨a₀, v₀⟩, some ⟨a₀, c₀⟩, none, ?_, ?_, ?_, ?_⟩
  · rw [consPlantedTree_parent_some, hpv, embedBranchVertex_some]; rfl
  · rw [consPlantedTree_parent_some, hpc, embedBranchVertex_none]; rfl
  · change (Ts a₀).label (some v₀) = r
    exact hlv.trans hgc
  · rw [consPlantedTree_parent_none]
    change (Ts a₀).label (some c₀) = i
    exact hlc.trans hc

/-! ### `W`-independent bounded tree-expansion combinators -/

/-- Helper for finite products of nonnegative real functions. -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- A family `F W i` admits a `W`-independent bounded expansion over `barTrees d k n i` supported
on predicate `P`. -/
def HasNodeExpansion (d k : ℕ)
    (P : ∀ {n : ℕ}, PlantedTree d k n → Prop)
    (F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ) : Prop :=
  ∃ M > 0, ∀ n : ℕ, ∃ γ : PlantedTree d k n → ℝ,
    (∀ T, |γ T| ≤ M) ∧
    (∀ T, γ T ≠ 0 → P T) ∧
    ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) → ∀ i : Fin n,
      F W i = ∑ T ∈ barTrees d k n i, γ T * treeWeightW W T

theorem hasNodeExpansion_iff (d k : ℕ)
    (P : ∀ {n : ℕ}, PlantedTree d k n → Prop)
    (F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ) :
    HasNodeExpansion d k P F ↔
      ∃ M > 0, ∀ n : ℕ, ∃ γ : PlantedTree d k n → ℝ,
        (∀ T, |γ T| ≤ M) ∧
        (∀ T, γ T ≠ 0 → P T) ∧
        ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) → ∀ i : Fin n,
          F W i = ∑ T ∈ barTrees d k n i, γ T * treeWeightW W T :=
  Iff.rfl

/-- A pair-indexed family `H W i r` (`r ≠ i`) admits a `W`-independent bounded expansion over
`barTrees d k n r` supported on predicate `Q i r U`. -/
def HasPairExpansion (d k : ℕ)
    (Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop)
    (H : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∃ M > 0, ∀ n : ℕ, ∃ γ : Fin n → PlantedTree d k n → ℝ,
    (∀ i U, |γ i U| ≤ M) ∧
    (∀ i r U, r ≠ i → γ i U ≠ 0 → U.rootLabel = r → Q i r U) ∧
    ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) →
      ∀ i r : Fin n, r ≠ i →
        H W i r = ∑ U ∈ barTrees d k n r, γ i U * treeWeightW W U

theorem hasPairExpansion_iff (d k : ℕ)
    (Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop)
    (H : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) :
    HasPairExpansion d k Q H ↔
      ∃ M > 0, ∀ n : ℕ, ∃ γ : Fin n → PlantedTree d k n → ℝ,
        (∀ i U, |γ i U| ≤ M) ∧
        (∀ i r U, r ≠ i → γ i U ≠ 0 → U.rootLabel = r → Q i r U) ∧
        ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) →
          ∀ i r : Fin n, r ≠ i →
            H W i r = ∑ U ∈ barTrees d k n r, γ i U * treeWeightW W U :=
  Iff.rfl

theorem hasNodeExpansion_congr {d k : ℕ}
    {P : ∀ {n : ℕ}, PlantedTree d k n → Prop}
    {F₁ F₂ : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (heq : ∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ),
      W.IsSymm → (∀ r, W r r = 0) → ∀ i : Fin n, F₁ W i = F₂ W i)
    (hF : HasNodeExpansion d k P F₁) :
    HasNodeExpansion d k P F₂ := by
  obtain ⟨M, hM, hγ⟩ := hF
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hP, hsum⟩ := hγ n
  exact ⟨γ, hb, hP, fun W hW hd i ↦ (heq W hW hd i).symm.trans (hsum W hW hd i)⟩

theorem hasPairExpansion_congr {d k : ℕ}
    {Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop}
    {H₁ H₂ : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (heq : ∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ),
      W.IsSymm → (∀ r, W r r = 0) → ∀ i r : Fin n, r ≠ i → H₁ W i r = H₂ W i r)
    (hH : HasPairExpansion d k Q H₁) :
    HasPairExpansion d k Q H₂ := by
  obtain ⟨M, hM, hγ⟩ := hH
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hQ, hsum⟩ := hγ n
  exact ⟨γ, hb, hQ, fun W hW hd i r hri ↦ (heq W hW hd i r hri).symm.trans (hsum W hW hd i r hri)⟩

theorem hasNodeExpansion_zero (d k : ℕ) (P : ∀ {n : ℕ}, PlantedTree d k n → Prop) :
    HasNodeExpansion d k P (fun _ _ ↦ 0) :=
  ⟨1, zero_lt_one, fun _ ↦ ⟨0, fun _ ↦ by simp, fun _ h ↦ absurd rfl h, fun _ _ _ _ ↦ by simp⟩⟩

theorem hasNodeExpansion_mono {d k : ℕ}
    {P₁ P₂ : ∀ {n : ℕ}, PlantedTree d k n → Prop}
    {F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (himp : ∀ {n : ℕ} (T : PlantedTree d k n), P₁ T → P₂ T)
    (hF : HasNodeExpansion d k P₁ F) : HasNodeExpansion d k P₂ F := by
  obtain ⟨M, hM, hγ⟩ := hF
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hP, heq⟩ := hγ n
  exact ⟨γ, hb, fun T hne ↦ himp T (hP T hne), heq⟩

theorem hasNodeExpansion_add {d k : ℕ}
    {P : ∀ {n : ℕ}, PlantedTree d k n → Prop}
    {F₁ F₂ : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (h₁ : HasNodeExpansion d k P F₁) (h₂ : HasNodeExpansion d k P F₂) :
    HasNodeExpansion d k P (fun W i ↦ F₁ W i + F₂ W i) := by
  obtain ⟨M₁, hM₁, hγ₁⟩ := h₁
  obtain ⟨M₂, hM₂, hγ₂⟩ := h₂
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, fun n ↦ ?_⟩
  obtain ⟨γ₁, hb₁, hP₁, heq₁⟩ := hγ₁ n
  obtain ⟨γ₂, hb₂, hP₂, heq₂⟩ := hγ₂ n
  refine ⟨fun T ↦ γ₁ T + γ₂ T,
    fun T ↦ (abs_add_le _ _).trans (add_le_add (hb₁ T) (hb₂ T)),
    fun T hne ↦ ?_, fun W hW hd i ↦ ?_⟩
  · by_cases h0 : γ₁ T = 0
    · exact hP₂ T (by simpa [h0] using hne)
    · exact hP₁ T h0
  · simp_rw [add_mul, Finset.sum_add_distrib, ← heq₁ W hW hd i, ← heq₂ W hW hd i]

theorem hasNodeExpansion_smul {d k : ℕ}
    {P : ∀ {n : ℕ}, PlantedTree d k n → Prop} (c : ℝ)
    {F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hF : HasNodeExpansion d k P F) :
    HasNodeExpansion d k P (fun W i ↦ c * F W i) := by
  obtain ⟨M, hM, hγ⟩ := hF
  refine ⟨(|c| + 1) * M, mul_pos (by positivity) hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hP, heq⟩ := hγ n
  refine ⟨fun T ↦ c * γ T, fun T ↦ ?_,
    fun T hne ↦ hP T (right_ne_zero_of_mul hne), fun W hW hd i ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (by linarith) (hb T) (abs_nonneg _) (by positivity)
  · dsimp only at heq ⊢
    rw [heq W hW hd i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by ring

theorem hasNodeExpansion_sub {d k : ℕ}
    {P : ∀ {n : ℕ}, PlantedTree d k n → Prop}
    {F₁ F₂ : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (h₁ : HasNodeExpansion d k P F₁) (h₂ : HasNodeExpansion d k P F₂) :
    HasNodeExpansion d k P (fun W i ↦ F₁ W i - F₂ W i) := by
  have hneg := hasNodeExpansion_smul (-1) h₂
  simpa [sub_eq_add_neg] using hasNodeExpansion_add h₁ hneg

theorem hasNodeExpansion_finset_sum {ι : Type*} (s : Finset ι) {d k : ℕ}
    {P : ∀ {n : ℕ}, PlantedTree d k n → Prop}
    {F : ι → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hF : ∀ x ∈ s, HasNodeExpansion d k P (F x)) :
    HasNodeExpansion d k P (fun W i ↦ ∑ x ∈ s, F x W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasNodeExpansion_zero d k P
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hasNodeExpansion_add (hF a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

theorem hasPairExpansion_zero (d k : ℕ)
    (Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop) :
    HasPairExpansion d k Q (fun _ _ _ ↦ 0) :=
  ⟨1, zero_lt_one, fun _ ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ by simp,
    fun _ _ _ _ h ↦ absurd rfl h, fun _ _ _ _ _ _ ↦ by simp⟩⟩

theorem hasPairExpansion_mono {d k : ℕ}
    {Q₁ Q₂ : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop}
    {H : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (himp : ∀ {n : ℕ} (i r : Fin n) (U : PlantedTree d k n), r ≠ i → Q₁ i r U → Q₂ i r U)
    (hH : HasPairExpansion d k Q₁ H) : HasPairExpansion d k Q₂ H := by
  obtain ⟨M, hM, hγ⟩ := hH
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hQ, heq⟩ := hγ n
  exact ⟨γ, hb, fun i r U hri hne hroot ↦ himp i r U hri (hQ i r U hri hne hroot), heq⟩

theorem hasPairExpansion_add {d k : ℕ}
    {Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop}
    {H₁ H₂ : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (h₁ : HasPairExpansion d k Q H₁) (h₂ : HasPairExpansion d k Q H₂) :
    HasPairExpansion d k Q (fun W i r ↦ H₁ W i r + H₂ W i r) := by
  obtain ⟨M₁, hM₁, hγ₁⟩ := h₁
  obtain ⟨M₂, hM₂, hγ₂⟩ := h₂
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, fun n ↦ ?_⟩
  obtain ⟨γ₁, hb₁, hQ₁, heq₁⟩ := hγ₁ n
  obtain ⟨γ₂, hb₂, hQ₂, heq₂⟩ := hγ₂ n
  refine ⟨fun i U ↦ γ₁ i U + γ₂ i U,
    fun i U ↦ (abs_add_le _ _).trans (add_le_add (hb₁ i U) (hb₂ i U)),
    fun i r U hri hne hroot ↦ ?_, fun W hW hd i r hri ↦ ?_⟩
  · by_cases h0 : γ₁ i U = 0
    · exact hQ₂ i r U hri (by simpa [h0] using hne) hroot
    · exact hQ₁ i r U hri h0 hroot
  · simp_rw [add_mul, Finset.sum_add_distrib, ← heq₁ W hW hd i r hri, ← heq₂ W hW hd i r hri]

theorem hasPairExpansion_smul {d k : ℕ}
    {Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop} (c : ℝ)
    {H : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hH : HasPairExpansion d k Q H) :
    HasPairExpansion d k Q (fun W i r ↦ c * H W i r) := by
  obtain ⟨M, hM, hγ⟩ := hH
  refine ⟨(|c| + 1) * M, mul_pos (by positivity) hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hQ, heq⟩ := hγ n
  refine ⟨fun i U ↦ c * γ i U, fun i U ↦ ?_,
    fun i r U hri hne ↦ hQ i r U hri (right_ne_zero_of_mul hne),
    fun W hW hd i r hri ↦ ?_⟩
  · rw [abs_mul]; exact mul_le_mul (by linarith) (hb i U) (abs_nonneg _) (by positivity)
  · dsimp only at heq ⊢
    rw [heq W hW hd i r hri, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hasPairExpansion_sub {d k : ℕ}
    {Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop}
    {H₁ H₂ : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (h₁ : HasPairExpansion d k Q H₁) (h₂ : HasPairExpansion d k Q H₂) :
    HasPairExpansion d k Q (fun W i r ↦ H₁ W i r - H₂ W i r) := by
  have hneg := hasPairExpansion_smul (-1) h₂
  simpa [sub_eq_add_neg] using hasPairExpansion_add h₁ hneg

theorem hasPairExpansion_finset_sum {ι : Type*} (s : Finset ι) {d k : ℕ}
    {Q : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d k n → Prop}
    {H : ι → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hH : ∀ x ∈ s, HasPairExpansion d k Q (H x)) :
    HasPairExpansion d k Q (fun W i r ↦ ∑ x ∈ s, H x W i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPairExpansion_zero d k Q
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hasPairExpansion_add (hH a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hH x (Finset.mem_insert_of_mem hx))

/-- View a node expansion `F W r` as a pair expansion independent of the avoided neighbor `i`. -/
theorem hasNodeExpansion_pair_of_hasNodeExpansion {d k : ℕ}
    {P : ∀ {n : ℕ}, PlantedTree d k n → Prop}
    {F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hF : HasNodeExpansion d k P F) :
    HasPairExpansion d k (fun _ _ U ↦ P U) (fun W _ r ↦ F W r) := by
  obtain ⟨M, hM, hγ⟩ := hF
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, hP, heq⟩ := hγ n
  exact ⟨fun _ U ↦ γ U, fun _ U ↦ hb U, fun _ _ U _ hne _ ↦ hP U hne,
    fun W hW hd _ r _ ↦ heq W hW hd r⟩

/-- Lift a single-depth node expansion from depth `h + 1` to `h + 2`. -/
theorem lift1_hasNodeExpansion {d h : ℕ}
    {P₁ : ∀ {n : ℕ}, PlantedTree d (h + 1) n → Prop}
    {P₂ : ∀ {n : ℕ}, PlantedTree d (h + 2) n → Prop}
    (hP_lift : ∀ {n : ℕ} (T : PlantedTree d (h + 1) n), P₁ T → P₂ (liftPlantedTree1 T))
    {F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hF : HasNodeExpansion d (h + 1) P₁ F) :
    HasNodeExpansion d (h + 2) P₂ F := by
  obtain ⟨M, hM, hγ⟩ := hF
  let C_sh : ℝ := (Fintype.card (PlantedShape d (h + 1)) : ℝ) + 1
  refine ⟨C_sh * M, mul_pos (by positivity) hM, fun n ↦ ?_⟩
  classical
  obtain ⟨γ, hb, hP, heq⟩ := hγ n
  let γ' : PlantedTree d (h + 2) n → ℝ := fun T' ↦
    ∑ T ∈ Finset.univ.filter (fun T : PlantedTree d (h + 1) n ↦ liftPlantedTree1 T = T'), γ T
  refine ⟨γ', fun T' ↦ ?_, fun T' hne ↦ ?_, fun W hW hd i ↦ ?_⟩
  · calc |γ' T'|
        ≤ ∑ T ∈ Finset.univ.filter (fun T ↦ liftPlantedTree1 T = T'), |γ T| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ Finset.univ.filter (fun T ↦ liftPlantedTree1 T = T'), M :=
          Finset.sum_le_sum fun T _ ↦ hb T
      _ = ((Finset.univ.filter (fun T ↦ liftPlantedTree1 T = T')).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C_sh * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM.le
          have hcard : ((Finset.univ.filter (fun T ↦ liftPlantedTree1 T = T')).card : ℝ) ≤
              (Fintype.card (PlantedShape d (h + 1)) : ℝ) := by
            exact_mod_cast card_fiber_liftPlantedTree1_le T'
          linarith
  · obtain ⟨T, hmem, hγT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [← (Finset.mem_filter.mp hmem).2]
    exact hP_lift T (hP T hγT)
  · rw [heq W hW hd i]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := barTrees d (h + 1) n i) (t := barTrees d (h + 2) n i)
      (g := liftPlantedTree1)
      (fun T hT ↦ mem_barTrees.mpr ((liftPlantedTree1_rootLabel T).trans (mem_barTrees.mp hT)))
      (fun T ↦ γ T * treeWeightW W T)
    rw [← hfib]
    refine Finset.sum_congr rfl fun T' hT' ↦ ?_
    have hi : T'.rootLabel = i := mem_barTrees.mp hT'
    have hset : (barTrees d (h + 1) n i).filter (fun T ↦ liftPlantedTree1 T = T') =
        Finset.univ.filter (fun T ↦ liftPlantedTree1 T = T') := by
      ext T; simp only [Finset.mem_filter, mem_barTrees, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← liftPlantedTree1_rootLabel, h, hi], h⟩⟩
    rw [hset, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [← (Finset.mem_filter.mp hT).2, treeWeightW_liftPlantedTree1]

/-- Lift a single-depth pair expansion from depth `h + 1` to `h + 2`. -/
theorem lift1_hasPairExpansion {d h : ℕ}
    {Q₁ : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (h + 1) n → Prop}
    {Q₂ : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (h + 2) n → Prop}
    (hQ_lift : ∀ {n : ℕ} (i r : Fin n) (U : PlantedTree d (h + 1) n),
      r ≠ i → Q₁ i r U → Q₂ i r (liftPlantedTree1 U))
    {H : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hH : HasPairExpansion d (h + 1) Q₁ H) :
    HasPairExpansion d (h + 2) Q₂ H := by
  obtain ⟨M, hM, hγ⟩ := hH
  let C_sh : ℝ := (Fintype.card (PlantedShape d (h + 1)) : ℝ) + 1
  refine ⟨C_sh * M, mul_pos (by positivity) hM, fun n ↦ ?_⟩
  classical
  obtain ⟨γ, hb, hQ, heq⟩ := hγ n
  let γ' : Fin n → PlantedTree d (h + 2) n → ℝ := fun i U' ↦
    ∑ U ∈ Finset.univ.filter (fun U : PlantedTree d (h + 1) n ↦ liftPlantedTree1 U = U'), γ i U
  refine ⟨γ', fun i U' ↦ ?_, fun i r U' hri hne hroot ↦ ?_, fun W hW hd i r hri ↦ ?_⟩
  · calc |γ' i U'|
        ≤ ∑ U ∈ Finset.univ.filter (fun U ↦ liftPlantedTree1 U = U'), |γ i U| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _U ∈ Finset.univ.filter (fun U ↦ liftPlantedTree1 U = U'), M :=
          Finset.sum_le_sum fun U _ ↦ hb i U
      _ = ((Finset.univ.filter (fun U ↦ liftPlantedTree1 U = U')).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C_sh * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM.le
          have hcard : ((Finset.univ.filter (fun U ↦ liftPlantedTree1 U = U')).card : ℝ) ≤
              (Fintype.card (PlantedShape d (h + 1)) : ℝ) := by
            exact_mod_cast card_fiber_liftPlantedTree1_le U'
          linarith
  · obtain ⟨U, hmem, hγU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have heqU := (Finset.mem_filter.mp hmem).2
    have hrU : U.rootLabel = r := by rw [← liftPlantedTree1_rootLabel, heqU, hroot]
    rw [← heqU]
    exact hQ_lift i r U hri (hQ i r U hri hγU hrU)
  · rw [heq W hW hd i r hri]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := barTrees d (h + 1) n r) (t := barTrees d (h + 2) n r)
      (g := liftPlantedTree1)
      (fun U hU ↦ mem_barTrees.mpr ((liftPlantedTree1_rootLabel U).trans (mem_barTrees.mp hU)))
      (fun U ↦ γ i U * treeWeightW W U)
    rw [← hfib]
    refine Finset.sum_congr rfl fun U' hU' ↦ ?_
    have hr : U'.rootLabel = r := mem_barTrees.mp hU'
    have hset : (barTrees d (h + 1) n r).filter (fun U ↦ liftPlantedTree1 U = U') =
        Finset.univ.filter (fun U ↦ liftPlantedTree1 U = U') := by
      ext U; simp only [Finset.mem_filter, mem_barTrees, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← liftPlantedTree1_rootLabel, h, hr], h⟩⟩
    rw [hset, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [← (Finset.mem_filter.mp hU).2, treeWeightW_liftPlantedTree1]

/-- Lift an unconstrained node expansion from depth `k₁` to any `k₂ ≥ k₁`. -/
theorem lift_bar_nodeExpansion {d : ℕ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {F : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hF : HasNodeExpansion d k₁ (fun _ ↦ True) F) :
    HasNodeExpansion d k₂ (fun _ ↦ True) F := by
  cases k₁ with
  | zero =>
      obtain ⟨_, _, hγ⟩ := hF
      refine ⟨1, zero_lt_one, fun n ↦ ⟨0, fun _ ↦ by simp, fun _ h ↦ absurd rfl h,
        fun W hW hd i ↦ ?_⟩⟩
      obtain ⟨_, _, _, heq⟩ := hγ n
      have hemp : barTrees d 0 n i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; exact fun T _ ↦ T.shape.elim
      rw [heq W hW hd i, hemp]; simp
  | succ h₁ =>
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction t with
      | zero => simpa
      | succ t ih =>
          rw [show h₁ + 1 + (t + 1) = (h₁ + t) + 2 by omega]
          have ih' : HasNodeExpansion d ((h₁ + t) + 1) (fun _ ↦ True) F := by
            rw [show (h₁ + t) + 1 = h₁ + 1 + t by omega]
            exact ih (by omega)
          exact lift1_hasNodeExpansion (fun _ _ ↦ trivial) ih'

/-- Lift a fixed-child pair expansion from depth `h + 1` to `h + t + 1`. -/
theorem lift_childLabel_pairExpansion {d h : ℕ} {t : ℕ}
    {H : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hH : HasPairExpansion d (h + 1) (fun i _ U ↦ U.childLabel = i) H) :
    HasPairExpansion d (h + t + 1) (fun i _ U ↦ U.childLabel = i) H := by
  induction t with
  | zero => simpa using hH
  | succ t ih =>
      exact lift1_hasPairExpansion
        (fun _ _ U _ hc ↦ (liftPlantedTree1_childLabel U).trans hc) ih

private def depth1LeafCount {d : ℕ} (S : SubtreeShape d 0) : Fin (d + 1) :=
  match S with
  | .leaf c => c

@[simp]
private lemma depth1LeafCount_leaf {d : ℕ} (c : Fin (d + 1)) :
    depth1LeafCount (.leaf c) = c := rfl

/-- Depth-`1` node expansion of `∑_{r ≠ i} W i r`. -/
theorem depth1_sum_nodeExpansion (d : ℕ) :
    HasNodeExpansion d 1 (fun _ ↦ True)
      (fun W i ↦ ∑ r ∈ Finset.univ.filter (· ≠ i), W i r) := by
  refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
  classical
  let γ : PlantedTree d 1 n → ℝ := fun T ↦ if (depth1LeafCount T.shape).1 = 0 then 1 else 0
  refine ⟨γ, fun T ↦ by simp only [γ]; split_ifs <;> norm_num, fun _ _ ↦ trivial,
    fun W hW _ i ↦ ?_⟩
  dsimp only
  have hbar : barTrees d 1 n i = (barTrees d 1 n i).filter (fun _ ↦ True) := by ext; simp
  rw [hbar, sum_depth_one_bijection i (fun _ ↦ True) (fun T ↦ γ T * treeWeightW W T)]
  have hfilt : (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ True) =
      Finset.univ.filter (· ≠ i) := by ext; simp
  rw [← Finset.sum_attach (Finset.univ.filter (· ≠ i))]
  refine Finset.sum_bij (fun r _ ↦ ⟨r.1, hfilt.symm ▸ r.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun r₁ _ r₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun r _ ↦ ⟨⟨r.1, hfilt ▸ r.2⟩, Finset.mem_attach _ _, rfl⟩) fun r _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp [γ, leafPlantedTree_shape, treeWeightW_leafPlantedTree, hW.apply r.1 i]
  · intro c _ hc0
    simp [γ, leafPlantedTree_shape, hc0]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Depth-`1` pair expansion of `W r i` supported on `U.childLabel = i`. -/
theorem depth1_edge_pairExpansion (d : ℕ) :
    HasPairExpansion d 1 (fun i _ U ↦ U.childLabel = i) (fun W i r ↦ W r i) := by
  refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
  classical
  let γ : Fin n → PlantedTree d 1 n → ℝ := fun i U ↦
    if U.childLabel = i ∧ (depth1LeafCount U.shape).1 = 0 then 1 else 0
  refine ⟨γ, fun i U ↦ by simp only [γ]; split_ifs <;> norm_num,
    fun i _ U _ hne _ ↦ ?_, fun W hW _ i r hri ↦ ?_⟩
  · simp only [γ] at hne
    split_ifs at hne with h
    · exact h.1
    · exact absurd rfl hne
  · have hbar : barTrees d 1 n r = (barTrees d 1 n r).filter (fun _ ↦ True) := by ext; simp
    rw [hbar, sum_depth_one_bijection r (fun _ ↦ True) (fun U ↦ γ i U * treeWeightW W U)]
    let r₀ : {x : Fin n // x ∈ Finset.univ.filter fun x ↦ x ≠ r ∧ True} :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri.symm, trivial⟩⟩
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp [γ, r₀, leafPlantedTree_shape, leafPlantedTree_childLabel,
          treeWeightW_leafPlantedTree, hW.apply i r]
      · intro c _ hc0
        simp [γ, leafPlantedTree_shape, hc0]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    · intro x _ hx
      have hne_xi : x.1 ≠ i := fun heq ↦ hx (Subtype.ext heq)
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [γ, leafPlantedTree_childLabel, hne_xi]
    · exact fun habs ↦ absurd (Finset.mem_attach _ r₀) habs

/-- Assemble `q : Fin (d + 1)` pair-expansions at root `i` across `r ≠ i`:
`W i r * ∏ a : Fin q.1, H a W i r` expands over `T ∈ barTrees d (h + 2) n i`. -/
theorem assembleBranches {d h : ℕ} (q : Fin (d + 1))
    {Q : Fin q.1 → ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (h + 1) n → Prop}
    {P : ∀ {n : ℕ}, PlantedTree d (h + 2) n → Prop}
    {H : Fin q.1 → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hH : ∀ a : Fin q.1, HasPairExpansion d (h + 1) (Q a) (H a))
    (hP : ∀ {n : ℕ} (i r : Fin n) (hr : r ≠ i)
      (Us : Fin q.1 → PlantedTree d (h + 1) n)
      (hroot : ∀ a : Fin q.1, (Us a).rootLabel = r),
      (∀ a : Fin q.1, Q a i r (Us a)) → P (consPlantedTree i r hr q Us hroot)) :
    HasNodeExpansion d (h + 2) P
      (fun W i ↦ ∑ r ∈ Finset.univ.filter (· ≠ i), W i r * ∏ a : Fin q.1, H a W i r) := by
  classical
  choose M hM hγ using hH
  refine ⟨∏ a : Fin q.1, M a, Finset.prod_pos fun a _ ↦ hM a, fun n ↦ ?_⟩
  choose γ hb hQ heq using fun a ↦ hγ a n
  let γ_out : PlantedTree d (h + 2) n → ℝ := fun T ↦
    if hm : T.rootArity = q then
      ∏ a : Fin q.1, γ a T.rootLabel (T.branch (a.cast (congrArg Fin.val hm).symm))
    else 0
  refine ⟨γ_out, fun T ↦ ?_, fun T hne ↦ ?_, fun W hW hd i ↦ ?_⟩
  · simp only [γ_out]
    split_ifs with hm
    · rw [Finset.abs_prod]
      exact prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ hb a _ _
    · simp [(Finset.prod_pos fun a _ ↦ hM a).le]
  · simp only [γ_out] at hne
    split_ifs at hne with hm
    · have heta := consPlantedTree_eta T
      let Us : Fin q.1 → PlantedTree d (h + 1) n :=
        fun a ↦ T.branch (a.cast (congrArg Fin.val hm).symm)
      have hroot : ∀ a : Fin q.1, (Us a).rootLabel = T.childLabel :=
        fun a ↦ PlantedTree.branch_rootLabel T _
      have hTeq : T = consPlantedTree T.rootLabel T.childLabel T.childLabel_ne_rootLabel
          q Us hroot := by
        conv_lhs => rw [← heta]
        cases hm; rfl
      rw [hTeq]
      refine hP T.rootLabel T.childLabel T.childLabel_ne_rootLabel Us hroot fun a ↦ ?_
      have hna : γ a T.rootLabel (Us a) ≠ 0 :=
        fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ a) h0)
      exact hQ a T.rootLabel T.childLabel (Us a) T.childLabel_ne_rootLabel hna (hroot a)
    · exact absurd rfl hne
  · dsimp only at heq ⊢
    have hpart : ∑ T ∈ barTrees d (h + 2) n i, γ_out T * treeWeightW W T =
        ∑ r ∈ (Finset.univ.filter (· ≠ i)).attach,
          ∑ T ∈ (barTrees d (h + 2) n i).filter (fun T ↦
              T.childLabel = r.1 ∧ T.rootArity = q ∧
                ∀ a : Fin T.rootArity.1, T.branch a ∈ barTrees d (h + 1) n r.1),
            γ_out T * treeWeightW W T := by
      have hsupp : ∑ T ∈ barTrees d (h + 2) n i, γ_out T * treeWeightW W T =
          ∑ T ∈ (barTrees d (h + 2) n i).filter (fun T ↦ T.rootArity = q),
            γ_out T * treeWeightW W T := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hnot ↦ ?_
        have hm : T.rootArity ≠ q := fun h ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
        simp [γ_out, hm]
      rw [hsupp, ← Finset.sum_biUnion]
      · congr 1; ext T
        simp only [Finset.mem_filter, mem_barTrees, Finset.mem_biUnion, Finset.mem_attach,
          true_and, Subtype.exists]
        refine ⟨fun ⟨hi, hm⟩ ↦ ⟨T.childLabel, ⟨Finset.mem_univ _, hi ▸ T.childLabel_ne_rootLabel⟩,
          hi, rfl, hm, fun a ↦ PlantedTree.branch_rootLabel T a⟩,
          fun ⟨_, _, hi, _, hm, _⟩ ↦ ⟨hi, hm⟩⟩
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun T h₁ h₂ ↦ hne (Subtype.ext
          ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1))
    rw [hpart, ← Finset.sum_attach (Finset.univ.filter (· ≠ i))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hri : r.1 ≠ i := (Finset.mem_filter.mp r.2).2
    rw [sum_consPlantedTree_fiber i r.1 hri q (barTrees d (h + 1) n r.1)
      (fun _ hU ↦ mem_barTrees.mp hU)]
    have hprod_H : (∏ a : Fin q.1, H a W i r.1) =
        ∑ Ts : (Fin q.1 → ↥(barTrees d (h + 1) n r.1)),
          ∏ a : Fin q.1, (γ a i (Ts a).1 * treeWeightW W (Ts a).1) := by
      have h1 : (∏ a : Fin q.1, H a W i r.1) =
          ∏ a : Fin q.1, ∑ U : ↥(barTrees d (h + 1) n r.1), γ a i U.1 * treeWeightW W U.1 := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [heq a W hW hd i r.1 hri, ← Finset.sum_coe_sort]
      rw [h1, Fintype.prod_sum]
    rw [hprod_H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Ts _ ↦ ?_
    simp only [γ_out, consPlantedTree_rootArity, ↓reduceDIte, consPlantedTree_rootLabel,
      consPlantedTree_branch, treeWeightW_consPlantedTree, hW.apply i r.1,
      Finset.prod_mul_distrib]
    have hcast :
        (∏ a : Fin q.1, γ a i (Ts (a.cast (congrArg Fin.val (rfl : q = q)).symm)).1) =
          ∏ a : Fin q.1, γ a i (Ts a).1 := rfl
    rw [hcast]
    ring

/-- Fixed-child assembly for `r ≠ i`: `W r i * ∏ b : Fin q.1, H b W r i` expands over
`U ∈ barTrees d (h + 2) n r` supported on `U.childLabel = i`. -/
theorem consFixedChild {d h : ℕ} (q : Fin (d + 1))
    {Q : Fin q.1 → ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (h + 1) n → Prop}
    {S : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (h + 2) n → Prop}
    {H : Fin q.1 → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hH : ∀ b : Fin q.1, HasPairExpansion d (h + 1) (Q b) (H b))
    (hS : ∀ {n : ℕ} (i r : Fin n) (hri : r ≠ i)
      (Vs : Fin q.1 → PlantedTree d (h + 1) n)
      (hroot : ∀ b : Fin q.1, (Vs b).rootLabel = i),
      (∀ b : Fin q.1, Q b r i (Vs b)) →
        S i r (consPlantedTree r i hri.symm q Vs hroot)) :
    HasPairExpansion d (h + 2) S
      (fun W i r ↦ W r i * ∏ b : Fin q.1, H b W r i) := by
  classical
  choose M hM hγ using hH
  refine ⟨∏ b : Fin q.1, M b, Finset.prod_pos fun b _ ↦ hM b, fun n ↦ ?_⟩
  choose γ hb hQ heq using fun b ↦ hγ b n
  let γ_out : Fin n → PlantedTree d (h + 2) n → ℝ := fun i U ↦
    if hc : U.childLabel = i then
      if hm : U.rootArity = q then
        ∏ b : Fin q.1, γ b U.rootLabel (U.branch (b.cast (congrArg Fin.val hm).symm))
      else 0
    else 0
  refine ⟨γ_out, fun i U ↦ ?_, fun i r U hri hne hrootU ↦ ?_, fun W hW hd i r hri ↦ ?_⟩
  · simp only [γ_out]
    split_ifs
    · rw [Finset.abs_prod]
      exact prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun b _ ↦ hb b _ _
    all_goals simp [(Finset.prod_pos fun b _ ↦ hM b).le]
  · simp only [γ_out] at hne
    split_ifs at hne with hc hm
    · have heta := consPlantedTree_eta U
      let Vs : Fin q.1 → PlantedTree d (h + 1) n :=
        fun b ↦ U.branch (b.cast (congrArg Fin.val hm).symm)
      have hrootV : ∀ b : Fin q.1, (Vs b).rootLabel = i :=
        fun b ↦ (PlantedTree.branch_rootLabel U _).trans hc
      have hUeq : U = consPlantedTree r i hri.symm q Vs hrootV := by
        conv_lhs => rw [← heta]
        subst hrootU; subst hc; cases hm; rfl
      rw [hUeq]
      refine hS i r hri Vs hrootV fun b ↦ ?_
      have hnb : γ b r (Vs b) ≠ 0 := by
        rw [← hrootU]
        exact fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ b) h0)
      exact hQ b r i (Vs b) hri.symm hnb (hrootV b)
    · exact absurd rfl hne
    · exact absurd rfl hne
  · dsimp only at heq ⊢
    have hfilt : ∑ U ∈ barTrees d (h + 2) n r, γ_out i U * treeWeightW W U =
        ∑ U ∈ (barTrees d (h + 2) n r).filter (fun U ↦
            U.childLabel = i ∧ U.rootArity = q ∧
              ∀ b : Fin U.rootArity.1, U.branch b ∈ barTrees d (h + 1) n i),
          γ_out i U * treeWeightW W U := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun U hU hnot ↦ ?_
      by_cases hc : U.childLabel = i
      · by_cases hm : U.rootArity = q
        · exfalso; refine hnot (Finset.mem_filter.mpr ⟨hU, hc, hm, fun b ↦ ?_⟩)
          exact mem_barTrees.mpr ((PlantedTree.branch_rootLabel U b).trans hc)
        · simp [γ_out, hc, hm]
      · simp [γ_out, hc]
    rw [hfilt, sum_consPlantedTree_fiber r i hri.symm q (barTrees d (h + 1) n i)
      (fun _ hV ↦ mem_barTrees.mp hV)]
    have hprod_H : (∏ b : Fin q.1, H b W r i) =
        ∑ Vs : (Fin q.1 → ↥(barTrees d (h + 1) n i)),
          ∏ b : Fin q.1, (γ b r (Vs b).1 * treeWeightW W (Vs b).1) := by
      have h1 : (∏ b : Fin q.1, H b W r i) =
          ∏ b : Fin q.1, ∑ V : ↥(barTrees d (h + 1) n i), γ b r V.1 * treeWeightW W V.1 := by
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [heq b W hW hd r i hri.symm, ← Finset.sum_coe_sort]
      rw [h1, Fintype.prod_sum]
    rw [hprod_H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Vs _ ↦ ?_
    simp only [γ_out, consPlantedTree_childLabel, consPlantedTree_rootArity, ↓reduceDIte,
      consPlantedTree_rootLabel, consPlantedTree_branch, treeWeightW_consPlantedTree,
      hW.apply i r, Finset.prod_mul_distrib]
    have hcast :
        (∏ b : Fin q.1, γ b r (Vs (b.cast (congrArg Fin.val (rfl : q = q)).symm)).1) =
          ∏ b : Fin q.1, γ b r (Vs b).1 := rfl
    rw [hcast]
    ring

/-- Split a `Fin q` product of a two-branch `if a.1 < r` selector into `x ^ r * y ^ p`. -/
theorem fin_prod_ite_lt {q : ℕ} (r p : ℕ) (hrp : r + p = q) (x y : ℝ) :
    (∏ a : Fin q, if a.1 < r then x else y) = x ^ r * y ^ p := by
  let e : Fin (r + p) ≃ Fin q := finCongr hrp
  rw [← Equiv.prod_comp e, Fin.prod_univ_add]
  congr 1
  · have hconst : x ^ r = ∏ _a : Fin r, x := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hlt : (e (Fin.castAdd p a)).1 < r := by simp [e]
    simp [hlt]
  · have hconst : y ^ p = ∏ _b : Fin p, y := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hnlt : ¬ (e (Fin.natAdd r b)).1 < r := by simp [e]
    simp [hnlt]

end Papers.arxiv_2604_25535
