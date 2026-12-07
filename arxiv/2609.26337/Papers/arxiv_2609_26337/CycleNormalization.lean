module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.ProofTheory.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import «Papers».arxiv_2609_26337.TraceManifolds
import Mathlib.Data.Fintype.Pi

/-!
# Tree Unraveling and Cycle Normalization for Cyclic Sequent Proofs

Tree unraveling of cyclic $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proofs into
infinitary $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivations, equivalence of cyclic pre-proofs via
invertible derivation homomorphisms, and transformation into cycle normal form with the
quantitative node bound $n^{2^{n/2}}$.

## Main declarations

- `Papers.arxiv_2609_26337.CycPreProof.treeUnraveling`,
  `Papers.arxiv_2609_26337.prop_treeUnraveling_isInfProof_iff`,
  `Papers.arxiv_2609_26337.prop_treeUnraveling_isInfProof`,
  `Papers.arxiv_2609_26337.FOIDSequent.IsCycProvable.isInfProvable`: Tree unraveling of a cyclic
  pre-proof into an infinitary derivation preserving the trace condition and provability.
- `Papers.arxiv_2609_26337.CycPreProof.Equiv`: Equivalence of cyclic pre-proofs via invertible
  derivation homomorphisms between their tree unravelings.
- `Papers.arxiv_2609_26337.thm_cycle_normalization`: Cycle normalization theorem producing an
  equivalent cyclic pre-proof in cycle normal form with at most $n^{2^{n/2}}$ nodes.

## Source correspondence

- `cyclic-proofs.tex`: Section 4.
- `generic-calculus.tex`: Section 5 (lines 39–45: cycle normal form and cycle normalization).
- `app-generic-calculuc.tex`: Appendix B.2
  (lines 295–335: cycle normal form, derivation homomorphisms, tree unraveling, equivalence,
  and cycle normalization with node bound $n^{2^{n/2}}$).
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Tree Unraveling and Infinitary Embedding -/

section TreeUnraveling

variable {Node : Type*} [Fintype Node] [DecidableEq Node]

/-- Extensionality for finite graph branches via their underlying node lists. -/
theorem GraphBranch.ext {P : CycPreProof Node} {b₁ b₂ : GraphBranch P}
    (h : b₁.path = b₂.path) : b₁ = b₂ := by
  cases b₁; cases b₂; cases h; rfl

/-- The root branch `[r]` of length $1$ in the graph $\mathcal{G}_{\mathcal{P}}$. -/
def GraphBranch.rootBranch (P : CycPreProof Node) : GraphBranch P where
  path := [P.toGraph.root]
  ne_nil := List.cons_ne_nil _ _
  head_eq_root := rfl
  is_chain := List.isChain_singleton _

/-- Extending a finite graph branch `b` by a single outgoing edge `(b.lastNode, m)` in
$\mathcal{G}_{\mathcal{P}}$. -/
def GraphBranch.snoc {P : CycPreProof Node} (b : GraphBranch P) (m : Node)
    (he : P.toGraph.edge b.lastNode m) : GraphBranch P where
  path := b.path ++ [m]
  ne_nil := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  head_eq_root := by
    rw [List.head_append_of_ne_nil b.ne_nil]
    exact b.head_eq_root
  is_chain := by
    refine List.isChain_append.mpr ⟨b.is_chain, List.isChain_singleton m, ?_⟩
    intro x hx y hy
    have hx' : x = b.lastNode := by
      have := List.getLast?_eq_some_getLast b.ne_nil
      rw [hx] at this; injection this
    have hy' : y = m := (Option.some.inj hy).symm
    rw [hx', hy']
    exact he

@[simp]
theorem GraphBranch.lastNode_rootBranch (P : CycPreProof Node) :
    (GraphBranch.rootBranch P).lastNode = P.toGraph.root := by
  cases P; simp [GraphBranch.lastNode_def, GraphBranch.rootBranch]

@[simp]
theorem GraphBranch.lastNode_snoc {P : CycPreProof Node} (b : GraphBranch P) (m : Node)
    (he : P.toGraph.edge b.lastNode m) :
    (b.snoc m he).lastNode = m := by
  cases b; simp [GraphBranch.lastNode_def, GraphBranch.snoc]

private def unravelEdgeTag (P : CycPreProof Node) (b₁ b₂ : GraphBranch P) : Option PremTag :=
  if b₂.path = b₁.path ++ [b₂.lastNode] then P.toGraph.edgeTag b₁.lastNode b₂.lastNode else none

/-- The tree unraveling $\mathcal{T}_{\mathcal{P}}$ of a cyclic pre-proof $\mathcal{P}$
(`app-generic-calculuc.tex` lines 307–321). -/
def CycPreProof.treeUnraveling (P : CycPreProof Node) : InfDerivation (GraphBranch P) where
  edgeTag := unravelEdgeTag P
  root := GraphBranch.rootBranch P
  label b := P.toGraph.label b.lastNode
  ruleApp b := P.toGraph.ruleApp b.lastNode
  valid_step b app happ := by
    obtain ⟨hconc, hprem, hex⟩ := P.toGraph.valid_step b.lastNode app happ
    refine ⟨hconc, ?_, ?_⟩
    · intro b' tag htag
      by_cases hp : b'.path = b.path ++ [b'.lastNode]
      · simp only [unravelEdgeTag, hp, ↓reduceIte] at htag
        exact hprem b'.lastNode tag htag
      · simp [unravelEdgeTag, hp] at htag
    · intro tag S' hS'
      obtain ⟨m, hm⟩ := hex tag S' hS'
      have he : P.toGraph.edge b.lastNode m := by
        change (P.toGraph.edgeTag b.lastNode m).isSome = true
        rw [hm]; rfl
      refine ⟨b.snoc m he, ?_⟩
      dsimp only [unravelEdgeTag]
      rw [GraphBranch.lastNode_snoc]
      change (if b.path ++ [m] = b.path ++ [m] then P.toGraph.edgeTag b.lastNode m else none) =
        some tag
      simp [hm]
  bud_no_child b hnone b' := by
    dsimp only [unravelEdgeTag]
    split_ifs with hp
    · exact P.toGraph.bud_no_child b.lastNode hnone b'.lastNode
    · rfl

/-- Characterization of directed edges in `P.treeUnraveling`. -/
theorem CycPreProof.treeUnraveling_edge_iff (P : CycPreProof Node) (b₁ b₂ : GraphBranch P) :
    P.treeUnraveling.edge b₁ b₂ ↔
      b₂.path = b₁.path ++ [b₂.lastNode] ∧ P.toGraph.edge b₁.lastNode b₂.lastNode := by
  change (unravelEdgeTag P b₁ b₂).isSome = true ↔ _
  dsimp only [unravelEdgeTag]
  by_cases hp : b₂.path = b₁.path ++ [b₂.lastNode]
  · simp [hp, InfDerivation.edge]
  · simp [hp]

/-- Every `treeUnraveling` is an infinitary pre-proof (no buds). -/
theorem CycPreProof.treeUnraveling_isPreProof (P : CycPreProof Node) :
    P.treeUnraveling.IsPreProof :=
  fun b ↦ P.toGraph_isPreProof b.lastNode

private theorem treeUnraveling_isEdgeTrace_of_edge {P : CycPreProof Node}
    {b₁ b₂ : GraphBranch P} (he : P.treeUnraveling.edge b₁ b₂) (τ τ' : FOFormula) :
    P.treeUnraveling.IsEdgeTrace b₁ b₂ τ τ' ↔
      P.toGraph.IsEdgeTrace b₁.lastNode b₂.lastNode τ τ' := by
  have hp : b₂.path = b₁.path ++ [b₂.lastNode] :=
    (P.treeUnraveling_edge_iff b₁ b₂).mp he |>.1
  have htag : P.treeUnraveling.edgeTag b₁ b₂ = P.toGraph.edgeTag b₁.lastNode b₂.lastNode := by
    change unravelEdgeTag P b₁ b₂ = _
    dsimp only [unravelEdgeTag]
    simp [hp]
  simp only [InfDerivation.IsEdgeTrace, htag]
  rfl

private theorem treeUnraveling_isEdgeProgress_of_edge {P : CycPreProof Node}
    {b₁ b₂ : GraphBranch P} (he : P.treeUnraveling.edge b₁ b₂) (τ τ' : FOFormula) :
    P.treeUnraveling.IsEdgeProgress b₁ b₂ τ τ' ↔
      P.toGraph.IsEdgeProgress b₁.lastNode b₂.lastNode τ τ' := by
  have hp : b₂.path = b₁.path ++ [b₂.lastNode] :=
    (P.treeUnraveling_edge_iff b₁ b₂).mp he |>.1
  have htag : P.treeUnraveling.edgeTag b₁ b₂ = P.toGraph.edgeTag b₁.lastNode b₂.lastNode := by
    change unravelEdgeTag P b₁ b₂ = _
    dsimp only [unravelEdgeTag]
    simp [hp]
  simp only [InfDerivation.IsEdgeProgress, htag]
  rfl

private def branchLiftAux {P : CycPreProof Node} {π : ℕ → Node} (hbr : P.toGraph.IsInfBranch π) :
    (i : ℕ) → { b : GraphBranch P // b.lastNode = π i }
  | 0 => ⟨GraphBranch.rootBranch P, (GraphBranch.lastNode_rootBranch P).trans hbr.1.symm⟩
  | i + 1 =>
    let prev := branchLiftAux hbr i
    ⟨prev.1.snoc (π (i + 1)) (by rw [prev.2]; exact hbr.2 i), GraphBranch.lastNode_snoc _ _ _⟩

private def branchLift {P : CycPreProof Node} {π : ℕ → Node} (hbr : P.toGraph.IsInfBranch π)
    (i : ℕ) : GraphBranch P :=
  (branchLiftAux hbr i).1

private theorem branchLift_lastNode {P : CycPreProof Node} {π : ℕ → Node}
    (hbr : P.toGraph.IsInfBranch π) (i : ℕ) : (branchLift hbr i).lastNode = π i :=
  (branchLiftAux hbr i).2

private theorem branchLift_isInfBranch {P : CycPreProof Node} {π : ℕ → Node}
    (hbr : P.toGraph.IsInfBranch π) :
    P.treeUnraveling.IsInfBranch (branchLift hbr) := by
  refine ⟨rfl, fun i ↦ (P.treeUnraveling_edge_iff _ _).mpr ⟨?_, ?_⟩⟩
  · change (branchLift hbr i).path ++ [π (i + 1)] =
      (branchLift hbr i).path ++ [(branchLift hbr (i + 1)).lastNode]
    rw [branchLift_lastNode]
  · rw [branchLift_lastNode, branchLift_lastNode]; exact hbr.2 i

/-- The tree unraveling `P.treeUnraveling` satisfies the trace condition if and only if
`P.toGraph` satisfies the trace condition. -/
theorem CycPreProof.treeUnraveling_hasTraceCondition_iff (P : CycPreProof Node) :
    P.treeUnraveling.HasTraceCondition ↔ P.toGraph.HasTraceCondition := by
  constructor
  · intro htc π hbr
    obtain ⟨k, τ, htr, hpr⟩ := htc (branchLift hbr) (branchLift_isInfBranch hbr)
    refine ⟨k, τ, fun i ↦ ?_, fun m ↦ ?_⟩
    · have h := (treeUnraveling_isEdgeTrace_of_edge
        ((branchLift_isInfBranch hbr).2 (k + i)) (τ i) (τ (i + 1))).mp (htr i)
      rwa [branchLift_lastNode, branchLift_lastNode] at h
    · obtain ⟨i, hi, hpi⟩ := hpr m
      have h := (treeUnraveling_isEdgeProgress_of_edge
        ((branchLift_isInfBranch hbr).2 (k + i)) (τ i) (τ (i + 1))).mp hpi
      rw [branchLift_lastNode, branchLift_lastNode] at h
      exact ⟨i, hi, h⟩
  · intro htc β hbr
    have hbr' : P.toGraph.IsInfBranch (fun i ↦ (β i).lastNode) :=
      ⟨by simpa [CycPreProof.treeUnraveling] using congrArg GraphBranch.lastNode hbr.1,
        fun i ↦ (P.treeUnraveling_edge_iff _ _).mp (hbr.2 i) |>.2⟩
    obtain ⟨k, τ, htr, hpr⟩ := htc _ hbr'
    refine ⟨k, τ, fun i ↦ ?_, fun m ↦ ?_⟩
    · exact (treeUnraveling_isEdgeTrace_of_edge (hbr.2 (k + i)) (τ i) (τ (i + 1))).mpr (htr i)
    · obtain ⟨i, hi, hpi⟩ := hpr m
      exact ⟨i, hi,
        (treeUnraveling_isEdgeProgress_of_edge (hbr.2 (k + i)) (τ i) (τ (i + 1))).mpr hpi⟩

/-- A cyclic pre-proof `P` is a cyclic proof of `S` if and only if its tree unraveling is an
infinitary proof of `S` (`app-generic-calculuc.tex` lines 323–325). -/
theorem prop_treeUnraveling_isInfProof_iff (P : CycPreProof Node) (S : FOIDSequent) :
    P.treeUnraveling.IsInfProofOf S ↔ P.IsCycProofOf S := by
  have hroot_eq : P.treeUnraveling.label P.treeUnraveling.root = P.deriv.label P.deriv.root := by
    change P.toGraph.label (GraphBranch.rootBranch P).lastNode = P.deriv.label P.deriv.root
    rw [GraphBranch.lastNode_rootBranch]
    rfl
  refine ⟨fun ⟨hroot, _, htc⟩ ↦ ⟨hroot_eq ▸ hroot, P.treeUnraveling_hasTraceCondition_iff.mp htc⟩,
    fun ⟨hroot, htc⟩ ↦ ⟨hroot_eq.symm ▸ hroot, P.treeUnraveling_isPreProof,
      P.treeUnraveling_hasTraceCondition_iff.mpr htc⟩⟩

/-- The tree unraveling of a cyclic proof of `S` is an infinitary proof of `S`
(`app-generic-calculuc.tex` lines 323–325). -/
theorem prop_treeUnraveling_isInfProof {P : CycPreProof Node} {S : FOIDSequent}
    (h : P.IsCycProofOf S) : P.treeUnraveling.IsInfProofOf S :=
  (prop_treeUnraveling_isInfProof_iff P S).mpr h

/-- Every cyclic-provable sequent is infinitary-provable (`cyclic-proofs.tex` line 15). -/
theorem FOIDSequent.IsCycProvable.isInfProvable {S : FOIDSequent} (h : S.IsCycProvable) :
    S.IsInfProvable := by
  rcases h with ⟨Node, _, _, P, hP⟩
  exact ⟨GraphBranch P, P.treeUnraveling, prop_treeUnraveling_isInfProof hP⟩

end TreeUnraveling

/-! ### Equivalence of Cyclic Pre-Proofs and Cycle Normalization -/

section CycleNormalization

/-- Identity derivation homomorphism. -/
def DerivationHom.id {Node : Type*} (D : InfDerivation Node) : DerivationHom D D where
  toFun x := x
  map_root := rfl
  map_edgeTag _ _ := rfl
  map_label _ := rfl
  map_ruleApp _ := rfl

/-- Composition of derivation homomorphisms. -/
def DerivationHom.comp {N₁ N₂ N₃ : Type*} {D₁ : InfDerivation N₁}
    {D₂ : InfDerivation N₂} {D₃ : InfDerivation N₃}
    (g : DerivationHom D₂ D₃) (f : DerivationHom D₁ D₂) : DerivationHom D₁ D₃ where
  toFun x := g.toFun (f.toFun x)
  map_root := by rw [f.map_root, g.map_root]
  map_edgeTag n m := by rw [f.map_edgeTag, g.map_edgeTag]
  map_label n := by rw [f.map_label, g.map_label]
  map_ruleApp n := by rw [f.map_ruleApp, g.map_ruleApp]

/-- Every derivation homomorphism preserves and reflects one-step edge traces. -/
theorem DerivationHom.map_isEdgeTrace_iff {N₁ N₂ : Type*}
    {D₁ : InfDerivation N₁} {D₂ : InfDerivation N₂}
    (f : DerivationHom D₁ D₂) (n m : N₁) (τ τ' : FOFormula) :
    D₁.IsEdgeTrace n m τ τ' ↔ D₂.IsEdgeTrace (f.toFun n) (f.toFun m) τ τ' := by
  simp only [InfDerivation.IsEdgeTrace, f.map_ruleApp, f.map_edgeTag]

/-- Every derivation homomorphism preserves and reflects one-step edge progressions. -/
theorem DerivationHom.map_isEdgeProgress_iff {N₁ N₂ : Type*}
    {D₁ : InfDerivation N₁} {D₂ : InfDerivation N₂}
    (f : DerivationHom D₁ D₂) (n m : N₁) (τ τ' : FOFormula) :
    D₁.IsEdgeProgress n m τ τ' ↔ D₂.IsEdgeProgress (f.toFun n) (f.toFun m) τ τ' := by
  simp only [InfDerivation.IsEdgeProgress, f.map_ruleApp, f.map_edgeTag]

private theorem DerivationHom.hasTraceCondition_of_hom {A B : Type*}
    {DA : InfDerivation A} {DB : InfDerivation B}
    (h : DerivationHom DA DB) (htc : DB.HasTraceCondition) : DA.HasTraceCondition := by
  intro π hbr
  have hbr' : DB.IsInfBranch (fun i ↦ h.toFun (π i)) :=
    ⟨by dsimp only; rw [hbr.1, h.map_root], fun i ↦ (h.map_edge_iff _ _).mp (hbr.2 i)⟩
  obtain ⟨k, τ, htr, hpr⟩ := htc _ hbr'
  refine ⟨k, τ, fun i ↦ (h.map_isEdgeTrace_iff _ _ _ _).mpr (htr i), fun m ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ := hpr m
  exact ⟨i, hi, (h.map_isEdgeProgress_iff _ _ _ _).mpr hpi⟩

/-- An invertible derivation homomorphism preserves and reflects the trace condition. -/
theorem DerivationHom.IsInvertible.hasTraceCondition_iff {N₁ N₂ : Type*}
    {D₁ : InfDerivation N₁} {D₂ : InfDerivation N₂}
    {f : DerivationHom D₁ D₂} (hinv : f.IsInvertible) :
    D₁.HasTraceCondition ↔ D₂.HasTraceCondition := by
  obtain ⟨g, _, _⟩ := hinv
  exact ⟨DerivationHom.hasTraceCondition_of_hom g, DerivationHom.hasTraceCondition_of_hom f⟩

/-- Two cyclic pre-proofs `P₁` and `P₂` are equivalent (`app-generic-calculuc.tex` line 327) if
there exists an invertible derivation homomorphism from `P₁.treeUnraveling` to
`P₂.treeUnraveling`. -/
def CycPreProof.Equiv {N₁ N₂ : Type*} [Fintype N₁] [DecidableEq N₁]
    [Fintype N₂] [DecidableEq N₂] (P₁ : CycPreProof N₁) (P₂ : CycPreProof N₂) : Prop :=
  ∃ f : DerivationHom P₁.treeUnraveling P₂.treeUnraveling, f.IsInvertible

/-- Reflexivity of cyclic pre-proof equivalence. -/
theorem CycPreProof.Equiv.refl {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : P.Equiv P :=
  ⟨DerivationHom.id _, DerivationHom.id _, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Symmetry of cyclic pre-proof equivalence. -/
theorem CycPreProof.Equiv.symm {N₁ N₂ : Type*} [Fintype N₁] [DecidableEq N₁]
    [Fintype N₂] [DecidableEq N₂] {P₁ : CycPreProof N₁} {P₂ : CycPreProof N₂}
    (h : P₁.Equiv P₂) : P₂.Equiv P₁ := by
  obtain ⟨f, g, hgf, hfg⟩ := h
  exact ⟨g, f, hfg, hgf⟩

/-- Transitivity of cyclic pre-proof equivalence. -/
theorem CycPreProof.Equiv.trans {N₁ N₂ N₃ : Type*} [Fintype N₁] [DecidableEq N₁]
    [Fintype N₂] [DecidableEq N₂] [Fintype N₃] [DecidableEq N₃]
    {P₁ : CycPreProof N₁} {P₂ : CycPreProof N₂} {P₃ : CycPreProof N₃}
    (h₁₂ : P₁.Equiv P₂) (h₂₃ : P₂.Equiv P₃) : P₁.Equiv P₃ := by
  obtain ⟨f₁, g₁, hgf₁, hfg₁⟩ := h₁₂
  obtain ⟨f₂, g₂, hgf₂, hfg₂⟩ := h₂₃
  refine ⟨f₂.comp f₁, g₁.comp g₂, fun x ↦ ?_, fun y ↦ ?_⟩
  · change g₁.toFun (g₂.toFun (f₂.toFun (f₁.toFun x))) = x
    rw [hgf₂, hgf₁]
  · change f₂.toFun (f₁.toFun (g₁.toFun (g₂.toFun y))) = y
    rw [hfg₁, hfg₂]

/-- Equivalent cyclic pre-proofs prove the same sequents. -/
theorem CycPreProof.Equiv.isCycProofOf_iff {N₁ N₂ : Type*} [Fintype N₁] [DecidableEq N₁]
    [Fintype N₂] [DecidableEq N₂] {P₁ : CycPreProof N₁} {P₂ : CycPreProof N₂}
    (heq : P₁.Equiv P₂) (S : FOIDSequent) :
    P₁.IsCycProofOf S ↔ P₂.IsCycProofOf S := by
  obtain ⟨f, hinv⟩ := heq
  rw [← prop_treeUnraveling_isInfProof_iff, ← prop_treeUnraveling_isInfProof_iff]
  have hroot : P₁.treeUnraveling.label P₁.treeUnraveling.root =
      P₂.treeUnraveling.label P₂.treeUnraveling.root := by
    rw [f.map_label, f.map_root]
  have htc := hinv.hasTraceCondition_iff
  exact ⟨fun ⟨hr, _, ht⟩ ↦ ⟨hroot.symm.trans hr, P₂.treeUnraveling_isPreProof, htc.mp ht⟩,
    fun ⟨hr, _, ht⟩ ↦ ⟨hroot.trans hr, P₁.treeUnraveling_isPreProof, htc.mpr ht⟩⟩

/-! #### Explicit Cycle-Normal-Form Unfolding and Quantitative Bound -/

@[simp]
private theorem toGraph_root {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : P.toGraph.root = P.deriv.root := rfl

private instance instDecidableEqGraphBranch {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} : DecidableEq (GraphBranch P) := fun a b ↦
  if h : a.path = b.path then isTrue (GraphBranch.ext h)
  else isFalse fun hab ↦ h (congrArg GraphBranch.path hab)

private abbrev CnfNode {Node : Type*} [Fintype Node] [DecidableEq Node] (P : CycPreProof Node) :
    Type _ :=
  { b : GraphBranch P // b.path.dropLast.Nodup }

private theorem cnfNode_length_le {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (x : CnfNode P) :
    x.1.path.length ≤ Fintype.card Node + 1 := by
  have hdl := x.2.length_le_card
  have hlen : x.1.path.dropLast.length = x.1.path.length - 1 := List.length_dropLast
  omega

private theorem finite_cnfNode {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : Finite (CnfNode P) := by
  let f : CnfNode P → Fin (Fintype.card Node + 1) → Option Node :=
    fun x j ↦ x.1.path[j.1]?
  refine Finite.of_injective f fun x y hxy ↦ ?_
  apply Subtype.ext; apply GraphBranch.ext
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < Fintype.card Node + 1
  · exact congrFun hxy ⟨i, hi⟩
  · have hx := cnfNode_length_le x
    have hy := cnfNode_length_le y
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private noncomputable instance instFintypeCnfNode {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} : Fintype (CnfNode P) :=
  @Fintype.ofFinite (CnfNode P) (finite_cnfNode P)

private theorem head_of_append_eq {α : Type*} {l₁ l₂ l : List α}
    (hne : l₁ ≠ []) (heq : l₁ ++ l₂ = l) (hl : l ≠ []) :
    l₁.head hne = l.head hl := by
  subst heq
  exact (List.head_append_of_ne_nil hne).symm

private theorem dropLast_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).dropLast = l.dropLast.map f := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.length_map, List.map_take]

private theorem card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase a) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private def subtypeList {α : Type*} {p : α → Prop} :
    (l : List α) → (∀ x ∈ l, p x) → List { x : α // p x }
  | [], _ => []
  | a :: t, h =>
    ⟨a, h a (by simp)⟩ :: subtypeList t fun x hx ↦ h x (by simp [hx])

private theorem subtypeList_map_val {α : Type*} {p : α → Prop}
    (l : List α) (h : ∀ x ∈ l, p x) :
    (subtypeList l h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [subtypeList, ih]

private theorem subtypeList_nodup {α : Type*} {p : α → Prop} :
    ∀ {l : List α}, l.Nodup → ∀ (h : ∀ x ∈ l, p x), (subtypeList l h).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hl, h => by
    rcases List.nodup_cons.mp hl with ⟨hat, htn⟩
    refine List.nodup_cons.mpr ⟨fun hm ↦ hat ?_, subtypeList_nodup htn _⟩
    have hmem : a ∈ (subtypeList t _).map Subtype.val := List.mem_map.mpr ⟨_, hm, rfl⟩
    rwa [subtypeList_map_val] at hmem

private def cnfDropLast {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (b : GraphBranch P) (hlen : 2 ≤ b.path.length) :
    GraphBranch P where
  path := b.path.dropLast
  ne_nil := by
    intro h; have := congrArg List.length h
    simp only [List.length_dropLast, List.length_nil] at this; omega
  head_eq_root := by
    have hne : b.path.dropLast ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil] at this; omega
    have hdecomp : b.path.dropLast ++ [b.lastNode] = b.path := by
      rw [GraphBranch.lastNode_def]
      exact List.dropLast_append_getLast b.ne_nil
    exact (head_of_append_eq hne hdecomp b.ne_nil).trans b.head_eq_root
  is_chain := by
    have hdecomp : b.path.dropLast ++ [b.lastNode] = b.path := by
      rw [GraphBranch.lastNode_def]
      exact List.dropLast_append_getLast b.ne_nil
    have hch := b.is_chain
    rw [← hdecomp] at hch
    exact (List.isChain_append.mp hch).1

private def cnfTakeBranch {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (b : GraphBranch P) (k : ℕ) (hk : 1 ≤ k) :
    GraphBranch P where
  path := b.path.take k
  ne_nil := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_nil] at hlen
    have hpos : 0 < b.path.length := List.length_pos_iff.mpr b.ne_nil
    omega
  head_eq_root := by
    have hne : b.path.take k ≠ [] := by
      intro h; have hlen := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      have hpos : 0 < b.path.length := List.length_pos_iff.mpr b.ne_nil
      omega
    have hdecomp : b.path.take k ++ b.path.drop k = b.path := List.take_append_drop k b.path
    exact (head_of_append_eq hne hdecomp b.ne_nil).trans b.head_eq_root
  is_chain := by
    have hdecomp : b.path.take k ++ b.path.drop k = b.path := List.take_append_drop k b.path
    have hch := b.is_chain
    rw [← hdecomp] at hch
    exact (List.isChain_append.mp hch).1

private theorem cnfTakeBranch_dropLast_nodup {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (x : CnfNode P) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ x.1.path.length - 1) :
    (cnfTakeBranch x.1 k hk).path.dropLast.Nodup := by
  have h1 : (x.1.path.dropLast.take k).dropLast.Sublist x.1.path.dropLast :=
    (List.dropLast_sublist _).trans (List.take_sublist _ _)
  have h2 : x.1.path.take k = x.1.path.dropLast.take k := by
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left hle]
  rw [← h2] at h1
  exact x.2.sublist h1

private theorem cnfTakeBranch_lastNode {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (b : GraphBranch P) {k : ℕ} (hk : 1 ≤ k) (hlt : k - 1 < b.path.length) :
    (cnfTakeBranch b k hk).lastNode = b.path[k - 1] := by
  rw [GraphBranch.lastNode_def, List.getLast_eq_getElem]
  simp only [cnfTakeBranch, List.getElem_take,
    List.length_take_of_le (by omega : k ≤ b.path.length)]

private def cnfRoot {Node : Type*} [Fintype Node] [DecidableEq Node] (P : CycPreProof Node) :
    CnfNode P :=
  ⟨GraphBranch.rootBranch P, by simp [GraphBranch.rootBranch]⟩

@[simp]
private theorem cnfRoot_lastNode {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : (cnfRoot P).1.lastNode = P.deriv.root :=
  GraphBranch.lastNode_rootBranch P

private def cnfEdgeTag {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (x y : CnfNode P) : Option PremTag :=
  if x.1.path.Nodup ∧ y.1.path = x.1.path ++ [y.1.lastNode] then
    P.toGraph.edgeTag x.1.lastNode y.1.lastNode
  else none

private def cnfRepeat {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (x : CnfNode P) : CnfNode P :=
  if h : x.1.lastNode ∈ x.1.path.dropLast then
    let idx := x.1.path.dropLast.idxOf x.1.lastNode
    have hidx_lt : idx < x.1.path.dropLast.length := List.idxOf_lt_length_of_mem h
    have hle : idx + 1 ≤ x.1.path.length - 1 := by
      rw [List.length_dropLast] at hidx_lt; omega
    ⟨cnfTakeBranch x.1 (idx + 1) (Nat.succ_pos _),
      cnfTakeBranch_dropLast_nodup x (Nat.succ_pos _) hle⟩
  else cnfRoot P

private theorem cnfRepeat_eq_of_mem {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} {x : CnfNode P} (h : x.1.lastNode ∈ x.1.path.dropLast) :
    cnfRepeat P x =
      ⟨cnfTakeBranch x.1 (x.1.path.dropLast.idxOf x.1.lastNode + 1) (Nat.succ_pos _),
        cnfTakeBranch_dropLast_nodup x (Nat.succ_pos _)
          (by
            have := List.idxOf_lt_length_of_mem h
            rw [List.length_dropLast] at this; omega)⟩ := by
  dsimp only [cnfRepeat]
  split_ifs; rfl

private theorem cnfNode_not_nodup_iff {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (x : CnfNode P) :
    ¬ x.1.path.Nodup ↔ x.1.lastNode ∈ x.1.path.dropLast := by
  have hdecomp : x.1.path.dropLast ++ [x.1.lastNode] = x.1.path := by
    rw [GraphBranch.lastNode_def]
    exact List.dropLast_append_getLast x.1.ne_nil
  rw [← hdecomp, List.nodup_append]
  simp [x.2]

private theorem cnfRepeat_props {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} {x : CnfNode P} (hbud : ¬ x.1.path.Nodup) :
    (cnfRepeat P x).1.path.Nodup ∧
      (cnfRepeat P x).1.lastNode = x.1.lastNode ∧
      ∃ k : ℕ, 1 ≤ k ∧ k < x.1.path.length ∧ (cnfRepeat P x).1.path = x.1.path.take k := by
  have hmem : x.1.lastNode ∈ x.1.path.dropLast := (cnfNode_not_nodup_iff x).mp hbud
  set idx := x.1.path.dropLast.idxOf x.1.lastNode
  have hidx_lt : idx < x.1.path.dropLast.length := List.idxOf_lt_length_of_mem hmem
  have hlen_dl : x.1.path.dropLast.length = x.1.path.length - 1 := List.length_dropLast
  have hpath : (cnfRepeat P x).1.path = x.1.path.take (idx + 1) := by
    rw [cnfRepeat_eq_of_mem hmem]; rfl
  have hnod : (cnfRepeat P x).1.path.Nodup := by
    rw [hpath]
    have htake : x.1.path.take (idx + 1) = x.1.path.dropLast.take (idx + 1) := by
      rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [htake]; exact x.2.sublist (List.take_sublist _ _)
  have hlast : (cnfRepeat P x).1.lastNode = x.1.lastNode := by
    rw [cnfRepeat_eq_of_mem hmem, cnfTakeBranch_lastNode x.1 (Nat.succ_pos _) (by omega)]
    change x.1.path[idx] = x.1.lastNode
    rw [← List.getElem_dropLast (xs := x.1.path) (i := idx) hidx_lt]
    exact List.getElem_idxOf hidx_lt
  exact ⟨hnod, hlast, idx + 1, Nat.succ_pos _, by omega, hpath⟩

private noncomputable def cnfUnfold {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : CycPreProof (CnfNode P) where
  deriv :=
    { edgeTag := cnfEdgeTag P
      root := cnfRoot P
      label x := P.toGraph.label x.1.lastNode
      ruleApp x := if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none
      valid_step x app happ := by
        by_cases hnod : x.1.path.Nodup
        · simp only [hnod, ↓reduceIte] at happ
          obtain ⟨hconc, hprem, hex⟩ := P.toGraph.valid_step x.1.lastNode app happ
          refine ⟨hconc, ?_, ?_⟩
          · intro y tag htag
            by_cases hcond : x.1.path.Nodup ∧ y.1.path = x.1.path ++ [y.1.lastNode]
            · simp only [cnfEdgeTag, hcond, and_self, ↓reduceIte] at htag
              exact hprem y.1.lastNode tag htag
            · simp [cnfEdgeTag, hcond] at htag
          · intro tag S' hS'
            obtain ⟨m, hm⟩ := hex tag S' hS'
            have he : P.toGraph.edge x.1.lastNode m := by
              change (P.toGraph.edgeTag x.1.lastNode m).isSome = true
              rw [hm]; rfl
            let y : CnfNode P := ⟨x.1.snoc m he, by
              change (x.1.path ++ [m]).dropLast.Nodup
              rwa [List.dropLast_concat]⟩
            refine ⟨y, ?_⟩
            dsimp only [cnfEdgeTag, y]
            rw [GraphBranch.lastNode_snoc]
            change (if x.1.path.Nodup ∧ x.1.path ++ [m] = x.1.path ++ [m] then
              P.toGraph.edgeTag x.1.lastNode m else none) = some tag
            simp [hnod, hm]
        · simp [hnod] at happ
      bud_no_child x hnone y := by
        by_cases hnod : x.1.path.Nodup
        · simp only [hnod, ↓reduceIte] at hnone
          exact False.elim (P.toGraph_isPreProof x.1.lastNode
            ((P.toGraph.rule_eq_none_iff _).mpr hnone))
        · dsimp only [cnfEdgeTag]; simp [hnod] }
  depth x := x.1.path.length - 1
  depth_root := rfl
  depth_edge {x y} he := by
    change (cnfEdgeTag P x y).isSome = true at he
    by_cases hcond : x.1.path.Nodup ∧ y.1.path = x.1.path ++ [y.1.lastNode]
    · have hlen : y.1.path.length = x.1.path.length + 1 := by
        rw [hcond.2, List.length_append]; rfl
      have hpos : 1 ≤ x.1.path.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr x.1.ne_nil)
      omega
    · simp [cnfEdgeTag, hcond] at he
  unique_parent y hne := by
    have hlen2 : 2 ≤ y.1.path.length := by
      have hpos : 1 ≤ y.1.path.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr y.1.ne_nil)
      rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
      · exfalso; apply hne
        apply Subtype.ext; apply GraphBranch.ext
        match hp : y.1.path with
        | [] => exact False.elim (y.1.ne_nil hp)
        | [a] =>
          have ha : a = P.toGraph.root := by simpa [hp] using y.1.head_eq_root
          simp [cnfRoot, GraphBranch.rootBranch, ha]
        | _ :: _ :: _ => simp [hp] at h1
      · exact hgt
    let p : CnfNode P := ⟨cnfDropLast y.1 hlen2, y.2.sublist (List.dropLast_sublist _)⟩
    have hp_concat : y.1.path = p.1.path ++ [y.1.lastNode] := by
      rw [GraphBranch.lastNode_def]
      exact (List.dropLast_append_getLast y.1.ne_nil).symm
    have hp_edge_g : P.toGraph.edge p.1.lastNode y.1.lastNode := by
      have hch := y.1.is_chain
      rw [hp_concat] at hch
      have hrel := (List.isChain_append.mp hch).2.2
      have hlast_p : p.1.path.getLast? = some p.1.lastNode := by
        rw [GraphBranch.lastNode_def]
        exact List.getLast?_eq_some_getLast p.1.ne_nil
      exact hrel p.1.lastNode hlast_p y.1.lastNode rfl
    refine ⟨p, ?_, ?_⟩
    · change (cnfEdgeTag P p y).isSome = true
      dsimp only [cnfEdgeTag]
      have hcond : p.1.path.Nodup ∧ y.1.path = p.1.path ++ [y.1.lastNode] := ⟨y.2, hp_concat⟩
      simp only [hcond, and_self, ↓reduceIte]
      exact hp_edge_g
    · intro q hq
      change (cnfEdgeTag P q y).isSome = true at hq
      by_cases hcond : q.1.path.Nodup ∧ y.1.path = q.1.path ++ [y.1.lastNode]
      · apply Subtype.ext; apply GraphBranch.ext
        change q.1.path = y.1.path.dropLast
        rw [hcond.2, List.dropLast_concat]
      · simp [cnfEdgeTag, hcond] at hq
  repeatFun := cnfRepeat P
  repeat_not_bud x hx := by
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hx ⊢
    have hnot : ¬ x.1.path.Nodup := by
      intro hnod
      change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) = none at hx
      simp only [hnod, ↓reduceIte] at hx
      exact P.toGraph_isPreProof x.1.lastNode ((P.toGraph.rule_eq_none_iff _).mpr hx)
    have hnod := (cnfRepeat_props hnot).1
    change (if (cnfRepeat P x).1.path.Nodup then _ else none) ≠ none
    simp only [hnod, ↓reduceIte]
    exact fun h ↦ P.toGraph_isPreProof _ ((P.toGraph.rule_eq_none_iff _).mpr h)
  repeat_companion x hx := by
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hx
    have hnot : ¬ x.1.path.Nodup := by
      intro hnod
      change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) = none at hx
      simp only [hnod, ↓reduceIte] at hx
      exact P.toGraph_isPreProof x.1.lastNode ((P.toGraph.rule_eq_none_iff _).mpr hx)
    change P.toGraph.label (cnfRepeat P x).1.lastNode = P.toGraph.label x.1.lastNode
    rw [(cnfRepeat_props hnot).2.1]

private theorem cnfUnfold_isInCycleNormalForm {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : (cnfUnfold P).IsInCycleNormalForm := by
  intro x hx
  rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hx
  have hnot : ¬ x.1.path.Nodup := by
    intro hnod
    change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) = none at hx
    simp only [hnod, ↓reduceIte] at hx
    exact P.toGraph_isPreProof x.1.lastNode ((P.toGraph.rule_eq_none_iff _).mpr hx)
  obtain ⟨-, -, k, hk1, hklt, hpath⟩ := cnfRepeat_props hnot
  have hstep : ∀ d : ℕ, k + d ≤ x.1.path.length →
      ∀ (y : CnfNode P), y.1.path = x.1.path.take (k + d) →
        (cnfUnfold P).deriv.IsAncestor (cnfRepeat P x) y := by
    intro d
    induction d with
    | zero =>
      intro _ y hy
      have : y = cnfRepeat P x :=
        Subtype.ext (GraphBranch.ext (hy.trans (by simpa using hpath.symm)))
      rw [this]; exact .refl
    | succ d ih =>
      intro hle y hy
      have hlen2 : 2 ≤ y.1.path.length := by
        rw [hy, List.length_take, Nat.min_eq_left hle]; omega
      let prev : CnfNode P := ⟨cnfDropLast y.1 hlen2, y.2.sublist (List.dropLast_sublist _)⟩
      have hprev_path : prev.1.path = x.1.path.take (k + d) := by
        change y.1.path.dropLast = x.1.path.take (k + d)
        rw [hy, List.dropLast_eq_take, List.length_take, Nat.min_eq_left hle, List.take_take]
        rw [Nat.min_eq_left (by omega)]
        congr 1
      have hanc : (cnfUnfold P).deriv.IsAncestor (cnfRepeat P x) prev :=
        ih (by omega) prev hprev_path
      have hedge : (cnfUnfold P).deriv.edge prev y := by
        change (cnfEdgeTag P prev y).isSome = true
        have hp_concat : y.1.path = prev.1.path ++ [y.1.lastNode] := by
          rw [GraphBranch.lastNode_def]
          exact (List.dropLast_append_getLast y.1.ne_nil).symm
        have hch := y.1.is_chain
        rw [hp_concat] at hch
        have hrel := (List.isChain_append.mp hch).2.2
        have hlast_prev : prev.1.path.getLast? = some prev.1.lastNode := by
          rw [GraphBranch.lastNode_def]
          exact List.getLast?_eq_some_getLast prev.1.ne_nil
        have heg : P.toGraph.edge prev.1.lastNode y.1.lastNode :=
          hrel prev.1.lastNode hlast_prev y.1.lastNode rfl
        dsimp only [cnfEdgeTag]
        have hcond : prev.1.path.Nodup ∧ y.1.path = prev.1.path ++ [y.1.lastNode] :=
          ⟨y.2, hp_concat⟩
        simp only [hcond, and_self, ↓reduceIte]
        exact heg
      exact .tail hanc hedge
  have hanc_x : (cnfUnfold P).deriv.IsAncestor (cnfRepeat P x) x := by
    have htake : x.1.path = x.1.path.take (k + (x.1.path.length - k)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_lt hklt), List.take_length]
    exact hstep (x.1.path.length - k) (by omega) x htake
  have hne : cnfRepeat P x ≠ x := by
    intro h
    have hl := congrArg (fun z : CnfNode P ↦ z.1.path.length) h
    rw [hpath, List.length_take, Nat.min_eq_left (Nat.le_of_lt hklt)] at hl
    omega
  exact ((cnfUnfold P).isProperAncestor_iff_isAncestor_and_ne).mpr ⟨hanc_x, hne⟩

private theorem cnfUnfold_equiv {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : P.Equiv (cnfUnfold P) := by
  let Q := cnfUnfold P
  have hstepSrc_last : ∀ x : CnfNode P,
      (if Q.deriv.ruleApp x = none then Q.repeatFun x else x).1.lastNode = x.1.lastNode := by
    intro x
    by_cases hnod : x.1.path.Nodup
    · have hne : Q.deriv.ruleApp x ≠ none := by
        change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) ≠ none
        simp only [hnod, ↓reduceIte]
        exact fun h ↦ P.toGraph_isPreProof _ ((P.toGraph.rule_eq_none_iff _).mpr h)
      simp [hne]
    · have heq : Q.deriv.ruleApp x = none := by
        change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) = none
        simp [hnod]
      simp only [heq, ↓reduceIte]
      exact (cnfRepeat_props hnod).2.1
  have hstepSrc_nodup : ∀ x : CnfNode P,
      (if Q.deriv.ruleApp x = none then Q.repeatFun x else x).1.path.Nodup := by
    intro x
    by_cases hnod : x.1.path.Nodup
    · have hne : Q.deriv.ruleApp x ≠ none := by
        change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) ≠ none
        simp only [hnod, ↓reduceIte]
        exact fun h ↦ P.toGraph_isPreProof _ ((P.toGraph.rule_eq_none_iff _).mpr h)
      simp [hne, hnod]
    · have heq : Q.deriv.ruleApp x = none := by
        change (if x.1.path.Nodup then P.toGraph.ruleApp x.1.lastNode else none) = none
        simp [hnod]
      simp only [heq, ↓reduceIte]
      exact (cnfRepeat_props hnod).1
  have hstep_next : ∀ (x : CnfNode P) (m : Node) (he : P.toGraph.edge x.1.lastNode m),
      ∃! y : CnfNode P, Q.toGraph.edge x y ∧ y.1.lastNode = m := by
    intro x m he
    let src := if Q.deriv.ruleApp x = none then Q.repeatFun x else x
    have hsrc_last : src.1.lastNode = x.1.lastNode := hstepSrc_last x
    have hsrc_nod : src.1.path.Nodup := hstepSrc_nodup x
    have he_src : P.toGraph.edge src.1.lastNode m := hsrc_last.symm ▸ he
    let y₀ : CnfNode P := ⟨src.1.snoc m he_src, by
      change (src.1.path ++ [m]).dropLast.Nodup
      rwa [List.dropLast_concat]⟩
    refine ⟨y₀, ⟨?_, GraphBranch.lastNode_snoc src.1 m he_src⟩, fun y ⟨hy, hyl⟩ ↦ ?_⟩
    · change (cnfEdgeTag P src y₀).isSome = true
      dsimp only [cnfEdgeTag, y₀]
      rw [GraphBranch.lastNode_snoc]
      change (if src.1.path.Nodup ∧ src.1.path ++ [m] = src.1.path ++ [m] then
        P.toGraph.edgeTag src.1.lastNode m else none).isSome = true
      simp only [hsrc_nod, and_self, ↓reduceIte, hsrc_last]
      exact he
    · change (cnfEdgeTag P src y).isSome = true at hy
      by_cases hcond : src.1.path.Nodup ∧ y.1.path = src.1.path ++ [y.1.lastNode]
      · apply Subtype.ext; apply GraphBranch.ext
        change y.1.path = src.1.path ++ [m]
        rw [hcond.2, hyl]
      · simp [cnfEdgeTag, hcond] at hy
  have hQ_edgeTag : ∀ x y : CnfNode P, Q.toGraph.edge x y →
      Q.toGraph.edgeTag x y = P.toGraph.edgeTag x.1.lastNode y.1.lastNode := by
    intro x y he
    let src := if Q.deriv.ruleApp x = none then Q.repeatFun x else x
    have hsl : src.1.lastNode = x.1.lastNode := hstepSrc_last x
    change (cnfEdgeTag P src y).isSome = true at he
    change cnfEdgeTag P src y = P.toGraph.edgeTag x.1.lastNode y.1.lastNode
    by_cases hcond : src.1.path.Nodup ∧ y.1.path = src.1.path ++ [y.1.lastNode]
    · simp only [cnfEdgeTag, hcond, and_self, ↓reduceIte, hsl]
    · simp [cnfEdgeTag, hcond] at he
  have hQ_ruleApp : ∀ x : CnfNode P, Q.toGraph.ruleApp x = P.toGraph.ruleApp x.1.lastNode := by
    intro x
    let src := if Q.deriv.ruleApp x = none then Q.repeatFun x else x
    have hsn : src.1.path.Nodup := hstepSrc_nodup x
    have hsl : src.1.lastNode = x.1.lastNode := hstepSrc_last x
    have hsrc_eq : Q.toGraph.ruleApp x = Q.deriv.ruleApp src := by
      change (if Q.deriv.ruleApp x = none then Q.deriv.ruleApp (Q.repeatFun x)
        else Q.deriv.ruleApp x) =
        Q.deriv.ruleApp (if Q.deriv.ruleApp x = none then Q.repeatFun x else x)
      by_cases h : Q.deriv.ruleApp x = none
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    rw [hsrc_eq]
    change (if src.1.path.Nodup then P.toGraph.ruleApp src.1.lastNode else none) = _
    simp only [hsn, ↓reduceIte, hsl]
  let proj : GraphBranch Q → GraphBranch P := fun β ↦
    { path := β.path.map fun x ↦ x.1.lastNode
      ne_nil := fun h ↦ by
        cases hp : β.path with
        | nil => exact β.ne_nil hp
        | cons _ _ => simp [hp] at h
      head_eq_root := by
        rw [List.head_map]
        have hx := congrArg (fun x : CnfNode P ↦ x.1.lastNode) β.head_eq_root
        simpa [Q, cnfUnfold] using hx
      is_chain := by
        rw [List.isChain_map]
        exact β.is_chain.imp fun {x y} hxy ↦ by
          change (P.toGraph.edgeTag x.1.lastNode y.1.lastNode).isSome = true
          rw [← hQ_edgeTag x y hxy]; exact hxy }
  have hproj_last : ∀ β : GraphBranch Q, (proj β).lastNode = β.lastNode.1.lastNode := fun β ↦ by
    simp only [GraphBranch.lastNode_def, proj, List.getLast_map]
  have hlift_ex : ∀ b : GraphBranch P, ∃! β : GraphBranch Q, proj β = b := by
    intro b
    induction hn : b.path.length generalizing b with
    | zero => exact False.elim (b.ne_nil (List.eq_nil_of_length_eq_zero hn))
    | succ k ih =>
      cases k with
      | zero =>
        have hb : b = GraphBranch.rootBranch P := by
          apply GraphBranch.ext
          match hp : b.path with
          | [] => exact False.elim (b.ne_nil hp)
          | [a] =>
            have ha : a = P.toGraph.root := by simpa [hp] using b.head_eq_root
            simp [GraphBranch.rootBranch, ha]
          | _ :: _ :: _ => simp [hp] at hn
        subst hb
        refine ⟨GraphBranch.rootBranch Q, ?_, fun β hβ ↦ ?_⟩
        · apply GraphBranch.ext
          simp [proj, GraphBranch.rootBranch, Q, cnfUnfold]
        · apply GraphBranch.ext
          have hlen := congrArg (fun z : GraphBranch P ↦ z.path.length) hβ
          change (β.path.map _).length = 1 at hlen
          rw [List.length_map] at hlen
          match hp : β.path with
          | [] => exact False.elim (β.ne_nil hp)
          | [x] =>
            have hx : x = Q.toGraph.root := by simpa [hp] using β.head_eq_root
            simp [GraphBranch.rootBranch, hx]
          | _ :: _ :: _ => simp [hp] at hlen
      | succ k' =>
        have hlen2 : 2 ≤ b.path.length := by omega
        let b₀ := cnfDropLast b hlen2
        have hb₀_len : b₀.path.length = k' + 1 := by
          change b.path.dropLast.length = k' + 1; rw [List.length_dropLast]; omega
        obtain ⟨β₀, hβ₀, hβ₀_uniq⟩ := ih b₀ hb₀_len
        have hb_concat : b.path = b₀.path ++ [b.lastNode] := by
          rw [GraphBranch.lastNode_def]
          exact (List.dropLast_append_getLast b.ne_nil).symm
        have he_g : P.toGraph.edge β₀.lastNode.1.lastNode b.lastNode := by
          have hl : β₀.lastNode.1.lastNode = b₀.lastNode := by
            rw [← hproj_last, hβ₀]
          rw [hl]
          have hch := b.is_chain; rw [hb_concat] at hch
          have hlast_b₀ : b₀.path.getLast? = some b₀.lastNode := by
            rw [GraphBranch.lastNode_def]
            exact List.getLast?_eq_some_getLast b₀.ne_nil
          exact (List.isChain_append.mp hch).2.2 b₀.lastNode hlast_b₀ b.lastNode rfl
        obtain ⟨y, ⟨hxy, hyl⟩, hy_uniq⟩ := hstep_next β₀.lastNode b.lastNode he_g
        refine ⟨β₀.snoc y hxy, ?_, fun β hβ ↦ ?_⟩
        · apply GraphBranch.ext
          change (β₀.path ++ [y]).map (fun x : CnfNode P ↦ x.1.lastNode) = b.path
          rw [List.map_append, List.map_singleton, hyl, hb_concat]
          exact congrArg (· ++ [b.lastNode]) (congrArg GraphBranch.path hβ₀)
        · have hβlen : 2 ≤ β.path.length := by
            have hl := congrArg (fun z : GraphBranch P ↦ z.path.length) hβ
            change (β.path.map _).length = b.path.length at hl
            rw [List.length_map] at hl; omega
          let β' := cnfDropLast β hβlen
          have hβ'_proj : proj β' = b₀ := by
            apply GraphBranch.ext
            change (β.path.dropLast).map (fun x : CnfNode P ↦ x.1.lastNode) = b.path.dropLast
            rw [← dropLast_map]
            exact congrArg List.dropLast (congrArg GraphBranch.path hβ)
          have hβ'_eq : β' = β₀ := hβ₀_uniq β' hβ'_proj
          have hβ_concat : β.path = β'.path ++ [β.lastNode] := by
            rw [GraphBranch.lastNode_def]
            exact (List.dropLast_append_getLast β.ne_nil).symm
          have hβ_edge : Q.toGraph.edge β₀.lastNode β.lastNode := by
            rw [← hβ'_eq]
            have hch := β.is_chain; rw [hβ_concat] at hch
            have hlast_β' : β'.path.getLast? = some β'.lastNode := by
              rw [GraphBranch.lastNode_def]
              exact List.getLast?_eq_some_getLast β'.ne_nil
            exact (List.isChain_append.mp hch).2.2 β'.lastNode hlast_β' β.lastNode rfl
          have hβ_last : β.lastNode.1.lastNode = b.lastNode := by
            rw [← hproj_last, hβ]
          have hy_eq : β.lastNode = y := hy_uniq β.lastNode ⟨hβ_edge, hβ_last⟩
          apply GraphBranch.ext
          rw [hβ_concat, hβ'_eq, hy_eq]; rfl
  let gHom : DerivationHom Q.treeUnraveling P.treeUnraveling :=
    { toFun := proj
      map_root := by
        apply GraphBranch.ext
        simp [proj, CycPreProof.treeUnraveling, GraphBranch.rootBranch, Q, cnfUnfold]
      map_edgeTag β₁ β₂ := by
        change unravelEdgeTag Q β₁ β₂ = unravelEdgeTag P (proj β₁) (proj β₂)
        dsimp only [unravelEdgeTag]
        by_cases h1 : β₂.path = β₁.path ++ [β₂.lastNode]
        · have h2 : (proj β₂).path = (proj β₁).path ++ [(proj β₂).lastNode] := by
            change β₂.path.map (fun x : CnfNode P ↦ x.1.lastNode) = _
            rw [h1, List.map_append, List.map_singleton, hproj_last]
          simp only [h1, h2, ↓reduceIte, hproj_last]
          by_cases he : Q.toGraph.edge β₁.lastNode β₂.lastNode
          · exact hQ_edgeTag β₁.lastNode β₂.lastNode he
          · have hnoneQ : Q.toGraph.edgeTag β₁.lastNode β₂.lastNode = none :=
              Option.not_isSome_iff_eq_none.mp he
            have hnoneP : P.toGraph.edgeTag β₁.lastNode.1.lastNode β₂.lastNode.1.lastNode =
                none := by
              by_contra hne
              have hβ₂_ch := β₂.is_chain
              rw [h1] at hβ₂_ch
              have hlast_β₁ : β₁.path.getLast? = some β₁.lastNode := by
                rw [GraphBranch.lastNode_def]
                exact List.getLast?_eq_some_getLast β₁.ne_nil
              have heQ :=
                (List.isChain_append.mp hβ₂_ch).2.2 β₁.lastNode hlast_β₁ β₂.lastNode rfl
              exact he heQ
            rw [hnoneQ, hnoneP]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (proj β₂).path = (proj β₁).path ++ [(proj β₂).lastNode]
          · exfalso
            have hβ₂len : 2 ≤ β₂.path.length := by
              have hl := congrArg List.length h2
              simp only [proj, List.length_append, List.length_map, List.length_singleton] at hl
              have hp1 := List.length_pos_iff.mpr β₁.ne_nil; omega
            let β' := cnfDropLast β₂ hβ₂len
            have hproj_eq : proj β' = proj β₁ := by
              apply GraphBranch.ext
              change β₂.path.dropLast.map (fun x : CnfNode P ↦ x.1.lastNode) = _
              rw [← dropLast_map]
              change (proj β₂).path.dropLast = (proj β₁).path
              rw [h2, List.dropLast_concat]
            have hβ'1 : β' = β₁ :=
              (hlift_ex (proj β₁)).unique hproj_eq rfl
            have hconcat : β₂.path = β'.path ++ [β₂.lastNode] := by
              rw [GraphBranch.lastNode_def]
              exact (List.dropLast_append_getLast β₂.ne_nil).symm
            exact h1 (hconcat.trans
              (congrArg (fun z : GraphBranch Q ↦ z.path ++ [β₂.lastNode]) hβ'1))
          · simp [h2]
      map_label β := by
        change P.toGraph.label β.lastNode.1.lastNode = P.toGraph.label (proj β).lastNode
        rw [hproj_last]
      map_ruleApp β := by
        change Q.toGraph.ruleApp β.lastNode = P.toGraph.ruleApp (proj β).lastNode
        rw [hQ_ruleApp, hproj_last] }
  let liftFun : GraphBranch P → GraphBranch Q := fun b ↦ (hlift_ex b).choose
  have hproj_lift : ∀ b : GraphBranch P, proj (liftFun b) = b := fun b ↦ (hlift_ex b).choose_spec.1
  have hlift_proj : ∀ β : GraphBranch Q, liftFun (proj β) = β := fun β ↦
    ((hlift_ex (proj β)).choose_spec.2 β rfl).symm
  let fHom : DerivationHom P.treeUnraveling Q.treeUnraveling :=
    { toFun := liftFun
      map_root := by
        have hr := gHom.map_root
        change proj Q.treeUnraveling.root = P.treeUnraveling.root at hr
        rw [← hr]
        exact hlift_proj Q.treeUnraveling.root
      map_edgeTag b₁ b₂ := by
        have h := gHom.map_edgeTag (liftFun b₁) (liftFun b₂)
        change Q.treeUnraveling.edgeTag (liftFun b₁) (liftFun b₂) =
          P.treeUnraveling.edgeTag (proj (liftFun b₁)) (proj (liftFun b₂)) at h
        rw [hproj_lift, hproj_lift] at h
        exact h.symm
      map_label b := by
        have h := gHom.map_label (liftFun b)
        change Q.treeUnraveling.label (liftFun b) = P.treeUnraveling.label (proj (liftFun b)) at h
        rw [hproj_lift] at h
        exact h.symm
      map_ruleApp b := by
        have h := gHom.map_ruleApp (liftFun b)
        change Q.treeUnraveling.ruleApp (liftFun b) =
          P.treeUnraveling.ruleApp (proj (liftFun b)) at h
        rw [hproj_lift] at h
        exact h.symm }
  exact ⟨fHom, gHom, hproj_lift, hlift_proj⟩

private def numNodupLists : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + (k + 1) * numNodupLists k

private theorem card_nodup_lists_le :
    ∀ (n : ℕ) {α : Type*} [Fintype α], Fintype.card α = n →
      ∀ (S : Finset (List α)), (∀ l ∈ S, l.Nodup) → S.card ≤ numNodupLists n := by
  classical
  intro n
  induction n with
  | zero =>
    intro α _ hcard S _
    have hsub : S ⊆ {[]} := fun l _ ↦ by
      cases l with
      | nil => exact Finset.mem_singleton_self _
      | cons a _ =>
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
    exact (Finset.card_le_card hsub).trans (by simp [numNodupLists])
  | succ k ih =>
    intro α _ hcard S hS
    let S_nil := S.filter fun l ↦ l = []
    let S_cons := S.filter fun l ↦ l ≠ []
    have hsplit : S.card = S_nil.card + S_cons.card := by
      have hdisj : Disjoint S_nil S_cons :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : S_nil ∪ S_cons = S := by
        ext l; simp only [S_nil, S_cons, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hnil_le : S_nil.card ≤ 1 := by
      have hsub : S_nil ⊆ {[]} := fun l hl ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hl).2
      exact (Finset.card_le_card hsub).trans (by simp)
    let mapB : α → Finset (List α) := fun a ↦ S_cons.filter fun l ↦ l.head? = some a
    let mapTail (a : α) : { l // l ∈ mapB a } → List { x : α // x ≠ a } := fun ⟨l, hl⟩ ↦
      subtypeList l.tail fun x hx hxa ↦ by
        have hlS : l ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
        have hnod : l.Nodup := hS l hlS
        have hhead := (Finset.mem_filter.mp hl).2
        cases l with
        | nil => simp at hhead
        | cons b t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          exact (List.nodup_cons.mp hnod).1 (hxa ▸ hx)
    let bucket (a : α) : Finset (List { x : α // x ≠ a }) :=
      (mapB a).attach.image (mapTail a)
    have hbucket_le : ∀ a : α, (bucket a).card ≤ numNodupLists k := by
      intro a
      have hca : Fintype.card { x : α // x ≠ a } = k := by
        rw [card_subtype_ne, hcard]; omega
      refine ih hca (bucket a) fun m hm ↦ ?_
      rcases Finset.mem_image.mp hm with ⟨⟨l, hl⟩, -, rfl⟩
      have hnod : l.Nodup := hS l (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
      exact subtypeList_nodup (hnod.sublist (List.tail_sublist l)) _
    have hcons_le : S_cons.card ≤ ∑ a : α, (bucket a).card := by
      have hcov : S_cons ⊆ Finset.univ.biUnion mapB := fun l hl ↦ by
        rcases Finset.mem_filter.mp hl with ⟨_, hlne⟩
        cases l with
        | nil => exact absurd rfl hlne
        | cons a t =>
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
            Finset.mem_filter.mpr ⟨hl, rfl⟩⟩
      refine (Finset.card_le_card hcov).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hinj : Set.InjOn (mapTail a) ↑(mapB a).attach := by
        intro ⟨l₁, hl₁⟩ _ ⟨l₂, hl₂⟩ _ heq
        apply Subtype.ext
        have htl_eq : l₁.tail = l₂.tail := by
          have := congrArg (List.map Subtype.val) heq
          simpa only [mapTail, subtypeList_map_val] using this
        have hh₁ := (Finset.mem_filter.mp hl₁).2
        have hh₂ := (Finset.mem_filter.mp hl₂).2
        cases l₁ with
        | nil => simp at hh₁
        | cons a₁ t₁ =>
          cases l₂ with
          | nil => simp at hh₂
          | cons a₂ t₂ =>
            simp only [List.head?_cons, Option.some.injEq] at hh₁ hh₂
            simp only [List.tail_cons] at htl_eq
            subst hh₁; subst hh₂; subst htl_eq; rfl
      have hcard_eq : (bucket a).card = (mapB a).attach.card :=
        Finset.card_image_of_injOn hinj
      rw [Finset.card_attach] at hcard_eq
      exact le_of_eq hcard_eq.symm
    have hsum_le : ∑ a : α, (bucket a).card ≤ (k + 1) * numNodupLists k := by
      calc ∑ a : α, (bucket a).card
          ≤ ∑ _a : α, numNodupLists k := Finset.sum_le_sum fun a _ ↦ hbucket_le a
        _ = Fintype.card α * numNodupLists k := by simp
        _ = (k + 1) * numNodupLists k := by rw [hcard]
    dsimp only [numNodupLists]
    omega

private theorem numNodupLists_le_pow (k : ℕ) : numNodupLists k ≤ (k + 1) ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    dsimp only [numNodupLists]
    have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    have h2 : 1 ≤ (m + 2) ^ m := Nat.one_le_pow m (m + 2) (by omega)
    calc 1 + (m + 1) * numNodupLists m
        ≤ 1 + (m + 1) * (m + 1) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) 1
      _ ≤ (m + 2) ^ m + (m + 1) * (m + 2) ^ m :=
          Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)
      _ = (m + 2) * (m + 2) ^ m := by ring
      _ = (m + 2) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem pow_two_div_two_ge (n : ℕ) (hn : 6 ≤ n) : n + 1 ≤ 2 ^ (n / 2) := by
  have hk : 3 ≤ n / 2 := by omega
  have haux : ∀ k : ℕ, 3 ≤ k → 2 * k + 2 ≤ 2 ^ k := by
    intro k hk3
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : 3 ≤ m
      · have := ih hm
        rw [Nat.pow_succ]; omega
      · have hm2 : m = 2 := by omega
        subst hm2; decide
  have := haux (n / 2) hk
  omega

private theorem cnf_card_bound {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (hnot : ¬ P.IsInCycleNormalForm) :
    Fintype.card (CnfNode P) ≤ (Fintype.card Node) ^ (2 ^ (Fintype.card Node / 2)) := by
  set n := Fintype.card Node
  have hex_bad : ∃ b : Node, P.deriv.IsBud b ∧ ¬ P.deriv.IsProperAncestor (P.repeatFun b) b := by
    by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨b₀, hb₀_bud, hb₀_nanc⟩ := hex_bad
  set a₀ := P.repeatFun b₀
  have ha₀_nbud : ¬ P.deriv.IsBud a₀ := P.repeat_not_bud b₀ hb₀_bud
  have hb₀_ne_r : b₀ ≠ P.deriv.root := fun h ↦ by
    have hroot_bud : P.deriv.IsBud P.deriv.root := h ▸ hb₀_bud
    have hne_ar : a₀ ≠ P.deriv.root := fun ha ↦ ha₀_nbud (ha ▸ hroot_bud)
    obtain ⟨p, hp, -⟩ := P.unique_parent a₀ hne_ar
    rcases Relation.ReflTransGen.cases_head (P.isAncestor_root p) with rfl | ⟨w, hw, -⟩
    · exact P.deriv.bud_not_edge hroot_bud a₀ hp
    · exact P.deriv.bud_not_edge hroot_bud w hw
  have ha₀_ne_b₀ : a₀ ≠ b₀ := fun h ↦ ha₀_nbud (h ▸ hb₀_bud)
  have ha₀_ne_r : a₀ ≠ P.deriv.root := fun h ↦
    hb₀_nanc (by
      rw [h]
      exact P.isProperAncestor_iff_isAncestor_and_ne.mpr ⟨P.isAncestor_root b₀, hb₀_ne_r.symm⟩)
  have hn3 : 3 ≤ n := by
    have hsub : ({P.deriv.root, a₀, b₀} : Finset Node) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : ({P.deriv.root, a₀, b₀} : Finset Node).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ha₀_ne_b₀]
      · simp [ha₀_ne_r.symm, hb₀_ne_r.symm]
    exact hcard3 ▸ Finset.card_le_card hsub
  by_cases hn_eq3 : n = 3
  · have hall3 : ∀ x : Node, x = P.deriv.root ∨ x = a₀ ∨ x = b₀ := by
      have hmem3 : ({P.deriv.root, a₀, b₀} : Finset Node) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        have hcard3 : ({P.deriv.root, a₀, b₀} : Finset Node).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ha₀_ne_b₀]
          · simp [ha₀_ne_r.symm, hb₀_ne_r.symm]
        rw [hcard3]; change n ≤ 3; omega
      intro x
      have hx : x ∈ ({P.deriv.root, a₀, b₀} : Finset Node) := hmem3.symm ▸ Finset.mem_univ x
      simpa using hx
    have hno_edge_a₀ : ∀ z : Node, ¬ P.deriv.edge a₀ z := fun z hz ↦ by
      rcases hall3 z with hzr | hza | hzb
      · rw [hzr] at hz; exact P.not_edge_root a₀ hz
      · rw [hza] at hz; have hd := P.depth_edge hz; omega
      · rw [hzb] at hz; exact hb₀_nanc (.single hz)
    have hno_edge_toGraph : ∀ x z : Node, x ≠ P.deriv.root → ¬ P.toGraph.edge x z := by
      intro x z hx
      rcases hall3 x with hxr | hxa | hxb
      · exact absurd hxr hx
      · rw [hxa]
        have hr : P.deriv.ruleApp a₀ ≠ none := mt (P.deriv.rule_eq_none_iff _).mpr ha₀_nbud
        change ¬ (P.deriv.edgeTag
          (if P.deriv.ruleApp a₀ = none then P.repeatFun a₀ else a₀) z).isSome = true
        simp only [hr, ↓reduceIte]
        exact hno_edge_a₀ z
      · rw [hxb]
        have hr : P.deriv.ruleApp b₀ = none := (P.deriv.rule_eq_none_iff _).mp hb₀_bud
        change ¬ (P.deriv.edgeTag
          (if P.deriv.ruleApp b₀ = none then P.repeatFun b₀ else b₀) z).isSome = true
        simp only [hr, ↓reduceIte]
        exact hno_edge_a₀ z
    have hlen_le2 : ∀ x : CnfNode P, x.1.path.length ≤ 2 := by
      intro x
      match hp : x.1.path with
      | [] => exact False.elim (x.1.ne_nil hp)
      | [_] => simp
      | [_, _] => simp
      | u :: v :: w :: rest =>
        exfalso
        have hch := x.1.is_chain; rw [hp] at hch
        rcases List.isChain_cons_cons.mp hch with ⟨huv, hrest⟩
        rcases List.isChain_cons_cons.mp hrest with ⟨hvw, -⟩
        have hu : u = P.deriv.root := by simpa [hp] using x.1.head_eq_root
        have hv_ne : v ≠ P.deriv.root := by
          intro hvr; rw [hu, hvr] at huv
          have hnr : ¬ P.deriv.IsBud P.deriv.root := fun hrb ↦ by
            obtain ⟨p, hp', -⟩ := P.unique_parent a₀ ha₀_ne_r
            rcases Relation.ReflTransGen.cases_head (P.isAncestor_root p) with rfl | ⟨q, hq, -⟩
            · exact P.deriv.bud_not_edge hrb a₀ hp'
            · exact P.deriv.bud_not_edge hrb q hq
          have hr : P.deriv.ruleApp P.deriv.root ≠ none :=
            mt (P.deriv.rule_eq_none_iff _).mpr hnr
          change (P.deriv.edgeTag (if P.deriv.ruleApp P.deriv.root = none then _ else _)
            P.deriv.root).isSome = true at huv
          simp only [hr, ↓reduceIte] at huv
          exact P.not_edge_root P.deriv.root huv
        exact hno_edge_toGraph v w hv_ne hvw
    have hinj : Function.Injective (fun x : CnfNode P ↦ x.1.lastNode) := by
      intro x y hxy
      apply Subtype.ext; apply GraphBranch.ext
      have hroot_eq : ∀ z : CnfNode P,
          z.1.path = [P.deriv.root] ∨ z.1.path = [P.deriv.root, z.1.lastNode] := by
        intro z
        have hl := hlen_le2 z
        match hp : z.1.path with
        | [] => exact False.elim (z.1.ne_nil hp)
        | [u] =>
          have hu : u = P.deriv.root := by simpa [hp] using z.1.head_eq_root
          exact Or.inl (by simp [hu])
        | [u, v] =>
          have hu : u = P.deriv.root := by simpa [hp] using z.1.head_eq_root
          have hv : z.1.lastNode = v := by simp [GraphBranch.lastNode_def, hp]
          exact Or.inr (by simp [hu, hv])
        | _ :: _ :: _ :: _ => simp [hp] at hl
      have hne_root : ∀ z : CnfNode P, z.1.path = [P.deriv.root, z.1.lastNode] →
          z.1.lastNode ≠ P.deriv.root := by
        intro z hz hzr
        have hch := z.1.is_chain; rw [hz, hzr] at hch
        have hrr := List.isChain_pair.mp hch
        have hnr : ¬ P.deriv.IsBud P.deriv.root := fun hrb ↦ by
          obtain ⟨p, hp', -⟩ := P.unique_parent a₀ ha₀_ne_r
          rcases Relation.ReflTransGen.cases_head (P.isAncestor_root p) with rfl | ⟨q, hq, -⟩
          · exact P.deriv.bud_not_edge hrb a₀ hp'
          · exact P.deriv.bud_not_edge hrb q hq
        have hr : P.deriv.ruleApp P.deriv.root ≠ none :=
          mt (P.deriv.rule_eq_none_iff _).mpr hnr
        change (P.deriv.edgeTag (if P.deriv.ruleApp P.deriv.root = none then _ else _)
          P.deriv.root).isSome = true at hrr
        simp only [hr, ↓reduceIte] at hrr
        exact P.not_edge_root P.deriv.root hrr
      rcases hroot_eq x with hx1 | hx2 <;> rcases hroot_eq y with hy1 | hy2
      · rw [hx1, hy1]
      · exfalso
        have hxl : x.1.lastNode = P.deriv.root := by simp [GraphBranch.lastNode_def, hx1]
        exact hne_root y hy2 (hxy.symm.trans hxl)
      · exfalso
        have hyl : y.1.lastNode = P.deriv.root := by simp [GraphBranch.lastNode_def, hy1]
        exact hne_root x hx2 (hxy.trans hyl)
      · dsimp only at hxy
        rw [hx2, hy2, hxy]
    have hcard_le : Fintype.card (CnfNode P) ≤ n := Fintype.card_le_of_injective _ hinj
    rw [hn_eq3] at hcard_le ⊢
    exact hcard_le.trans (by decide : 3 ≤ 3 ^ (2 ^ (3 / 2)))
  · have hn4 : 4 ≤ n := by omega
    let NonRoot := { x : Node // x ≠ P.toGraph.root }
    let S_nr : Finset (CnfNode P) := Finset.univ.filter fun x ↦ x ≠ cnfRoot P
    have hcard_split : Fintype.card (CnfNode P) ≤ 1 + S_nr.card := by
      have hsub : (Finset.univ : Finset (CnfNode P)) ⊆ insert (cnfRoot P) S_nr := by
        intro x _; by_cases h : x = cnfRoot P
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      calc Fintype.card (CnfNode P) = (Finset.univ : Finset (CnfNode P)).card := rfl
        _ ≤ (insert (cnfRoot P) S_nr).card := Finset.card_le_card hsub
        _ ≤ 1 + S_nr.card := by
          have := Finset.card_insert_le (cnfRoot P) S_nr; omega
    let tailNR : ∀ x : CnfNode P, x ∈ S_nr → List NonRoot × Node := fun x hx ↦
      (subtypeList x.1.path.dropLast.tail fun v hv hvr ↦ by
        have hlen2 : 2 ≤ x.1.path.length := by
          have hne := (Finset.mem_filter.mp hx).2
          have hpos := List.length_pos_iff.mpr x.1.ne_nil
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
          · exfalso; apply hne; apply Subtype.ext; apply GraphBranch.ext
            match hp : x.1.path with
            | [] => exact False.elim (x.1.ne_nil hp)
            | [a] =>
              have ha : a = P.toGraph.root := by simpa [hp] using x.1.head_eq_root
              simp [cnfRoot, GraphBranch.rootBranch, ha]
            | _ :: _ :: _ => simp [hp] at h1
          · exact hgt
        have hdl_ne : x.1.path.dropLast ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_dropLast, List.length_nil] at this; omega
        have hdl_head : x.1.path.dropLast.head hdl_ne = P.toGraph.root := by
          have hd := List.dropLast_append_getLast x.1.ne_nil
          exact (head_of_append_eq hdl_ne hd x.1.ne_nil).trans x.1.head_eq_root
        cases hdl : x.1.path.dropLast with
        | nil => exact hdl_ne hdl
        | cons h t =>
          have hh : h = P.toGraph.root := by simpa [hdl] using hdl_head
          have hnod := x.2; rw [hdl, hh] at hnod
          rw [hdl] at hv
          exact (List.nodup_cons.mp hnod).1 (hvr ▸ hv),
        x.1.lastNode)
    let mapNR : { x // x ∈ S_nr } → List NonRoot × Node := fun ⟨x, hx⟩ ↦ tailNR x hx
    let img := S_nr.attach.image mapNR
    have hinj : Set.InjOn mapNR ↑S_nr.attach := by
      intro ⟨x, hx⟩ _ ⟨y, hy⟩ _ heq
      apply Subtype.ext; apply Subtype.ext; apply GraphBranch.ext
      have hlast : x.1.lastNode = y.1.lastNode := congrArg Prod.snd heq
      have htail : x.1.path.dropLast.tail = y.1.path.dropLast.tail := by
        have := congrArg (fun p ↦ p.1.map Subtype.val) heq
        simpa only [mapNR, tailNR, subtypeList_map_val] using this
      have hdl_eq : ∀ z : CnfNode P, z ∈ S_nr →
          z.1.path.dropLast = P.toGraph.root :: z.1.path.dropLast.tail := by
        intro z hz
        have hlen2 : 2 ≤ z.1.path.length := by
          have hne := (Finset.mem_filter.mp hz).2
          have hpos := List.length_pos_iff.mpr z.1.ne_nil
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
          · exfalso; apply hne; apply Subtype.ext; apply GraphBranch.ext
            match hp : z.1.path with
            | [] => exact False.elim (z.1.ne_nil hp)
            | [a] =>
              have ha : a = P.toGraph.root := by simpa [hp] using z.1.head_eq_root
              simp [cnfRoot, GraphBranch.rootBranch, ha]
            | _ :: _ :: _ => simp [hp] at h1
          · exact hgt
        have hdl_ne : z.1.path.dropLast ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_dropLast, List.length_nil] at this; omega
        have hdl_head : z.1.path.dropLast.head hdl_ne = P.toGraph.root := by
          have hd := List.dropLast_append_getLast z.1.ne_nil
          exact (head_of_append_eq hdl_ne hd z.1.ne_nil).trans z.1.head_eq_root
        cases hdl : z.1.path.dropLast with
        | nil => exact False.elim (hdl_ne hdl)
        | cons h t =>
          have hh : h = P.toGraph.root := by simpa [hdl] using hdl_head
          simp [hh]
      rw [← List.dropLast_append_getLast x.1.ne_nil, ← List.dropLast_append_getLast y.1.ne_nil,
        ← GraphBranch.lastNode_def, ← GraphBranch.lastNode_def,
        hdl_eq x hx, hdl_eq y hy, htail, hlast]
    have hSnr_eq : S_nr.card = img.card := by
      have hcard_img : img.card = S_nr.attach.card := Finset.card_image_of_injOn hinj
      simpa using hcard_img.symm
    let fstSet : Finset (List NonRoot) := img.image Prod.fst
    have hsub_prod : img ⊆ fstSet ×ˢ (Finset.univ : Finset Node) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    have hfst_nodup : ∀ l ∈ fstSet, l.Nodup := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨⟨x, hx⟩, -, rfl⟩
      exact subtypeList_nodup (x.2.sublist (List.tail_sublist _)) _
    have hcard_NR : Fintype.card NonRoot = n - 1 := card_subtype_ne P.toGraph.root
    have hfst_le : fstSet.card ≤ numNodupLists (n - 1) :=
      card_nodup_lists_le (n - 1) hcard_NR fstSet hfst_nodup
    have hcard_cnf : Fintype.card (CnfNode P) ≤ 1 + numNodupLists (n - 1) * n := by
      calc Fintype.card (CnfNode P) ≤ 1 + S_nr.card := hcard_split
        _ = 1 + img.card := by rw [hSnr_eq]
        _ ≤ 1 + (fstSet ×ˢ (Finset.univ : Finset Node)).card :=
            Nat.add_le_add_left (Finset.card_le_card hsub_prod) 1
        _ = 1 + fstSet.card * n := by rw [Finset.card_product]; rfl
        _ ≤ 1 + numNodupLists (n - 1) * n :=
            Nat.add_le_add_left (Nat.mul_le_mul_right n hfst_le) 1
    by_cases hn4' : n = 4
    · rw [hn4'] at hcard_cnf ⊢
      exact hcard_cnf.trans (by decide : 1 + numNodupLists 3 * 4 ≤ 4 ^ (2 ^ (4 / 2)))
    · by_cases hn5' : n = 5
      · rw [hn5'] at hcard_cnf ⊢
        exact hcard_cnf.trans (by decide : 1 + numNodupLists 4 * 5 ≤ 5 ^ (2 ^ (5 / 2)))
      · have hn6 : 6 ≤ n := by omega
        have h1 : numNodupLists (n - 1) ≤ n ^ (n - 1) := by
          have := numNodupLists_le_pow (n - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
        have h2 : 1 + numNodupLists (n - 1) * n ≤ n ^ (n + 1) := by
          have hm : numNodupLists (n - 1) * n ≤ n ^ n := by
            calc numNodupLists (n - 1) * n ≤ n ^ (n - 1) * n := Nat.mul_le_mul_right n h1
              _ = n ^ ((n - 1) + 1) := (Nat.pow_succ n (n - 1)).symm
              _ = n ^ n := by rw [Nat.sub_add_cancel (by omega)]
          have hpos : 1 ≤ n ^ n := Nat.one_le_pow n n (by omega)
          calc 1 + numNodupLists (n - 1) * n ≤ n ^ n + n ^ n := Nat.add_le_add hpos hm
            _ = n ^ n * 2 := by ring
            _ ≤ n ^ n * n := Nat.mul_le_mul_left _ (by omega)
            _ = n ^ (n + 1) := (Nat.pow_succ n n).symm
        exact hcard_cnf.trans
          (h2.trans (Nat.pow_le_pow_right (by omega) (pow_two_div_two_ge n hn6)))

/-- Cycle normalization theorem (`app-generic-calculuc.tex` lines 332–335): every cyclic
pre-proof `P` with $n$ nodes is equivalent to a cyclic pre-proof `P'` in cycle normal form with
at most $n^{2^{n/2}}$ nodes, preserving cyclic proofhood for every sequent. -/
theorem thm_cycle_normalization.{u} {Node : Type u} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) :
    ∃ (Node' : Type u) (_ : Fintype Node') (_ : DecidableEq Node') (P' : CycPreProof Node'),
      P.Equiv P' ∧
      P'.IsInCycleNormalForm ∧
      (∀ S : FOIDSequent, P.IsCycProofOf S ↔ P'.IsCycProofOf S) ∧
      Fintype.card Node' ≤ (Fintype.card Node) ^ (2 ^ (Fintype.card Node / 2)) ∧
      (Fintype.card Node' : ℝ) ≤
        (Fintype.card Node : ℝ) ^ ((2 : ℝ) ^ ((Fintype.card Node : ℝ) / 2)) := by
  classical
  set n := Fintype.card Node
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨P.deriv.root⟩
  have hreal_lift : ∀ m : ℕ, m ≤ n ^ (2 ^ (n / 2)) →
      (m : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2)) := by
    intro m hm
    have h1 : (m : ℝ) ≤ ((n ^ (2 ^ (n / 2)) : ℕ) : ℝ) := Nat.cast_le.mpr hm
    have h2 : ((n ^ (2 ^ (n / 2)) : ℕ) : ℝ) = (n : ℝ) ^ (((2 ^ (n / 2) : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    have h3 : ((2 ^ (n / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hdivR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
      linarith
    exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) h3)
  by_cases hcnf : P.IsInCycleNormalForm
  · have hpow : n ≤ n ^ (2 ^ (n / 2)) :=
      Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) n
    exact ⟨Node, ‹_›, ‹_›, P, CycPreProof.Equiv.refl P, hcnf, fun _ ↦ Iff.rfl, hpow,
      hreal_lift n hpow⟩
  · have heq : P.Equiv (cnfUnfold P) := cnfUnfold_equiv P
    have hcard : Fintype.card (CnfNode P) ≤ n ^ (2 ^ (n / 2)) := cnf_card_bound P hcnf
    exact ⟨CnfNode P, instFintypeCnfNode, inferInstance, cnfUnfold P, heq,
      cnfUnfold_isInCycleNormalForm P, fun S ↦ heq.isCycProofOf_iff S, hcard,
      hreal_lift _ hcard⟩

end CycleNormalization

end Papers.arxiv_2609_26337
