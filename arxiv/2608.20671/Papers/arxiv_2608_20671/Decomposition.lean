module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v3),
   https://arxiv.org/abs/2608.20671v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Computability.TuringDegree.Enumeration.AcceptableNumbering

/-!
# Block-Triangular Decomposition and Condensation-Graph Incremental Transpilation

This module formalizes Section 5.2 and Figure 1 of Takuma Imamura, *Bootstrapping Mutual
Attestation with
Kleene's Second Recursion Theorem* (`arXiv:2608.20671v3`):

1. **Block-triangular simultaneous fixed-point decomposition**: `block_triangular_fixed_point`
   proves the repaired decomposition theorem of Section 5.2: if the first $s$ equations do not
   depend on the trailing $t$ variables, then solving the first $s$-variable system with zeros in
   the trailing block and subsequently solving the remaining $t$-variable system after substituting
   the first-block solution yields a joint $(s+t)$-tuple solving the full system.
2. **Counterexample to the literal un-repaired statement**:
   `exists_counterexample_literal_block_triangular` demonstrates on `Computability.stdNumbering`
   that if independence from the second block is assumed only for the $s$-th component rather than
   all $1 \le i \le s$, the combined $(s+t)$-tuple fails to solve the first equation when $s \ge 2$.
3. **Dependency digraph, condensation DAG, sink SCC closure, and incremental updates**:
   `dependencyDigraph`, `isAcyclic_condensation_dependency`, `sink_scc_closed`,
   `reverse_topological_incremental_fixed_point`, and `incremental_update_preserves_unreachable`
   formalize incremental transpilation along reverse topological order in the condensation DAG
   $C(G)$ and prove that updates to a subset $U$ of nodes leave unaffected all nodes from which no
   vertex of $U$ is reachable in $G$.
4. **Concrete 8-node dependency graph witness**:
   `fig1Graph` and `fig1Graph_condensation_properties` verify the exact 4-component condensation
   structure, sink SCCs $S_3 = \{6, 7\}$ and $S_4 = \{8\}$, and reverse topological transpilation
   order $(S_3, S_4), S_2, S_1$ depicted in Figure 1.

## Main declarations

- `Papers.arxiv_2608_20671.block_triangular_fixed_point`,
  `Papers.arxiv_2608_20671.exists_block_triangular_fixed_point`
- `Papers.arxiv_2608_20671.exists_counterexample_literal_block_triangular`,
  `Papers.arxiv_2608_20671.exists_counterexample_literal_block_triangular_std1`
- `Papers.arxiv_2608_20671.dependencyDigraph`,
  `Papers.arxiv_2608_20671.isAcyclic_condensation_dependency`,
  `Papers.arxiv_2608_20671.sink_scc_closed`
- `Papers.arxiv_2608_20671.RespectsDependency`,
  `Papers.arxiv_2608_20671.mergeDownstream`,
  `Papers.arxiv_2608_20671.reverse_topological_incremental_fixed_point`,
  `Papers.arxiv_2608_20671.exists_reverse_topological_fixed_point`,
  `Papers.arxiv_2608_20671.reflTransGen_iff_condensation_reflTransGen`,
  `Papers.arxiv_2608_20671.exists_incremental_update_fixed_point`,
  `Papers.arxiv_2608_20671.incremental_update_preserves_unreachable`
- `Papers.arxiv_2608_20671.fig1Graph`,
  `Papers.arxiv_2608_20671.fig1Graph_condensation_properties`,
  `Papers.arxiv_2608_20671.fig1Graph_incremental_update_witness`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v3`):
  - Section 5.2 (Theorem at lines 848–864):
    `block_triangular_fixed_point`, `exists_block_triangular_fixed_point`,
    `exists_counterexample_literal_block_triangular`,
    `exists_counterexample_literal_block_triangular_std1`.
  - Section 5.2 (lines 721–730, 840–846, 877–888):
    `dependencyDigraph`, `isAcyclic_condensation_dependency`, `sink_scc_closed`,
    `RespectsDependency`, `mergeDownstream`,
    `reverse_topological_incremental_fixed_point`, `exists_reverse_topological_fixed_point`,
    `reflTransGen_iff_condensation_reflTransGen`, `exists_incremental_update_fixed_point`,
    `incremental_update_preserves_unreachable`.
  - Figure 1 (lines 734–837):
    `fig1Graph`, `fig1Graph_condensation_properties`, `fig1Graph_incremental_update_witness`.

## Formalization Notes

- In `main.tex` (Section 5.2, lines 848–864), the unlabelled block-triangular theorem prints
  "for all $1 \le i \le s$, the function $f_s$ does not dependent on the variables in the second
  block" ($f_s$ instead of $f_i$), "$g_{s+j}(\vec{e}_T, -)$" ($g_{s+j}$ instead of $g_j$),
  "$\vec{e} := (e_1, \dots, e_s, r_1, \dots, r_t)$" ($r_1, \dots, r_t$ instead of
  $e_{s+1}, \dots, e_{s+t}$), and "$1 \le i \le s+1$" ($s+1$ instead of $s+t$). All four
  typographical slips are repaired in `block_triangular_fixed_point`, and
  `exists_counterexample_literal_block_triangular` /
  `exists_counterexample_literal_block_triangular_std1` exhibit concrete counterexamples when only
  $f_s$ is assumed independent of the second block.
-/

public section

open PaperLib.Computability Relation

namespace Papers.arxiv_2608_20671

/-! ### Block-Triangular Simultaneous Fixed-Point Decomposition -/

/-- **Block-Triangular Simultaneous Fixed-Point Decomposition** (Section 5.2, repaired):
if the first `s` equations `f (Fin.castAdd t i)` do not depend on the second block `Fin t → ℕ`,
`eS : Fin s → ℕ` solves the first `s` equations with zeros in the second block, and
`eT : Fin t → ℕ` solves the remaining `t` equations `g j := f (Fin.natAdd s j) eS`, then the
concatenated `(s + t)`-tuple `Fin.append eS eT` solves all `s + t` equations simultaneously. -/
theorem block_triangular_fixed_point {n s t : ℕ}
    {φ : ℕ → (Fin n → ℕ) →. ℕ}
    {f : Fin (s + t) → (Fin s → ℕ) → (Fin t → ℕ) → (Fin n → ℕ) →. ℕ}
    (hindep : ∀ (i : Fin s) (u : Fin s → ℕ) (v₁ v₂ : Fin t → ℕ),
      f (Fin.castAdd t i) u v₁ = f (Fin.castAdd t i) u v₂)
    {eS : Fin s → ℕ}
    (heS : ∀ i : Fin s, φ (eS i) = f (Fin.castAdd t i) eS (fun _ ↦ 0))
    {eT : Fin t → ℕ}
    (heT : ∀ j : Fin t, φ (eT j) = f (Fin.natAdd s j) eS eT) :
    ∀ i : Fin (s + t), φ (Fin.append eS eT i) = f i eS eT := by
  intro i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [Fin.append_left, heS i₁, hindep i₁ eS (fun _ ↦ 0) eT]
  · rw [Fin.append_right, heT i₂]

/-- **Two-Stage Block-Triangular Fixed-Point Existence** (Section 5.2, lines 877–882):
given an acceptable numbering `φ` of $\mathcal{P}^{(n)}$ and computable partial functions
`f i : (Fin s → ℕ) → (Fin t → ℕ) → (Fin n → ℕ) →. ℕ` whose first `s` equations are independent of
the second block `Fin t → ℕ`, applying Smullyan's simultaneous recursion theorem first to the
`s`-variable block at `0` and then to the `t`-variable block after substituting `eS` produces a
pair `(eS, eT)` whose concatenation `Fin.append eS eT` solves all `s + t` equations. -/
theorem exists_block_triangular_fixed_point {n s t : ℕ}
    {φ : ℕ → (Fin n → ℕ) →. ℕ} (hφ : IsAcceptableNumbering n φ)
    {f : Fin (s + t) → (Fin s → ℕ) → (Fin t → ℕ) → (Fin n → ℕ) →. ℕ}
    (hf : ∀ i : Fin (s + t),
      Partrec fun q : ((Fin s → ℕ) × (Fin t → ℕ)) × (Fin n → ℕ) ↦ f i q.1.1 q.1.2 q.2)
    (hindep : ∀ (i : Fin s) (u : Fin s → ℕ) (v₁ v₂ : Fin t → ℕ),
      f (Fin.castAdd t i) u v₁ = f (Fin.castAdd t i) u v₂) :
    ∃ (eS : Fin s → ℕ) (eT : Fin t → ℕ),
      (∀ i : Fin s, φ (eS i) = f (Fin.castAdd t i) eS (fun _ ↦ 0)) ∧
      (∀ j : Fin t, φ (eT j) = f (Fin.natAdd s j) eS eT) ∧
      (∀ i : Fin (s + t), φ (Fin.append eS eT i) = f i eS eT) := by
  have hfS : ∀ i : Fin s,
      Partrec₂ fun (u : Fin s → ℕ) (x : Fin n → ℕ) ↦ f (Fin.castAdd t i) u (fun _ ↦ 0) x := by
    intro i
    have hmap : Computable fun p : (Fin s → ℕ) × (Fin n → ℕ) ↦
        ((p.1, (fun _ : Fin t ↦ (0 : ℕ))), p.2) :=
      (Computable.fst.pair (Computable.const (fun _ : Fin t ↦ (0 : ℕ)))).pair Computable.snd
    exact (hf (Fin.castAdd t i)).comp hmap
  obtain ⟨eS, heS⟩ := hφ.exists_simultaneous_fixed_point hfS
  have hfT : ∀ j : Fin t,
      Partrec₂ fun (v : Fin t → ℕ) (x : Fin n → ℕ) ↦ f (Fin.natAdd s j) eS v x := by
    intro j
    have hmap : Computable fun p : (Fin t → ℕ) × (Fin n → ℕ) ↦ ((eS, p.1), p.2) :=
      ((Computable.const eS).pair Computable.fst).pair Computable.snd
    exact (hf (Fin.natAdd s j)).comp hmap
  obtain ⟨eT, heT⟩ := hφ.exists_simultaneous_fixed_point hfT
  exact ⟨eS, eT, heS, heT, block_triangular_fixed_point hindep heS heT⟩

/-- **Counterexample to the literal un-repaired hypothesis** (`f_s` instead of `f_i` for all
`1 ≤ i ≤ s` in Section 5.2): for `s = 2`, `t = 1`, `n = 0` over the canonical acceptable
numbering `Computability.stdNumbering 0`, there exist computable partial functions
`f₀, f₁, f₂ : (Fin 2 → ℕ) × (Fin 1 → ℕ) × (Fin 0 → ℕ) →. ℕ` and solutions `eS : Fin 2 → ℕ`,
`eT : Fin 1 → ℕ` such that the last first-block equation `f₁` is independent of the second block,
`eS` solves the first-block system at `0`, `eT` solves the second-block system at `eS`, yet
`Fin.append eS eT` fails to solve the `0`-th equation `f₀`. -/
theorem exists_counterexample_literal_block_triangular :
    ∃ (f : Fin 3 → (Fin 2 → ℕ) → (Fin 1 → ℕ) → (Fin 0 → ℕ) →. ℕ)
      (eS : Fin 2 → ℕ) (eT : Fin 1 → ℕ),
      (∀ i : Fin 3,
        Partrec fun q : ((Fin 2 → ℕ) × (Fin 1 → ℕ)) × (Fin 0 → ℕ) ↦ f i q.1.1 q.1.2 q.2) ∧
      (∀ (u : Fin 2 → ℕ) (v₁ v₂ : Fin 1 → ℕ), f 1 u v₁ = f 1 u v₂) ∧
      (∀ i : Fin 2, stdNumbering 0 (eS i) = f (Fin.castAdd 1 i) eS (fun _ ↦ 0)) ∧
      (∀ j : Fin 1, stdNumbering 0 (eT j) = f (Fin.natAdd 2 j) eS eT) ∧
      stdNumbering 0 (Fin.append eS eT 0) ≠ f 0 eS eT := by
  have h0 : Partrec (fun _ : Fin 0 → ℕ ↦ Part.some (0 : ℕ)) :=
    (Computable.const (0 : ℕ)).partrec
  have h1 : Partrec (fun _ : Fin 0 → ℕ ↦ Part.some (1 : ℕ)) :=
    (Computable.const (1 : ℕ)).partrec
  obtain ⟨c0, hc0⟩ := (isComputableNumbering_stdNumbering 0).exists_index h0
  obtain ⟨c1, hc1⟩ := (isComputableNumbering_stdNumbering 0).exists_index h1
  have hc_ne : c1 ≠ c0 := by
    intro heq
    subst heq
    have hval : Part.some (0 : ℕ) = Part.some 1 :=
      (congrFun hc0 (fun _ ↦ 0)).symm.trans (congrFun hc1 (fun _ ↦ 0))
    have : (0 : ℕ) = 1 := Part.some_inj.mp hval
    omega
  let cTarget : ℕ := if c1 = 0 then c0 else c1
  have hcTarget_pos : cTarget ≠ 0 := by
    dsimp only [cTarget]
    split_ifs with h
    · subst h; exact hc_ne.symm
    · exact h
  have hcTarget_idx : ∃ y : ℕ, stdNumbering 0 cTarget = fun _ ↦ Part.some y := by
    dsimp only [cTarget]
    split_ifs
    · exact ⟨0, hc0⟩
    · exact ⟨1, hc1⟩
  obtain ⟨yTarget, hyTarget⟩ := hcTarget_idx
  let f : Fin 3 → (Fin 2 → ℕ) → (Fin 1 → ℕ) → (Fin 0 → ℕ) →. ℕ := fun i _ v _ ↦
    match i with
    | ⟨0, _⟩ => Part.some (v 0)
    | ⟨1, _⟩ => Part.some 0
    | ⟨2, _⟩ => Part.some yTarget
  have hcomp : ∀ i : Fin 3,
      Partrec fun q : ((Fin 2 → ℕ) × (Fin 1 → ℕ)) × (Fin 0 → ℕ) ↦ f i q.1.1 q.1.2 q.2 := by
    intro i
    fin_cases i
    · exact ((Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.const (0 : Fin 1))).to_comp).partrec
    · exact (Computable.const (0 : ℕ)).partrec
    · exact (Computable.const yTarget).partrec
  let eS : Fin 2 → ℕ := fun _ ↦ c0
  let eT : Fin 1 → ℕ := fun _ ↦ cTarget
  refine ⟨f, eS, eT, hcomp, fun _ _ _ ↦ rfl, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i
    · exact hc0
    · exact hc0
  · fin_cases j
    exact hyTarget
  · intro hcontra
    have hval := congrFun hcontra (fun _ ↦ 0)
    have hlhs : stdNumbering 0 (Fin.append eS eT 0) (fun _ ↦ 0) = Part.some 0 :=
      congrFun hc0 (fun _ ↦ 0)
    rw [hlhs] at hval
    dsimp only [f, eT] at hval
    exact hcTarget_pos (Part.some_inj.mp hval).symm

/-- **Positive-Arity (`n = 1`) Counterexample** to the literal un-repaired hypothesis (`f_s`
instead of `f_i` for all `1 ≤ i ≤ s` in Section 5.2) over `Computability.stdNumbering 1`.
-/
theorem exists_counterexample_literal_block_triangular_std1 :
    ∃ (f : Fin 3 → (Fin 2 → ℕ) → (Fin 1 → ℕ) → (Fin 1 → ℕ) →. ℕ)
      (eS : Fin 2 → ℕ) (eT : Fin 1 → ℕ),
      (∀ i : Fin 3,
        Partrec fun q : ((Fin 2 → ℕ) × (Fin 1 → ℕ)) × (Fin 1 → ℕ) ↦ f i q.1.1 q.1.2 q.2) ∧
      (∀ (u : Fin 2 → ℕ) (v₁ v₂ : Fin 1 → ℕ), f 1 u v₁ = f 1 u v₂) ∧
      (∀ i : Fin 2, stdNumbering 1 (eS i) = f (Fin.castAdd 1 i) eS (fun _ ↦ 0)) ∧
      (∀ j : Fin 1, stdNumbering 1 (eT j) = f (Fin.natAdd 2 j) eS eT) ∧
      stdNumbering 1 (Fin.append eS eT 0) ≠ f 0 eS eT := by
  have h0 : Partrec (fun x : Fin 1 → ℕ ↦ Part.some (x 0)) :=
    ((Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1))).to_comp).partrec
  have h1 : Partrec (fun x : Fin 1 → ℕ ↦ Part.some (x 0 + 1)) :=
    ((Primrec.succ.comp
      (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1)))).to_comp).partrec
  obtain ⟨c0, hc0⟩ := (isComputableNumbering_stdNumbering 1).exists_index h0
  obtain ⟨c1, hc1⟩ := (isComputableNumbering_stdNumbering 1).exists_index h1
  have hc_ne : c1 ≠ c0 := by
    intro heq
    subst heq
    have hval : Part.some (0 : ℕ) = Part.some 1 :=
      (congrFun hc0 (fun _ ↦ 0)).symm.trans (congrFun hc1 (fun _ ↦ 0))
    have : (0 : ℕ) = 1 := Part.some_inj.mp hval
    omega
  let cTarget : ℕ := if c1 = 0 then c0 else c1
  have hcTarget_pos : cTarget ≠ 0 := by
    dsimp only [cTarget]
    split_ifs with h
    · subst h; exact hc_ne.symm
    · exact h
  have hcTarget_idx : ∃ g : (Fin 1 → ℕ) →. ℕ, Partrec g ∧ stdNumbering 1 cTarget = g := by
    dsimp only [cTarget]
    split_ifs
    · exact ⟨_, h0, hc0⟩
    · exact ⟨_, h1, hc1⟩
  obtain ⟨gTarget, hgTarget, hyTarget⟩ := hcTarget_idx
  let f : Fin 3 → (Fin 2 → ℕ) → (Fin 1 → ℕ) → (Fin 1 → ℕ) →. ℕ := fun i _ v x ↦
    match i with
    | ⟨0, _⟩ => Part.some (x 0 + v 0)
    | ⟨1, _⟩ => Part.some (x 0)
    | ⟨2, _⟩ => gTarget x
  have hcomp : ∀ i : Fin 3,
      Partrec fun q : ((Fin 2 → ℕ) × (Fin 1 → ℕ)) × (Fin 1 → ℕ) ↦ f i q.1.1 q.1.2 q.2 := by
    intro i
    fin_cases i
    · have hx0 : Primrec fun q : ((Fin 2 → ℕ) × (Fin 1 → ℕ)) × (Fin 1 → ℕ) ↦ q.2 0 :=
        Primrec.fin_app.comp Primrec.snd (Primrec.const 0)
      have hv0 : Primrec fun q : ((Fin 2 → ℕ) × (Fin 1 → ℕ)) × (Fin 1 → ℕ) ↦ q.1.2 0 :=
        Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)
      exact ((Primrec.nat_add.comp hx0 hv0).to_comp).partrec
    · exact ((Primrec.fin_app.comp Primrec.snd (Primrec.const (0 : Fin 1))).to_comp).partrec
    · exact hgTarget.comp Computable.snd
  let eS : Fin 2 → ℕ := fun _ ↦ c0
  let eT : Fin 1 → ℕ := fun _ ↦ cTarget
  refine ⟨f, eS, eT, hcomp, fun _ _ _ ↦ rfl, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i
    · exact hc0
    · exact hc0
  · fin_cases j
    exact hyTarget
  · intro hcontra
    have hval := congrFun hcontra (fun _ ↦ 0)
    have hlhs : stdNumbering 1 (Fin.append eS eT 0) (fun _ ↦ 0) = Part.some 0 :=
      congrFun hc0 (fun _ ↦ 0)
    rw [hlhs] at hval
    dsimp only [f, eT] at hval
    have heq := Part.some_inj.mp hval
    omega

/-! ### Dependency Graph, Condensation DAG, and Incremental Reverse-Topological Updates -/

/-- The dependency digraph `G` on a node type `V` induced by a reference relation
`dependsOn : V → V → Prop`, where `G.Adj u v` means node `u` references node `v`. -/
def dependencyDigraph {V : Type*} (dependsOn : V → V → Prop) : Digraph V where
  Adj := dependsOn

/-- Definitional unfolding of `dependencyDigraph`. -/
lemma dependencyDigraph_def {V : Type*} (dependsOn : V → V → Prop) :
    dependencyDigraph dependsOn = ⟨dependsOn⟩ := by
  rfl

/-- Adjacency characterization for `dependencyDigraph`. -/
@[simp, grind =]
theorem dependencyDigraph_adj {V : Type*} (dependsOn : V → V → Prop) (u v : V) :
    (dependencyDigraph dependsOn).Adj u v ↔ dependsOn u v :=
  .rfl

/-- The condensation graph `C(G)` of any dependency digraph `G` is a directed acyclic graph. -/
theorem isAcyclic_condensation_dependency {V : Type*} (dependsOn : V → V → Prop) :
    (dependencyDigraph dependsOn).condensation.IsAcyclic :=
  Digraph.isAcyclic_condensation (dependencyDigraph dependsOn)

/-- Reachability `ReflTransGen G.Adj w u` in `G` is equivalent to directed reachability
`ReflTransGen G.condensation.Adj (mk w) (mk u)` in the condensation DAG `C(G)`
(Section 5.2, line 885). -/
theorem reflTransGen_iff_condensation_reflTransGen {V : Type*} {G : Digraph V} {w u : V} :
    ReflTransGen G.Adj w u ↔
      ReflTransGen G.condensation.Adj
        (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w)
        (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ u) :=
  Digraph.stronglyConnectedComponent_mk_le_mk_iff.symm.trans
    Digraph.reflTransGen_condensation_iff_le.symm

/-- Any sink vertex `S` of the condensation digraph `C(G)` is closed under outgoing dependency
arcs in `G` and can therefore be transpiled independently of nodes outside `S`. -/
theorem sink_scc_closed {V : Type*} {G : Digraph V}
    {S : @Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩}
    (hS : G.condensation.IsSink S) {u v : V}
    (hu : @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ u = S)
    (huv : G.Adj u v) :
    @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v = S := by
  by_contra hne
  exact hS (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v)
    ⟨Ne.symm hne, u, v, hu, rfl, huv⟩

/-- A family of node behavior functionals `f : V → (V → ℕ) → (Fin n → ℕ) →. ℕ` *respects* a
dependency digraph `G : Digraph V` if `f v e` depends only on the values `e w` at out-neighbors
`w` with `G.Adj v w`. -/
def RespectsDependency {V : Type*} {n : ℕ} (G : Digraph V)
    (f : V → (V → ℕ) → (Fin n → ℕ) →. ℕ) : Prop :=
  ∀ (v : V) (e₁ e₂ : V → ℕ), (∀ w : V, G.Adj v w → e₁ w = e₂ w) → f v e₁ = f v e₂

/-- Definitional unfolding of `RespectsDependency`. -/
theorem respectsDependency_def {V : Type*} {n : ℕ} (G : Digraph V)
    (f : V → (V → ℕ) → (Fin n → ℕ) →. ℕ) :
    RespectsDependency G f =
      ∀ (v : V) (e₁ e₂ : V → ℕ),
        (∀ w : V, G.Adj v w → e₁ w = e₂ w) → f v e₁ = f v e₂ := by
  rfl

/-- Characterization of `RespectsDependency` for rewriting and `grind`. -/
@[grind =]
theorem respectsDependency_iff {V : Type*} {n : ℕ} (G : Digraph V)
    (f : V → (V → ℕ) → (Fin n → ℕ) →. ℕ) :
    RespectsDependency G f ↔
      ∀ (v : V) (e₁ e₂ : V → ℕ),
        (∀ w : V, G.Adj v w → e₁ w = e₂ w) → f v e₁ = f v e₂ := by
  exact Iff.rfl

/-- Given per-SCC partial assignments `eSCC` on the strongly connected components of `G`,
`mergeDownstream G eSCC C w` supplies `eSCC C w` inside `C`, supplies the already-resolved
downstream assignment `eSCC (mk w) w` when `C ≤ mk w` in the condensation partial order, and
supplies the default value `0` on unresolved upstream components (`¬ C ≤ mk w`). -/
noncomputable def mergeDownstream {V : Type*} (G : Digraph V)
    (eSCC : (@Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩) → (V → ℕ))
    (C : @Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩) (w : V) : ℕ :=
  @ite ℕ (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w = C) (Classical.propDecidable _)
    (eSCC C w)
    (@ite ℕ (C ≤ @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w) (Classical.propDecidable _)
      (eSCC (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w) w) 0)

/-- Definitional unfolding of `mergeDownstream`. -/
theorem mergeDownstream_def {V : Type*} (G : Digraph V)
    (eSCC : (@Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩) → (V → ℕ))
    (C : @Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩) (w : V) :
    mergeDownstream G eSCC C w =
      @ite ℕ (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w = C)
        (Classical.propDecidable _) (eSCC C w)
        (@ite ℕ (C ≤ @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w)
          (Classical.propDecidable _)
          (eSCC (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w) w) 0) := by
  rfl

/-- **Incremental Reverse-Topological Transpilation Correctness**:
if `f` respects the dependency digraph `G` and each strongly connected component `C` of `G` is
solved sequentially in reverse topological order (`eSCC C` solves `f v (mergeDownstream G eSCC C)`
for every `v` in `C`), then the combined global assignment `v ↦ eSCC (mk v) v` solves the full
system `φ (eGlobal v) = f v eGlobal` for every `v : V`. -/
theorem reverse_topological_incremental_fixed_point {V : Type*} {n : ℕ}
    {G : Digraph V} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    {f : V → (V → ℕ) → (Fin n → ℕ) →. ℕ} (hf : RespectsDependency G f)
    (eSCC : (@Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩) → (V → ℕ))
    (hSCC : ∀ (C : @Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩) (v : V),
      @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v = C →
        φ (eSCC C v) = f v (mergeDownstream G eSCC C)) :
    ∀ v : V, φ (eSCC (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v) v) =
      f v fun w ↦ eSCC (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w) w := by
  intro v
  let C := @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v
  rw [hSCC C v rfl]
  refine hf v (mergeDownstream G eSCC C)
    (fun w ↦ eSCC (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w) w) fun w hAdj ↦ ?_
  have hle : C ≤ @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ w :=
    Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr (.single hAdj)
  simp only [mergeDownstream, hle, ↓reduceIte]
  split_ifs with hCw
  · rw [hCw]
  · rfl

private lemma computable_vec_ofFn_decomp {α : Type*} [Primcodable α] :
    ∀ {r : ℕ} {g : Fin r → α → ℕ}, (∀ j, Computable (g j)) →
      Computable fun u ↦ List.Vector.ofFn fun j ↦ g j u
  | 0, _, _ => Computable.const List.Vector.nil
  | _ + 1, _, hg =>
    (Computable.vector_cons.comp (hg 0)
      (computable_vec_ofFn_decomp fun j ↦ hg j.succ)).of_eq fun _ ↦ rfl

private lemma solve_scc_subset {k n : ℕ}
    {φ : ℕ → (Fin n → ℕ) →. ℕ} (hφ : IsAcceptableNumbering n φ)
    {f : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ}
    (hf : ∀ i : Fin k, Partrec₂ (f i))
    (S : Finset (Fin k)) (base : Fin k → ℕ) :
    ∃ eS : Fin k → ℕ,
      (∀ i ∉ S, eS i = base i) ∧
      ∀ i ∈ S, φ (eS i) = f i eS := by
  classical
  let m := S.card
  let emb : Fin m ≃ S := S.equivFin.symm
  let liftCoord (j : Fin k) (u : Fin m → ℕ) : ℕ :=
    if hj : j ∈ S then u (emb.symm ⟨j, hj⟩) else base j
  let liftAssign (u : Fin m → ℕ) (j : Fin k) : ℕ := liftCoord j u
  have hlift_comp : Computable liftAssign := by
    have hcoord : ∀ j : Fin k, Computable (liftCoord j) := fun j ↦ by
      by_cases hj : j ∈ S
      · exact ((Primrec.fin_app.comp Primrec.id
          (Primrec.const (emb.symm ⟨j, hj⟩))).to_comp).of_eq fun u ↦ by simp [liftCoord, hj]
      · exact (Computable.const (base j)).of_eq fun u ↦ by simp [liftCoord, hj]
    exact (Primrec.vector_get'.to_comp.comp (computable_vec_ofFn_decomp hcoord)).of_eq
      fun u ↦ by ext j; simp [liftAssign]
  let g : Fin m → (Fin m → ℕ) → (Fin n → ℕ) →. ℕ := fun idx u x ↦
    f (emb idx).1 (liftAssign u) x
  have hg : ∀ idx : Fin m, Partrec₂ (g idx) := fun idx ↦
    (hf (emb idx).1).comp (hlift_comp.comp Computable.fst) Computable.snd
  obtain ⟨uSol, huSol⟩ := hφ.exists_simultaneous_fixed_point hg
  refine ⟨liftAssign uSol, fun i hi ↦ by simp [liftAssign, liftCoord, hi], fun i hi ↦ ?_⟩
  let idx : Fin m := emb.symm ⟨i, hi⟩
  have h1 := huSol idx
  have hemb : (emb idx).1 = i := by simp [idx]
  have hlhs : liftAssign uSol i = uSol idx := by simp [liftAssign, liftCoord, hi, idx]
  rw [hlhs, h1]
  dsimp only [g]
  rw [hemb]

/-- **Constructive Reverse-Topological Existence Theorem** (Section 5.2, lines 840–846):
for any acceptable numbering `φ` of $\mathcal{P}^{(n)}$, any dependency digraph
`G : Digraph (Fin k)`, and any computable family `f : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ`
respecting `G`, processing the strongly connected components of `G` in reverse topological order of
`C(G)` via Smullyan's simultaneous recursion theorem constructs a global solution `e : Fin k → ℕ`
satisfying `∀ i, φ (e i) = f i e`. -/
theorem exists_reverse_topological_fixed_point {k n : ℕ}
    {φ : ℕ → (Fin n → ℕ) →. ℕ} (hφ : IsAcceptableNumbering n φ)
    (G : Digraph (Fin k))
    {f : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ}
    (hf_part : ∀ i : Fin k, Partrec₂ (f i))
    (hf_dep : RespectsDependency G f) :
    ∃ e : Fin k → ℕ, ∀ i : Fin k, φ (e i) = f i e := by
  classical
  let SCC := @Quiver.StronglyConnectedComponent (Fin k) ⟨G.AdjHom⟩
  let mk : Fin k → SCC := @Quiver.StronglyConnectedComponent.mk (Fin k) ⟨G.AdjHom⟩
  have : Fintype SCC := Fintype.ofSurjective mk
    (@Quiver.StronglyConnectedComponent.mk_surjective (Fin k) ⟨G.AdjHom⟩)
  obtain ⟨σ, hσ⟩ :=
    (Digraph.isAcyclic_iff_exists_equiv_fin (D := G.condensation)).mp
      (Digraph.isAcyclic_condensation G)
  let N := Fintype.card SCC
  have hstep : ∀ m : ℕ, m ≤ N →
      ∃ e : Fin k → ℕ, ∀ i : Fin k, N - m ≤ (σ (mk i)).1 → φ (e i) = f i e := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ ↦ 0, fun i hi ↦ ?_⟩
      have hlt : (σ (mk i)).1 < N := (σ (mk i)).isLt
      omega
    | succ m ih =>
      obtain ⟨ePrev, hePrev⟩ := ih (Nat.le_of_succ_le hm)
      let targetIdx : Fin N := ⟨N - (m + 1), by omega⟩
      let C : SCC := σ.symm targetIdx
      let S : Finset (Fin k) := Finset.univ.filter fun i ↦ mk i = C
      obtain ⟨eNext, heNext_out, heNext_in⟩ := solve_scc_subset hφ hf_part S ePrev
      refine ⟨eNext, fun i hi ↦ ?_⟩
      by_cases hiC : mk i = C
      · exact heNext_in i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiC⟩)
      · have hσ_ne : σ (mk i) ≠ targetIdx := by
          intro heq
          apply hiC
          simpa [C] using congrArg σ.symm heq
        have hgt : N - m ≤ (σ (mk i)).1 := by
          have hval : targetIdx.1 = N - (m + 1) := rfl
          have hne_val : (σ (mk i)).1 ≠ N - (m + 1) := fun h ↦ hσ_ne (Fin.ext h)
          omega
        have hi_not_S : i ∉ S := by simp [S, hiC]
        rw [heNext_out i hi_not_S, hePrev i hgt]
        refine hf_dep i ePrev eNext fun w hAdj ↦ ?_
        have hw_not_C : mk w ≠ C := by
          intro hwC
          have hcond : G.condensation.Adj (mk i) C := ⟨hiC, i, w, rfl, hwC, hAdj⟩
          have hlt := hσ hcond
          have hC_eq : σ C = targetIdx := σ.apply_symm_apply targetIdx
          rw [hC_eq] at hlt
          have hlt_val : (σ (mk i)).1 < N - (m + 1) := hlt
          omega
        have hw_not_S : w ∉ S := by simp [S, hw_not_C]
        exact (heNext_out w hw_not_S).symm
  obtain ⟨e, he⟩ := hstep N (le_refl N)
  exact ⟨e, fun i ↦ he i (by omega)⟩

/-- **Constructive Incremental Update Theorem** (Section 5.2, lines 885–888):
given an existing solution `e : Fin k → ℕ` to `f` and an updated computable family `f'` respecting
the same dependency digraph `G` that agrees with `f` outside an updated vertex set
`U : Set (Fin k)`, re-solving only the strongly connected components in reverse topological order
that can reach `U` constructs a global solution `e' : Fin k → ℕ` to the updated system
`∀ i, φ (e' i) = f' i e'` while leaving `e' w = e w` unchanged at every node `w` with no directed
path to `U` in `G`. -/
theorem exists_incremental_update_fixed_point {k n : ℕ}
    {φ : ℕ → (Fin n → ℕ) →. ℕ} (hφ : IsAcceptableNumbering n φ)
    (G : Digraph (Fin k))
    {f f' : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ}
    {U : Set (Fin k)}
    (hf'_part : ∀ i : Fin k, Partrec₂ (f' i))
    (hf'_dep : RespectsDependency G f')
    (hf'_agree : ∀ v : Fin k, v ∉ U → ∀ d : Fin k → ℕ, f' v d = f v d)
    (e : Fin k → ℕ)
    (he : ∀ v : Fin k, φ (e v) = f v e) :
    ∃ e' : Fin k → ℕ,
      (∀ i : Fin k, φ (e' i) = f' i e') ∧
      (∀ w : Fin k, (∀ u ∈ U, ¬ ReflTransGen G.Adj w u) → e' w = e w) := by
  classical
  let SCC := @Quiver.StronglyConnectedComponent (Fin k) ⟨G.AdjHom⟩
  let mk : Fin k → SCC := @Quiver.StronglyConnectedComponent.mk (Fin k) ⟨G.AdjHom⟩
  have : Fintype SCC := Fintype.ofSurjective mk
    (@Quiver.StronglyConnectedComponent.mk_surjective (Fin k) ⟨G.AdjHom⟩)
  obtain ⟨σ, hσ⟩ :=
    (Digraph.isAcyclic_iff_exists_equiv_fin (D := G.condensation)).mp
      (Digraph.isAcyclic_condensation G)
  let N := Fintype.card SCC
  let affectedSCC (C : SCC) : Prop := ∃ v : Fin k, mk v = C ∧ ∃ u ∈ U, ReflTransGen G.Adj v u
  have hstep : ∀ m : ℕ, m ≤ N →
      ∃ e' : Fin k → ℕ,
        (∀ w : Fin k, (∀ u ∈ U, ¬ ReflTransGen G.Adj w u) → e' w = e w) ∧
        (∀ i : Fin k, (σ (mk i)).1 < N - m → e' i = e i) ∧
        (∀ i : Fin k, N - m ≤ (σ (mk i)).1 → φ (e' i) = f' i e') := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨e, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
      have hlt : (σ (mk i)).1 < N := (σ (mk i)).isLt
      omega
    | succ m ih =>
      obtain ⟨ePrev, hPrev_unreach, hPrev_lt, hPrev_solved⟩ := ih (Nat.le_of_succ_le hm)
      let targetIdx : Fin N := ⟨N - (m + 1), by omega⟩
      let C : SCC := σ.symm targetIdx
      by_cases hAff : affectedSCC C
      · let S : Finset (Fin k) := Finset.univ.filter fun i ↦ mk i = C
        obtain ⟨eNext, heNext_out, heNext_in⟩ := solve_scc_subset hφ hf'_part S ePrev
        refine ⟨eNext, ?_, ?_, ?_⟩
        · intro w hw
          have hw_not_C : mk w ≠ C := by
            intro hwC
            rcases hAff with ⟨v, hvC, u, huU, hvu⟩
            have hwv : ReflTransGen G.Adj w v :=
              (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp (hwC.trans hvC.symm)).1
            exact hw u huU (hwv.trans hvu)
          have hw_not_S : w ∉ S := by simp [S, hw_not_C]
          rw [heNext_out w hw_not_S, hPrev_unreach w hw]
        · intro i hi_lt
          have hi_not_C : mk i ≠ C := by
            intro hiC
            have hC_eq : σ C = targetIdx := σ.apply_symm_apply targetIdx
            rw [hiC, hC_eq] at hi_lt
            change N - (m + 1) < N - (m + 1) at hi_lt
            omega
          have hi_not_S : i ∉ S := by simp [S, hi_not_C]
          rw [heNext_out i hi_not_S, hPrev_lt i (by omega)]
        · intro i hi_ge
          by_cases hiC : mk i = C
          · exact heNext_in i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiC⟩)
          · have hσ_ne : σ (mk i) ≠ targetIdx := by
              intro heq; apply hiC; simpa [C] using congrArg σ.symm heq
            have hgt : N - m ≤ (σ (mk i)).1 := by
              have hne_val : (σ (mk i)).1 ≠ N - (m + 1) := fun h ↦ hσ_ne (Fin.ext h)
              omega
            have hi_not_S : i ∉ S := by simp [S, hiC]
            rw [heNext_out i hi_not_S, hPrev_solved i hgt]
            refine hf'_dep i ePrev eNext fun w hAdj ↦ ?_
            have hw_not_C : mk w ≠ C := by
              intro hwC
              have hcond : G.condensation.Adj (mk i) C := ⟨hiC, i, w, rfl, hwC, hAdj⟩
              have hlt := hσ hcond
              have hC_eq : σ C = targetIdx := σ.apply_symm_apply targetIdx
              rw [hC_eq] at hlt
              have hlt_val : (σ (mk i)).1 < N - (m + 1) := hlt
              omega
            have hw_not_S : w ∉ S := by simp [S, hw_not_C]
            exact (heNext_out w hw_not_S).symm
      · refine ⟨ePrev, hPrev_unreach, fun i hi_lt ↦ hPrev_lt i (by omega), fun i hi_ge ↦ ?_⟩
        by_cases hiC : mk i = C
        · have hi_unreach : ∀ u ∈ U, ¬ ReflTransGen G.Adj i u :=
            fun u huU hiu ↦ hAff ⟨i, hiC, u, huU, hiu⟩
          have hiU : i ∉ U := fun hi_mem ↦ hi_unreach i hi_mem .refl
          have hePrev_i : ePrev i = e i := hPrev_unreach i hi_unreach
          rw [hePrev_i, he i, ← hf'_agree i hiU e]
          refine hf'_dep i e ePrev fun w hAdj ↦ ?_
          have hw_unreach : ∀ u ∈ U, ¬ ReflTransGen G.Adj w u :=
            fun u huU hwu ↦ hi_unreach u huU (ReflTransGen.head hAdj hwu)
          exact (hPrev_unreach w hw_unreach).symm
        · have hσ_ne : σ (mk i) ≠ targetIdx := by
            intro heq; apply hiC; simpa [C] using congrArg σ.symm heq
          have hgt : N - m ≤ (σ (mk i)).1 := by
            have hne_val : (σ (mk i)).1 ≠ N - (m + 1) := fun h ↦ hσ_ne (Fin.ext h)
            omega
          exact hPrev_solved i hgt
  obtain ⟨e', h_unreach, -, h_solved⟩ := hstep N (le_refl N)
  exact ⟨e', fun i ↦ h_solved i (by omega), h_unreach⟩

/-- **Update Propagation Scope Bound** (Section 5.2, lines 885–888):
if node definitions are modified only on a subset `U : Set V` (`∀ v ∉ U, f' v = f v`), `f'`
respects the dependency digraph `G`, and `e'` preserves the previous solution `e` on all nodes
from which no vertex of `U` is reachable in `G`, then keeping `e' w = e w` automatically satisfies
the updated fixed-point equation `φ (e' w) = f' w e'` at every unreachable node `w : V`. -/
theorem incremental_update_preserves_unreachable {V : Type*} {n : ℕ}
    {G : Digraph V} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    {f f' : V → (V → ℕ) → (Fin n → ℕ) →. ℕ}
    {U : Set V}
    (hf'_dep : RespectsDependency G f')
    (hf'_agree : ∀ v : V, v ∉ U → ∀ d : V → ℕ, f' v d = f v d)
    (e e' : V → ℕ)
    (he : ∀ v : V, φ (e v) = f v e)
    (hpres : ∀ w : V, (∀ u ∈ U, ¬ ReflTransGen G.Adj w u) → e' w = e w) :
    ∀ w : V, (∀ u ∈ U, ¬ ReflTransGen G.Adj w u) →
      φ (e' w) = f' w e' := by
  intro w hw
  have hwU : w ∉ U := fun hmem ↦ hw w hmem .refl
  rw [hpres w hw, he w, ← hf'_agree w hwU e]
  refine hf'_dep w e e' fun z hAdj ↦ ?_
  have hz : ∀ u ∈ U, ¬ ReflTransGen G.Adj z u :=
    fun u huU hzu ↦ hw u huU (ReflTransGen.head hAdj hzu)
  exact (hpres z hz).symm

/-! ### Concrete 8-Node Dependency Graph Witness -/

/-- Adjacency predicate for the 8-vertex dependency graph $G$,
indexing vertices `1, \dots, 8` as `0, \dots, 7 : Fin 8`:
- $S_1 = \{0, 1\}$ with $0 \leftrightarrow 1$;
- $S_2 = \{2, 3, 4\}$ with $2 \to 3 \to 4 \to 2$;
- $S_3 = \{5, 6\}$ with $5 \leftrightarrow 6$;
- $S_4 = \{7\}$;
- inter-component arcs $1 \to 2$, $1 \to 6$, $3 \to 5$, and $2 \to 7$. -/
def fig1Adj (u v : Fin 8) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => true
  | 2, 3 | 3, 4 | 4, 2 => true
  | 5, 6 | 6, 5 => true
  | 1, 2 | 1, 6 | 3, 5 | 2, 7 => true
  | _, _ => false

/-- Definitional unfolding of `fig1Adj`. -/
theorem fig1Adj_def (u v : Fin 8) :
    fig1Adj u v =
      match u.val, v.val with
      | 0, 1 | 1, 0 => true
      | 2, 3 | 3, 4 | 4, 2 => true
      | 5, 6 | 6, 5 => true
      | 1, 2 | 1, 6 | 3, 5 | 2, 7 => true
      | _, _ => false := by
  rfl

/-- The 8-vertex dependency digraph $G$. -/
def fig1Graph : Digraph (Fin 8) :=
  dependencyDigraph fun u v ↦ fig1Adj u v = true

/-- Definitional unfolding of `fig1Graph`. -/
theorem fig1Graph_def :
    fig1Graph = dependencyDigraph fun u v ↦ fig1Adj u v = true := by
  rfl

/-- Adjacency characterization for `fig1Graph`. -/
@[simp, grind =]
theorem fig1Graph_adj (u v : Fin 8) :
    fig1Graph.Adj u v ↔ fig1Adj u v = true := by
  exact .rfl

private lemma fig1Graph_reach_bounds {u v : Fin 8} (huv : ReflTransGen fig1Graph.Adj u v) :
    (u.val ≤ 1) ∨ (2 ≤ u.val ∧ u.val ≤ 4 ∧ 2 ≤ v.val) ∨
    (5 ≤ u.val ∧ u.val ≤ 6 ∧ 5 ≤ v.val ∧ v.val ≤ 6) ∨ (u.val = 7 ∧ v.val = 7) := by
  induction huv with
  | refl =>
    fin_cases u <;> simp
  | @tail x y _ hxy ih =>
    have hadj : fig1Adj x y = true := hxy
    fin_cases x <;> fin_cases y <;> simp_all [fig1Adj] <;> omega

/-- Verification of the strongly connected components, sink status of $S_3 = \{6, 7\}$ and
$S_4 = \{8\}$, non-sink status of $S_1 = \{1, 2\}$ and $S_2 = \{3, 4, 5\}$, and reverse
topological order in the condensation graph $C(G)$. -/
theorem fig1Graph_condensation_properties :
    let mk := @Quiver.StronglyConnectedComponent.mk (Fin 8) ⟨fig1Graph.AdjHom⟩
    mk 0 = mk 1 ∧
    mk 2 = mk 3 ∧ mk 3 = mk 4 ∧
    mk 5 = mk 6 ∧
    mk 0 ≠ mk 2 ∧ mk 0 ≠ mk 5 ∧ mk 0 ≠ mk 7 ∧
    mk 2 ≠ mk 5 ∧ mk 2 ≠ mk 7 ∧ mk 5 ≠ mk 7 ∧
    fig1Graph.condensation.IsSink (mk 5) ∧
    fig1Graph.condensation.IsSink (mk 7) ∧
    ¬ fig1Graph.condensation.IsSink (mk 0) ∧
    ¬ fig1Graph.condensation.IsSink (mk 2) ∧
    fig1Graph.condensation.Adj (mk 0) (mk 2) ∧
    fig1Graph.condensation.Adj (mk 0) (mk 5) ∧
    fig1Graph.condensation.Adj (mk 2) (mk 5) ∧
    fig1Graph.condensation.Adj (mk 2) (mk 7) := by
  intro mk
  have h01 : fig1Graph.Adj 0 1 := rfl
  have h10 : fig1Graph.Adj 1 0 := rfl
  have h23 : fig1Graph.Adj 2 3 := rfl
  have h34 : fig1Graph.Adj 3 4 := rfl
  have h42 : fig1Graph.Adj 4 2 := rfl
  have h56 : fig1Graph.Adj 5 6 := rfl
  have h65 : fig1Graph.Adj 6 5 := rfl
  have h12 : fig1Graph.Adj 1 2 := rfl
  have h16 : fig1Graph.Adj 1 6 := rfl
  have h35 : fig1Graph.Adj 3 5 := rfl
  have h27 : fig1Graph.Adj 2 7 := rfl
  have s01 : mk 0 = mk 1 :=
    Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr ⟨.single h01, .single h10⟩
  have s23 : mk 2 = mk 3 :=
    Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr
      ⟨.single h23, (ReflTransGen.single h34).tail h42⟩
  have s34 : mk 3 = mk 4 :=
    Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr
      ⟨.single h34, (ReflTransGen.single h42).tail h23⟩
  have s56 : mk 5 = mk 6 :=
    Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr ⟨.single h56, .single h65⟩
  have n02 : mk 0 ≠ mk 2 := by
    intro h
    have h20 := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp h).2
    rcases fig1Graph_reach_bounds h20 with h1 | h2 | h3 | h4 <;> omega
  have n05 : mk 0 ≠ mk 5 := by
    intro h
    have h50 := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp h).2
    rcases fig1Graph_reach_bounds h50 with h1 | h2 | h3 | h4 <;> omega
  have n07 : mk 0 ≠ mk 7 := by
    intro h
    have h70 := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp h).2
    rcases fig1Graph_reach_bounds h70 with h1 | h2 | h3 | h4 <;> omega
  have n25 : mk 2 ≠ mk 5 := by
    intro h
    have h52 := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp h).2
    rcases fig1Graph_reach_bounds h52 with h1 | h2 | h3 | h4 <;> omega
  have n27 : mk 2 ≠ mk 7 := by
    intro h
    have h72 := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp h).2
    rcases fig1Graph_reach_bounds h72 with h1 | h2 | h3 | h4 <;> omega
  have n57 : mk 5 ≠ mk 7 := by
    intro h
    have h75 := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp h).2
    rcases fig1Graph_reach_bounds h75 with h1 | h2 | h3 | h4 <;> omega
  have hs5 : fig1Graph.condensation.IsSink (mk 5) := by
    intro C ⟨hne, u, v, hu, hv, huv⟩
    have huv' : fig1Adj u v = true := huv
    have hu_mem : u = 5 ∨ u = 6 := by
      have h5u := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hu).2
      rcases fig1Graph_reach_bounds h5u with h1 | h2 | h3 | h4
      · omega
      · omega
      · fin_cases u <;> simp_all
      · omega
    rcases hu_mem with rfl | rfl
    · have hv_eq : v = 6 := by fin_cases v <;> first | rfl | exact absurd huv' (by decide)
      subst hv_eq
      exact hne (s56.trans hv)
    · have hv_eq : v = 5 := by fin_cases v <;> first | rfl | exact absurd huv' (by decide)
      subst hv_eq
      exact hne hv
  have hs7 : fig1Graph.condensation.IsSink (mk 7) := by
    intro C ⟨hne, u, v, hu, hv, huv⟩
    have huv' : fig1Adj u v = true := huv
    have hu_eq : u = 7 := by
      have h7u := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hu).2
      rcases fig1Graph_reach_bounds h7u with h1 | h2 | h3 | h4 <;> (fin_cases u <;> simp_all)
    subst hu_eq
    fin_cases v <;> exact absurd huv' (by decide)
  refine ⟨s01, s23, s34, s56, n02, n05, n07, n25, n27, n57, hs5, hs7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact h (mk 2) ⟨n02, 1, 2, s01.symm, rfl, h12⟩
  · intro h
    exact h (mk 5) ⟨n25, 3, 5, s23.symm, rfl, h35⟩
  · exact ⟨n02, 1, 2, s01.symm, rfl, h12⟩
  · exact ⟨n05, 1, 6, s01.symm, s56.symm, h16⟩
  · exact ⟨n25, 3, 5, s23.symm, rfl, h35⟩
  · exact ⟨n27, 2, 7, rfl, rfl, h27⟩

/-- Unconditional non-degenerate witness instantiating `RespectsDependency`,
`exists_reverse_topological_fixed_point`, and `exists_incremental_update_fixed_point` on
`fig1Graph` over `Computability.stdNumbering 1`: updating only $S_4 = \{7\}$ changes `e' 7`
while preserving every node in the unreachable sink component $S_3 = \{5, 6\}$. -/
theorem fig1Graph_incremental_update_witness :
    ∃ (f f' : Fin 8 → (Fin 8 → ℕ) → (Fin 1 → ℕ) →. ℕ) (e e' : Fin 8 → ℕ),
      (∀ i : Fin 8, Partrec₂ (f i)) ∧
      (∀ i : Fin 8, Partrec₂ (f' i)) ∧
      RespectsDependency fig1Graph f ∧
      RespectsDependency fig1Graph f' ∧
      (∀ v : Fin 8, v ∉ ({7} : Set (Fin 8)) → ∀ d : Fin 8 → ℕ, f' v d = f v d) ∧
      (∀ v : Fin 8, stdNumbering 1 (e v) = f v e) ∧
      (∀ v : Fin 8, stdNumbering 1 (e' v) = f' v e') ∧
      e' 5 = e 5 ∧ e' 6 = e 6 ∧ e' 7 ≠ e 7 := by
  let depSum (v : Fin 8) (d : Fin 8 → ℕ) : ℕ :=
    match v with
    | 0 => d 1
    | 1 => d 0 + d 2 + d 6
    | 2 => d 3 + d 7
    | 3 => d 4 + d 5
    | 4 => d 2
    | 5 => d 6
    | 6 => d 5
    | 7 => 0
  let f : Fin 8 → (Fin 8 → ℕ) → (Fin 1 → ℕ) →. ℕ := fun v d x ↦
    Part.some (x 0 + depSum v d)
  let f' : Fin 8 → (Fin 8 → ℕ) → (Fin 1 → ℕ) →. ℕ := fun v d x ↦
    if v = 7 then Part.some (x 0 + 1) else f v d x
  have hx0 : Primrec fun q : (Fin 8 → ℕ) × (Fin 1 → ℕ) ↦ q.2 0 :=
    Primrec.fin_app.comp Primrec.snd (Primrec.const 0)
  have hd : ∀ j : Fin 8, Primrec fun q : (Fin 8 → ℕ) × (Fin 1 → ℕ) ↦ q.1 j :=
    fun j ↦ Primrec.fin_app.comp Primrec.fst (Primrec.const j)
  have hf_part : ∀ i : Fin 8, Partrec₂ (f i) := by
    intro i
    fin_cases i
    · exact ((Primrec.nat_add.comp hx0 (hd 1)).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0
        (Primrec.nat_add.comp (Primrec.nat_add.comp (hd 0) (hd 2)) (hd 6))).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0 (Primrec.nat_add.comp (hd 3) (hd 7))).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0 (Primrec.nat_add.comp (hd 4) (hd 5))).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0 (hd 2)).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0 (hd 6)).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0 (hd 5)).to_comp).partrec
    · exact ((Primrec.nat_add.comp hx0 (Primrec.const 0)).to_comp).partrec
  have hf'_part : ∀ i : Fin 8, Partrec₂ (f' i) := by
    intro i
    fin_cases i
    · exact hf_part 0
    · exact hf_part 1
    · exact hf_part 2
    · exact hf_part 3
    · exact hf_part 4
    · exact hf_part 5
    · exact hf_part 6
    · exact ((Primrec.succ.comp hx0).to_comp).partrec
  have hf_dep : RespectsDependency fig1Graph f := by
    rw [respectsDependency_iff]
    intro v e₁ e₂ h
    fin_cases v
    · have h1 := h 1 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h1]
    · have h0 := h 0 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      have h2 := h 2 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      have h6 := h 6 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h0, h2, h6]
    · have h3 := h 3 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      have h7 := h 7 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h3, h7]
    · have h4 := h 4 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      have h5 := h 5 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h4, h5]
    · have h2 := h 2 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h2]
    · have h6 := h 6 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h6]
    · have h5 := h 5 (by rw [fig1Graph_adj, fig1Adj_def]; rfl)
      dsimp only [f, depSum]; rw [h5]
    · rfl
  have hf'_dep : RespectsDependency fig1Graph f' := by
    rw [respectsDependency_iff]
    intro v e₁ e₂ h
    by_cases hv : v = 7
    · subst hv; rfl
    · simp only [f', hv, ↓reduceIte]
      exact (respectsDependency_iff fig1Graph f).mp hf_dep v e₁ e₂ h
  have hf'_agree : ∀ v : Fin 8, v ∉ ({7} : Set (Fin 8)) → ∀ d : Fin 8 → ℕ, f' v d = f v d := by
    intro v hv d
    have hne : v ≠ 7 := by simpa using hv
    simp [f', hne]; rfl
  obtain ⟨e, he⟩ := exists_reverse_topological_fixed_point
    (isAcceptableNumbering_stdNumbering 1) fig1Graph hf_part hf_dep
  obtain ⟨e', he', he'_unreach⟩ := exists_incremental_update_fixed_point
    (isAcceptableNumbering_stdNumbering 1) fig1Graph hf'_part hf'_dep hf'_agree e he
  have h5_unreach : ∀ u ∈ ({7} : Set (Fin 8)), ¬ ReflTransGen fig1Graph.Adj 5 u := by
    intro u hu h5u
    rw [Set.mem_singleton_iff] at hu; subst hu
    rcases fig1Graph_reach_bounds h5u with h1 | h2 | h3 | h4 <;> omega
  have h6_unreach : ∀ u ∈ ({7} : Set (Fin 8)), ¬ ReflTransGen fig1Graph.Adj 6 u := by
    intro u hu h6u
    rw [Set.mem_singleton_iff] at hu; subst hu
    rcases fig1Graph_reach_bounds h6u with h1 | h2 | h3 | h4 <;> omega
  have he5 : e' 5 = e 5 := he'_unreach 5 h5_unreach
  have he6 : e' 6 = e 6 := he'_unreach 6 h6_unreach
  have he7 : e' 7 ≠ e 7 := by
    intro heq
    have hval : stdNumbering 1 (e 7) (fun _ ↦ 0) = stdNumbering 1 (e' 7) (fun _ ↦ 0) := by
      rw [heq]
    rw [he 7, he' 7] at hval
    dsimp only [f, f', depSum] at hval
    simp only [↓reduceIte, Nat.add_zero, Nat.zero_add, Part.some_inj] at hval
    omega
  exact ⟨f, f', e, e', hf_part, hf'_part, hf_dep, hf'_dep, hf'_agree, he, he', he5, he6, he7⟩

end Papers.arxiv_2608_20671
