module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dick Maryopi, "Lossless Address Coding for
Quantum Networks", arXiv:2607.23510 (v1), https://arxiv.org/abs/2607.23510. Original paper
copyright (c) 2026 Dick Maryopi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# System Model and Hierarchical Address Structure (`arXiv:2607.23510`, Sections II–III)

Formalizes the two-tier hierarchical quantum network model, cluster partition, abstract
intra-cluster suffix assignment, hierarchical prefix–suffix bitstring addressing, and the concrete
13-node 3-cluster benchmark network from Sections II, III, IV.B.2, and VI (Figure 1) of
*Lossless Address Coding for Quantum Networks* by Dick Maryopi (`arXiv:2607.23510`).

## Main declarations

- `TwoTierQuantumNetwork`: a quantum network graph $G = (V, E)$ partitioned into
  a tier-2 Entanglement Service Provider (ESP) layer
  $V_{\mathrm{e}} = \{v_{\mathrm{e}, j}\}_{j \in J}$ and a tier-1 user layer
  $V_{\mathrm{u}} = V \setminus V_{\mathrm{e}}$, together with a cluster partition $\mu : V \to J$
  such that each ESP node $v_{\mathrm{e}, j}$ serves and belongs to its own cluster $V_j$.
- `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.espNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.espFinset`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.userNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.userFinset`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.userSubgraph`,
  `TwoTierQuantumNetwork.espSubgraph`: tier node sets, finite sets, and induced
  subgraphs $G_{\mathrm{u}} = G[V_{\mathrm{u}}]$ and $G_{\mathrm{e}} = G[V_{\mathrm{e}}]$.
- `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.espNodes_union_userNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.disjoint_espNodes_userNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.card_espFinset`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.card_espFinset_add_card_userFinset`: two-tier
  bipartition and cardinality identities $|V_{\mathrm{e}}| = n_{\mathrm{e}}$ and
  $n = n_{\mathrm{e}} + n_{\mathrm{u}}$.
- `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterFinset`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterSubgraph`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.iUnion_clusterNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.pairwiseDisjoint_clusterNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.existsUnique_cluster`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.sum_card_clusterFinset`: cluster partition
  $V = \bigsqcup_{j \in J} V_j$ and induced cluster subgraphs $G_j = G[V_j]$.
- `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterUserNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterUserFinset`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterNodes_eq_insert_clusterUserNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.clusterUserNodes_subset_userNodes`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.iUnion_clusterUserNodes`,
  `TwoTierQuantumNetwork.card_clusterFinset_eq_succ`: intra-cluster decomposition
  $V_j = \{v_{\mathrm{e}, j}\} \cup V_{\mathrm{u}, j}$.
- `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.intraClusterSuffix`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.hierarchicalBitAddress`,
  `Papers.arxiv_2607_23510.prefixLength`, `Papers.arxiv_2607_23510.suffixLength`,
  `TwoTierQuantumNetwork.length_hierarchicalBitAddress`: abstract intra-cluster
  suffix assignment $\sigma_j(v)$ and hierarchical prefix–suffix address concatenation
  $\hat{c}(v) = \kappa_{\mu(v)} \sigma(v)$.
- `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.cluster_eq_of_hierarchicalBitAddress_eq`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.injective_hierarchicalBitAddress`,
  `Papers.arxiv_2607_23510.TwoTierQuantumNetwork.isPrefixFreeCode_hierarchicalBitAddress`: unique
  cluster and node identification and global prefix-free preservation under prefix-free cluster
  prefixes and intra-cluster suffixes.
- `Papers.arxiv_2607_23510.figOneGraph`, `Papers.arxiv_2607_23510.figOneNetwork`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_espFinset`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_userFinset`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_clusterFinset_zero`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_clusterFinset_one`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_clusterFinset_two`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_clusterUserFinset_zero`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_clusterUserFinset_one`,
  `Papers.arxiv_2607_23510.figOneNetwork_card_clusterUserFinset_two`: concrete 13-node, 3-cluster
  hierarchical quantum network of Figure 1 and Section VI.

## Source correspondence

- Section II (Equations (1)–(7)):
  `TwoTierQuantumNetwork`, `espNodes`, `espFinset`, `userNodes`, `userFinset`, `userSubgraph`,
  `espSubgraph`, `espNodes_union_userNodes`, `disjoint_espNodes_userNodes`,
  `espFinset_union_userFinset`, `disjoint_espFinset_userFinset`, `card_espFinset`,
  `card_espFinset_add_card_userFinset`, `clusterNodes`, `clusterFinset`, `clusterSubgraph`,
  `mem_clusterNodes_iff`, `mem_clusterFinset_iff`, `espNode_mem_clusterNodes`,
  `iUnion_clusterNodes`, `pairwiseDisjoint_clusterNodes`, `existsUnique_cluster`,
  `sum_card_clusterFinset`, `clusterUserNodes`, `clusterUserFinset`,
  `espNode_notMem_clusterUserNodes`, `clusterNodes_eq_insert_clusterUserNodes`,
  `clusterUserNodes_subset_userNodes`, `iUnion_clusterUserNodes`, `card_clusterFinset_eq_succ`.
- Section III (Equations (8)–(9)) and Section IV.B.2 (Equation (25)):
  `intraClusterSuffix`, `intraClusterSuffix_espNode`, `intraClusterSuffix_of_mem_clusterUserNodes`,
  `hierarchicalBitAddress`, `prefixLength`, `suffixLength`, `length_hierarchicalBitAddress`,
  `cluster_eq_of_prefix_hierarchicalBitAddress`, `cluster_eq_of_hierarchicalBitAddress_prefix`,
  `cluster_eq_of_hierarchicalBitAddress_eq`, `injective_hierarchicalBitAddress`,
  `isPrefixFreeCode_hierarchicalBitAddress`.
- Figure 1 (`Network_standalone.pdf`) and Section VI:
  `figOneGraph`, `figOneNetwork`,
  `figOneNetwork_card_espFinset`, `figOneNetwork_card_userFinset`,
  `figOneNetwork_card_clusterFinset_zero`, `figOneNetwork_card_clusterFinset_one`,
  `figOneNetwork_card_clusterFinset_two`, `figOneNetwork_card_clusterUserFinset_zero`,
  `figOneNetwork_card_clusterUserFinset_one`, `figOneNetwork_card_clusterUserFinset_two`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_23510

/-! ### Two-tier hierarchical quantum network model -/

/-- A two-tier hierarchical quantum network on a finite node type `V` and finite cluster index
type `J`.

It consists of a physical quantum link graph `graph : SimpleGraph V`, an injective assignment
`espNode : J → V` of tier-2 Entanglement Service Provider (ESP) nodes $v_{\mathrm{e}, j}$, and a
node-cluster mapping `cluster : V → J` ($\mu : V \to J$) such that every ESP node belongs to its
own cluster (`cluster (espNode j) = j`). -/
structure TwoTierQuantumNetwork (V J : Type*) [Fintype V] [Fintype J] where
  /-- The physical quantum link graph $G = (V, E)$. -/
  graph : SimpleGraph V
  /-- The tier-2 Entanglement Service Provider (ESP) node $v_{\mathrm{e}, j} \in V$ serving
  cluster $j \in J$. -/
  espNode : J → V
  /-- Distinct clusters are served by distinct ESP nodes. -/
  espNode_injective : Function.Injective espNode
  /-- The node-cluster association $\mu : V \to J$ assigning each node to its cluster. -/
  cluster : V → J
  /-- Every ESP node $v_{\mathrm{e}, j}$ belongs to its own cluster $j$. -/
  cluster_espNode : ∀ j : J, cluster (espNode j) = j

attribute [simp, grind =] TwoTierQuantumNetwork.cluster_espNode

namespace TwoTierQuantumNetwork

variable {V J : Type*} [Fintype V] [Fintype J] (N : TwoTierQuantumNetwork V J)

/-- `N.cluster` is a left inverse of `N.espNode`. -/
lemma cluster_leftInverse_espNode : Function.LeftInverse N.cluster N.espNode :=
  N.cluster_espNode

/-- The node-cluster map `N.cluster` is surjective onto `J`. -/
lemma cluster_surjective : Function.Surjective N.cluster :=
  N.cluster_leftInverse_espNode.surjective

/-- Two ESP nodes coincide if and only if their cluster indices coincide. -/
@[simp, grind =] lemma espNode_inj {j₁ j₂ : J} :
    N.espNode j₁ = N.espNode j₂ ↔ j₁ = j₂ :=
  N.espNode_injective.eq_iff

/-! #### Two-tier node partition and induced subgraphs -/

/-- The set $V_{\mathrm{e}} = \{v_{\mathrm{e}, j} : j \in J\}$ of tier-2 Entanglement Service
Provider (ESP) nodes. -/
@[expose] def espNodes : Set V := Set.range N.espNode

/-- Definitional unfolding of `espNodes`. -/
lemma espNodes_def : N.espNodes = Set.range N.espNode := rfl

/-- Membership in `espNodes`. -/
@[simp, grind =] lemma mem_espNodes_iff (v : V) :
    v ∈ N.espNodes ↔ ∃ j : J, N.espNode j = v := Iff.rfl

/-- Every ESP node `N.espNode j` belongs to `N.espNodes`. -/
lemma espNode_mem_espNodes (j : J) : N.espNode j ∈ N.espNodes :=
  ⟨j, rfl⟩

/-- A node `v` belongs to `N.espNodes` if and only if it is the ESP node of its own cluster. -/
lemma mem_espNodes_iff_eq_espNode_cluster (v : V) :
    v ∈ N.espNodes ↔ v = N.espNode (N.cluster v) := by
  refine ⟨?_, fun h ↦ ⟨N.cluster v, h.symm⟩⟩
  rintro ⟨j, rfl⟩
  rw [N.cluster_espNode]

/-- The finite set $V_{\mathrm{e}}$ of tier-2 ESP nodes. -/
@[expose] def espFinset [DecidableEq V] : Finset V := Finset.univ.image N.espNode

/-- Definitional unfolding of `espFinset`. -/
lemma espFinset_def [DecidableEq V] : N.espFinset = Finset.univ.image N.espNode := rfl

/-- Coercion of `espFinset` to `Set V` equals `espNodes`. -/
@[simp, grind =] lemma coe_espFinset [DecidableEq V] :
    (N.espFinset : Set V) = N.espNodes := by
  simp [espFinset, espNodes]

/-- Membership in `espFinset` is equivalent to membership in `espNodes`. -/
@[simp, grind =] lemma mem_espFinset_iff [DecidableEq V] (v : V) :
    v ∈ N.espFinset ↔ v ∈ N.espNodes := by
  rw [← Finset.mem_coe, coe_espFinset]

/-- Every ESP node `N.espNode j` belongs to `N.espFinset`. -/
lemma espNode_mem_espFinset [DecidableEq V] (j : J) :
    N.espNode j ∈ N.espFinset := by
  simp

/-- The set $V_{\mathrm{u}} = V \setminus V_{\mathrm{e}}$ of tier-1 user nodes. -/
@[expose] def userNodes : Set V := N.espNodesᶜ

/-- Definitional unfolding of `userNodes`. -/
lemma userNodes_def : N.userNodes = N.espNodesᶜ := rfl

/-- Membership in `userNodes` is non-membership in `espNodes`. -/
@[simp, grind =] lemma mem_userNodes_iff (v : V) :
    v ∈ N.userNodes ↔ v ∉ N.espNodes := Iff.rfl

/-- No ESP node `N.espNode j` belongs to `N.userNodes`. -/
lemma espNode_notMem_userNodes (j : J) :
    N.espNode j ∉ N.userNodes := by
  simp

/-- A node `v` belongs to `N.userNodes` if and only if it is distinct from the ESP node of its
cluster. -/
lemma mem_userNodes_iff_ne_espNode_cluster (v : V) :
    v ∈ N.userNodes ↔ v ≠ N.espNode (N.cluster v) := by
  rw [mem_userNodes_iff, mem_espNodes_iff_eq_espNode_cluster]

/-- The finite set $V_{\mathrm{u}} = V \setminus V_{\mathrm{e}}$ of tier-1 user nodes. -/
@[expose] def userFinset [DecidableEq V] : Finset V := Finset.univ \ N.espFinset

/-- Definitional unfolding of `userFinset`. -/
lemma userFinset_def [DecidableEq V] : N.userFinset = Finset.univ \ N.espFinset := rfl

/-- Coercion of `userFinset` to `Set V` equals `userNodes`. -/
@[simp, grind =] lemma coe_userFinset [DecidableEq V] :
    (N.userFinset : Set V) = N.userNodes := by
  ext v
  simp [userFinset, userNodes]

/-- Membership in `userFinset` is equivalent to membership in `userNodes`. -/
@[simp, grind =] lemma mem_userFinset_iff [DecidableEq V] (v : V) :
    v ∈ N.userFinset ↔ v ∈ N.userNodes := by
  rw [← Finset.mem_coe, coe_userFinset]

/-- The tier-1 user-node induced subgraph $G_{\mathrm{u}} = G[V_{\mathrm{u}}]$. -/
@[expose] def userSubgraph : SimpleGraph N.userNodes := N.graph.induce N.userNodes

/-- Definitional unfolding of `userSubgraph`. -/
lemma userSubgraph_def : N.userSubgraph = N.graph.induce N.userNodes := rfl

/-- Adjacency in `userSubgraph` is adjacency in `N.graph`. -/
@[simp, grind =] lemma userSubgraph_adj (u v : N.userNodes) :
    N.userSubgraph.Adj u v ↔ N.graph.Adj u.1 v.1 := Iff.rfl

/-- The tier-2 ESP-node induced subgraph $G_{\mathrm{e}} = G[V_{\mathrm{e}}]$. -/
@[expose] def espSubgraph : SimpleGraph N.espNodes := N.graph.induce N.espNodes

/-- Definitional unfolding of `espSubgraph`. -/
lemma espSubgraph_def : N.espSubgraph = N.graph.induce N.espNodes := rfl

/-- Adjacency in `espSubgraph` is adjacency in `N.graph`. -/
@[simp, grind =] lemma espSubgraph_adj (u v : N.espNodes) :
    N.espSubgraph.Adj u v ↔ N.graph.Adj u.1 v.1 := Iff.rfl

/-- The ESP and user node sets cover all network nodes: $V_{\mathrm{e}} \cup V_{\mathrm{u}} = V$. -/
@[simp, grind =] theorem espNodes_union_userNodes :
    N.espNodes ∪ N.userNodes = Set.univ :=
  Set.union_compl_self N.espNodes

/-- The ESP and user node sets are disjoint: $V_{\mathrm{e}} \cap V_{\mathrm{u}} = \emptyset$. -/
theorem disjoint_espNodes_userNodes : Disjoint N.espNodes N.userNodes :=
  disjoint_compl_right

/-- The finite sets of ESP and user nodes cover `Finset.univ`. -/
@[simp, grind =] theorem espFinset_union_userFinset [DecidableEq V] :
    N.espFinset ∪ N.userFinset = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ N.espFinset)

/-- The finite sets of ESP and user nodes are disjoint. -/
theorem disjoint_espFinset_userFinset [DecidableEq V] :
    Disjoint N.espFinset N.userFinset :=
  Finset.disjoint_sdiff

/-- The number of ESP nodes equals the number of clusters: $|V_{\mathrm{e}}| = n_{\mathrm{e}}$. -/
@[simp, grind =] theorem card_espFinset [DecidableEq V] :
    N.espFinset.card = Fintype.card J := by
  rw [espFinset, Finset.card_image_of_injective _ N.espNode_injective, Finset.card_univ]

/-- The total number of nodes is the sum of ESP and user node counts:
$n_{\mathrm{e}} + n_{\mathrm{u}} = n$. -/
theorem card_espFinset_add_card_userFinset [DecidableEq V] :
    N.espFinset.card + N.userFinset.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint N.disjoint_espFinset_userFinset,
    N.espFinset_union_userFinset, Finset.card_univ]

/-! #### Cluster partition and induced subgraphs -/

/-- The set $V_j = \{v \in V : \mu(v) = j\}$ of nodes belonging to cluster $j$. -/
@[expose] def clusterNodes (j : J) : Set V := {v | N.cluster v = j}

/-- Definitional unfolding of `clusterNodes`. -/
lemma clusterNodes_def (j : J) : N.clusterNodes j = {v | N.cluster v = j} := rfl

/-- Node-cluster membership equivalence: $v \in V_j \iff \mu(v) = j$. -/
@[simp, grind =] theorem mem_clusterNodes_iff (v : V) (j : J) :
    v ∈ N.clusterNodes j ↔ N.cluster v = j := Iff.rfl

/-- The finite set $V_j$ of nodes belonging to cluster $j$. -/
@[expose] def clusterFinset [DecidableEq J] (j : J) : Finset V :=
  Finset.univ.filter (fun v ↦ N.cluster v = j)

/-- Definitional unfolding of `clusterFinset`. -/
lemma clusterFinset_def [DecidableEq J] (j : J) :
    N.clusterFinset j = Finset.univ.filter (fun v ↦ N.cluster v = j) := rfl

/-- Coercion of `clusterFinset j` to `Set V` equals `clusterNodes j`. -/
@[simp, grind =] lemma coe_clusterFinset [DecidableEq J] (j : J) :
    (N.clusterFinset j : Set V) = N.clusterNodes j := by
  ext v
  simp [clusterFinset, clusterNodes]

/-- Membership in `clusterFinset j` is equivalent to `N.cluster v = j`. -/
@[simp, grind =] theorem mem_clusterFinset_iff [DecidableEq J] (v : V) (j : J) :
    v ∈ N.clusterFinset j ↔ N.cluster v = j := by
  simp [clusterFinset]

/-- The induced subgraph $G_j = G[V_j]$ of cluster $j$. -/
@[expose] def clusterSubgraph (j : J) : SimpleGraph (N.clusterNodes j) :=
  N.graph.induce (N.clusterNodes j)

/-- Definitional unfolding of `clusterSubgraph`. -/
lemma clusterSubgraph_def (j : J) :
    N.clusterSubgraph j = N.graph.induce (N.clusterNodes j) := rfl

/-- Adjacency in `clusterSubgraph j` is adjacency in `N.graph`. -/
@[simp, grind =] lemma clusterSubgraph_adj (j : J) (u v : N.clusterNodes j) :
    (N.clusterSubgraph j).Adj u v ↔ N.graph.Adj u.1 v.1 := Iff.rfl

/-- Every ESP node $v_{\mathrm{e}, j}$ belongs to its own cluster $V_j$. -/
theorem espNode_mem_clusterNodes (j : J) :
    N.espNode j ∈ N.clusterNodes j :=
  N.cluster_espNode j

/-- Every ESP node $v_{\mathrm{e}, j}$ belongs to `clusterFinset j`. -/
lemma espNode_mem_clusterFinset [DecidableEq J] (j : J) :
    N.espNode j ∈ N.clusterFinset j := by
  simp

/-- The clusters cover the entire vertex set: $\bigcup_{j \in J} V_j = V$. -/
@[simp, grind =] theorem iUnion_clusterNodes :
    (⋃ j : J, N.clusterNodes j) = Set.univ := by
  ext v
  simp

/-- Distinct clusters are disjoint: $V_j \cap V_{j'} = \emptyset$ for $j \ne j'$. -/
theorem pairwiseDisjoint_clusterNodes :
    Pairwise (fun j j' : J ↦ Disjoint (N.clusterNodes j) (N.clusterNodes j')) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)

/-- Every node $v \in V$ belongs to a unique cluster $V_j$. -/
theorem existsUnique_cluster (v : V) : ∃! j : J, v ∈ N.clusterNodes j :=
  ⟨N.cluster v, rfl, fun _ hj ↦ hj.symm⟩

/-- The sum of the cluster sizes equals the total number of nodes:
$\sum_{j \in J} |V_j| = |V|$. -/
theorem sum_card_clusterFinset [DecidableEq J] :
    ∑ j : J, (N.clusterFinset j).card = Fintype.card V := by
  simp only [clusterFinset]
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := N.cluster) (s := Finset.univ) (t := Finset.univ) (fun v _ ↦ Finset.mem_univ _),
    Finset.card_univ]

/-! #### Intra-cluster user node decomposition -/

/-- The set $V_{\mathrm{u}, j} = V_j \setminus \{v_{\mathrm{e}, j}\}$ of user nodes in
cluster $j$. -/
@[expose] def clusterUserNodes (j : J) : Set V := N.clusterNodes j \ {N.espNode j}

/-- Definitional unfolding of `clusterUserNodes`. -/
lemma clusterUserNodes_def (j : J) :
    N.clusterUserNodes j = N.clusterNodes j \ {N.espNode j} := rfl

/-- Membership in `clusterUserNodes j`: `v` is in cluster `j` and is not its ESP node. -/
@[simp, grind =] lemma mem_clusterUserNodes_iff (v : V) (j : J) :
    v ∈ N.clusterUserNodes j ↔ N.cluster v = j ∧ v ≠ N.espNode j := Iff.rfl

/-- The finite set $V_{\mathrm{u}, j} = V_j \setminus \{v_{\mathrm{e}, j}\}$ of user nodes in
cluster $j$. -/
@[expose] def clusterUserFinset [DecidableEq V] [DecidableEq J] (j : J) : Finset V :=
  (N.clusterFinset j).erase (N.espNode j)

/-- Definitional unfolding of `clusterUserFinset`. -/
lemma clusterUserFinset_def [DecidableEq V] [DecidableEq J] (j : J) :
    N.clusterUserFinset j = (N.clusterFinset j).erase (N.espNode j) := rfl

/-- Coercion of `clusterUserFinset j` to `Set V` equals `clusterUserNodes j`. -/
@[simp, grind =] lemma coe_clusterUserFinset [DecidableEq V] [DecidableEq J] (j : J) :
    (N.clusterUserFinset j : Set V) = N.clusterUserNodes j := by
  ext v
  simp [clusterUserFinset, clusterUserNodes, and_comm]

/-- Membership in `clusterUserFinset j`. -/
@[simp, grind =] lemma mem_clusterUserFinset_iff [DecidableEq V] [DecidableEq J]
    (v : V) (j : J) :
    v ∈ N.clusterUserFinset j ↔ N.cluster v = j ∧ v ≠ N.espNode j := by
  simp [clusterUserFinset, and_comm]

/-- The ESP node $v_{\mathrm{e}, j}$ does not belong to the user node set $V_{\mathrm{u}, j}$ of
cluster $j$. -/
theorem espNode_notMem_clusterUserNodes (j : J) :
    N.espNode j ∉ N.clusterUserNodes j := by
  simp

/-- The ESP node $v_{\mathrm{e}, j}$ does not belong to `clusterUserFinset j`. -/
lemma espNode_notMem_clusterUserFinset [DecidableEq V] [DecidableEq J] (j : J) :
    N.espNode j ∉ N.clusterUserFinset j := by
  simp

/-- Each cluster decomposes into its ESP node and its user nodes:
$V_j = \{v_{\mathrm{e}, j}\} \cup V_{\mathrm{u}, j}$. -/
theorem clusterNodes_eq_insert_clusterUserNodes (j : J) :
    N.clusterNodes j = insert (N.espNode j) (N.clusterUserNodes j) := by
  rw [clusterUserNodes, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (N.espNode_mem_clusterNodes j)]

/-- Every intra-cluster user node belongs to the tier-1 user layer:
$V_{\mathrm{u}, j} \subseteq V_{\mathrm{u}}$. -/
theorem clusterUserNodes_subset_userNodes (j : J) :
    N.clusterUserNodes j ⊆ N.userNodes := by
  rintro v hv ⟨j', rfl⟩
  rw [mem_clusterUserNodes_iff, N.cluster_espNode] at hv
  exact hv.2 (congrArg N.espNode hv.1)

/-- The intra-cluster user node sets partition the tier-1 user layer:
$\bigcup_{j \in J} V_{\mathrm{u}, j} = V_{\mathrm{u}}$. -/
@[simp, grind =] theorem iUnion_clusterUserNodes :
    (⋃ j : J, N.clusterUserNodes j) = N.userNodes := by
  refine Set.Subset.antisymm (Set.iUnion_subset N.clusterUserNodes_subset_userNodes) ?_
  intro v hv
  refine Set.mem_iUnion.mpr ⟨N.cluster v, rfl, ?_⟩
  exact (N.mem_userNodes_iff_ne_espNode_cluster v).mp hv

/-- Each cluster has cardinality one greater than its intra-cluster user node count:
$|V_j| = |V_{\mathrm{u}, j}| + 1$. -/
theorem card_clusterFinset_eq_succ [DecidableEq V] [DecidableEq J] (j : J) :
    (N.clusterFinset j).card = (N.clusterUserFinset j).card + 1 :=
  (Finset.card_erase_add_one (N.espNode_mem_clusterFinset j)).symm

/-! ### Intra-cluster suffix assignment and hierarchical bitstring addressing -/

/-- Abstract intra-cluster suffix assignment $\sigma_j(v)$: assigns the empty bitstring `[]` when
`v` is the ESP node $v_{\mathrm{e}, \mu(v)}$ of its cluster, and `σUser v` when `v` is a user
node. -/
@[expose] def intraClusterSuffix [DecidableEq V] (σUser : V → List Bool) (v : V) : List Bool :=
  if v = N.espNode (N.cluster v) then [] else σUser v

/-- Definitional unfolding of `intraClusterSuffix`. -/
lemma intraClusterSuffix_def [DecidableEq V] (σUser : V → List Bool) (v : V) :
    N.intraClusterSuffix σUser v =
      if v = N.espNode (N.cluster v) then [] else σUser v := rfl

/-- The intra-cluster suffix assigned to any ESP node $v_{\mathrm{e}, j}$ is empty:
$\sigma_j(v_{\mathrm{e}, j}) = \varnothing$. -/
@[simp, grind =] theorem intraClusterSuffix_espNode [DecidableEq V]
    (σUser : V → List Bool) (j : J) :
    N.intraClusterSuffix σUser (N.espNode j) = [] := by
  simp [intraClusterSuffix]

/-- The intra-cluster suffix assigned to any user node $v \in V_{\mathrm{u}, j}$ is `σUser v`. -/
theorem intraClusterSuffix_of_mem_clusterUserNodes [DecidableEq V]
    (σUser : V → List Bool) {v : V} {j : J} (hv : v ∈ N.clusterUserNodes j) :
    N.intraClusterSuffix σUser v = σUser v := by
  rw [mem_clusterUserNodes_iff] at hv
  rcases hv with ⟨hcluster, hne⟩
  simp [intraClusterSuffix, hcluster, hne]

/-- The intra-cluster suffix assigned to any tier-1 user node $v \in V_{\mathrm{u}}$ is
`σUser v`. -/
@[simp, grind =] theorem intraClusterSuffix_of_mem_userNodes [DecidableEq V]
    (σUser : V → List Bool) {v : V} (hv : v ∈ N.userNodes) :
    N.intraClusterSuffix σUser v = σUser v := by
  have hne : v ≠ N.espNode (N.cluster v) :=
    (N.mem_userNodes_iff_ne_espNode_cluster v).mp hv
  simp [intraClusterSuffix, hne]

/-- Hierarchical prefix–suffix bitstring address map
$\hat{c}(v) = \kappa_{\mu(v)} \sigma(v)$ concatenating the cluster prefix `κ (N.cluster v)` and
the intra-cluster suffix `σ v`. -/
@[expose] def hierarchicalBitAddress (κ : J → List Bool) (σ : V → List Bool) (v : V) : List Bool :=
  κ (N.cluster v) ++ σ v

/-- Definitional unfolding of `hierarchicalBitAddress`. -/
lemma hierarchicalBitAddress_def (κ : J → List Bool) (σ : V → List Bool) (v : V) :
    N.hierarchicalBitAddress κ σ v = κ (N.cluster v) ++ σ v := rfl

/-- Pointwise evaluation of `hierarchicalBitAddress`. -/
@[simp, grind =] lemma hierarchicalBitAddress_apply
    (κ : J → List Bool) (σ : V → List Bool) (v : V) :
    N.hierarchicalBitAddress κ σ v = κ (N.cluster v) ++ σ v := rfl

/-- Under `intraClusterSuffix`, the hierarchical bitstring address of the ESP node
$v_{\mathrm{e}, j}$ is purely its cluster prefix $\kappa_j$. -/
lemma hierarchicalBitAddress_espNode_intraClusterSuffix [DecidableEq V]
    (κ : J → List Bool) (σUser : V → List Bool) (j : J) :
    N.hierarchicalBitAddress κ (N.intraClusterSuffix σUser) (N.espNode j) = κ j := by
  simp [hierarchicalBitAddress]

end TwoTierQuantumNetwork

/-- Length $\ell(\kappa_j)$ of the prefix codeword assigned to cluster $j$. -/
@[expose] def prefixLength {J : Type*} (κ : J → List Bool) (j : J) : ℕ := (κ j).length

/-- Definitional unfolding of `prefixLength`. -/
lemma prefixLength_def {J : Type*} (κ : J → List Bool) (j : J) :
    prefixLength κ j = (κ j).length := rfl

/-- Pointwise evaluation of `prefixLength`. -/
@[simp, grind =] lemma prefixLength_apply {J : Type*} (κ : J → List Bool) (j : J) :
    prefixLength κ j = (κ j).length := rfl

/-- Length $\ell(\sigma(v))$ of the suffix codeword assigned to node $v$. -/
@[expose] def suffixLength {V : Type*} (σ : V → List Bool) (v : V) : ℕ := (σ v).length

/-- Definitional unfolding of `suffixLength`. -/
lemma suffixLength_def {V : Type*} (σ : V → List Bool) (v : V) :
    suffixLength σ v = (σ v).length := rfl

/-- Pointwise evaluation of `suffixLength`. -/
@[simp, grind =] lemma suffixLength_apply {V : Type*} (σ : V → List Bool) (v : V) :
    suffixLength σ v = (σ v).length := rfl

namespace TwoTierQuantumNetwork

variable {V J : Type*} [Fintype V] [Fintype J] (N : TwoTierQuantumNetwork V J)

/-- The length of a hierarchical address is the sum of its cluster prefix length and node suffix
length: $\ell(\hat{c}(v)) = \ell(\kappa_{\mu(v)}) + \ell(\sigma(v))$. -/
theorem length_hierarchicalBitAddress
    (κ : J → List Bool) (σ : V → List Bool) (v : V) :
    (N.hierarchicalBitAddress κ σ v).length =
      prefixLength κ (N.cluster v) + suffixLength σ v :=
  List.length_append

/-- If the cluster prefix code `κ` is prefix-free and `κ (N.cluster v₁)` is a prefix of the
hierarchical address of `v₂`, then `v₁` and `v₂` belong to the same cluster. -/
theorem cluster_eq_of_prefix_hierarchicalBitAddress
    {κ : J → List Bool} {σ : V → List Bool}
    (hκ : InformationTheory.IsPrefixFreeCode κ) {v₁ v₂ : V}
    (hpref : κ (N.cluster v₁) <+: N.hierarchicalBitAddress κ σ v₂) :
    N.cluster v₁ = N.cluster v₂ := by
  rcases hpref with ⟨t, ht⟩
  rw [hierarchicalBitAddress_apply, List.append_eq_append_iff] at ht
  rcases ht with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · exact InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hκ _ _ ⟨s, hs.symm⟩
  · exact (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hκ _ _ ⟨s, hs.symm⟩).symm

/-- If the cluster prefix code `κ` is prefix-free and the hierarchical address of `v₁` is a prefix
of the hierarchical address of `v₂`, then `v₁` and `v₂` belong to the same cluster. -/
theorem cluster_eq_of_hierarchicalBitAddress_prefix
    {κ : J → List Bool} {σ : V → List Bool}
    (hκ : InformationTheory.IsPrefixFreeCode κ) {v₁ v₂ : V}
    (hpref : N.hierarchicalBitAddress κ σ v₁ <+: N.hierarchicalBitAddress κ σ v₂) :
    N.cluster v₁ = N.cluster v₂ :=
  N.cluster_eq_of_prefix_hierarchicalBitAddress hκ
    ((List.prefix_append (κ (N.cluster v₁)) (σ v₁)).trans hpref)

/-- If the cluster prefix code `κ` is prefix-free, then any two nodes with the same hierarchical
address belong to the same cluster. -/
theorem cluster_eq_of_hierarchicalBitAddress_eq
    {κ : J → List Bool} {σ : V → List Bool}
    (hκ : InformationTheory.IsPrefixFreeCode κ) {v₁ v₂ : V}
    (heq : N.hierarchicalBitAddress κ σ v₁ = N.hierarchicalBitAddress κ σ v₂) :
    N.cluster v₁ = N.cluster v₂ :=
  N.cluster_eq_of_hierarchicalBitAddress_prefix hκ
    (by rw [heq])

/-- If the cluster prefix code `κ` is prefix-free and the suffix map `σ` is injective on each
cluster $V_j$, then the hierarchical addressing map $\hat{c} : V \to \mathrm{List\ Bool}$ is
globally injective. -/
theorem injective_hierarchicalBitAddress
    {κ : J → List Bool} {σ : V → List Bool}
    (hκ : InformationTheory.IsPrefixFreeCode κ)
    (hσ : ∀ j : J, Set.InjOn σ (N.clusterNodes j)) :
    Function.Injective (N.hierarchicalBitAddress κ σ) := by
  intro v₁ v₂ heq
  have hcl : N.cluster v₁ = N.cluster v₂ :=
    N.cluster_eq_of_hierarchicalBitAddress_eq hκ heq
  have happeq : κ (N.cluster v₁) ++ σ v₁ = κ (N.cluster v₁) ++ σ v₂ := by
    simpa [hierarchicalBitAddress, hcl] using heq
  exact hσ (N.cluster v₁) rfl hcl.symm (List.append_cancel_left happeq)

/-- If the cluster prefix code `κ` is prefix-free and the suffix map `σ` is prefix-free within
each cluster $V_j$, then the global hierarchical address map `N.hierarchicalBitAddress κ σ` is an
injective prefix-free code. -/
theorem isPrefixFreeCode_hierarchicalBitAddress
    {κ : J → List Bool} {σ : V → List Bool}
    (hκ : InformationTheory.IsPrefixFreeCode κ)
    (hσ : ∀ j : J, ∀ v₁ ∈ N.clusterNodes j, ∀ v₂ ∈ N.clusterNodes j,
      σ v₁ <+: σ v₂ → v₁ = v₂) :
    InformationTheory.IsPrefixFreeCode (N.hierarchicalBitAddress κ σ) := by
  refine InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun v₁ v₂ hpref ↦ ?_
  have hcl : N.cluster v₁ = N.cluster v₂ :=
    N.cluster_eq_of_hierarchicalBitAddress_prefix hκ hpref
  have hpref' : κ (N.cluster v₁) ++ σ v₁ <+: κ (N.cluster v₁) ++ σ v₂ := by
    simpa [hierarchicalBitAddress, hcl] using hpref
  exact hσ (N.cluster v₁) v₁ rfl v₂ hcl.symm
    ((List.prefix_append_right_inj (κ (N.cluster v₁))).mp hpref')

end TwoTierQuantumNetwork

export TwoTierQuantumNetwork (espNodes espNodes_def mem_espNodes_iff espNode_mem_espNodes
  mem_espNodes_iff_eq_espNode_cluster espFinset espFinset_def coe_espFinset mem_espFinset_iff
  espNode_mem_espFinset userNodes userNodes_def mem_userNodes_iff espNode_notMem_userNodes
  mem_userNodes_iff_ne_espNode_cluster userFinset userFinset_def coe_userFinset mem_userFinset_iff
  userSubgraph userSubgraph_def userSubgraph_adj espSubgraph espSubgraph_def espSubgraph_adj
  espNodes_union_userNodes disjoint_espNodes_userNodes espFinset_union_userFinset
  disjoint_espFinset_userFinset card_espFinset card_espFinset_add_card_userFinset
  clusterNodes clusterNodes_def mem_clusterNodes_iff clusterFinset clusterFinset_def
  coe_clusterFinset mem_clusterFinset_iff clusterSubgraph clusterSubgraph_def clusterSubgraph_adj
  espNode_mem_clusterNodes espNode_mem_clusterFinset iUnion_clusterNodes
  pairwiseDisjoint_clusterNodes existsUnique_cluster sum_card_clusterFinset
  clusterUserNodes clusterUserNodes_def mem_clusterUserNodes_iff clusterUserFinset
  clusterUserFinset_def coe_clusterUserFinset mem_clusterUserFinset_iff
  espNode_notMem_clusterUserNodes espNode_notMem_clusterUserFinset
  clusterNodes_eq_insert_clusterUserNodes clusterUserNodes_subset_userNodes
  iUnion_clusterUserNodes card_clusterFinset_eq_succ intraClusterSuffix intraClusterSuffix_def
  intraClusterSuffix_espNode intraClusterSuffix_of_mem_clusterUserNodes
  intraClusterSuffix_of_mem_userNodes hierarchicalBitAddress hierarchicalBitAddress_def
  hierarchicalBitAddress_apply hierarchicalBitAddress_espNode_intraClusterSuffix
  length_hierarchicalBitAddress cluster_eq_of_prefix_hierarchicalBitAddress
  cluster_eq_of_hierarchicalBitAddress_prefix cluster_eq_of_hierarchicalBitAddress_eq
  injective_hierarchicalBitAddress isPrefixFreeCode_hierarchicalBitAddress)

/-! ### Concrete 13-node 3-cluster network of Figure 1 and Section VI -/

/-- Undirected edge list of the 13-node, 3-cluster quantum network depicted in Figure 1:
- Tier-2 ESP triangle on `{0, 7, 12}`;
- Cluster 0 (ESP `0`, user nodes `1, 2, 3, 4, 5, 6`): ESP link `(0, 1)`, upper user triangle
  `(1, 2), (1, 3), (2, 3)`, spoke `(1, 4)`, and lower user triangle `(1, 5), (1, 6), (5, 6)`;
- Cluster 1 (ESP `7`, user nodes `8, 9, 10, 11`): ESP link `(7, 8)` and user path
  `(8, 9), (8, 10), (10, 11)`;
- Cluster 2 (ESP `12`, 0 user nodes). -/
@[expose] def figOneEdgePairs : List (Fin 13 × Fin 13) :=
  [(0, 7), (0, 12), (7, 12),
   (0, 1), (1, 2), (1, 3), (2, 3), (1, 4), (1, 5), (1, 6), (5, 6),
   (7, 8), (8, 9), (8, 10), (10, 11)]

/-- Physical quantum link graph `SimpleGraph (Fin 13)` of the 13-node hierarchical quantum network
in Figure 1. -/
@[expose] def figOneGraph : SimpleGraph (Fin 13) :=
  SimpleGraph.fromRel (fun u v ↦ (u, v) ∈ figOneEdgePairs)

/-- ESP node assignment for the 13-node, 3-cluster network of Figure 1 and Section VI:
cluster `0` has ESP node `0`, cluster `1` has ESP node `7`, and cluster `2` has ESP node `12`. -/
@[expose] def figOneEspNode : Fin 3 → Fin 13
  | 0 => 0
  | 1 => 7
  | 2 => 12

/-- Node-cluster assignment for the 13-node, 3-cluster network of Figure 1 and Section VI:
nodes `0..6` belong to cluster `0` (7 nodes), nodes `7..11` belong to cluster `1` (5 nodes), and
node `12` belongs to cluster `2` (1 node). -/
@[expose] def figOneCluster (v : Fin 13) : Fin 3 :=
  if v.1 < 7 then 0 else if v.1 < 12 then 1 else 2

/-- The concrete 13-node, 3-cluster two-tier hierarchical quantum network of Figure 1 and
Section VI, with 3 ESP nodes and 10 user nodes partitioned into clusters of 6, 4, and 0 user
nodes. -/
@[expose] def figOneNetwork : TwoTierQuantumNetwork (Fin 13) (Fin 3) where
  graph := figOneGraph
  espNode := figOneEspNode
  espNode_injective := by decide
  cluster := figOneCluster
  cluster_espNode := by decide

/-- The Figure 1 benchmark network has 3 ESP nodes ($n_{\mathrm{e}} = 3$). -/
theorem figOneNetwork_card_espFinset :
    figOneNetwork.espFinset.card = 3 := by decide

/-- The Figure 1 benchmark network has 10 user nodes ($n_{\mathrm{u}} = 10$). -/
@[simp, grind =] theorem figOneNetwork_card_userFinset :
    figOneNetwork.userFinset.card = 10 := by decide

/-- Cluster 0 in the Figure 1 network has 7 total nodes (1 ESP node and 6 user nodes). -/
@[simp, grind =] theorem figOneNetwork_card_clusterFinset_zero :
    (figOneNetwork.clusterFinset 0).card = 7 := by decide

/-- Cluster 1 in the Figure 1 network has 5 total nodes (1 ESP node and 4 user nodes). -/
@[simp, grind =] theorem figOneNetwork_card_clusterFinset_one :
    (figOneNetwork.clusterFinset 1).card = 5 := by decide

/-- Cluster 2 in the Figure 1 network has 1 total node (1 ESP node and 0 user nodes). -/
@[simp, grind =] theorem figOneNetwork_card_clusterFinset_two :
    (figOneNetwork.clusterFinset 2).card = 1 := by decide

/-- Cluster 0 in the Figure 1 network has 6 user nodes. -/
@[simp, grind =] theorem figOneNetwork_card_clusterUserFinset_zero :
    (figOneNetwork.clusterUserFinset 0).card = 6 := by decide

/-- Cluster 1 in the Figure 1 network has 4 user nodes. -/
@[simp, grind =] theorem figOneNetwork_card_clusterUserFinset_one :
    (figOneNetwork.clusterUserFinset 1).card = 4 := by decide

/-- Cluster 2 in the Figure 1 network has 0 user nodes. -/
@[simp, grind =] theorem figOneNetwork_card_clusterUserFinset_two :
    (figOneNetwork.clusterUserFinset 2).card = 0 := by decide

attribute [nolint defsWithUnderscore]
  TwoTierQuantumNetwork.graph TwoTierQuantumNetwork.espNode TwoTierQuantumNetwork.cluster
  TwoTierQuantumNetwork.espNodes TwoTierQuantumNetwork.espFinset TwoTierQuantumNetwork.userNodes
  TwoTierQuantumNetwork.userFinset TwoTierQuantumNetwork.userSubgraph
  TwoTierQuantumNetwork.espSubgraph TwoTierQuantumNetwork.clusterNodes
  TwoTierQuantumNetwork.clusterFinset TwoTierQuantumNetwork.clusterSubgraph
  TwoTierQuantumNetwork.clusterUserNodes TwoTierQuantumNetwork.clusterUserFinset
  TwoTierQuantumNetwork.intraClusterSuffix TwoTierQuantumNetwork.hierarchicalBitAddress
  prefixLength suffixLength figOneEdgePairs figOneGraph figOneEspNode figOneCluster
  figOneNetwork

end Papers.arxiv_2607_23510
