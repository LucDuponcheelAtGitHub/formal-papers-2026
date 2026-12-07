module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Papers.arxiv_2609_30173.NetworkDesign
public import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# GridSFM Heterogeneous Graph Carrier, Positional Diffusion Encoder, and Backbone Blocks

Heterogeneous 7-type power-grid graph encoding, Gaussian error linear unit (`GELU`), diffusion
positional encoder, and pre-normalized residual `GridBlock` stack for `arXiv:2609.30173v2`:

1. **Seven-type heterogeneous power-grid graph (`GridNodeType`, `HeteroPowerGraph`)**:
   the seven node types `Σ = {bus, gen, load, shunt, line, transformer, cycle}`, positional-encoded
   subset `Σ_p = {bus, line, transformer, cycle}`, unsigned device attachments (`gen`, `load`,
   `shunt` to `bus`), signed bus-branch and branch-cycle incidences, extraction of `GridIncidence`,
   and canonical embedding `ACOPFGrid.toHeteroPowerGraph` (supporting multiple generators per bus).
2. **Smooth Gaussian Error Linear Unit (`gelu`)**: `x ↦ x * cdf (gaussianReal 0 1) x`, with closed
   error-function form `x * (1 + erf (x / √2)) / 2`, explicit derivative, everywhere
   differentiability, and `C^∞` (`ContDiff ℝ ⊤`) smoothness via `TauCeti.Probability`.
3. **Diffusion positional encoding and feature lifting (`DiffusionPosEncoder`)**:
   per-type initialization (`eq:pe-init`), `T`-step Laplacian diffusion (`eq:diffusion-pe`),
   `LayerNorm` + two-layer GELU MLP readout (`eq:pe-readout`), and feature lifting (`eq:lift`).
4. **Pre-normalized `GridBlock` layers and 8-layer backbone (`GridBlock`, `GridBackbone`)**:
   three distinct per-type `LayerNormAffine` modules (`eq:gridblock-appendix`), type-grouped
   projected multi-head linear self-attention (`Attn_i`), signed heterogeneous message passing
   (`MP_i`), position-wise two-layer GELU `FFN`, and an `8`-block residual stack.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- Section III-A & `\label{appendix:graph-encoding}` (`main.tex:649-650, 2110-2208`):
  `GridNodeType`, `EncodedNodeType`, `HeteroPowerGraph`, `HeteroPowerGraph.toGridIncidence`,
  `ACOPFGrid.toHeteroPowerGraph`, `gelu`, `DiffusionPosEncoder`, `DiffusionPosEncoder.encode`.
- Section III-B & `\label{sec:nn-design-appendix}` (`main.tex:756-803, 934-936, 2213-2314`):
  `GridBlock`, `GridBlock.apply`, `GridBlockStack`, `GridBackbone` (with `numBlocks = 8`).

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open NeuralNetwork ProbabilityTheory TauCeti.Probability
open scoped BigOperators ContDiff

/-! ### 1. Seven-Type Heterogeneous Power-Grid Graph Carrier -/

/-- The seven heterogeneous node types
`Σ = {bus, gen, load, shunt, line, transformer, cycle}` of `GridSFM`. -/
inductive GridNodeType : Type
  | bus : GridNodeType
  | gen : GridNodeType
  | load : GridNodeType
  | shunt : GridNodeType
  | acLine : GridNodeType
  | transformer : GridNodeType
  | cycle : GridNodeType
  deriving DecidableEq, Repr

instance : Fintype GridNodeType where
  elems := {.bus, .gen, .load, .shunt, .acLine, .transformer, .cycle}
  complete x := by cases x <;> simp

instance : Inhabited GridNodeType := ⟨.bus⟩

/-- Adjacent neighbor type tag for heterogeneous bus-centered signed message passing (`6` other
node types relative to a node, or the `7` heterogeneous types in `GridNodeType`). -/
inductive EncodedNodeType : Type
  | bus : EncodedNodeType
  | acLine : EncodedNodeType
  | transformer : EncodedNodeType
  | cycle : EncodedNodeType
  deriving DecidableEq, Repr

instance : Fintype EncodedNodeType where
  elems := {.bus, .acLine, .transformer, .cycle}
  complete x := by cases x <;> simp

instance : Inhabited EncodedNodeType := ⟨.bus⟩

/-- Canonical injection from positional-encoded node types `Σ_p` into `GridNodeType`. -/
@[expose] def EncodedNodeType.toGridNodeType : EncodedNodeType → GridNodeType
  | .bus => .bus
  | .acLine => .acLine
  | .transformer => .transformer
  | .cycle => .cycle

@[simp]
theorem EncodedNodeType.toGridNodeType_injective :
    Function.Injective EncodedNodeType.toGridNodeType := by
  intro a b hab
  cases a <;> cases b <;> simp_all [EncodedNodeType.toGridNodeType]

/-- Five node types directly adjacent to buses in the heterogeneous graph:
`{acLine, transformer, gen, load, shunt}`. -/
inductive BusNeighborType : Type
  | acLine : BusNeighborType
  | transformer : BusNeighborType
  | gen : BusNeighborType
  | load : BusNeighborType
  | shunt : BusNeighborType
  deriving DecidableEq, Repr

instance : Fintype BusNeighborType where
  elems := {.acLine, .transformer, .gen, .load, .shunt}
  complete x := by cases x <;> simp

instance : Inhabited BusNeighborType := ⟨.acLine⟩

/-- Six fusion source types aggregated at each bus in `eq:fusion-a`: the five directly adjacent
types plus two-hop cycle aggregation. -/
inductive FusionSourceType : Type
  | acLine : FusionSourceType
  | transformer : FusionSourceType
  | gen : FusionSourceType
  | load : FusionSourceType
  | shunt : FusionSourceType
  | cycle : FusionSourceType
  deriving DecidableEq, Repr

instance : Fintype FusionSourceType where
  elems := {.acLine, .transformer, .gen, .load, .shunt, .cycle}
  complete x := by cases x <;> simp

instance : Inhabited FusionSourceType := ⟨.acLine⟩

/-- Seven-type heterogeneous power-grid graph with unsigned bus-device attachments (`gen`, `load`,
`shunt`) and signed bus-branch (`±1` endpoints) and branch-cycle incidences. -/
structure HeteroPowerGraph where
  /-- Number of buses (non-slack count `+ 1`, or positive bus count `nBus + 1`). -/
  nBusPred : ℕ
  /-- Number of generators `|V_gen|`. -/
  nGen : ℕ
  /-- Number of loads `|V_load|`. -/
  nLoad : ℕ
  /-- Number of shunts `|V_shunt|`. -/
  nShunt : ℕ
  /-- Number of AC transmission lines `|V_ac|`. -/
  nAc : ℕ
  /-- Number of transformers `|V_tr|`. -/
  nTr : ℕ
  /-- Number of fundamental cycles `|V_cycle|`. -/
  nCyc : ℕ
  /-- Unsigned attachment of each generator to its host bus (many-to-one allowed). -/
  genBus : Fin nGen → Fin (nBusPred + 1)
  /-- Unsigned attachment of each load to its host bus. -/
  loadBus : Fin nLoad → Fin (nBusPred + 1)
  /-- Unsigned attachment of each shunt to its host bus. -/
  shuntBus : Fin nShunt → Fin (nBusPred + 1)
  /-- From-bus endpoint of each AC line (`+1` edge sign). -/
  acSrc : Fin nAc → Fin (nBusPred + 1)
  /-- To-bus endpoint of each AC line (`-1` edge sign). -/
  acDst : Fin nAc → Fin (nBusPred + 1)
  /-- Distinct endpoints on every AC line. -/
  ac_ne : ∀ e : Fin nAc, acSrc e ≠ acDst e
  /-- From-bus endpoint of each transformer (`+1` edge sign). -/
  trSrc : Fin nTr → Fin (nBusPred + 1)
  /-- To-bus endpoint of each transformer (`-1` edge sign). -/
  trDst : Fin nTr → Fin (nBusPred + 1)
  /-- Distinct endpoints on every transformer. -/
  tr_ne : ∀ e : Fin nTr, trSrc e ≠ trDst e
  /-- Signed AC-line-to-cycle traversal matrix `A_ac^cycle` (entries in `{-1, 0, 1}`). -/
  acCycleSign : Matrix (Fin nAc) (Fin nCyc) ℝ
  /-- Signed transformer-to-cycle traversal matrix `A_tr^cycle` (entries in `{-1, 0, 1}`). -/
  trCycleSign : Matrix (Fin nTr) (Fin nCyc) ℝ

namespace HeteroPowerGraph

section StructureAndIncidences
variable (G : HeteroPowerGraph)

/-- Total number of buses `|V_bus| = G.nBusPred + 1 ≥ 1`. -/
abbrev numBuses : ℕ := G.nBusPred + 1

/-- Node index type partitioned by the seven heterogeneous node types of `G`. -/
abbrev NodeIdx : GridNodeType → Type
  | .bus => Fin G.numBuses
  | .gen => Fin G.nGen
  | .load => Fin G.nLoad
  | .shunt => Fin G.nShunt
  | .acLine => Fin G.nAc
  | .transformer => Fin G.nTr
  | .cycle => Fin G.nCyc

instance instFintypeNodeIdx (τ : GridNodeType) : Fintype (G.NodeIdx τ) :=
  match τ with
  | .bus => inferInstanceAs (Fintype (Fin G.numBuses))
  | .gen => inferInstanceAs (Fintype (Fin G.nGen))
  | .load => inferInstanceAs (Fintype (Fin G.nLoad))
  | .shunt => inferInstanceAs (Fintype (Fin G.nShunt))
  | .acLine => inferInstanceAs (Fintype (Fin G.nAc))
  | .transformer => inferInstanceAs (Fintype (Fin G.nTr))
  | .cycle => inferInstanceAs (Fintype (Fin G.nCyc))

instance instDecidableEqNodeIdx (τ : GridNodeType) : DecidableEq (G.NodeIdx τ) :=
  match τ with
  | .bus => inferInstanceAs (DecidableEq (Fin G.numBuses))
  | .gen => inferInstanceAs (DecidableEq (Fin G.nGen))
  | .load => inferInstanceAs (DecidableEq (Fin G.nLoad))
  | .shunt => inferInstanceAs (DecidableEq (Fin G.nShunt))
  | .acLine => inferInstanceAs (DecidableEq (Fin G.nAc))
  | .transformer => inferInstanceAs (DecidableEq (Fin G.nTr))
  | .cycle => inferInstanceAs (DecidableEq (Fin G.nCyc))

/-- Total heterogeneous node index type `Σ_{τ ∈ Σ} V_τ`. -/
abbrev AnyNodeIdx : Type := (τ : GridNodeType) × G.NodeIdx τ

/-- Node-type assignment map `σ : V → Σ`. -/
@[expose] def nodeType (u : G.AnyNodeIdx) : GridNodeType := u.1

@[simp]
theorem nodeType_mk (τ : GridNodeType) (i : G.NodeIdx τ) :
    G.nodeType ⟨τ, i⟩ = τ := by rfl

/-- Node index type restricted to positional-encoded node types `Σ_p`. -/
abbrev EncodedIdx (τ : EncodedNodeType) : Type := G.NodeIdx τ.toGridNodeType

instance instFintypeEncodedIdx (τ : EncodedNodeType) : Fintype (G.EncodedIdx τ) :=
  instFintypeNodeIdx G τ.toGridNodeType

instance instDecidableEqEncodedIdx (τ : EncodedNodeType) : DecidableEq (G.EncodedIdx τ) :=
  instDecidableEqNodeIdx G τ.toGridNodeType

/-- Signed bus-to-AC-line incidence matrix `A_ac` (`+1` at `acSrc`, `-1` at `acDst`). -/
def A_ac : Matrix (Fin G.numBuses) (Fin G.nAc) ℝ :=
  Matrix.of fun i e ↦ if G.acSrc e = i then 1 else if G.acDst e = i then -1 else 0

@[simp]
theorem A_ac_apply (i : Fin G.numBuses) (e : Fin G.nAc) :
    G.A_ac i e = if G.acSrc e = i then 1 else if G.acDst e = i then -1 else 0 := by rfl

/-- Signed bus-to-transformer incidence matrix `A_tr` (`+1` at `trSrc`, `-1` at `trDst`). -/
def A_tr : Matrix (Fin G.numBuses) (Fin G.nTr) ℝ :=
  Matrix.of fun i e ↦ if G.trSrc e = i then 1 else if G.trDst e = i then -1 else 0

@[simp]
theorem A_tr_apply (i : Fin G.numBuses) (e : Fin G.nTr) :
    G.A_tr i e = if G.trSrc e = i then 1 else if G.trDst e = i then -1 else 0 := by rfl

/-- Signed incidence package `GridIncidence` induced by `G`, supporting nonzero transformers and
cycles alongside AC lines. -/
def toGridIncidence : GridIncidence G.numBuses G.nAc G.nTr G.nCyc where
  A_ac := G.A_ac
  A_tr := G.A_tr
  A_cyc_ac := G.acCycleSign
  A_cyc_tr := G.trCycleSign

/-- Node-type Laplacian `L_σ` associated with each positional-encoded type `σ ∈ Σ_p`. -/
def encodedLaplacian : (τ : EncodedNodeType) → Matrix (G.EncodedIdx τ) (G.EncodedIdx τ) ℝ
  | .bus => G.toGridIncidence.busLaplacian
  | .acLine => G.toGridIncidence.acLineLaplacian
  | .transformer => G.toGridIncidence.transformerLaplacian
  | .cycle => G.toGridIncidence.cycleLaplacian

/-- Every node-type Laplacian `G.encodedLaplacian τ` is symmetric and positive semidefinite. -/
theorem posSemidef_encodedLaplacian (τ : EncodedNodeType) :
    (G.encodedLaplacian τ).PosSemidef := by
  cases τ with
  | bus => exact G.toGridIncidence.posSemidef_busLaplacian
  | acLine => exact G.toGridIncidence.posSemidef_acLineLaplacian
  | transformer => exact G.toGridIncidence.posSemidef_transformerLaplacian
  | cycle => exact G.toGridIncidence.posSemidef_cycleLaplacian

/-- Heterogeneous incidence adjacency predicate between two arbitrary nodes in `G`:
generators, loads, and shunts attach to their host bus; AC lines and transformers attach to their
two endpoint buses and to cycles with nonzero traversal sign. -/
noncomputable def areAdjacent : G.AnyNodeIdx → G.AnyNodeIdx → Bool
  | ⟨.bus, i⟩, ⟨.gen, g⟩ => G.genBus g == i
  | ⟨.gen, g⟩, ⟨.bus, i⟩ => G.genBus g == i
  | ⟨.bus, i⟩, ⟨.load, l⟩ => G.loadBus l == i
  | ⟨.load, l⟩, ⟨.bus, i⟩ => G.loadBus l == i
  | ⟨.bus, i⟩, ⟨.shunt, s⟩ => G.shuntBus s == i
  | ⟨.shunt, s⟩, ⟨.bus, i⟩ => G.shuntBus s == i
  | ⟨.bus, i⟩, ⟨.acLine, e⟩ => (G.acSrc e == i) || (G.acDst e == i)
  | ⟨.acLine, e⟩, ⟨.bus, i⟩ => (G.acSrc e == i) || (G.acDst e == i)
  | ⟨.bus, i⟩, ⟨.transformer, e⟩ => (G.trSrc e == i) || (G.trDst e == i)
  | ⟨.transformer, e⟩, ⟨.bus, i⟩ => (G.trSrc e == i) || (G.trDst e == i)
  | ⟨.acLine, e⟩, ⟨.cycle, c⟩ => decide (G.acCycleSign e c ≠ 0)
  | ⟨.cycle, c⟩, ⟨.acLine, e⟩ => decide (G.acCycleSign e c ≠ 0)
  | ⟨.transformer, e⟩, ⟨.cycle, c⟩ => decide (G.trCycleSign e c ≠ 0)
  | ⟨.cycle, c⟩, ⟨.transformer, e⟩ => decide (G.trCycleSign e c ≠ 0)
  | _, _ => false

/-- Signed edge weight `s_{ij}` entering receiving node `u` from neighbor `v`:
`+1` on unsigned device edges (`gen`, `load`, `shunt`), signed `±1` on bus–branch edges, and
cycle-traversal sign on branch–cycle edges. -/
def edgeSign : G.AnyNodeIdx → G.AnyNodeIdx → ℝ
  | ⟨.bus, _⟩, ⟨.gen, _⟩ => 1
  | ⟨.gen, _⟩, ⟨.bus, _⟩ => 1
  | ⟨.bus, _⟩, ⟨.load, _⟩ => 1
  | ⟨.load, _⟩, ⟨.bus, _⟩ => 1
  | ⟨.bus, _⟩, ⟨.shunt, _⟩ => 1
  | ⟨.shunt, _⟩, ⟨.bus, _⟩ => 1
  | ⟨.bus, i⟩, ⟨.acLine, e⟩ => G.A_ac i e
  | ⟨.acLine, e⟩, ⟨.bus, i⟩ => G.A_ac i e
  | ⟨.bus, i⟩, ⟨.transformer, e⟩ => G.A_tr i e
  | ⟨.transformer, e⟩, ⟨.bus, i⟩ => G.A_tr i e
  | ⟨.acLine, e⟩, ⟨.cycle, c⟩ => G.acCycleSign e c
  | ⟨.cycle, c⟩, ⟨.acLine, e⟩ => G.acCycleSign e c
  | ⟨.transformer, e⟩, ⟨.cycle, c⟩ => G.trCycleSign e c
  | ⟨.cycle, c⟩, ⟨.transformer, e⟩ => G.trCycleSign e c
  | _, _ => 0

/-- Symmetry of undirected graph incidence `G.areAdjacent u v = G.areAdjacent v u`. -/
theorem areAdjacent_symm (u v : G.AnyNodeIdx) : G.areAdjacent u v = G.areAdjacent v u := by
  rcases u with ⟨τ₁, i₁⟩
  rcases v with ⟨τ₂, i₂⟩
  cases τ₁ <;> cases τ₂ <;> rfl

/-- Finite set `N(u) ∩ V_τ` of neighbors of node `u` having target node type `τ`. -/
noncomputable def neighborsOfType (u : G.AnyNodeIdx) (τ : GridNodeType) : Finset (G.NodeIdx τ) :=
  Finset.univ.filter fun j ↦ G.areAdjacent u ⟨τ, j⟩

@[simp]
theorem mem_neighborsOfType_iff (u : G.AnyNodeIdx) (τ : GridNodeType) (j : G.NodeIdx τ) :
    j ∈ G.neighborsOfType u τ ↔ G.areAdjacent u ⟨τ, j⟩ = true := by
  simp [neighborsOfType]

/-- Unsigned generator attachments place `s_{i,g} = +1` and neighbor filter `genBus g = i`. -/
theorem mem_neighborsOfType_bus_gen (i : Fin G.numBuses) (g : Fin G.nGen) :
    (g : G.NodeIdx .gen) ∈ G.neighborsOfType ⟨.bus, (i : G.NodeIdx .bus)⟩ .gen ↔
      G.genBus g = i := by
  rw [mem_neighborsOfType_iff]
  have h1 : G.areAdjacent ⟨.bus, i⟩ ⟨.gen, g⟩ = (G.genBus g == i) := by rfl
  rw [h1]
  exact @beq_iff_eq (Fin G.numBuses) _ _ (G.genBus g) i

/-- Unique host bus of generator `g`: `N(g) ∩ V_bus = {G.genBus g}`. -/
@[simp]
theorem neighborsOfType_gen_bus (g : Fin G.nGen) :
    G.neighborsOfType ⟨.gen, (g : G.NodeIdx .gen)⟩ .bus =
      ({(G.genBus g : G.NodeIdx .bus)} : Finset (G.NodeIdx .bus)) := by
  refine Finset.ext fun (i : Fin G.numBuses) ↦ ?_
  rw [mem_neighborsOfType_iff]
  have h1 : G.areAdjacent ⟨.gen, g⟩ ⟨.bus, i⟩ = (G.genBus g == i) := by rfl
  rw [h1]
  change (G.genBus g == i) = true ↔ i ∈ ({G.genBus g} : Finset (Fin G.numBuses))
  rw [@beq_iff_eq (Fin G.numBuses) _ _ (G.genBus g) i, Finset.mem_singleton, eq_comm]

/-- Controlled buses of a `HeteroPowerGraph` (slack bus `0` plus all generator host buses),
allowing multiple generators per bus. -/
def controlledBuses : Finset (Fin G.numBuses) :=
  insert 0 (Finset.univ.image G.genBus)

theorem controlledBuses_def :
    G.controlledBuses = insert 0 (Finset.univ.image G.genBus) := by rfl

end StructureAndIncidences

end HeteroPowerGraph

namespace ACOPFGrid

/-- Construct a `HeteroPowerGraph` from an `ACOPFGrid` together with any cycle-incidence data
(`nCyc` cycles and `acCycleSign`) and shunt/load nodes (with `1` load node per bus carrying
demand, `0` transformers since `ACOPFGrid` carries undifferentiated AC branches). -/
@[expose] def toHeteroPowerGraph {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ := 0) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ := 0) :
    HeteroPowerGraph where
  nBusPred := n_b
  nGen := n_g
  nLoad := n_b + 1
  nShunt := n_b + 1
  nAc := n_ℓ
  nTr := 0
  nCyc := nCyc
  genBus := grid.genBus
  loadBus := id
  shuntBus := id
  acSrc := grid.branchSrc
  acDst := grid.branchDst
  ac_ne := grid.branch_ne
  trSrc := Fin.elim0
  trDst := Fin.elim0
  tr_ne := fun e ↦ Fin.elim0 e
  acCycleSign := acCycleSign
  trCycleSign := 0

/-- The signed AC incidence matrix of `grid.toHeteroPowerGraph` equals
`grid.signedBranchIncidence`. -/
@[simp]
theorem toHeteroPowerGraph_A_ac {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ := 0) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ := 0) :
    (grid.toHeteroPowerGraph nCyc acCycleSign).A_ac = grid.signedBranchIncidence := by
  refine Matrix.ext (m := Fin (n_b + 1)) (n := Fin n_ℓ) fun i ℓ ↦ ?_
  have hA := HeteroPowerGraph.A_ac_apply (grid.toHeteroPowerGraph nCyc acCycleSign) i ℓ
  rw [hA, signedBranchIncidence_apply]
  rfl

/-- Voltage-controlled buses of `grid.toHeteroPowerGraph` match `grid.controlledBuses`. -/
@[simp]
theorem toHeteroPowerGraph_controlledBuses {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ := 0) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ := 0) :
    (grid.toHeteroPowerGraph nCyc acCycleSign).controlledBuses = grid.controlledBuses := by
  rw [HeteroPowerGraph.controlledBuses_def, controlledBuses_def]
  rfl

end ACOPFGrid

/-! ### 2. Gaussian Error Linear Unit (`GELU`) -/

section GELU

/-- Standard Gaussian Error Linear Unit `GELU(x) = x * Φ(x)`, where `Φ` is the standard normal
cumulative distribution function `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * cdf (gaussianReal 0 1) x

theorem gelu_def (x : ℝ) : gelu x = x * cdf (gaussianReal 0 1) x := by rfl

/-- Closed-form error-function representation `GELU(x) = x * (1 + erf(x / √2)) / 2`. -/
theorem gelu_eq_erf (x : ℝ) :
    gelu x = x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 := by
  rw [gelu_def, cdf_gaussianReal_zero_one]
  ring

@[simp]
theorem gelu_zero : gelu 0 = 0 := by simp [gelu_def]

/-- Explicit derivative of `gelu` everywhere on `ℝ`:
`GELU'(x) = Φ(x) + x * φ(x)` where `φ = gaussianPDFReal 0 1`. -/
theorem hasDerivAt_gelu (x : ℝ) :
    HasDerivAt gelu (cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl) |>.congr_deriv ?_
  simp [one_mul]

/-- Everywhere differentiability of `gelu` on `ℝ`. -/
theorem differentiable_gelu : Differentiable ℝ gelu := fun x ↦
  (hasDerivAt_gelu x).differentiableAt

/-- Infinite smoothness (`ContDiff ℝ ⊤`) of `gelu` on `ℝ`. -/
theorem contDiff_gelu {n : ℕ∞} : ContDiff ℝ n gelu :=
  contDiff_id.mul (contDiff_cdf_gaussianReal 0 one_ne_zero)

/-- Continuity of `gelu` on `ℝ`. -/
theorem continuous_gelu : Continuous gelu :=
  differentiable_gelu.continuous

/-- Exact equality between `gelu` and canonical `Real.gelu` from
`PaperLib.Analysis.Approximation.ActivationLipschitz` (since `cdf (gaussianReal 0 1)` agrees
everywhere with `Real.standardNormalCDF`). -/
theorem gelu_eq_paperLib_gelu (x : ℝ) : gelu x = Real.gelu x := by
  have hcdf : cdf (gaussianReal 0 1) x = Real.standardNormalCDF x := by
    have hdiff : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ cdf (gaussianReal 0 1) u - Real.standardNormalCDF u) 0 t := by
      intro t
      simpa [sub_self] using (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).fun_sub
        (Real.hasDerivAt_standardNormalCDF t)
    have h0 := is_const_of_deriv_eq_zero
      (fun t ↦ (hdiff t).differentiableAt)
      (fun t ↦ (hdiff t).deriv) x 0
    have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      rw [cdf_gaussianReal_zero_one, zero_div, TauCeti.Real.erf_zero]
      ring
    rw [hcdf0, Real.standardNormalCDF_zero, sub_self] at h0
    exact sub_eq_zero.mp h0
  rw [gelu_def, Real.gelu_def, hcdf]

/-- Exact equality between `eluPlusOne x` and `Real.elu 1 x + 1` from
`PaperLib.Analysis.Approximation.ActivationLipschitz`. -/
theorem eluPlusOne_eq_elu (x : ℝ) : eluPlusOne x = Real.elu 1 x + 1 := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [eluPlusOne_of_pos hx, Real.elu_of_nonneg hx.le]
  · simp
  · rw [eluPlusOne_of_nonpos hx.le, Real.elu_of_neg hx]
    ring

end GELU

/-! ### 3. Diffusion Positional Encoder and Feature Lifting (`eq:pe-init`–`eq:lift`) -/

section DiffusionPosEncoder

/-- Two-layer GELU MLP readout (`eq:pe-readout`) mapping `dIn` concatenated diffusion features
through hidden width `dHid` back to output width `dOut`, built from `AffineLayer`. -/
structure GeluMLP (dIn dHid dOut : ℕ) where
  /-- First affine layer `W_1 x + b_1 : Fin dIn → Fin dHid`. -/
  fc1 : AffineLayer dIn dHid
  /-- Second affine layer `W_2 h + b_2 : Fin dHid → Fin dOut`. -/
  fc2 : AffineLayer dHid dOut

/-- Evaluate two-layer GELU MLP `fc2.eval (multidimAct gelu (fc1.eval x))`. -/
noncomputable def GeluMLP.eval {dIn dHid dOut : ℕ} (M : GeluMLP dIn dHid dOut)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  M.fc2.eval (multidimAct gelu (M.fc1.eval x))

/-- Learnable parameters for positional encoding and input feature lifting of a single
positional-encoded node type `σ ∈ Σ_p`:
- `peInit`: `W_σ^pe, b_σ^pe` mapping raw node features of width `dFeat` to `dPos`;
- `alpha`: `T` per-channel step vectors `α_σ^(t) ∈ ℝ^{dPos}`;
- `readoutMlp` and `readoutNorm`: two-layer GELU MLP + `LayerNorm` mapping `(T + 1) * dPos` to
  `dPos`;
- `liftNorm` and `liftProj`: `LayerNorm` + affine lift mapping `dFeat + dPos` to `dModel`. -/
structure EncodedTypeInitWeights (dFeat dPos T dMlpHid dModel : ℕ) where
  /-- Affine positional-encoding initialization `e_i^(0) = W_σ^pe f_i + b_σ^pe`. -/
  peInit : AffineLayer dFeat dPos
  /-- Learned per-step, per-channel diffusion rates `α_σ^(t)`. -/
  alpha : Fin T → Fin dPos → ℝ
  /-- Two-layer GELU MLP readout (`eq:pe-readout`) mapping `(T + 1) * dPos` to `dPos`. -/
  readoutMlp : GeluMLP ((T + 1) * dPos) dMlpHid dPos
  /-- Output layer normalization of positional readout `LayerNorm_σ`. -/
  readoutNorm : LayerNormAffine dPos
  /-- Input layer normalization applied to concatenated `[f_i; e_i^pos]`. -/
  liftNorm : LayerNormAffine (dFeat + dPos)
  /-- Affine feature-lifting map `W_σ^in · + b_σ^in` to common hidden width `dModel`. -/
  liftProj : AffineLayer (dFeat + dPos) dModel

/-- Learnable input-lifting weights for unencoded device node types (`gen`, `load`, `shunt`). -/
structure UnencodedTypeInitWeights (dFeat dModel : ℕ) where
  /-- Input layer normalization over raw features `f_i`. -/
  liftNorm : LayerNormAffine dFeat
  /-- Affine feature-lifting map `W_σ^in · + b_σ^in` to common hidden width `dModel`. -/
  liftProj : AffineLayer dFeat dModel

/-- Equivalence flattening the `(T + 1) × dPos` visited diffusion trajectory into
`Fin ((T + 1) * dPos)`. -/
def peTrajectoryEquiv (T dPos : ℕ) : Fin (T + 1) × Fin dPos ≃ Fin ((T + 1) * dPos) :=
  finProdFinEquiv

/-- Positional encoding initialization `e_i^(0) = W_σ^pe f_i + b_σ^pe` (`eq:pe-init`). -/
def peInit {nNodes dFeat dPos T dMlpHid dModel : ℕ}
    (W : EncodedTypeInitWeights dFeat dPos T dMlpHid dModel)
    (feat : Fin nNodes → Fin dFeat → ℝ) : Matrix (Fin nNodes) (Fin dPos) ℝ :=
  Matrix.of fun i c ↦ W.peInit.eval (feat i) c

/-- Full `T`-step positional-encoding diffusion and `LayerNorm(MLP([e^(0); ...; e^(T)]))`
readout (`eq:diffusion-pe` & `eq:pe-readout`). -/
noncomputable def encodedPosEmbedding {nNodes dFeat dPos T dMlpHid dModel : ℕ} (eps : ℝ)
    (W : EncodedTypeInitWeights dFeat dPos T dMlpHid dModel)
    (L : Matrix (Fin nNodes) (Fin nNodes) ℝ)
    (feat : Fin nNodes → Fin dFeat → ℝ) : Fin nNodes → Fin dPos → ℝ :=
  let E₀ := peInit W feat
  let α : ℕ → Fin dPos → ℝ := fun t ↦ if h : t < T then W.alpha ⟨t, h⟩ else 0
  fun i ↦
    let concatStates : Fin ((T + 1) * dPos) → ℝ := fun k ↦
      let p := (peTrajectoryEquiv T dPos).symm k
      diffusionState L E₀ α p.1.1 i p.2
    W.readoutNorm.eval eps (W.readoutMlp.eval concatStates)

/-- Feature lifting `z_i^(0) = W_σ^in LayerNorm_σ([f_i; e_i^pos]) + b_σ^in` (`eq:lift`) for a
positional-encoded node type `σ ∈ Σ_p`. -/
noncomputable def liftEncodedFeatures {nNodes dFeat dPos T dMlpHid dModel : ℕ} (eps : ℝ)
    (W : EncodedTypeInitWeights dFeat dPos T dMlpHid dModel)
    (L : Matrix (Fin nNodes) (Fin nNodes) ℝ)
    (feat : Fin nNodes → Fin dFeat → ℝ) : Fin nNodes → Fin dModel → ℝ :=
  let pos := encodedPosEmbedding eps W L feat
  fun i ↦
    let concatFeat : Fin (dFeat + dPos) → ℝ := Fin.addCases (feat i) (pos i)
    W.liftProj.eval (W.liftNorm.eval eps concatFeat)

/-- Feature lifting `z_i^(0) = W_σ^in LayerNorm_σ(f_i) + b_σ^in` for an unencoded device type. -/
noncomputable def liftUnencodedFeatures {nNodes dFeat dModel : ℕ} (eps : ℝ)
    (W : UnencodedTypeInitWeights dFeat dModel)
    (feat : Fin nNodes → Fin dFeat → ℝ) : Fin nNodes → Fin dModel → ℝ :=
  fun i ↦ W.liftProj.eval (W.liftNorm.eval eps (feat i))

/-- Bundled per-type raw feature dimensions and initial encoder/lift weights across all 7 node
types of `GridSFM`. -/
structure GridSFMEncoderParams (T dPos dMlpHid dModel : ℕ) where
  /-- Raw feature width for `bus` nodes. -/
  dBusFeat : ℕ
  /-- Raw feature width for `gen` nodes. -/
  dGenFeat : ℕ
  /-- Raw feature width for `load` nodes. -/
  dLoadFeat : ℕ
  /-- Raw feature width for `shunt` nodes. -/
  dShuntFeat : ℕ
  /-- Raw feature width for `acLine` nodes. -/
  dAcFeat : ℕ
  /-- Raw feature width for `transformer` nodes. -/
  dTrFeat : ℕ
  /-- Raw feature width for `cycle` nodes. -/
  dCycFeat : ℕ
  /-- Diffusion positional encoder and lifting weights for `bus` nodes. -/
  busInit : EncodedTypeInitWeights dBusFeat dPos T dMlpHid dModel
  /-- Diffusion positional encoder and lifting weights for `acLine` nodes. -/
  acInit : EncodedTypeInitWeights dAcFeat dPos T dMlpHid dModel
  /-- Diffusion positional encoder and lifting weights for `transformer` nodes. -/
  trInit : EncodedTypeInitWeights dTrFeat dPos T dMlpHid dModel
  /-- Diffusion positional encoder and lifting weights for `cycle` nodes. -/
  cycInit : EncodedTypeInitWeights dCycFeat dPos T dMlpHid dModel
  /-- Feature-lifting weights for `gen` device nodes. -/
  genInit : UnencodedTypeInitWeights dGenFeat dModel
  /-- Feature-lifting weights for `load` device nodes. -/
  loadInit : UnencodedTypeInitWeights dLoadFeat dModel
  /-- Feature-lifting weights for `shunt` device nodes. -/
  shuntInit : UnencodedTypeInitWeights dShuntFeat dModel

/-- Raw per-node feature map associated with each heterogeneous node type of `G`. -/
structure RawNodeFeatures (G : HeteroPowerGraph) {T dPos dMlpHid dModel : ℕ}
    (P : GridSFMEncoderParams T dPos dMlpHid dModel) where
  /-- Per-bus raw feature vectors. -/
  featBus : Fin G.numBuses → Fin P.dBusFeat → ℝ
  /-- Per-generator raw feature vectors. -/
  featGen : Fin G.nGen → Fin P.dGenFeat → ℝ
  /-- Per-load raw feature vectors. -/
  featLoad : Fin G.nLoad → Fin P.dLoadFeat → ℝ
  /-- Per-shunt raw feature vectors. -/
  featShunt : Fin G.nShunt → Fin P.dShuntFeat → ℝ
  /-- Per-AC-line raw feature vectors. -/
  featAc : Fin G.nAc → Fin P.dAcFeat → ℝ
  /-- Per-transformer raw feature vectors. -/
  featTr : Fin G.nTr → Fin P.dTrFeat → ℝ
  /-- Per-cycle raw feature vectors. -/
  featCyc : Fin G.nCyc → Fin P.dCycFeat → ℝ

/-- Initial hidden embeddings `z^(0) : G.AnyNodeIdx → Fin dModel → ℝ` obtained by positional
diffusion (`eq:pe-init`–`eq:pe-readout`) and per-type affine lifting (`eq:lift`) across all 7
node types of `G`. -/
noncomputable def encodeGridFeatures (G : HeteroPowerGraph) {T dPos dMlpHid dModel : ℕ} (eps : ℝ)
    (P : GridSFMEncoderParams T dPos dMlpHid dModel) (raw : RawNodeFeatures G P) :
    G.AnyNodeIdx → Fin dModel → ℝ
  | ⟨.bus, i⟩ => liftEncodedFeatures eps P.busInit (G.encodedLaplacian .bus) raw.featBus i
  | ⟨.gen, g⟩ => liftUnencodedFeatures eps P.genInit raw.featGen g
  | ⟨.load, l⟩ => liftUnencodedFeatures eps P.loadInit raw.featLoad l
  | ⟨.shunt, s⟩ => liftUnencodedFeatures eps P.shuntInit raw.featShunt s
  | ⟨.acLine, e⟩ => liftEncodedFeatures eps P.acInit (G.encodedLaplacian .acLine) raw.featAc e
  | ⟨.transformer, e⟩ =>
      liftEncodedFeatures eps P.trInit (G.encodedLaplacian .transformer) raw.featTr e
  | ⟨.cycle, c⟩ => liftEncodedFeatures eps P.cycInit (G.encodedLaplacian .cycle) raw.featCyc c

end DiffusionPosEncoder

/-! ### 4. Pre-Normalized `GridBlock` Layers and 8-Layer Backbone Stack -/

section GridBlockStack

/-- Parameters of a single pre-normalized heterogeneous `GridBlock` layer (`eq:gridblock-appendix`)
with common hidden dimension `dModel`, `H` attention heads (with `dHeadK + 1` query/key width and
`dHeadV` value width), FFN hidden width `dFF`, and per-node-type weights:
1. three distinct per-type layer normalizations (`normAttn`, `normMp`, `normFfn`);
2. per-type multi-head linear self-attention weights `attn`;
3. ordered-pair `(τ, σ)` signed message-passing weights `(mpW, mpSelfW, mpBias)`;
4. per-type positionwise two-layer GELU feed-forward sublayers `ffn`. -/
structure GridBlock (H dHeadK dHeadV dModel dFF : ℕ) where
  /-- First per-type pre-normalization `LayerNorm` preceding `Attn`. -/
  normAttn : GridNodeType → LayerNormAffine dModel
  /-- Second per-type pre-normalization `LayerNorm` preceding `MP`. -/
  normMp : GridNodeType → LayerNormAffine dModel
  /-- Third per-type pre-normalization `LayerNorm` preceding `FFN`. -/
  normFfn : GridNodeType → LayerNormAffine dModel
  /-- Per-type multi-head normalized linear self-attention projections. -/
  attn : GridNodeType → LinearSelfAttnWeights H dHeadK dHeadV dModel dModel
  /-- Ordered-pair `(τ_nbr, σ_dst)` neighbor transformation matrix `W_{τ,σ}`. -/
  mpW : GridNodeType → GridNodeType → Matrix (Fin dModel) (Fin dModel) ℝ
  /-- Ordered-pair `(τ_nbr, σ_dst)` self transformation matrix `W'_{τ,σ}`. -/
  mpSelfW : GridNodeType → GridNodeType → Matrix (Fin dModel) (Fin dModel) ℝ
  /-- Ordered-pair `(τ_nbr, σ_dst)` bias vector `b_{τ,σ}`. -/
  mpBias : GridNodeType → GridNodeType → Fin dModel → ℝ
  /-- Per-type position-wise two-layer GELU feed-forward sublayer. -/
  ffn : GridNodeType → FeedForwardSublayer dModel dFF

namespace GridBlock

section Forward
variable {H dHeadK dHeadV dModel dFF : ℕ}

/-- Apply per-type `LayerNormAffine` across all nodes of `G`. -/
noncomputable def applyPerTypeLayerNorm (G : HeteroPowerGraph) (eps : ℝ)
    (norms : GridNodeType → LayerNormAffine dModel)
    (z : G.AnyNodeIdx → Fin dModel → ℝ) (u : G.AnyNodeIdx) : Fin dModel → ℝ :=
  (norms u.1).eval eps (z u)

/-- Same-type attention sublayer `Attn_u(z̃)` on `G`: node `u` attends exclusively to nodes in
`V_{σ(u)}`. -/
noncomputable def attnSublayer (G : HeteroPowerGraph)
    (B : GridBlock H dHeadK dHeadV dModel dFF)
    (zNorm : G.AnyNodeIdx → Fin dModel → ℝ) (u : G.AnyNodeIdx) : Fin dModel → ℝ :=
  typeGroupedLinearSelfAttention G.nodeType B.attn zNorm u

/-- Heterogeneous signed message-passing sublayer `MP_u(z̃)` (`eq:mp-update-appendix`) aggregating
neighbors of `u` across each of the 7 candidate node types `τ : GridNodeType` (returning `0` on
empty type-neighborhoods `N(u) ∩ V_τ = ∅`). -/
noncomputable def mpSublayer (G : HeteroPowerGraph)
    (B : GridBlock H dHeadK dHeadV dModel dFF)
    (zNorm : G.AnyNodeIdx → Fin dModel → ℝ) (u : G.AnyNodeIdx) : Fin dModel → ℝ :=
  let nbrIdx := fun τ : GridNodeType ↦
    (G.neighborsOfType u τ).image fun j ↦ (⟨τ, j⟩ : G.AnyNodeIdx)
  let equivIdx : GridNodeType ≃ Fin 7 :=
    { toFun := fun
        | .bus => 0
        | .gen => 1
        | .load => 2
        | .shunt => 3
        | .acLine => 4
        | .transformer => 5
        | .cycle => 6
      invFun := fun i ↦
        match i.val with
        | 0 => .bus
        | 1 => .gen
        | 2 => .load
        | 3 => .shunt
        | 4 => .acLine
        | 5 => .transformer
        | _ => .cycle
      left_inv := fun τ ↦ by cases τ <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  signedMessagePassing (T := 7)
    (fun k ↦ nbrIdx (equivIdx.symm k))
    (fun _ v ↦ G.edgeSign u v)
    (fun k ↦ B.mpW (equivIdx.symm k) u.1)
    (fun k ↦ B.mpSelfW (equivIdx.symm k) u.1)
    (fun k ↦ B.mpBias (equivIdx.symm k) u.1)
    zNorm (zNorm u)

/-- Full pre-normalized residual `GridBlock` transition `z ↦ z^ffn` (`eq:gridblock-appendix`):
1. `z^attn_u = z_u + Attn_u(LayerNorm_1(z))`
2. `z^mp_u   = z^attn_u + MP_u(LayerNorm_2(z^attn))`
3. `z^ffn_u  = z^mp_u + FFN_u(LayerNorm_3(z^mp_u))` (with `GELU` activation). -/
noncomputable def forward (G : HeteroPowerGraph) (eps : ℝ)
    (B : GridBlock H dHeadK dHeadV dModel dFF)
    (z : G.AnyNodeIdx → Fin dModel → ℝ) : G.AnyNodeIdx → Fin dModel → ℝ :=
  let zNorm1 := applyPerTypeLayerNorm G eps B.normAttn z
  let zAttn : G.AnyNodeIdx → Fin dModel → ℝ := fun u ↦ z u + B.attnSublayer G zNorm1 u
  let zNorm2 := applyPerTypeLayerNorm G eps B.normMp zAttn
  let zMp : G.AnyNodeIdx → Fin dModel → ℝ := fun u ↦ zAttn u + B.mpSublayer G zNorm2 u
  let zNorm3 := applyPerTypeLayerNorm G eps B.normFfn zMp
  fun u ↦ zMp u + (B.ffn u.1).eval gelu (zNorm3 u)

theorem forward_def (G : HeteroPowerGraph) (eps : ℝ)
    (B : GridBlock H dHeadK dHeadV dModel dFF)
    (z : G.AnyNodeIdx → Fin dModel → ℝ) :
    B.forward G eps z =
      let zNorm1 := applyPerTypeLayerNorm G eps B.normAttn z
      let zAttn : G.AnyNodeIdx → Fin dModel → ℝ := fun u ↦ z u + B.attnSublayer G zNorm1 u
      let zNorm2 := applyPerTypeLayerNorm G eps B.normMp zAttn
      let zMp : G.AnyNodeIdx → Fin dModel → ℝ := fun u ↦ zAttn u + B.mpSublayer G zNorm2 u
      let zNorm3 := applyPerTypeLayerNorm G eps B.normFfn zMp
      fun u ↦ zMp u + (B.ffn u.1).eval gelu (zNorm3 u) := by rfl

/-- Evaluate a sequential stack of `GridBlock` layers on `z₀`. -/
noncomputable def forwardStack (G : HeteroPowerGraph) (eps : ℝ) :
    List (GridBlock H dHeadK dHeadV dModel dFF) →
      (G.AnyNodeIdx → Fin dModel → ℝ) → (G.AnyNodeIdx → Fin dModel → ℝ)
  | [], z => z
  | B :: rest, z => forwardStack G eps rest (B.forward G eps z)

@[simp]
theorem forwardStack_nil (G : HeteroPowerGraph) (eps : ℝ)
    (z : G.AnyNodeIdx → Fin dModel → ℝ) :
    forwardStack (H := H) (dHeadK := dHeadK) (dHeadV := dHeadV) (dFF := dFF) G eps [] z = z := by
  rfl

@[simp]
theorem forwardStack_cons (G : HeteroPowerGraph) (eps : ℝ)
    (B : GridBlock H dHeadK dHeadV dModel dFF)
    (rest : List (GridBlock H dHeadK dHeadV dModel dFF))
    (z : G.AnyNodeIdx → Fin dModel → ℝ) :
    forwardStack G eps (B :: rest) z = forwardStack G eps rest (B.forward G eps z) := by
  rfl

/-- Fixed-depth `nLayers`-block `GridSFM` backbone stack (`nLayers = 8`, `H = 4` in the paper). -/
noncomputable def forwardFinStack {nLayers : ℕ} (G : HeteroPowerGraph) (eps : ℝ)
    (blocks : Fin nLayers → GridBlock H dHeadK dHeadV dModel dFF)
    (z : G.AnyNodeIdx → Fin dModel → ℝ) : G.AnyNodeIdx → Fin dModel → ℝ :=
  forwardStack G eps (List.ofFn blocks) z

end Forward

end GridBlock

end GridBlockStack

end Papers.arxiv_2609_30173
