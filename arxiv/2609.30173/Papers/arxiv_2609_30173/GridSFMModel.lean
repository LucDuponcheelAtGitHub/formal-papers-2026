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

public import Papers.arxiv_2609_30173.GridSFMBackbone

/-!
# GridSFM Output Fusion, Per-Quantity Control Heads, and End-to-End Model

Output fusion, instance-level descriptor `χ ∈ ℝ⁷`, two-layer GELU pre-heads, operational box
clamping, and complete end-to-end `GridSFM` forward pass for `arXiv:2609.30173v2`:

1. **Multi-hop output fusion (`eq:fusion-agg`–`eq:fusion-d`)**:
   - `busAdjacentAgg` (`a_i^τ` for `τ ∈ {acLine, transformer, gen, load, shunt}`)
   - `busCycleAgg` (`a_i^{cycle}` two-hop signed branch-to-cycle mean)
   - `busReadout` (`z_i^{bus}` via `LayerNorm_bus`), `genReadout` (`z_i^{gen}` via
     `LayerNorm_gen`), coordinatewise `poolReadout` (`z^{pool}` concatenating mean/max over buses
     and all positional-encoded types `Σ_p`), and `globalSummary` (`z^{glob}` via
     `LayerNorm_glob`).
2. **Grid descriptor `χ ∈ ℝ⁷` and bus generator setpoint mean `v_i^{set}`**:
   scale- and loading-summary vector `ACOPFGrid.gridDescriptor` (bus count, generator count,
   normalized active/reactive loads, mean voltage band, mean branch rating, and mean branch
   admittance magnitude, with explicit `/ 0` guards) and multi-generator mean setpoint
   `ACOPFGrid.meanGenSetpoint` (`0` when no generators attach to bus `i`).
3. **GELU pre-heads and box-clamped control output (`eq:heads-a`–`eq:heads-f`)**:
   `genPreHead` (`p̌_g^g`), `voltagePreHead` (`v̌_i`), operational box-clamped controls
   `(p̂^g, v̂_{N_v})`, end-to-end `GridSFMParams.forward` (encoding → 8 `GridBlock` layers →
   fusion → heads), and proof that every `GridSFM` prediction satisfies the generator and
   controlled-bus box bounds.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- Section III-C & `\label{sec:output-appendix}` (`main.tex:948-950, 2319-2403`):
  `busAdjacentAgg`, `busCycleAgg`, `busReadout`, `genReadout`, `poolReadout`, `globalSummary`,
  `ACOPFGrid.gridDescriptor`, `meanGenSetpointOfGenMap`, `ACOPFGrid.meanGenSetpoint`,
  `GeluControlHead`, `GridSFMParams`, `GridSFMParams.forward`, `GridSFMParams.forward_mem_bounds`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open NeuralNetwork
open scoped BigOperators Matrix

/-! ### 1. Coordinate-Wise Mean / Max Pooling and Two-Hop Fusion (`eq:fusion-agg`–`eq:fusion`) -/

section Fusion

/-- Coordinate-wise mean `(1 / |S|) ∑_{k ∈ S} z_k` returning `0` when `S` is empty. -/
noncomputable def coordMeanPool {ι : Type*} {d : ℕ} (s : Finset ι)
    (z : ι → Fin d → ℝ) (c : Fin d) : ℝ :=
  if s.Nonempty then (∑ k ∈ s, z k c) / (s.card : ℝ) else 0

@[simp]
theorem coordMeanPool_empty {ι : Type*} {d : ℕ} (z : ι → Fin d → ℝ) (c : Fin d) :
    coordMeanPool (∅ : Finset ι) z c = 0 := by simp [coordMeanPool]

/-- Coordinate-wise maximum `sup_{k ∈ S} z_k` returning `0` when `S` is empty. -/
noncomputable def coordMaxPool {ι : Type*} {d : ℕ} (s : Finset ι)
    (z : ι → Fin d → ℝ) (c : Fin d) : ℝ :=
  if hs : s.Nonempty then s.sup' hs (fun k ↦ z k c) else 0

@[simp]
theorem coordMaxPool_empty {ι : Type*} {d : ℕ} (z : ι → Fin d → ℝ) (c : Fin d) :
    coordMaxPool (∅ : Finset ι) z c = 0 := by simp [coordMaxPool]

/-- Embed `BusNeighborType` into `GridNodeType`. -/
@[expose] def BusNeighborType.toGridNodeType : BusNeighborType → GridNodeType
  | .acLine => .acLine
  | .transformer => .transformer
  | .gen => .gen
  | .load => .load
  | .shunt => .shunt

/-- Embed `BusNeighborType` into `FusionSourceType`. -/
@[expose] def BusNeighborType.toFusionSourceType : BusNeighborType → FusionSourceType
  | .acLine => .acLine
  | .transformer => .transformer
  | .gen => .gen
  | .load => .load
  | .shunt => .shunt

/-- Direct adjacent-type signed neighborhood mean `a_i^τ` at bus `i` (`eq:fusion-agg`), returning
`0` when `N(i) ∩ V_τ = ∅`. -/
noncomputable def busAdjacentAgg (G : HeteroPowerGraph) {d : ℕ}
    (z : G.AnyNodeIdx → Fin d → ℝ) (i : Fin G.numBuses) (τ : BusNeighborType) (c : Fin d) : ℝ :=
  let nbrs := G.neighborsOfType ⟨.bus, i⟩ τ.toGridNodeType
  if nbrs.Nonempty then
    (nbrs.card : ℝ)⁻¹ *
      ∑ j ∈ nbrs, G.edgeSign ⟨.bus, i⟩ ⟨τ.toGridNodeType, j⟩ * z ⟨τ.toGridNodeType, j⟩ c
  else 0

/-- Two-hop bus-to-branch-to-cycle signed mean aggregation `a_i^{cycle}` (`eq:fusion-cycle`),
summing over AC lines and transformers incident to bus `i` (vanishing when empty). -/
noncomputable def busCycleAgg (G : HeteroPowerGraph) {d : ℕ}
    (z : G.AnyNodeIdx → Fin d → ℝ) (i : Fin G.numBuses) (c : Fin d) : ℝ :=
  let branchMean : GridNodeType → ℝ := fun τ ↦
    let branches := G.neighborsOfType ⟨.bus, i⟩ τ
    if branches.Nonempty then
      (branches.card : ℝ)⁻¹ * ∑ j ∈ branches,
        let s_ij := G.edgeSign ⟨.bus, i⟩ ⟨τ, j⟩
        let cycs := G.neighborsOfType ⟨τ, j⟩ .cycle
        let cycMean :=
          if cycs.Nonempty then
            (cycs.card : ℝ)⁻¹ *
              ∑ j' ∈ cycs, G.edgeSign ⟨τ, j⟩ ⟨.cycle, j'⟩ * z ⟨.cycle, j'⟩ c
          else 0
        s_ij * cycMean
    else 0
  branchMean .acLine + branchMean .transformer

/-- Complete six-source aggregation `a_i^τ` for `τ : FusionSourceType` combining `busAdjacentAgg`
and two-hop `busCycleAgg`. -/
noncomputable def busFusionSource (G : HeteroPowerGraph) {d : ℕ}
    (z : G.AnyNodeIdx → Fin d → ℝ) (i : Fin G.numBuses) :
    FusionSourceType → Fin d → ℝ
  | .acLine => busAdjacentAgg G z i .acLine
  | .transformer => busAdjacentAgg G z i .transformer
  | .gen => busAdjacentAgg G z i .gen
  | .load => busAdjacentAgg G z i .load
  | .shunt => busAdjacentAgg G z i .shunt
  | .cycle => busCycleAgg G z i

/-- Parameters of the GridSFM fusion readout stage (`eq:fusion-a`–`eq:fusion-d`) mapping node
representations of width `dModel` into bus readouts, generator readouts, and global summary.
Note: `z^{pool}` concatenates 10 pooled `dModel`-dimensional summaries (`mean/max` over buses
`z^{bus}`, plus `mean/max` over each of the 4 positional-encoded types in `Σ_p`), giving width
`10 * dModel`. -/
structure GridFusionParams (dModel : ℕ) where
  /-- Per-source fusion matrices `W_{bus,τ}^{fuse}` across `τ ∈ FusionSourceType`. -/
  W_bus : FusionSourceType → Matrix (Fin dModel) (Fin dModel) ℝ
  /-- Bus residual fusion matrix `W'_{bus}`. -/
  W_bus_self : Matrix (Fin dModel) (Fin dModel) ℝ
  /-- Bus readout layer normalization `LayerNorm_{bus}`. -/
  normBus : LayerNormAffine dModel
  /-- Generator fusion matrix `W_{gen}^{fuse}` from host bus readout `z_j^{bus}`. -/
  W_gen : Matrix (Fin dModel) (Fin dModel) ℝ
  /-- Generator residual fusion matrix `W'_{gen}`. -/
  W_gen_self : Matrix (Fin dModel) (Fin dModel) ℝ
  /-- Generator readout layer normalization `LayerNorm_{gen}`. -/
  normGen : LayerNormAffine dModel
  /-- Global pooling projection matrix `W_{glob}^{fuse}` from `10 * dModel` pooled features. -/
  W_glob : Matrix (Fin dModel) (Fin (10 * dModel)) ℝ
  /-- Global summary layer normalization `LayerNorm_{glob}`. -/
  normGlob : LayerNormAffine dModel

/-- Bus fusion readout `z_i^{bus} = LayerNorm_{bus}(∑_τ W_{bus,τ} a_i^τ + W'_{bus} z_i)`
(`eq:fusion-a`). -/
noncomputable def busReadout (G : HeteroPowerGraph) {dModel : ℕ} (eps : ℝ)
    (P : GridFusionParams dModel) (z : G.AnyNodeIdx → Fin dModel → ℝ)
    (i : Fin G.numBuses) : Fin dModel → ℝ :=
  P.normBus.eval eps
    ((∑ τ : FusionSourceType, P.W_bus τ *ᵥ busFusionSource G z i τ) +
      P.W_bus_self *ᵥ z ⟨.bus, i⟩)

/-- Generator fusion readout `z_g^{gen} = LayerNorm_{gen}(W_{gen} z_{j(g)}^{bus} + W'_{gen} z_g)`
where `j(g) = G.genBus g` is the unique host bus of generator `g` (`eq:fusion-b`). -/
noncomputable def genReadout (G : HeteroPowerGraph) {dModel : ℕ} (eps : ℝ)
    (P : GridFusionParams dModel) (z : G.AnyNodeIdx → Fin dModel → ℝ)
    (zBus : Fin G.numBuses → Fin dModel → ℝ) (g : Fin G.nGen) : Fin dModel → ℝ :=
  P.normGen.eval eps (P.W_gen *ᵥ zBus (G.genBus g) + P.W_gen_self *ᵥ z ⟨.gen, g⟩)

/-- Ten-block pooled vector `z^{pool} ∈ ℝ^{10 * dModel}` (`eq:fusion-d`) concatenating
`(mean z^{bus}, max z^{bus})` and `{ (mean_{V_τ} z, max_{V_τ} z) }_{τ ∈ Σ_p}`. -/
noncomputable def poolReadout (G : HeteroPowerGraph) {dModel : ℕ}
    (z : G.AnyNodeIdx → Fin dModel → ℝ)
    (zBus : Fin G.numBuses → Fin dModel → ℝ) : Fin (10 * dModel) → ℝ :=
  let blocks : Fin 10 → Fin dModel → ℝ := fun
    | 0 => coordMeanPool (Finset.univ : Finset (Fin G.numBuses)) zBus
    | 1 => coordMaxPool (Finset.univ : Finset (Fin G.numBuses)) zBus
    | 2 => coordMeanPool (Finset.univ : Finset (G.NodeIdx .bus)) (fun k ↦ z ⟨.bus, k⟩)
    | 3 => coordMaxPool (Finset.univ : Finset (G.NodeIdx .bus)) (fun k ↦ z ⟨.bus, k⟩)
    | 4 => coordMeanPool (Finset.univ : Finset (G.NodeIdx .acLine)) (fun k ↦ z ⟨.acLine, k⟩)
    | 5 => coordMaxPool (Finset.univ : Finset (G.NodeIdx .acLine)) (fun k ↦ z ⟨.acLine, k⟩)
    | 6 =>
        coordMeanPool (Finset.univ : Finset (G.NodeIdx .transformer)) (fun k ↦ z ⟨.transformer, k⟩)
    | 7 =>
        coordMaxPool (Finset.univ : Finset (G.NodeIdx .transformer)) (fun k ↦ z ⟨.transformer, k⟩)
    | 8 => coordMeanPool (Finset.univ : Finset (G.NodeIdx .cycle)) (fun k ↦ z ⟨.cycle, k⟩)
    | 9 => coordMaxPool (Finset.univ : Finset (G.NodeIdx .cycle)) (fun k ↦ z ⟨.cycle, k⟩)
  fun k ↦
    let p := finProdFinEquiv.symm k
    blocks p.1 p.2

/-- Global summary vector `z^{glob} = LayerNorm_{glob}(W_{glob}^{fuse} z^{pool})`
(`eq:fusion-c`). -/
noncomputable def globalSummary (G : HeteroPowerGraph) {dModel : ℕ} (eps : ℝ)
    (P : GridFusionParams dModel) (z : G.AnyNodeIdx → Fin dModel → ℝ)
    (zBus : Fin G.numBuses → Fin dModel → ℝ) : Fin dModel → ℝ :=
  P.normGlob.eval eps (P.W_glob *ᵥ poolReadout G z zBus)

end Fusion

/-! ### 2. Per-Instance Grid Descriptor `χ ∈ ℝ⁷` and Multi-Generator Setpoint Mean -/

/-- Mean voltage setpoint `v_i^{set}` of generators attached to bus `i` under any (possibly
many-to-one) generator-to-bus map `genBusMap` and per-generator voltage setpoints `genSetpoints`
(`0` when no generator attaches to bus `i`; Appendix B.3). -/
noncomputable def meanGenSetpointOfGenMap {nBuses nGen : ℕ} (genBusMap : Fin nGen → Fin nBuses)
    (genSetpoints : Fin nGen → ℝ) (i : Fin nBuses) : ℝ :=
  let busGens := Finset.univ.filter fun g : Fin nGen ↦ genBusMap g = i
  if busGens.Nonempty then (∑ g ∈ busGens, genSetpoints g) / (busGens.card : ℝ) else 0

@[simp]
theorem meanGenSetpointOfGenMap_of_empty {nBuses nGen : ℕ} (genBusMap : Fin nGen → Fin nBuses)
    (genSetpoints : Fin nGen → ℝ) {i : Fin nBuses} (hnone : ∀ g : Fin nGen, genBusMap g ≠ i) :
    meanGenSetpointOfGenMap genBusMap genSetpoints i = 0 := by
  have hempty : (Finset.univ.filter fun g : Fin nGen ↦ genBusMap g = i) = ∅ := by
    ext g
    simp [hnone g]
  simp [meanGenSetpointOfGenMap, hempty]

namespace ACOPFGrid

section DescriptorAndSetpoints
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Seven-component per-instance scale and loading descriptor `χ ∈ ℝ⁷` (Appendix B.3):
`(busCount, genCount, activeLoadFraction, reactiveLoadFraction, meanVoltageBand,
  meanBranchRating, meanBranchAdmittanceMag)` with explicit `= 0` guards when total generation
capability or branch count vanishes. -/
noncomputable def gridDescriptor : Fin 7 → ℝ :=
  let totalCap := ∑ g : Fin n_g, (grid.pGenMax g - grid.pGenMin g)
  let totalPD := ∑ i : Fin (n_b + 1), grid.pDemand i
  let totalQD := ∑ i : Fin (n_b + 1), grid.qDemand i
  let meanVBand := (∑ i : Fin (n_b + 1), (grid.vMax i - grid.vMin i)) / ((n_b + 1 : ℕ) : ℝ)
  let meanS := if n_ℓ = 0 then 0 else (∑ ℓ : Fin n_ℓ, grid.sMax ℓ) / (n_ℓ : ℝ)
  let meanY := if n_ℓ = 0 then 0 else (∑ ℓ : Fin n_ℓ, grid.branchAdmittanceMag ℓ) / (n_ℓ : ℝ)
  fun
    | 0 => ((n_b + 1 : ℕ) : ℝ)
    | 1 => (n_g : ℝ)
    | 2 => if totalCap = 0 then 0 else totalPD / totalCap
    | 3 => if totalCap = 0 then 0 else totalQD / totalCap
    | 4 => meanVBand
    | 5 => meanS
    | 6 => meanY

/-- Mean generator voltage setpoint `v_i^{set}` at bus `i` of `grid` (`0` when no generator
attaches to bus `i`; Appendix B.3). -/
noncomputable def meanGenSetpoint (genSetpoints : Fin n_g → ℝ) (i : Fin (n_b + 1)) : ℝ :=
  meanGenSetpointOfGenMap grid.genBus genSetpoints i

/-- When bus `i` hosts generator `g` under `grid.genBus`, `grid.meanGenSetpoint` equals
`genSetpoints g`. -/
@[simp]
theorem meanGenSetpoint_genBus (genSetpoints : Fin n_g → ℝ) (g : Fin n_g) :
    grid.meanGenSetpoint genSetpoints (grid.genBus g) = genSetpoints g := by
  have hs : (Finset.univ.filter fun g' : Fin n_g ↦ grid.genBus g' = grid.genBus g) = {g} := by
    ext g'
    simp [grid.genBus.injective.eq_iff]
  dsimp only [meanGenSetpoint, meanGenSetpointOfGenMap]
  rw [hs]
  simp

@[simp]
theorem meanGenSetpoint_of_not_mem (genSetpoints : Fin n_g → ℝ) {i : Fin (n_b + 1)}
    (hi : ∀ g : Fin n_g, grid.genBus g ≠ i) :
    grid.meanGenSetpoint genSetpoints i = 0 :=
  meanGenSetpointOfGenMap_of_empty grid.genBus genSetpoints hi

end DescriptorAndSetpoints

end ACOPFGrid

/-! ### 3. Two-Layer GELU Output Heads and End-to-End `GridSFM` Model (`eq:heads`) -/

section OutputHeadsAndModel

/-- Two-layer GELU pre-head `(w_2)ᵀ GELU(W_1 η + b_1) + b_2` (`eq:heads-c`/`d`). -/
structure GeluControlHead (dIn dHid : ℕ) where
  /-- First-layer affine map `W_1 η + b_1` from `dIn` to `dHid`. -/
  fc1 : AffineLayer dIn dHid
  /-- Second-layer output weight vector `w_2 ∈ ℝ^{dHid}`. -/
  w2 : Fin dHid → ℝ
  /-- Second-layer scalar bias `b_2 ∈ ℝ`. -/
  b2 : ℝ

/-- Evaluate `GeluControlHead` at concatenated input vector `η : Fin dIn → ℝ`. -/
noncomputable def GeluControlHead.eval {dIn dHid : ℕ} (H : GeluControlHead dIn dHid)
    (η : Fin dIn → ℝ) : ℝ :=
  (∑ k : Fin dHid, H.w2 k * gelu (H.fc1.eval η k)) + H.b2

theorem GeluControlHead.eval_def {dIn dHid : ℕ} (H : GeluControlHead dIn dHid)
    (η : Fin dIn → ℝ) :
    H.eval η = (∑ k : Fin dHid, H.w2 k * gelu (H.fc1.eval η k)) + H.b2 := by rfl

/-- Bundle of complete `GridSFM` model parameters for diffusion horizon `T`, positional width
`dPos`, positional readout hidden width `dMlpHid`, hidden width `dModel`, `nLayers` residual
`GridBlock` layers (`8` by default), `H` attention heads (`4`), FFN width `dFF`, and output-head
hidden widths `dHeadP, dHeadVolt`. -/
structure GridSFMParams
    (T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ) where
  /-- Layer-normalization variance stabilizer `eps > 0`. -/
  normEps : ℝ
  /-- Diffusion positional encoder and per-type feature lifting parameters. -/
  encoder : GridSFMEncoderParams T dPos dMlpHid dModel
  /-- Stack of `nLayers` pre-normalized `GridBlock` layers (`nLayers = 8` in GridSFM). -/
  blocks : Fin nLayers → GridBlock H dHeadK dHeadV dModel dFF
  /-- Multi-hop bus/generator/global fusion parameters. -/
  fusion : GridFusionParams dModel
  /-- Active-generation two-layer GELU pre-head over `[z^{gen}_g; z^{glob}; χ]`. -/
  genHead : GeluControlHead (dModel + dModel + 7) dHeadP
  /-- Controlled-bus voltage two-layer GELU pre-head over `[z^{bus}_i; z^{glob}; χ; v^{set}_i]`. -/
  voltHead : GeluControlHead (dModel + dModel + 7 + 1) dHeadVolt

/-- Predicted active generation `p̂^g` and voltage-controlled bus magnitudes `v̂_{N_v}` produced by
end-to-end evaluation of `GridSFM`. -/
structure GridSFMOutput {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ) where
  /-- Clamped active-power setpoints `p̂^g : Fin n_g → ℝ`. -/
  pHatGen : Fin n_g → ℝ
  /-- Clamped voltage magnitudes `v̂_{N_v}` on controlled buses `grid.controlledBuses`. -/
  vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ

namespace GridSFMParams

/-- Concatenate `[z^{gen}_g; z^{glob}; χ] : Fin (dModel + dModel + 7) → ℝ` (`eq:heads-e`). -/
def concatGenInput {dModel : ℕ} (zGen zGlob : Fin dModel → ℝ) (chi : Fin 7 → ℝ) :
    Fin (dModel + dModel + 7) → ℝ :=
  Fin.addCases (Fin.addCases zGen zGlob) chi

/-- Concatenate `[z^{bus}_i; z^{glob}; χ; v^{set}_i] : Fin (dModel + dModel + 7 + 1) → ℝ`
(`eq:heads-f`). -/
def concatVoltInput {dModel : ℕ} (zBus zGlob : Fin dModel → ℝ) (chi : Fin 7 → ℝ)
    (vSet : ℝ) : Fin (dModel + dModel + 7 + 1) → ℝ :=
  Fin.addCases (concatGenInput zBus zGlob chi) (fun _ ↦ vSet)

/-- End-to-end `GridSFM` forward pass on `grid : ACOPFGrid n_b n_g n_ℓ` given raw graph features
`raw`, cycle incidence `(nCyc, acCycleSign)`, and generator voltage setpoints `genSetpoints`:
1. encode nodes (`eq:pe-init`, `eq:diffusion-pe`, `eq:pe-readout`, `eq:lift`);
2. propagate through `blocks` (`eq:gridblock-appendix`);
3. apply multi-hop fusion (`eq:fusion-agg`–`eq:fusion-d`);
4. evaluate two-layer GELU pre-heads (`eq:heads-c`–`eq:heads-f`) and clamp (`eq:heads-a`,
   `eq:heads-b`) onto physical generator and voltage limits. -/
noncomputable def forward
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ := 0) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ := 0)
    (raw : RawNodeFeatures (grid.toHeteroPowerGraph nCyc acCycleSign) M.encoder)
    (genSetpoints : Fin n_g → ℝ) : GridSFMOutput grid :=
  let G := grid.toHeteroPowerGraph nCyc acCycleSign
  let z₀ := encodeGridFeatures G M.normEps M.encoder raw
  let zFinal := GridBlock.forwardFinStack G M.normEps M.blocks z₀
  let zBus := fun i : Fin G.numBuses ↦ busReadout G M.normEps M.fusion zFinal i
  let zGlob := globalSummary G M.normEps M.fusion zFinal zBus
  let chi := grid.gridDescriptor
  { pHatGen := fun g ↦
      let zGen := genReadout G M.normEps M.fusion zFinal zBus g
      let pCheck := M.genHead.eval (concatGenInput zGen zGlob chi)
      grid.activeGenHead g pCheck
    vHatCtrl := fun i ↦
      let vSet := grid.meanGenSetpoint genSetpoints i.1
      let vCheck := M.voltHead.eval (concatVoltInput (zBus i.1) zGlob chi vSet)
      grid.voltageHead i.1 vCheck }

theorem forward_pHatGen
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ)
    (raw : RawNodeFeatures (grid.toHeteroPowerGraph nCyc acCycleSign) M.encoder)
    (genSetpoints : Fin n_g → ℝ) (g : Fin n_g) :
    let G := grid.toHeteroPowerGraph nCyc acCycleSign
    let z₀ := encodeGridFeatures G M.normEps M.encoder raw
    let zFinal := GridBlock.forwardFinStack G M.normEps M.blocks z₀
    let zBus := fun i : Fin G.numBuses ↦ busReadout G M.normEps M.fusion zFinal i
    let zGlob := globalSummary G M.normEps M.fusion zFinal zBus
    let zGen := genReadout G M.normEps M.fusion zFinal zBus g
    (M.forward grid nCyc acCycleSign raw genSetpoints).pHatGen g =
      grid.activeGenHead g (M.genHead.eval (concatGenInput zGen zGlob grid.gridDescriptor)) := by
  rfl

theorem forward_vHatCtrl
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ)
    (raw : RawNodeFeatures (grid.toHeteroPowerGraph nCyc acCycleSign) M.encoder)
    (genSetpoints : Fin n_g → ℝ)
    (i : {j : Fin (n_b + 1) // j ∈ grid.controlledBuses}) :
    let G := grid.toHeteroPowerGraph nCyc acCycleSign
    let z₀ := encodeGridFeatures G M.normEps M.encoder raw
    let zFinal := GridBlock.forwardFinStack G M.normEps M.blocks z₀
    let zBus := fun k : Fin G.numBuses ↦ busReadout G M.normEps M.fusion zFinal k
    let zGlob := globalSummary G M.normEps M.fusion zFinal zBus
    let vSet := grid.meanGenSetpoint genSetpoints i.1
    (M.forward grid nCyc acCycleSign raw genSetpoints).vHatCtrl i =
      grid.voltageHead i.1
        (M.voltHead.eval (concatVoltInput (zBus i.1) zGlob grid.gridDescriptor vSet)) := by
  rfl

/-- Every output produced by `GridSFMParams.forward` automatically satisfies all generator active
power and controlled-bus voltage magnitude limits. -/
theorem forward_mem_bounds
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (nCyc : ℕ := 0) (acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ := 0)
    (raw : RawNodeFeatures (grid.toHeteroPowerGraph nCyc acCycleSign) M.encoder)
    (genSetpoints : Fin n_g → ℝ) :
    let out := M.forward grid nCyc acCycleSign raw genSetpoints
    (∀ g : Fin n_g, grid.pGenMin g ≤ out.pHatGen g ∧ out.pHatGen g ≤ grid.pGenMax g) ∧
      (∀ i : {j : Fin (n_b + 1) // j ∈ grid.controlledBuses},
        grid.vMin i.1 ≤ out.vHatCtrl i ∧ out.vHatCtrl i ≤ grid.vMax i.1) := by
  refine ⟨fun g ↦ grid.activeGenHead_mem_bounds g _, fun i ↦ grid.voltageHead_mem_bounds i.1 _⟩

end GridSFMParams

end OutputHeadsAndModel

end Papers.arxiv_2609_30173
