module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2609_01624.GeneralHypergraph
public import Papers.arxiv_2609_01624.RichClub
public import Papers.arxiv_2609_01624.TOHypergraph

/-!
# Generalized Hyper-Rich Club Filtrations and Unnormalized Curves

Formalizes the generalized hyper-rich club filtrations and unnormalized curves on
`GeneralDirectedHypergraph`: mode-dispatched vertex-induced subhypergraphs (`induceByMode`),
mode-dispatched `k`-densities (`genKDensityByMode`), breadth-`k`, positional `d_i^k`, and
combined `I`-degree filtrations (`genKDegreeFiltration`, `genPosDegreeFiltration`,
`genIDegreeFiltration`), tiered/positional/combined subhypergraphs and unnormalized rich club
curves (`genTieredRichClubCurve`, `genPosTieredRichClubCurve`, `genCombinedRichClubCurve`),
singleton-`I` coincidence, and commutation with `TOHypergraph.toGeneral`.

## Main declarations

- `Papers.arxiv_2609_01624.GeneralDirectedHypergraph.induceByMode`,
  `Papers.arxiv_2609_01624.TOHypergraph.induceByMode_toGeneral`,
  `Papers.arxiv_2609_01624.genKDensityByMode`.
- `Papers.arxiv_2609_01624.genKDegreeFiltration`,
  `Papers.arxiv_2609_01624.genMaxKDegree`,
  `Papers.arxiv_2609_01624.genPosDegreeFiltration`,
  `Papers.arxiv_2609_01624.genMaxPosDegree`,
  `Papers.arxiv_2609_01624.genIDegreeFiltration`,
  `Papers.arxiv_2609_01624.genMaxIDegree`.
- `Papers.arxiv_2609_01624.genTieredSubhypergraph`,
  `Papers.arxiv_2609_01624.genPosTieredSubhypergraph`,
  `Papers.arxiv_2609_01624.genCombinedSubhypergraph`,
  `Papers.arxiv_2609_01624.genTieredRichClubCurve`,
  `Papers.arxiv_2609_01624.genPosTieredRichClubCurve`,
  `Papers.arxiv_2609_01624.genCombinedRichClubCurve`,
  `Papers.arxiv_2609_01624.toGeneral_filtrationSubhypergraphs`.

## Source correspondence

- `arXiv:2609.01624v2`, Section 5.1 (`generalized_richclub.tex:54-100, 150`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_01624

section GeneralFiltrationsAndCurves

/-- Hyperedge multiset of `GeneralDirectedHypergraph.strictSubhypergraph`. -/
@[grind =]
theorem GeneralDirectedHypergraph.strictSubhypergraph_edges {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (W : Finset V) :
    (H.strictSubhypergraph W).edges = H.edges.filter fun e ↦ ∀ p ∈ e, p ⊆ W := by
  rfl

/-- Vertex membership in `H.kTierSubhypergraph k`. -/
theorem GeneralDirectedHypergraph.mem_kTierSubhypergraph_verts {V : Type*}
    (H : GeneralDirectedHypergraph V) (k : ℕ) (v : V) :
    v ∈ (H.kTierSubhypergraph k).verts ↔ ∃ e ∈ H.kEdges k, ∃ p ∈ e, v ∈ p :=
  GeneralDirectedHypergraph.mem_edgeInducedSubhypergraph_verts

/-- Vertex membership in `H.iTierSubhypergraph I`. -/
theorem GeneralDirectedHypergraph.mem_iTierSubhypergraph_verts {V : Type*}
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (v : V) :
    v ∈ (H.iTierSubhypergraph I).verts ↔
      ∃ e ∈ H.edges.filter (fun e ↦ e.length ∈ I), ∃ p ∈ e, v ∈ p :=
  GeneralDirectedHypergraph.mem_edgeInducedSubhypergraph_verts

/-- Dispatch vertex-induced subhypergraph construction on `H : GeneralDirectedHypergraph V`
according to `mode`. -/
noncomputable def GeneralDirectedHypergraph.induceByMode {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (W : Finset V) : GeneralDirectedHypergraph V := by
  classical
  exact match mode with
    | .strict => H.strictSubhypergraph W
    | .cropped => H.croppedSubhypergraph W

/-- Definitional unfolding of `GeneralDirectedHypergraph.induceByMode` in `.strict` mode. -/
@[simp, grind =]
theorem GeneralDirectedHypergraph.induceByMode_strict {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (W : Finset V) :
    H.induceByMode .strict W = H.strictSubhypergraph W := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Definitional unfolding of `GeneralDirectedHypergraph.induceByMode` in `.cropped` mode. -/
@[simp, grind =]
theorem GeneralDirectedHypergraph.induceByMode_cropped {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (W : Finset V) :
    H.induceByMode .cropped W = H.croppedSubhypergraph W := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Vertex set of `H.induceByMode mode W` equals `H.verts ∩ W` in both modes. -/
theorem GeneralDirectedHypergraph.induceByMode_verts {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (W : Finset V) :
    (H.induceByMode mode W).verts = H.verts ∩ W := by
  cases mode with
  | strict => rw [induceByMode_strict, strictSubhypergraph_verts]
  | cropped => rw [induceByMode_cropped, croppedSubhypergraph_verts]

/-- `induceByMode` commutes with `TOHypergraph.toGeneral` in both `.strict` and `.cropped`
modes. -/
theorem TOHypergraph.induceByMode_toGeneral {V : Type*}
    (mode : SubhypergraphMode) (H : TOHypergraph V) (W : Finset V) :
    (H.induceByMode mode W).toGeneral = H.toGeneral.induceByMode mode W := by
  classical
  cases mode with
  | strict =>
    rw [TOHypergraph.induceByMode_strict, GeneralDirectedHypergraph.induceByMode_strict,
      TOHypergraph.strictSubhypergraph_toGeneral]
  | cropped =>
    rw [TOHypergraph.induceByMode_cropped, GeneralDirectedHypergraph.induceByMode_cropped,
      TOHypergraph.croppedSubhypergraph_toGeneral]

/-- Dispatch generalized `k`-density evaluation on `H : GeneralDirectedHypergraph V` according
to `dmode`. -/
noncomputable def genKDensityByMode {V : Type*} (dmode : KDensityMode)
    (H : GeneralDirectedHypergraph V) (k : ℕ) : ℝ :=
  match dmode with
  | .reduced => genReducedKDensity H k
  | .simple => genSimpleKDensity H k

/-- Definitional unfolding of `genKDensityByMode`. -/
theorem genKDensityByMode_def {V : Type*} (dmode : KDensityMode)
    (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genKDensityByMode dmode H k =
      match dmode with
      | .reduced => genReducedKDensity H k
      | .simple => genSimpleKDensity H k := by rfl

/-- In `.reduced` mode, `genKDensityByMode` evaluates `genReducedKDensity H k`. -/
@[simp, grind =]
theorem genKDensityByMode_reduced {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genKDensityByMode .reduced H k = genReducedKDensity H k := by rfl

/-- In `.simple` mode, `genKDensityByMode` evaluates `genSimpleKDensity H k`. -/
@[simp, grind =]
theorem genKDensityByMode_simple {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genKDensityByMode .simple H k = genSimpleKDensity H k := by rfl

/-- `genKDensityByMode dmode H k` is always non-negative. -/
theorem genKDensityByMode_nonneg {V : Type*} (dmode : KDensityMode)
    (H : GeneralDirectedHypergraph V) (k : ℕ) : 0 ≤ genKDensityByMode dmode H k := by
  cases dmode with
  | reduced => rw [genKDensityByMode_reduced]; exact genReducedKDensity_nonneg H k
  | simple => rw [genKDensityByMode_simple]; exact genSimpleKDensity_nonneg H k

/-- Vertex breadth-`k` degree filtration `W_ℓ = {v ∈ H.verts | ℓ ≤ H.kDegree k v}`. -/
noncomputable def genKDegreeFiltration {V : Type*} (H : GeneralDirectedHypergraph V)
    (k ℓ : ℕ) : Finset V := by
  classical exact centralityFiltration H.verts (H.kDegree k) ℓ

/-- Characterization of `genKDegreeFiltration` given `[DecidableEq V]`. -/
theorem genKDegreeFiltration_eq {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (k ℓ : ℕ) :
    genKDegreeFiltration H k ℓ = centralityFiltration H.verts (H.kDegree k) ℓ := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Maximum breadth-`k` degree `m^k` attained by a vertex of `H`. -/
noncomputable def genMaxKDegree {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) : ℕ := by
  classical exact maxCentrality H.verts (H.kDegree k)

/-- Characterization of `genMaxKDegree` given `[DecidableEq V]`. -/
theorem genMaxKDegree_eq {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genMaxKDegree H k = maxCentrality H.verts (H.kDegree k) := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- At `ℓ = 0`, `genKDegreeFiltration H k 0` equals `H.verts`. -/
@[simp, grind =]
theorem genKDegreeFiltration_zero {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genKDegreeFiltration H k 0 = H.verts := by
  classical rw [genKDegreeFiltration_eq, centralityFiltration_zero]

/-- `genKDegreeFiltration H k` is antitone in `ℓ`. -/
theorem genKDegreeFiltration_antitone {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    Antitone (genKDegreeFiltration H k) := by
  classical
  intro ℓ₁ ℓ₂ hℓ; rw [genKDegreeFiltration_eq, genKDegreeFiltration_eq]
  exact centralityFiltration_antitone H.verts (H.kDegree k) hℓ

/-- Above `genMaxKDegree H k`, `genKDegreeFiltration H k` is empty. -/
@[simp, grind =]
theorem genKDegreeFiltration_succ_max_eq_empty {V : Type*} (H : GeneralDirectedHypergraph V)
    (k : ℕ) : genKDegreeFiltration H k (genMaxKDegree H k + 1) = ∅ := by
  classical rw [genKDegreeFiltration_eq, genMaxKDegree_eq, centralityFiltration_succ_max_eq_empty]

/-- Positional breadth-`k` degree filtration `W_ℓ = {v ∈ H.verts | ℓ ≤ H.posDegree k i v}`. -/
noncomputable def genPosDegreeFiltration {V : Type*} (H : GeneralDirectedHypergraph V)
    (k i ℓ : ℕ) : Finset V := by
  classical exact centralityFiltration H.verts (H.posDegree k i) ℓ

/-- Characterization of `genPosDegreeFiltration` given `[DecidableEq V]`. -/
theorem genPosDegreeFiltration_eq {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (k i ℓ : ℕ) :
    genPosDegreeFiltration H k i ℓ = centralityFiltration H.verts (H.posDegree k i) ℓ := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Maximum positional breadth-`k` degree attained by a vertex of `H` in position `i`. -/
noncomputable def genMaxPosDegree {V : Type*} (H : GeneralDirectedHypergraph V)
    (k i : ℕ) : ℕ := by
  classical exact maxCentrality H.verts (H.posDegree k i)

/-- Characterization of `genMaxPosDegree` given `[DecidableEq V]`. -/
theorem genMaxPosDegree_eq {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (k i : ℕ) : genMaxPosDegree H k i = maxCentrality H.verts (H.posDegree k i) := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- At `ℓ = 0`, `genPosDegreeFiltration H k i 0` equals `H.verts`. -/
@[simp, grind =]
theorem genPosDegreeFiltration_zero {V : Type*} (H : GeneralDirectedHypergraph V) (k i : ℕ) :
    genPosDegreeFiltration H k i 0 = H.verts := by
  classical rw [genPosDegreeFiltration_eq, centralityFiltration_zero]

/-- `genPosDegreeFiltration H k i` is antitone in `ℓ`. -/
theorem genPosDegreeFiltration_antitone {V : Type*} (H : GeneralDirectedHypergraph V) (k i : ℕ) :
    Antitone (genPosDegreeFiltration H k i) := by
  classical
  intro ℓ₁ ℓ₂ hℓ; rw [genPosDegreeFiltration_eq, genPosDegreeFiltration_eq]
  exact centralityFiltration_antitone H.verts (H.posDegree k i) hℓ

/-- Above `genMaxPosDegree H k i`, `genPosDegreeFiltration H k i` is empty. -/
@[simp, grind =]
theorem genPosDegreeFiltration_succ_max_eq_empty {V : Type*} (H : GeneralDirectedHypergraph V)
    (k i : ℕ) : genPosDegreeFiltration H k i (genMaxPosDegree H k i + 1) = ∅ := by
  classical
  rw [genPosDegreeFiltration_eq, genMaxPosDegree_eq, centralityFiltration_succ_max_eq_empty]

/-- Combined `I`-degree filtration `W_ℓ = {v ∈ H.verts | ℓ ≤ H.iDegree I v}`. -/
noncomputable def genIDegreeFiltration {V : Type*} (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) (ℓ : ℕ) : Finset V := by
  classical exact centralityFiltration H.verts (H.iDegree I) ℓ

/-- Characterization of `genIDegreeFiltration` given `[DecidableEq V]`. -/
theorem genIDegreeFiltration_eq {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) (ℓ : ℕ) :
    genIDegreeFiltration H I ℓ = centralityFiltration H.verts (H.iDegree I) ℓ := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Maximum `I`-degree attained by a vertex of `H`. -/
noncomputable def genMaxIDegree {V : Type*} (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : ℕ := by
  classical exact maxCentrality H.verts (H.iDegree I)

/-- Characterization of `genMaxIDegree` given `[DecidableEq V]`. -/
theorem genMaxIDegree_eq {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : genMaxIDegree H I = maxCentrality H.verts (H.iDegree I) := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- At `ℓ = 0`, `genIDegreeFiltration H I 0` equals `H.verts`. -/
@[simp, grind =]
theorem genIDegreeFiltration_zero {V : Type*} (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : genIDegreeFiltration H I 0 = H.verts := by
  classical rw [genIDegreeFiltration_eq, centralityFiltration_zero]

/-- `genIDegreeFiltration H I` is antitone in `ℓ`. -/
theorem genIDegreeFiltration_antitone {V : Type*} (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : Antitone (genIDegreeFiltration H I) := by
  classical
  intro ℓ₁ ℓ₂ hℓ; rw [genIDegreeFiltration_eq, genIDegreeFiltration_eq]
  exact centralityFiltration_antitone H.verts (H.iDegree I) hℓ

/-- Above `genMaxIDegree H I`, `genIDegreeFiltration H I` is empty. -/
@[simp, grind =]
theorem genIDegreeFiltration_succ_max_eq_empty {V : Type*} (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : genIDegreeFiltration H I (genMaxIDegree H I + 1) = ∅ := by
  classical
  rw [genIDegreeFiltration_eq, genMaxIDegree_eq, centralityFiltration_succ_max_eq_empty]

/-- Filtered breadth-`k` tier subhypergraph `H^k_ℓ = (H^k)|_{W_ℓ}` under `mode`. -/
noncomputable def genTieredSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) : GeneralDirectedHypergraph V :=
  (H.kTierSubhypergraph k).induceByMode mode (genKDegreeFiltration H k ℓ)

/-- Definitional unfolding of `genTieredSubhypergraph`. -/
theorem genTieredSubhypergraph_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) :
    genTieredSubhypergraph mode H k ℓ =
      (H.kTierSubhypergraph k).induceByMode mode (genKDegreeFiltration H k ℓ) := by rfl

/-- In `.strict` mode, `genTieredSubhypergraph .strict H k ℓ` is `k`-breadth-regular. -/
theorem isKBreadthRegular_genTieredSubhypergraph_strict {V : Type*}
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) :
    (genTieredSubhypergraph .strict H k ℓ).IsKBreadthRegular k := by
  classical
  rw [genTieredSubhypergraph_def, GeneralDirectedHypergraph.induceByMode_strict]
  intro e he
  rw [GeneralDirectedHypergraph.mem_strictSubhypergraph_edges] at he
  exact H.isKBreadthRegular_kTierSubhypergraph k e he.1

/-- Filtered breadth-`k` tier subhypergraph along positional filtration
`genPosDegreeFiltration`. -/
noncomputable def genPosTieredSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) : GeneralDirectedHypergraph V :=
  (H.kTierSubhypergraph k).induceByMode mode (genPosDegreeFiltration H k i ℓ)

/-- Definitional unfolding of `genPosTieredSubhypergraph`. -/
theorem genPosTieredSubhypergraph_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) :
    genPosTieredSubhypergraph mode H k i ℓ =
      (H.kTierSubhypergraph k).induceByMode mode (genPosDegreeFiltration H k i ℓ) := by rfl

/-- Filtered `I`-tier subhypergraph `H^I_ℓ = (H^I)|_{W_ℓ}` under `mode`. -/
noncomputable def genCombinedSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : GeneralDirectedHypergraph V :=
  (H.iTierSubhypergraph I).induceByMode mode (genIDegreeFiltration H I ℓ)

/-- Definitional unfolding of `genCombinedSubhypergraph`. -/
theorem genCombinedSubhypergraph_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    genCombinedSubhypergraph mode H I ℓ =
      (H.iTierSubhypergraph I).induceByMode mode (genIDegreeFiltration H I ℓ) := by rfl

/-- At singleton `I = {k}`, `genCombinedSubhypergraph mode H {k} ℓ` coincides with
`genTieredSubhypergraph mode H k ℓ` for every `mode`. -/
@[simp]
theorem genCombinedSubhypergraph_singleton {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) :
    genCombinedSubhypergraph mode H {k} ℓ = genTieredSubhypergraph mode H k ℓ := by
  classical
  have htier : H.iTierSubhypergraph {k} = H.kTierSubhypergraph k := by
    have hedges : (H.iTierSubhypergraph {k}).edges = H.kEdges k := by
      rw [GeneralDirectedHypergraph.iTierSubhypergraph_edges, GeneralDirectedHypergraph.kEdges_def]
      exact Multiset.filter_congr fun _ _ ↦ Finset.mem_singleton
    ext1
    · ext v
      rw [GeneralDirectedHypergraph.mem_iTierSubhypergraph_verts,
        GeneralDirectedHypergraph.mem_kTierSubhypergraph_verts]
      simp_rw [Finset.mem_singleton, ← GeneralDirectedHypergraph.kEdges_def]
    · rw [hedges, GeneralDirectedHypergraph.kTierSubhypergraph_edges]
  have hfilt : genIDegreeFiltration H {k} ℓ = genKDegreeFiltration H k ℓ := by
    rw [genIDegreeFiltration_eq, genKDegreeFiltration_eq]
    ext v; simp [mem_centralityFiltration, GeneralDirectedHypergraph.iDegree_def]
  rw [genCombinedSubhypergraph_def, genTieredSubhypergraph_def, htier, hfilt]

/-- Generalized unnormalized tiered `k`-hyper-rich club curve `φ^k(ℓ) = δ^k(H^k_ℓ)`. -/
noncomputable def genTieredRichClubCurve {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) : ℝ :=
  genKDensityByMode dmode (genTieredSubhypergraph mode H k ℓ) k

/-- Definitional unfolding of `genTieredRichClubCurve`. -/
theorem genTieredRichClubCurve_def {V : Type*} (mode : SubhypergraphMode) (dmode : KDensityMode)
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) :
    genTieredRichClubCurve mode dmode H k ℓ =
      genKDensityByMode dmode (genTieredSubhypergraph mode H k ℓ) k := by rfl

/-- `genTieredRichClubCurve` is always non-negative. -/
theorem genTieredRichClubCurve_nonneg {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) :
    0 ≤ genTieredRichClubCurve mode dmode H k ℓ := by
  rw [genTieredRichClubCurve_def]; exact genKDensityByMode_nonneg dmode _ k

/-- Generalized unnormalized positional tiered hyper-rich club curve `φ_i^k(ℓ)`. -/
noncomputable def genPosTieredRichClubCurve {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) : ℝ :=
  genKDensityByMode dmode (genPosTieredSubhypergraph mode H k i ℓ) k

/-- Definitional unfolding of `genPosTieredRichClubCurve`. -/
theorem genPosTieredRichClubCurve_def {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) :
    genPosTieredRichClubCurve mode dmode H k i ℓ =
      genKDensityByMode dmode (genPosTieredSubhypergraph mode H k i ℓ) k := by rfl

/-- `genPosTieredRichClubCurve` is always non-negative. -/
theorem genPosTieredRichClubCurve_nonneg {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) :
    0 ≤ genPosTieredRichClubCurve mode dmode H k i ℓ := by
  rw [genPosTieredRichClubCurve_def]; exact genKDensityByMode_nonneg dmode _ k

/-- Generalized unnormalized combined `I`-hyper-rich club curve `φ^I(ℓ) = δ^I(H^I_ℓ)`. -/
noncomputable def genCombinedRichClubCurve {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  genIDensity (genCombinedSubhypergraph mode H I ℓ) I

/-- Definitional unfolding of `genCombinedRichClubCurve`. -/
theorem genCombinedRichClubCurve_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    genCombinedRichClubCurve mode H I ℓ =
      genIDensity (genCombinedSubhypergraph mode H I ℓ) I := by rfl

/-- `genCombinedRichClubCurve` is always non-negative. -/
theorem genCombinedRichClubCurve_nonneg {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    0 ≤ genCombinedRichClubCurve mode H I ℓ := by
  rw [genCombinedRichClubCurve_def]; exact genIDensity_nonneg _ I

/-- For `I = {k}` under `.strict` mode and `2 ≤ k`, `genCombinedRichClubCurve .strict H {k} ℓ`
coincides with `genTieredRichClubCurve .strict .reduced H k ℓ`. -/
theorem genCombinedRichClubCurve_singleton_strict {V : Type*}
    (H : GeneralDirectedHypergraph V) {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    genCombinedRichClubCurve .strict H {k} ℓ =
      genTieredRichClubCurve .strict .reduced H k ℓ := by
  rw [genCombinedRichClubCurve_def, genCombinedSubhypergraph_singleton, genTieredRichClubCurve_def,
    genKDensityByMode_reduced,
    genReducedKDensity_eq_of_isKBreadthRegular
      (isKBreadthRegular_genTieredSubhypergraph_strict H k ℓ) hk,
    genIDensity_def, Finset.sum_singleton, Finset.sum_singleton]

private lemma kTierSubhypergraph_toGeneral {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    (H.kTierSubhypergraph k).toGeneral = H.toGeneral.kTierSubhypergraph k := by
  ext1
  · ext v
    rw [TOHypergraph.toGeneral_verts, TOHypergraph.mem_kTierSubhypergraph_verts,
      GeneralDirectedHypergraph.mem_kTierSubhypergraph_verts, TOHypergraph.kEdges_toGeneral]
    constructor
    · rintro ⟨e, he, hve⟩
      exact ⟨e.map fun x ↦ ({x} : Finset V), Multiset.mem_map_of_mem _ he, {v},
        List.mem_map_of_mem hve, Finset.mem_singleton_self v⟩
    · rintro ⟨e', he', p, hp, hvp⟩
      rcases Multiset.mem_map.mp he' with ⟨e, he, rfl⟩
      rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
      rw [← Finset.mem_singleton.mp hvp] at hw
      exact ⟨e, he, hw⟩
  · rw [TOHypergraph.toGeneral_edges, TOHypergraph.kTierSubhypergraph_edges,
      GeneralDirectedHypergraph.kTierSubhypergraph_edges, TOHypergraph.kEdges_toGeneral]

/-- Under `TOHypergraph.toGeneral`, `genTieredSubhypergraph`, `genPosTieredSubhypergraph`, and
`genCombinedSubhypergraph` commute with `.toGeneral`. -/
theorem toGeneral_filtrationSubhypergraphs {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k i ℓ : ℕ) (I : Finset ℕ) :
    genTieredSubhypergraph mode H.toGeneral k ℓ = (tieredSubhypergraph mode H k ℓ).toGeneral ∧
      genPosTieredSubhypergraph mode H.toGeneral k i ℓ =
        (posTieredSubhypergraph mode H k i ℓ).toGeneral ∧
      genCombinedSubhypergraph mode H.toGeneral I ℓ =
        (combinedSubhypergraph mode H I ℓ).toGeneral := by
  classical
  have hkd : genKDegreeFiltration H.toGeneral k ℓ = kDegreeFiltration H k ℓ := by
    rw [genKDegreeFiltration_eq, kDegreeFiltration_eq, TOHypergraph.toGeneral_verts]
    ext v; simp [mem_centralityFiltration]
  have hpd : genPosDegreeFiltration H.toGeneral k i ℓ = posDegreeFiltration H k i ℓ := by
    rw [genPosDegreeFiltration_eq, posDegreeFiltration_eq, TOHypergraph.toGeneral_verts]
    ext v; simp [mem_centralityFiltration]
  have hid : genIDegreeFiltration H.toGeneral I ℓ = iDegreeFiltration H I ℓ := by
    rw [genIDegreeFiltration_eq, iDegreeFiltration_eq, TOHypergraph.toGeneral_verts]
    ext v; simp [mem_centralityFiltration]
  have hit : H.toGeneral.iTierSubhypergraph I = (H.iTierSubhypergraph I).toGeneral := by
    have hedges : (H.toGeneral.iTierSubhypergraph I).edges =
        ((H.iTierSubhypergraph I).toGeneral).edges := by
      rw [GeneralDirectedHypergraph.iTierSubhypergraph_edges, TOHypergraph.toGeneral_edges,
        TOHypergraph.toGeneral_edges, TOHypergraph.iTierSubhypergraph_edges, Multiset.filter_map]
      exact congrArg (Multiset.map _) (Multiset.filter_congr fun _ _ ↦ by simp)
    ext1
    · ext v
      rw [TOHypergraph.toGeneral_verts, GeneralDirectedHypergraph.mem_iTierSubhypergraph_verts,
        TOHypergraph.mem_iTierSubhypergraph_verts, TOHypergraph.toGeneral_edges]
      constructor
      · rintro ⟨e', he', p, hp, hvp⟩
        rcases Multiset.mem_filter.mp he' with ⟨he'E, he'I⟩
        rcases Multiset.mem_map.mp he'E with ⟨e, he, rfl⟩
        rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
        have hvw : v = w := Finset.mem_singleton.mp hvp
        subst hvw
        exact ⟨e, Multiset.mem_filter.mpr ⟨he, by simpa using he'I⟩, hw⟩
      · rintro ⟨e, he, hve⟩
        rcases Multiset.mem_filter.mp he with ⟨heE, heI⟩
        exact ⟨e.map fun x ↦ ({x} : Finset V),
          Multiset.mem_filter.mpr ⟨Multiset.mem_map_of_mem _ heE, by simpa using heI⟩,
          {v}, List.mem_map_of_mem hve, Finset.mem_singleton_self v⟩
    · exact hedges
  refine ⟨?_, ?_, ?_⟩
  · rw [genTieredSubhypergraph_def, tieredSubhypergraph_def, hkd, ← kTierSubhypergraph_toGeneral,
      TOHypergraph.induceByMode_toGeneral]
  · rw [genPosTieredSubhypergraph_def, posTieredSubhypergraph_def, hpd,
      ← kTierSubhypergraph_toGeneral, TOHypergraph.induceByMode_toGeneral]
  · rw [genCombinedSubhypergraph_def, combinedSubhypergraph_def, hid, hit,
      TOHypergraph.induceByMode_toGeneral]

end GeneralFiltrationsAndCurves

end Papers.arxiv_2609_01624
