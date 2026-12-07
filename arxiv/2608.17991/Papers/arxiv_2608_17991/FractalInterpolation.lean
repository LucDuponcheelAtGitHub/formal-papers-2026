module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Pavjeet Singh, Saurabh Kumar
   Katiyar, Tanmoy Som, "Generalized multivariate Fractal Interpolation Function and
   $\alpha$-Fractal Function", arXiv:2608.17991v1, https://arxiv.org/abs/2608.17991. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2608_17991.Contractions
public import Papers.arxiv_2608_17991.Grid

/-!
# Multivariate Fractal Interpolation Functions via Matkowski and Rakotch Contractions

This module formalizes the construction of multivariate fractal interpolation functions (FIFs) on
the $q$-dimensional unit hypercube $I^q = [0, 1]^q$ using Matkowski and Rakotch contractions from
Pandey, Singh, Katiyar, and Som (`arXiv:2608.17991v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17991.SatisfiesCornerJoinUp`,
  `Papers.arxiv_2608_17991.SatisfiesSubcellGluing`,
  `Papers.arxiv_2608_17991.satisfiesSubcellGluing_of_dim_one`: corner join-up, adjacent-subcell
  gluing, and automatic gluing in dimension $q = 1$.
- `Papers.arxiv_2608_17991.fifIFSMap`, `Papers.arxiv_2608_17991.fifEuclidIFSMap`,
  `Papers.arxiv_2608_17991.fifWeightedIFSMap`, `Papers.arxiv_2608_17991.fifRawOp`,
  `Papers.arxiv_2608_17991.fifRBOperator`: skew-product IFS branches $\Omega_{\mathrm{idx}}$ and
  the multivariate Read–Bajraktarević operator $T : \mathcal{C}^*(I^q) \to \mathcal{C}(I^q)$.
- `Papers.arxiv_2608_17991.fifRBOperator_mem_gridInterpSet`,
  `Papers.arxiv_2608_17991.fifRBToGrid`, `Papers.arxiv_2608_17991.fifRBSelfCorner`,
  `Papers.arxiv_2608_17991.fifRBSelfGrid`,
  `Papers.arxiv_2608_17991.fifRBOperator_dim_one_mem_gridInterpSet`: grid interpolation invariance
  $T(\mathcal{C}^*(I^q)) \subseteq \mathcal{C}^{**}(I^q)$ and $T^n(\mathcal{C}^{**}(I^q)) \subseteq
  \mathcal{C}^{**}(I^q)$ ($n \ge 2$).
- `Papers.arxiv_2608_17991.bivariateSeamVerticalMap`,
  `Papers.arxiv_2608_17991.exists_bivariate_discontinuous_fifRawOp`: smooth bivariate
  counterexample on the $2 \times 2$ dyadic grid showing seam discontinuity under corner join-up
  alone for $q \ge 2$.
- `Papers.arxiv_2608_17991.IsVerticalPhiContraction`, `Papers.arxiv_2608_17991.matkowskiFIF`,
  `Papers.arxiv_2608_17991.existsUnique_matkowskiFIF`,
  `Papers.arxiv_2608_17991.graphSet_matkowskiFIF_eq_iUnion`,
  `Papers.arxiv_2608_17991.existsUnique_matkowskiFIF_dim_one`: Matkowski contraction of $T$,
  unique continuous FIF $f^*$, full-grid interpolation, and graph invariance.
- `Papers.arxiv_2608_17991.IsHorizontalLipschitzVerticalRakotch`,
  `Papers.arxiv_2608_17991.rakotchSkewWeight`, `Papers.arxiv_2608_17991.rakotchSkewControl`,
  `Papers.arxiv_2608_17991.isRakotchContractionWith_fifWeightedIFSMap`,
  `Papers.arxiv_2608_17991.rakotchFIF_weightedAttractor_and_graph`,
  `Papers.arxiv_2608_17991.rakotchFIF_dim_one`,
  `Papers.arxiv_2608_17991.exists_bivariate_nonBanach_rakotchFIF`: weighted $\mathcal{D}_\theta$
  Rakotch contractivity, unique attractor $\mathcal{G} = \mathcal{G}(f^*)$, Hausdorff convergence in
  $\mathcal{H}_{\mathcal{D}_\theta}$ and $\mathcal{H}_{\mathcal{D}_0}$, and a bivariate non-Banach
  witness.

## Source correspondence

- Vertical maps, IFS branches, and operator $T$ (Eqs. (4)–(6), lines
  350–376): `SatisfiesCornerJoinUp`, `SatisfiesSubcellGluing`, `satisfiesSubcellGluing_of_dim_one`,
  `fifIFSMap`, `fifEuclidIFSMap`, `fifWeightedIFSMap`, `fifRawOp`, `fifRBOperator`.
- Grid interpolation lemma (Lemma 1, lines 377–403): `fifRBOperator_mem_gridInterpSet`,
  `fifRBToGrid`, `fifRBSelfCorner`, `fifRBSelfGrid`, `fifRBOperator_dim_one_mem_gridInterpSet`.
- Matkowski FIF theorem (Theorem 3.1, lines 405–464): `IsVerticalPhiContraction`,
  `existsUnique_matkowskiFIF`, `matkowskiFIF`, `graphSet_matkowskiFIF_eq_iUnion`,
  `existsUnique_matkowskiFIF_dim_one`.
- Rakotch FIF and attractor theorem (Theorem 3.2, lines 465–535):
  `IsHorizontalLipschitzVerticalRakotch`, `isRakotchContractionWith_fifWeightedIFSMap`,
  `rakotchFIF_weightedAttractor_and_graph`, `rakotchFIF_dim_one`,
  `exists_bivariate_nonBanach_rakotchFIF`.

## Formalization Notes

- In Section 3 (Eq. (4) and Lemma 1, lines 350–403 of
  `arXiv:2608.17991v1`), corner join-up suffices unconditionally when $q = 1$
  (`satisfiesSubcellGluing_of_dim_one`), whereas for $q \ge 2$ adjacent subcells meet along
  $(q - 1)$-dimensional faces containing non-corner boundary points; see
  `exists_bivariate_discontinuous_fifRawOp` on $I^2$ and the repaired condition
  `SatisfiesSubcellGluing`.
-/

public section

namespace Papers.arxiv_2608_17991

open Set Filter TopologicalSpace Metric
open scoped NNReal unitInterval

/-! ### 1. Vertical Maps, Subcell Gluing, IFS Branches, and Read–Bajraktarević Operator -/

section OperatorAndGluing

section JoinUpAndGluing

variable {q : ℕ} {N : Fin q → ℕ}

/-- Vertical map continuity and corner join-up condition: each $F_{\mathrm{idx}} : I^q \times
\mathbb{R} \to \mathbb{R}$ is jointly continuous and maps every corner value
$(x_{\varepsilon}, z_{\varepsilon})$ to $z_{\mathrm{cellEndpointNode}(\mathrm{idx}, \varepsilon)}$.
-/
def SatisfiesCornerJoinUp (zData : NodeIndex N → ℝ)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) : Prop :=
  (∀ idx : CellIndex N, Continuous (Function.uncurry (F idx))) ∧
    ∀ (idx : CellIndex N) (ε : CornerIndex q),
      F idx (cornerPoint ε) (zData (cornerToNode N ε)) = zData (cellEndpointNode idx ε)

/-- Definitional unfolding of `SatisfiesCornerJoinUp`. -/
lemma satisfiesCornerJoinUp_def (zData : NodeIndex N → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) :
    SatisfiesCornerJoinUp zData F =
      ((∀ idx : CellIndex N, Continuous (Function.uncurry (F idx))) ∧
        ∀ (idx : CellIndex N) (ε : CornerIndex q),
          F idx (cornerPoint ε) (zData (cornerToNode N ε)) = zData (cellEndpointNode idx ε)) := by
  rfl

/-- Characterization of `SatisfiesCornerJoinUp`. -/
@[grind =]
lemma satisfiesCornerJoinUp_iff {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ} :
    SatisfiesCornerJoinUp zData F ↔
      (∀ idx : CellIndex N, Continuous (Function.uncurry (F idx))) ∧
        ∀ (idx : CellIndex N) (ε : CornerIndex q),
          F idx (cornerPoint ε) (zData (cornerToNode N ε)) = zData (cellEndpointNode idx ε) := by
  rfl

/-- Joint continuity of $(x, z) \mapsto F_{\mathrm{idx}}(x, z)$ under `SatisfiesCornerJoinUp`. -/
lemma SatisfiesCornerJoinUp.continuous_uncurry {zData : NodeIndex N → ℝ}
    {F : CellIndex N → UnitCube q → ℝ → ℝ} (hF : SatisfiesCornerJoinUp zData F)
    (idx : CellIndex N) : Continuous (Function.uncurry (F idx)) := hF.1 idx

/-- Corner join-up identity for `SatisfiesCornerJoinUp`. -/
lemma SatisfiesCornerJoinUp.corner_eq {zData : NodeIndex N → ℝ}
    {F : CellIndex N → UnitCube q → ℝ → ℝ} (hF : SatisfiesCornerJoinUp zData F)
    (idx : CellIndex N) (ε : CornerIndex q) :
    F idx (cornerPoint ε) (zData (cornerToNode N ε)) = zData (cellEndpointNode idx ε) :=
  hF.2 idx ε

/-- Continuity of $p \mapsto F_{\mathrm{idx}}(g(p), h(p))$ under `SatisfiesCornerJoinUp`. -/
lemma SatisfiesCornerJoinUp.continuous_comp {α : Type*} [TopologicalSpace α]
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hF : SatisfiesCornerJoinUp zData F) (idx : CellIndex N)
    {g : α → UnitCube q} {h : α → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ F idx (g a) (h a)) :=
  (hF.continuous_uncurry idx).comp (hg.prodMk hh)

/-- Adjacent-subcell face-matching condition ensuring that the local branches of the
Read–Bajraktarević operator agree on overlapping subcells for every $f \in \mathcal{C}^*(I^q)$. -/
def SatisfiesSubcellGluing (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (zData : NodeIndex N → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) : Prop :=
  ∀ f ∈ cornerInterpSet zData, ∀ (idx₁ idx₂ : CellIndex N) {x : UnitCube q},
    x ∈ subCell xNode idx₁ → x ∈ subCell xNode idx₂ →
    F idx₁ (cellInvMap uInv idx₁ x) (f (cellInvMap uInv idx₁ x)) =
      F idx₂ (cellInvMap uInv idx₂ x) (f (cellInvMap uInv idx₂ x))

/-- Definitional unfolding of `SatisfiesSubcellGluing`. -/
lemma satisfiesSubcellGluing_def (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (zData : NodeIndex N → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) :
    SatisfiesSubcellGluing xNode uInv zData F =
      (∀ f ∈ cornerInterpSet zData, ∀ (idx₁ idx₂ : CellIndex N) {x : UnitCube q},
        x ∈ subCell xNode idx₁ → x ∈ subCell xNode idx₂ →
        F idx₁ (cellInvMap uInv idx₁ x) (f (cellInvMap uInv idx₁ x)) =
          F idx₂ (cellInvMap uInv idx₂ x) (f (cellInvMap uInv idx₂ x))) := by rfl

/-- Characterization of `SatisfiesSubcellGluing`. -/
@[grind =]
lemma satisfiesSubcellGluing_iff {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {uInv : ∀ k, Fin (N k) → unitInterval → unitInterval}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ} :
    SatisfiesSubcellGluing xNode uInv zData F ↔
      ∀ f ∈ cornerInterpSet zData, ∀ (idx₁ idx₂ : CellIndex N) {x : UnitCube q},
        x ∈ subCell xNode idx₁ → x ∈ subCell xNode idx₂ →
        F idx₁ (cellInvMap uInv idx₁ x) (f (cellInvMap uInv idx₁ x)) =
          F idx₂ (cellInvMap uInv idx₂ x) (f (cellInvMap uInv idx₂ x)) := by rfl

end JoinUpAndGluing

/-- **Univariate Automatic Subcell Gluing**: in dimension $q = 1$, corner join-up automatically
implies `SatisfiesSubcellGluing`, because overlapping distinct subintervals intersect only at shared
grid endpoints whose local inverse images are the two corners of $I^1$. -/
theorem satisfiesSubcellGluing_of_dim_one {N : Fin 1 → ℕ}
    {xNode : ∀ k : Fin 1, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k : Fin 1, Fin (N k) → unitInterval → unitInterval}
    {μ : ∀ k : Fin 1, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube 1 → ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) :
    SatisfiesSubcellGluing xNode uInv zData F := by
  intro f hf idx₁ idx₂ x hx₁ hx₂
  rw [mem_cornerInterpSet_iff] at hf
  rcases eq_or_ne idx₁ idx₂ with rfl | hne
  · rfl
  · have hk : idx₁ 0 ≠ idx₂ 0 := fun h0 ↦ hne (funext fun k ↦ Subsingleton.elim k 0 ▸ h0)
    rcases hG.subCell_overlap_coord hx₁ hx₂ hk with ⟨heq₁, heq₂⟩ | ⟨heq₁, heq₂⟩
    · have hnode : (idx₁ 0).succ = (idx₂ 0).castSucc := hG.injective 0 (heq₁.symm.trans heq₂)
      have hinv₁ : cellInvMap uInv idx₁ x = cornerPoint (fun _ ↦ true) := by
        funext k; rw [Subsingleton.elim k 0, cellInvMap_apply, heq₁,
          hS.uInv_right_endpoint 0 (idx₁ 0), cornerPoint_apply]; simp
      have hinv₂ : cellInvMap uInv idx₂ x = cornerPoint (fun _ ↦ false) := by
        funext k; rw [Subsingleton.elim k 0, cellInvMap_apply, heq₂,
          hS.uInv_left_endpoint 0 (idx₂ 0), cornerPoint_apply]; simp
      have hend : cellEndpointNode idx₁ (fun _ ↦ true) =
          cellEndpointNode idx₂ (fun _ ↦ false) := by
        funext k; rw [Subsingleton.elim k 0]; simp [cellEndpointNode_apply, hnode]
      rw [hinv₁, hinv₂, hf (fun _ ↦ true), hf (fun _ ↦ false),
        hF.corner_eq idx₁ (fun _ ↦ true), hF.corner_eq idx₂ (fun _ ↦ false), hend]
    · have hnode : (idx₁ 0).castSucc = (idx₂ 0).succ := hG.injective 0 (heq₁.symm.trans heq₂)
      have hinv₁ : cellInvMap uInv idx₁ x = cornerPoint (fun _ ↦ false) := by
        funext k; rw [Subsingleton.elim k 0, cellInvMap_apply, heq₁,
          hS.uInv_left_endpoint 0 (idx₁ 0), cornerPoint_apply]; simp
      have hinv₂ : cellInvMap uInv idx₂ x = cornerPoint (fun _ ↦ true) := by
        funext k; rw [Subsingleton.elim k 0, cellInvMap_apply, heq₂,
          hS.uInv_right_endpoint 0 (idx₂ 0), cornerPoint_apply]; simp
      have hend : cellEndpointNode idx₁ (fun _ ↦ false) =
          cellEndpointNode idx₂ (fun _ ↦ true) := by
        funext k; rw [Subsingleton.elim k 0]; simp [cellEndpointNode_apply, hnode]
      rw [hinv₁, hinv₂, hf (fun _ ↦ false), hf (fun _ ↦ true),
        hF.corner_eq idx₁ (fun _ ↦ false), hF.corner_eq idx₂ (fun _ ↦ true), hend]

section IFSBranches

variable {q : ℕ} {N : Fin q → ℕ}

/-- Skew-product IFS map $\Omega_{\mathrm{idx}}(x, z) = (u_{\mathrm{idx}}(x),
F_{\mathrm{idx}}(x, z))$ on the raw product $I^q \times \mathbb{R}$. -/
def fifIFSMap (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : UnitCube q × ℝ) :
    UnitCube q × ℝ :=
  (cellMap u idx p.1, F idx p.1 p.2)

/-- Definitional unfolding of `fifIFSMap`. -/
lemma fifIFSMap_def (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : UnitCube q × ℝ) :
    fifIFSMap u F idx p = (cellMap u idx p.1, F idx p.1 p.2) := by rfl

/-- Evaluation formula for `fifIFSMap`. -/
@[simp, grind =]
lemma fifIFSMap_apply (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : UnitCube q × ℝ) :
    fifIFSMap u F idx p = (cellMap u idx p.1, F idx p.1 p.2) := by rfl

/-- Skew-product IFS map $\Omega_{\mathrm{idx}}$ transported to `EuclidGraphSpace q`
($(X, \mathcal{D}_0)$). -/
def fifEuclidIFSMap (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : EuclidGraphSpace q) :
    EuclidGraphSpace q :=
  EuclidGraphSpace.ofProd (fifIFSMap u F idx p.toProd)

/-- Definitional unfolding of `fifEuclidIFSMap`. -/
lemma fifEuclidIFSMap_def (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : EuclidGraphSpace q) :
    fifEuclidIFSMap u F idx p = EuclidGraphSpace.ofProd (fifIFSMap u F idx p.toProd) := by rfl

/-- Underlying pair of `fifEuclidIFSMap u F idx p`. -/
@[simp, grind =]
lemma toProd_fifEuclidIFSMap (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : EuclidGraphSpace q) :
    (fifEuclidIFSMap u F idx p).toProd = fifIFSMap u F idx p.toProd := by rfl

/-- Skew-product IFS map $\Omega_{\mathrm{idx}}$ transported to `WeightedGraphSpace q θ`
($(X, \mathcal{D}_\theta)$). -/
def fifWeightedIFSMap (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : WeightedGraphSpace q θ) :
    WeightedGraphSpace q θ :=
  WeightedGraphSpace.ofProd (fifIFSMap u F idx p.toProd)

/-- Definitional unfolding of `fifWeightedIFSMap`. -/
lemma fifWeightedIFSMap_def (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : WeightedGraphSpace q θ) :
    fifWeightedIFSMap θ u F idx p = WeightedGraphSpace.ofProd (fifIFSMap u F idx p.toProd) := by rfl

/-- Underlying pair of `fifWeightedIFSMap θ u F idx p`. -/
@[simp, grind =]
lemma toProd_fifWeightedIFSMap (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : WeightedGraphSpace q θ) :
    (fifWeightedIFSMap θ u F idx p).toProd = fifIFSMap u F idx p.toProd := by rfl

/-- `weightedEuclidHomeomorph` intertwines `fifWeightedIFSMap` and `fifEuclidIFSMap`. -/
lemma weightedEuclidHomeomorph_fifWeightedIFSMap {θ : ℝ} [Fact (0 < θ)]
    (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : WeightedGraphSpace q θ) :
    weightedEuclidHomeomorph q θ (fifWeightedIFSMap θ u F idx p) =
      fifEuclidIFSMap u F idx (weightedEuclidHomeomorph q θ p) := by
  rw [weightedEuclidHomeomorph_apply, weightedEuclidHomeomorph_apply, fifWeightedIFSMap_def,
    fifEuclidIFSMap_def, WeightedGraphSpace.toProd_ofProd, EuclidGraphSpace.toProd_ofProd]

/-- Continuity of `fifIFSMap u F idx` on `UnitCube q × ℝ`. -/
theorem continuous_fifIFSMap {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (idx : CellIndex N) : Continuous (fifIFSMap u F idx) :=
  ((hS.continuous_cellMap idx).comp continuous_fst).prodMk
    (hF.continuous_comp idx continuous_fst continuous_snd)

/-- Continuity of `fifEuclidIFSMap u F idx` on `EuclidGraphSpace q`. -/
theorem continuous_fifEuclidIFSMap {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (idx : CellIndex N) : Continuous (fifEuclidIFSMap u F idx) :=
  ((euclidGraphHomeomorphProd q).symm.continuous.comp
    ((continuous_fifIFSMap hS hF idx).comp (euclidGraphHomeomorphProd q).continuous)).congr
    fun p ↦ by simp [fifEuclidIFSMap_def]

/-- Continuity of `fifWeightedIFSMap θ u F idx` on `WeightedGraphSpace q θ` for `0 < θ`. -/
theorem continuous_fifWeightedIFSMap {θ : ℝ} [Fact (0 < θ)]
    {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (idx : CellIndex N) : Continuous (fifWeightedIFSMap θ u F idx) :=
  ((weightedGraphHomeomorphProd q θ).symm.continuous.comp
    ((continuous_fifIFSMap hS hF idx).comp (weightedGraphHomeomorphProd q θ).continuous)).congr
    fun p ↦ by simp [fifWeightedIFSMap_def]

/-- Function-level Read–Bajraktarević operator gluing the local subcell branches
$y \mapsto F_{\mathrm{idx}}(u_{\mathrm{idx}}^{-1}(y), f(u_{\mathrm{idx}}^{-1}(y)))$ across
`subCell xNode` via `Set.piecewiseCover`. -/
noncomputable def fifRawOp (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (f : UnitCube q → ℝ) (x : UnitCube q) : ℝ :=
  Set.piecewiseCover (subCell xNode)
    (fun idx y ↦ F idx (cellInvMap uInv idx y) (f (cellInvMap uInv idx y))) f x

/-- Definitional unfolding of `fifRawOp`. -/
lemma fifRawOp_def (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (F : CellIndex N → UnitCube q → ℝ → ℝ) (f : UnitCube q → ℝ) (x : UnitCube q) :
    fifRawOp xNode uInv F f x =
      Set.piecewiseCover (subCell xNode)
        (fun idx y ↦ F idx (cellInvMap uInv idx y) (f (cellInvMap uInv idx y))) f x := by rfl

end IFSBranches

section RBOperatorAPI

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
  {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}

/-- Under `SatisfiesSubcellGluing`, `fifRawOp` evaluates on every subcell `subCell xNode idx` to
$F_{\mathrm{idx}}(u_{\mathrm{idx}}^{-1}(x), f(u_{\mathrm{idx}}^{-1}(x)))$ for
$f \in \mathcal{C}^*(I^q)$. -/
theorem fifRawOp_of_mem_subCell (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    {f : C(UnitCube q, ℝ)} (hf : f ∈ cornerInterpSet zData)
    {idx : CellIndex N} {x : UnitCube q} (hx : x ∈ subCell xNode idx) :
    fifRawOp xNode uInv F f x = F idx (cellInvMap uInv idx x) (f (cellInvMap uInv idx x)) :=
  Set.piecewiseCover_of_mem (fun i j _ hi hj ↦ hGlue f hf i j hi hj) hx

/-- Global continuity of `fifRawOp xNode uInv F f` on `UnitCube q` for every
$f \in \mathcal{C}^*(I^q)$. -/
theorem continuous_fifRawOp (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    {f : C(UnitCube q, ℝ)} (hf : f ∈ cornerInterpSet zData) :
    Continuous (fifRawOp xNode uInv F f) := by
  unfold fifRawOp
  refine Set.continuous_piecewiseCover_of_iUnion_eq_univ
    (g := fun idx y ↦ F idx (cellInvMap uInv idx y) (f (cellInvMap uInv idx y)))
    (isClosed_subCell xNode) hG.iUnion_subCell_eq_univ
    (fun i j _ hi hj ↦ hGlue f hf i j hi hj) fun idx ↦ ?_
  have hinv := hS.continuousOn_cellInvMap idx
  exact (hF.continuous_uncurry idx).comp_continuousOn
    (hinv.prodMk (f.continuous.comp_continuousOn hinv))

/-- The multivariate Read–Bajraktarević operator $T : \mathcal{C}^*(I^q) \to \mathcal{C}(I^q)$. -/
noncomputable def fifRBOperator (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData) :
    C(UnitCube q, ℝ) :=
  ⟨fifRawOp xNode uInv F f.1, continuous_fifRawOp hG hS hF hGlue f.2⟩

/-- Definitional unfolding of `fifRBOperator`. -/
lemma fifRBOperator_def (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (f : cornerInterpSet zData) :
    fifRBOperator hG hS hF hGlue f =
      ⟨fifRawOp xNode uInv F f.1, continuous_fifRawOp hG hS hF hGlue f.2⟩ := by rfl

/-- Pointwise evaluation of `fifRBOperator` as `fifRawOp`. -/
@[grind =]
lemma fifRBOperator_apply (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (f : cornerInterpSet zData) (x : UnitCube q) :
    fifRBOperator hG hS hF hGlue f x = fifRawOp xNode uInv F f.1 x := by rfl

/-- Subcell evaluation formula for `fifRBOperator`. -/
theorem fifRBOperator_apply_of_mem_subCell (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData)
    {idx : CellIndex N} {x : UnitCube q} (hx : x ∈ subCell xNode idx) :
    fifRBOperator hG hS hF hGlue f x =
      F idx (cellInvMap uInv idx x) (f.1 (cellInvMap uInv idx x)) :=
  fifRawOp_of_mem_subCell hGlue f.2 hx

/-- Evaluation of `fifRBOperator` along `cellMap u idx`. -/
@[simp]
theorem fifRBOperator_cellMap (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData)
    (idx : CellIndex N) (x : UnitCube q) :
    fifRBOperator hG hS hF hGlue f (cellMap u idx x) = F idx x (f.1 x) := by
  rw [fifRBOperator_apply_of_mem_subCell hG hS hF hGlue f (hS.cellMap_mem_subCell idx x),
    hS.cellInvMap_cellMap idx x]

end RBOperatorAPI
end OperatorAndGluing

/-! ### 2. Grid Interpolation Invariance of $T$ and Bivariate Seam Counterexample -/

section GridInvarianceAndCounterexample
section MultivariateGridInvariance

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
  {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}

/-- **Grid Interpolation Invariance of the Read–Bajraktarević Operator**: $Tf \in
\mathcal{C}^{**}(I^q)$ for every $f \in \mathcal{C}^*(I^q)$. -/
theorem fifRBOperator_mem_gridInterpSet (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData) :
    fifRBOperator hG hS hF hGlue f ∈ gridInterpSet xNode zData := by
  rw [mem_gridInterpSet_iff]; intro m
  obtain ⟨idx, hmem⟩ := hG.exists_mem_subCell (gridPoint xNode m)
  obtain ⟨ε, rfl⟩ := (hG.gridPoint_mem_subCell_iff m idx).mp hmem
  rw [fifRBOperator_apply_of_mem_subCell hG hS hF hGlue f hmem,
    hS.cellInvMap_gridPoint_cellEndpointNode idx ε, mem_cornerInterpSet_iff.mp f.2 ε,
    hF.corner_eq idx ε]

/-- Every image $Tf$ of $f \in \mathcal{C}^*(I^q)$ belongs back to $\mathcal{C}^*(I^q)$. -/
theorem fifRBOperator_mem_cornerInterpSet (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData) :
    fifRBOperator hG hS hF hGlue f ∈ cornerInterpSet zData :=
  hG.gridInterpSet_subset_cornerInterpSet zData (fifRBOperator_mem_gridInterpSet hG hS hF hGlue f)

/-- Bundled Read–Bajraktarević operator $T : \mathcal{C}^*(I^q) \to \mathcal{C}^{**}(I^q)$. -/
noncomputable def fifRBToGrid (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData) :
    gridInterpSet xNode zData :=
  ⟨fifRBOperator hG hS hF hGlue f, fifRBOperator_mem_gridInterpSet hG hS hF hGlue f⟩

/-- Coercing `fifRBToGrid` to `C(UnitCube q, ℝ)` recovers `fifRBOperator`. -/
@[simp, norm_cast, grind =]
lemma coe_fifRBToGrid (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (f : cornerInterpSet zData) :
    (fifRBToGrid hG hS hF hGlue f : C(UnitCube q, ℝ)) = fifRBOperator hG hS hF hGlue f := by rfl

/-- Self-map $T : \mathcal{C}^*(I^q) \to \mathcal{C}^*(I^q)$. -/
noncomputable def fifRBSelfCorner (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : cornerInterpSet zData) :
    cornerInterpSet zData :=
  ⟨fifRBOperator hG hS hF hGlue f, fifRBOperator_mem_cornerInterpSet hG hS hF hGlue f⟩

/-- Coercing `fifRBSelfCorner` to `C(UnitCube q, ℝ)` recovers `fifRBOperator`. -/
@[simp, norm_cast, grind =]
lemma coe_fifRBSelfCorner (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (f : cornerInterpSet zData) :
    (fifRBSelfCorner hG hS hF hGlue f : C(UnitCube q, ℝ)) = fifRBOperator hG hS hF hGlue f := by rfl

/-- Self-map $T : \mathcal{C}^{**}(I^q) \to \mathcal{C}^{**}(I^q)$. -/
noncomputable def fifRBSelfGrid (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (f : gridInterpSet xNode zData) :
    gridInterpSet xNode zData :=
  fifRBToGrid hG hS hF hGlue ⟨f.1, hG.gridInterpSet_subset_cornerInterpSet zData f.2⟩

/-- Coercing `fifRBSelfGrid` to `C(UnitCube q, ℝ)` agrees with `fifRBOperator`. -/
@[simp, norm_cast, grind =]
lemma coe_fifRBSelfGrid (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (f : gridInterpSet xNode zData) :
    (fifRBSelfGrid hG hS hF hGlue f : C(UnitCube q, ℝ)) =
      fifRBOperator hG hS hF hGlue ⟨f.1, hG.gridInterpSet_subset_cornerInterpSet zData f.2⟩ := by
  rfl

/-- Every iterate $T^n$ ($n \ge 1$) maps $\mathcal{C}^*(I^q)$ into $\mathcal{C}^{**}(I^q)$. -/
theorem coe_iterate_fifRBSelfCorner_mem_gridInterpSet (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) {n : ℕ} (hn : 1 ≤ n)
    (f : cornerInterpSet zData) :
    (((fifRBSelfCorner hG hS hF hGlue)^[n] f : cornerInterpSet zData) : C(UnitCube q, ℝ)) ∈
      gridInterpSet xNode zData := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, Function.iterate_succ_apply', coe_fifRBSelfCorner]
  exact fifRBOperator_mem_gridInterpSet hG hS hF hGlue _

/-- Iterate compatibility between `fifRBSelfGrid` and `fifRBSelfCorner` for all $n \in \mathbb{N}$.
-/
theorem coe_iterate_fifRBSelfGrid (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (n : ℕ) (f : gridInterpSet xNode zData) :
    (((fifRBSelfGrid hG hS hF hGlue)^[n] f : gridInterpSet xNode zData) : C(UnitCube q, ℝ)) =
      (((fifRBSelfCorner hG hS hF hGlue)^[n]
        ⟨f.1, hG.gridInterpSet_subset_cornerInterpSet zData f.2⟩ : cornerInterpSet zData) :
        C(UnitCube q, ℝ)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', coe_fifRBSelfGrid, coe_fifRBSelfCorner]
    congr 1; exact Subtype.ext ih

end MultivariateGridInvariance

/-- **Univariate Read–Bajraktarević Operator** ($q = 1$), requiring no subcell gluing hypothesis. -/
noncomputable def fifRBOperatorDimOne {N : Fin 1 → ℕ}
    {xNode : ∀ k : Fin 1, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k : Fin 1, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k : Fin 1, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube 1 → ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (f : cornerInterpSet zData) : C(UnitCube 1, ℝ) :=
  fifRBOperator hG hS hF (satisfiesSubcellGluing_of_dim_one hG hS hF) f

/-- **Unconditional Univariate Grid Interpolation Lemma** ($q = 1$). -/
theorem fifRBOperator_dim_one_mem_gridInterpSet {N : Fin 1 → ℕ}
    {xNode : ∀ k : Fin 1, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k : Fin 1, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k : Fin 1, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube 1 → ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (f : cornerInterpSet zData) :
    fifRBOperatorDimOne hG hS hF f ∈ gridInterpSet xNode zData :=
  fifRBOperator_mem_gridInterpSet hG hS hF (satisfiesSubcellGluing_of_dim_one hG hS hF) f

/-- Subdivision count $N = (2, 2)$ for the uniform $2 \times 2$ dyadic grid on $I^2$. -/
abbrev dyadicBivariateCount : Fin 2 → ℕ := fun _ ↦ 2

/-- Coordinate nodes $0, 1/2, 1$ of the uniform $2 \times 2$ dyadic grid on $I^2$. -/
noncomputable def dyadicBivariateNode (_ : Fin 2) (j : Fin 3) : unitInterval :=
  if (j : ℕ) = 0 then 0 else if (j : ℕ) = 1 then ⟨1 / 2, by norm_num⟩ else 1

/-- The uniform $2 \times 2$ dyadic grid on $I^2$ satisfies `IsGridPartition`. -/
theorem isGridPartition_dyadicBivariate :
    IsGridPartition dyadicBivariateCount dyadicBivariateNode := by
  rw [isGridPartition_iff]
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ rfl, fun _ ↦ rfl, fun k i j hij ↦ ?_⟩
  change (dyadicBivariateNode k i : ℝ) < (dyadicBivariateNode k j : ℝ)
  fin_cases i <;> fin_cases j <;> simp_all [dyadicBivariateNode]; norm_num

private lemma unitQuad_bounds_and_lip (a b : unitInterval) :
    (0 ≤ (a : ℝ) * (1 - (a : ℝ)) ∧ (a : ℝ) * (1 - (a : ℝ)) ≤ 1 / 4) ∧
      |(a : ℝ) * (1 - (a : ℝ)) - (b : ℝ) * (1 - (b : ℝ))| ≤ |(a : ℝ) - (b : ℝ)| := by
  refine ⟨⟨mul_nonneg a.2.1 (sub_nonneg.mpr a.2.2), by nlinarith [sq_nonneg (2 * (a : ℝ) - 1)]⟩,
    ?_⟩
  rw [show (a : ℝ) * (1 - (a : ℝ)) - (b : ℝ) * (1 - (b : ℝ)) =
      ((a : ℝ) - (b : ℝ)) * (1 - (a : ℝ) - (b : ℝ)) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [a.2.2, b.2.2], by linarith [a.2.1, b.2.1]⟩)

private lemma continuous_bivarCoord (k : Fin 2) :
    Continuous (fun p : UnitCube 2 × ℝ ↦ (p.1 k : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)

/-- Smooth vertical map family on the $2 \times 2$ dyadic grid of $I^2$. -/
noncomputable def bivariateSeamVerticalMap (idx : CellIndex dyadicBivariateCount)
    (x : UnitCube 2) (z : ℝ) : ℝ :=
  if idx 0 = 0 ∧ idx 1 = 0 then (1 / 4 : ℝ) * z + (x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ)
  else (1 / 4 : ℝ) * z

/-- `bivariateSeamVerticalMap` satisfies `SatisfiesCornerJoinUp` for zero interpolation data. -/
theorem satisfiesCornerJoinUp_bivariateSeamVerticalMap :
    SatisfiesCornerJoinUp (0 : NodeIndex dyadicBivariateCount → ℝ) bivariateSeamVerticalMap := by
  refine ⟨fun idx ↦ ?_, fun idx ε ↦ ?_⟩
  · unfold Function.uncurry bivariateSeamVerticalMap; split_ifs
    · exact (continuous_const.mul continuous_snd).add
        (((continuous_bivarCoord 0).mul (continuous_const.sub (continuous_bivarCoord 0))).mul
          (continuous_bivarCoord 1))
    · exact continuous_const.mul continuous_snd
  · simp only [Pi.zero_apply, bivariateSeamVerticalMap]; split_ifs
    · cases h : ε 0 <;> simp [cornerPoint_apply, h]
    · ring

/-- Every branch of `bivariateSeamVerticalMap` is horizontally $1$-Lipschitz in each coordinate and
vertically $(1/4)$-contractive. -/
theorem abs_sub_bivariateSeamVerticalMap_le (idx : CellIndex dyadicBivariateCount)
    (x y : UnitCube 2) (z₁ z₂ : ℝ) :
    |bivariateSeamVerticalMap idx x z₁ - bivariateSeamVerticalMap idx y z₂| ≤
      (∑ k : Fin 2, 1 * |(x k : ℝ) - (y k : ℝ)|) + (1 / 4 : ℝ) * |z₁ - z₂| := by
  rw [Fin.sum_univ_two]; simp only [one_mul, bivariateSeamVerticalMap]
  split_ifs with hcell
  · obtain ⟨_, hlip0⟩ := unitQuad_bounds_and_lip (x 0) (y 0)
    have hpoly : |(x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ) -
        (y 0 : ℝ) * (1 - (y 0 : ℝ)) * (y 1 : ℝ)| ≤
        |(x 0 : ℝ) - (y 0 : ℝ)| + |(x 1 : ℝ) - (y 1 : ℝ)| := by
      have hdecomp : (x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ) -
          (y 0 : ℝ) * (1 - (y 0 : ℝ)) * (y 1 : ℝ) =
          ((x 0 : ℝ) * (1 - (x 0 : ℝ)) - (y 0 : ℝ) * (1 - (y 0 : ℝ))) * (x 1 : ℝ) +
            (y 0 : ℝ) * (1 - (y 0 : ℝ)) * ((x 1 : ℝ) - (y 1 : ℝ)) := by ring
      rw [hdecomp]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (x 1).2.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (x 1).2.2).trans hlip0
      · obtain ⟨⟨hy_nn, hy_le⟩, _⟩ := unitQuad_bounds_and_lip (y 0) (x 0)
        rw [abs_mul, abs_of_nonneg hy_nn]; nlinarith [abs_nonneg ((x 1 : ℝ) - (y 1 : ℝ))]
    rw [show (1 / 4 : ℝ) * z₁ + (x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ) -
        ((1 / 4 : ℝ) * z₂ + (y 0 : ℝ) * (1 - (y 0 : ℝ)) * (y 1 : ℝ)) =
        ((x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ) - (y 0 : ℝ) * (1 - (y 0 : ℝ)) * (y 1 : ℝ)) +
          (1 / 4 : ℝ) * (z₁ - z₂) by ring]
    refine (abs_add_le _ _).trans (add_le_add hpoly ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  · rw [show (1 / 4 : ℝ) * z₁ - (1 / 4 : ℝ) * z₂ = (1 / 4 : ℝ) * (z₁ - z₂) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [abs_nonneg ((x 0 : ℝ) - (y 0 : ℝ)), abs_nonneg ((x 1 : ℝ) - (y 1 : ℝ))]

private lemma seamMinusCoord_mem (n : ℕ) : (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (n : ℝ) + 4)]⟩

private lemma seamPlusCoord_mem (n : ℕ) : (1 / 2 : ℝ) + 1 / ((n : ℝ) + 4) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (n : ℝ) + 4)], by linarith⟩

private lemma dyadicSubInterval_iff (k : Fin 2) (i : Fin 2) (t : unitInterval) :
    t ∈ subInterval dyadicBivariateNode k i ↔
      (if i = 0 then (0 : ℝ) else 1 / 2) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (if i = 0 then (1 / 2 : ℝ) else 1) := by
  rw [mem_subInterval_iff_coe]; fin_cases i <;> simp [dyadicBivariateNode]

/-- **Bivariate Seam-Discontinuity Counterexample**: on $I^2$ with the uniform $2 \times 2$ dyadic
grid and canonical affine subinterval contractions, `bivariateSeamVerticalMap` satisfies corner
join-up, horizontal Lipschitz continuity, and vertical contraction factor $1/4$, yet the local
branches for $f \equiv 0$ disagree at $(1/4, 1/2)$ and `fifRawOp` is discontinuous on $I^2$. -/
theorem exists_bivariate_discontinuous_fifRawOp :
    let N := dyadicBivariateCount; let xNode := dyadicBivariateNode
    let u := affineSubMap xNode; let uInv := affineSubInvMap xNode; let μ := affineSubScale xNode
    let zData : NodeIndex N → ℝ := 0; let F := bivariateSeamVerticalMap
    IsGridPartition N xNode ∧ IsSubintervalSystem xNode u uInv μ ∧ SatisfiesCornerJoinUp zData F ∧
      (∀ idx x y z₁ z₂, |F idx x z₁ - F idx y z₂| ≤
        (∑ k : Fin 2, 1 * |(x k : ℝ) - (y k : ℝ)|) + (1 / 4 : ℝ) * |z₁ - z₂|) ∧
      (0 : C(UnitCube 2, ℝ)) ∈ cornerInterpSet zData ∧
      (∃ (idx₁ idx₂ : CellIndex N) (p : UnitCube 2),
        p ∈ subCell xNode idx₁ ∧ p ∈ subCell xNode idx₂ ∧
        F idx₁ (cellInvMap uInv idx₁ p) 0 = 1 / 4 ∧ F idx₂ (cellInvMap uInv idx₂ p) 0 = 0) ∧
      ¬ SatisfiesSubcellGluing xNode uInv zData F ∧
      ¬ Continuous (fifRawOp xNode uInv F (0 : C(UnitCube 2, ℝ))) := by
  dsimp only
  have hG := isGridPartition_dyadicBivariate
  have hS := isSubintervalSystem_affine hG
  have hF := satisfiesCornerJoinUp_bivariateSeamVerticalMap
  have h0_mem : (0 : C(UnitCube 2, ℝ)) ∈ cornerInterpSet (0 : NodeIndex dyadicBivariateCount → ℝ) :=
    mem_cornerInterpSet_iff.mpr fun _ ↦ rfl
  let idx₀₀ : CellIndex dyadicBivariateCount := fun _ ↦ 0
  let idx₀₁ : CellIndex dyadicBivariateCount := fun k ↦ if k = 0 then 0 else 1
  let p : UnitCube 2 := ![⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
  have hp₀₀ : p ∈ subCell dyadicBivariateNode idx₀₀ := by
    rw [mem_subCell_iff, Fin.forall_fin_two, dyadicSubInterval_iff, dyadicSubInterval_iff]
    simp [p, idx₀₀]; norm_num
  have hp₀₁ : p ∈ subCell dyadicBivariateNode idx₀₁ := by
    rw [mem_subCell_iff, Fin.forall_fin_two, dyadicSubInterval_iff, dyadicSubInterval_iff]
    simp [p, idx₀₁]; norm_num
  have hval₀₀ : bivariateSeamVerticalMap idx₀₀
      (cellInvMap (affineSubInvMap dyadicBivariateNode) idx₀₀ p) 0 = 1 / 4 := by
    have hc0 : (cellInvMap (affineSubInvMap dyadicBivariateNode) idx₀₀ p 0 : ℝ) = 1 / 2 := by
      rw [cellInvMap_apply, affineSubInvMap_def, Set.coe_projIcc]
      simp [affineSubScale_apply, p, idx₀₀, dyadicBivariateNode]; norm_num
    have hc1 : (cellInvMap (affineSubInvMap dyadicBivariateNode) idx₀₀ p 1 : ℝ) = 1 := by
      rw [cellInvMap_apply, affineSubInvMap_def, Set.coe_projIcc]
      simp [affineSubScale_apply, p, idx₀₀, dyadicBivariateNode]
    simp only [bivariateSeamVerticalMap, idx₀₀, and_self, ↓reduceIte, hc0, hc1]; norm_num
  have hval₀₁ : bivariateSeamVerticalMap idx₀₁
      (cellInvMap (affineSubInvMap dyadicBivariateNode) idx₀₁ p) 0 = 0 := by
    have hne1 : idx₀₁ 1 ≠ 0 := by decide
    simp [bivariateSeamVerticalMap, hne1]
  have hnot_glue : ¬ SatisfiesSubcellGluing dyadicBivariateNode
      (affineSubInvMap dyadicBivariateNode) 0 bivariateSeamVerticalMap := fun hgl ↦ by
    have heq := hgl (0 : C(UnitCube 2, ℝ)) h0_mem idx₀₀ idx₀₁ hp₀₀ hp₀₁
    simp only [ContinuousMap.zero_apply] at heq; rw [hval₀₀, hval₀₁] at heq; norm_num at heq
  refine ⟨hG, hS, hF, abs_sub_bivariateSeamVerticalMap_le, h0_mem,
    ⟨idx₀₀, idx₀₁, p, hp₀₀, hp₀₁, hval₀₀, hval₀₁⟩, hnot_glue, ?_⟩
  intro hcont
  let qMinus : ℕ → UnitCube 2 := fun n ↦
    ![⟨1 / 4, by norm_num⟩, ⟨1 / 2 - 1 / ((n : ℝ) + 4), seamMinusCoord_mem n⟩]
  let qPlus : ℕ → UnitCube 2 := fun n ↦
    ![⟨1 / 4, by norm_num⟩, ⟨1 / 2 + 1 / ((n : ℝ) + 4), seamPlusCoord_mem n⟩]
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr
      fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
  have ht_minus : Tendsto qMinus atTop (nhds p) := by
    rw [tendsto_pi_nhds, Fin.forall_fin_two, tendsto_subtype_rng, tendsto_subtype_rng]
    exact ⟨tendsto_const_nhds,
      by simpa [qMinus, p] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv_tendsto⟩
  have ht_plus : Tendsto qPlus atTop (nhds p) := by
    rw [tendsto_pi_nhds, Fin.forall_fin_two, tendsto_subtype_rng, tendsto_subtype_rng]
    exact ⟨tendsto_const_nhds,
      by simpa [qPlus, p] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv_tendsto⟩
  have hraw_minus : ∀ n : ℕ, fifRawOp dyadicBivariateNode (affineSubInvMap dyadicBivariateNode)
      bivariateSeamVerticalMap (0 : C(UnitCube 2, ℝ)) (qMinus n) =
      (1 / 2 : ℝ) * (1 / 2 - 1 / ((n : ℝ) + 4)) := fun n ↦ by
    have hn_pos : 0 < 1 / ((n : ℝ) + 4) := by positivity
    have hmem₀₀ : qMinus n ∈ subCell dyadicBivariateNode idx₀₀ := by
      rw [mem_subCell_iff, Fin.forall_fin_two, dyadicSubInterval_iff, dyadicSubInterval_iff]
      refine ⟨by simp [qMinus, idx₀₀]; norm_num, ?_⟩
      simp only [idx₀₀, ↓reduceIte]
      exact ⟨(qMinus n 1).2.1, by change 1 / 2 - 1 / ((n : ℝ) + 4) ≤ 1 / 2; linarith⟩
    have hunique : ∀ j : CellIndex dyadicBivariateCount,
        qMinus n ∈ subCell dyadicBivariateNode j → j = idx₀₀ := fun j hj ↦ by
      rw [mem_subCell_iff, Fin.forall_fin_two] at hj; funext k
      have hk_pair : j 0 = 0 ∧ j 1 = 0 := by
        refine ⟨?_, ?_⟩
        · have hj0 := ((dyadicSubInterval_iff 0 (j 0) (qMinus n 0)).mp hj.1).1
          by_contra hne0; simp [hne0, qMinus] at hj0; norm_num at hj0
        · have hj1 := ((dyadicSubInterval_iff 1 (j 1) (qMinus n 1)).mp hj.2).1
          by_contra hne1; simp only [hne1, ↓reduceIte] at hj1
          change 1 / 2 ≤ 1 / 2 - 1 / ((n : ℝ) + 4) at hj1; linarith
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · exact hk_pair.1
      · exact hk_pair.2
    rw [fifRawOp_def, Set.piecewiseCover_def]
    split_ifs with hex
    · rw [hunique hex.choose hex.choose_spec]
      have hc0 : (cellInvMap (affineSubInvMap dyadicBivariateNode) idx₀₀ (qMinus n) 0 : ℝ) =
          1 / 2 := by
        rw [cellInvMap_apply, affineSubInvMap_def, Set.coe_projIcc]
        simp [affineSubScale_apply, qMinus, idx₀₀, dyadicBivariateNode]; norm_num
      have hc1 : (cellInvMap (affineSubInvMap dyadicBivariateNode) idx₀₀ (qMinus n) 1 : ℝ) =
          2 * (1 / 2 - 1 / ((n : ℝ) + 4)) := by
        have hb0 : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 4) := (qMinus n 1).2.1
        rw [cellInvMap_apply, affineSubInvMap_def, Set.coe_projIcc]
        simp only [affineSubScale_apply, idx₀₀, dyadicBivariateNode, Fin.val_castSucc,
          Fin.val_zero, ↓reduceIte, Icc.coe_zero, sub_zero, Fin.val_succ, zero_add,
          one_ne_zero]
        have hqm : (qMinus n 1 : ℝ) = 1 / 2 - 1 / ((n : ℝ) + 4) := rfl
        rw [hqm, show (1 / 2 - 1 / ((n : ℝ) + 4)) / (1 / 2) =
          2 * (1 / 2 - 1 / ((n : ℝ) + 4)) by ring,
          min_eq_right (by linarith), max_eq_right (by linarith)]
      simp only [ContinuousMap.zero_apply, bivariateSeamVerticalMap, idx₀₀, and_self, ↓reduceIte,
        hc0, hc1]; ring
    · exact False.elim (hex ⟨idx₀₀, hmem₀₀⟩)
  have hraw_plus : ∀ n : ℕ, fifRawOp dyadicBivariateNode (affineSubInvMap dyadicBivariateNode)
      bivariateSeamVerticalMap (0 : C(UnitCube 2, ℝ)) (qPlus n) = 0 := fun n ↦ by
    have hn_pos : 0 < 1 / ((n : ℝ) + 4) := by positivity
    have hmem₀₁ : qPlus n ∈ subCell dyadicBivariateNode idx₀₁ := by
      rw [mem_subCell_iff, Fin.forall_fin_two, dyadicSubInterval_iff, dyadicSubInterval_iff]
      refine ⟨by simp [qPlus, idx₀₁]; norm_num, ?_⟩
      simp only [idx₀₁, one_ne_zero, ↓reduceIte]
      exact ⟨by change 1 / 2 ≤ 1 / 2 + 1 / ((n : ℝ) + 4); linarith, (qPlus n 1).2.2⟩
    have hnot0 : ∀ j : CellIndex dyadicBivariateCount,
        qPlus n ∈ subCell dyadicBivariateNode j → j 1 ≠ 0 := fun j hj h0 ↦ by
      rw [mem_subCell_iff] at hj
      have hj1 := ((dyadicSubInterval_iff 1 (j 1) (qPlus n 1)).mp (hj 1)).2
      rw [h0] at hj1
      change 1 / 2 + 1 / ((n : ℝ) + 4) ≤ (if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 1) at hj1
      simp at hj1; linarith
    rw [fifRawOp_def, Set.piecewiseCover_def]
    split_ifs with hex
    · have hne1 := hnot0 hex.choose hex.choose_spec
      simp [bivariateSeamVerticalMap, hne1]
    · exact False.elim (hex ⟨idx₀₁, hmem₀₁⟩)
  have hlim_minus : Tendsto (fun n ↦ fifRawOp dyadicBivariateNode
      (affineSubInvMap dyadicBivariateNode) bivariateSeamVerticalMap
      (0 : C(UnitCube 2, ℝ)) (qMinus n)) atTop (nhds (1 / 4 : ℝ)) := by
    simp only [hraw_minus]
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 - 0) by norm_num]
    exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv_tendsto)
  have hlim_plus : Tendsto (fun n ↦ fifRawOp dyadicBivariateNode
      (affineSubInvMap dyadicBivariateNode) bivariateSeamVerticalMap
      (0 : C(UnitCube 2, ℝ)) (qPlus n)) atTop (nhds (0 : ℝ)) := by
    simp only [hraw_plus]; exact tendsto_const_nhds
  have heq_minus : fifRawOp dyadicBivariateNode (affineSubInvMap dyadicBivariateNode)
      bivariateSeamVerticalMap (0 : C(UnitCube 2, ℝ)) p = 1 / 4 :=
    tendsto_nhds_unique ((hcont.tendsto p).comp ht_minus) hlim_minus
  have heq_plus : fifRawOp dyadicBivariateNode (affineSubInvMap dyadicBivariateNode)
      bivariateSeamVerticalMap (0 : C(UnitCube 2, ℝ)) p = 0 :=
    tendsto_nhds_unique ((hcont.tendsto p).comp ht_plus) hlim_plus
  linarith

end GridInvarianceAndCounterexample

/-! ### 3. Multivariate Fractal Interpolation via Matkowski Contractions -/

section MatkowskiFIF

/-- Uniform Matkowski $\varphi$-contraction hypothesis on the vertical maps $F_{\mathrm{idx}}$. -/
def IsVerticalPhiContraction {q : ℕ} {N : Fin q → ℕ}
    (φ : ℝ → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) : Prop :=
  IsComparisonFunction φ ∧
    ∀ (idx : CellIndex N) (x : UnitCube q) (z₁ z₂ : ℝ), |F idx x z₁ - F idx x z₂| ≤ φ |z₁ - z₂|

/-- Definitional unfolding of `IsVerticalPhiContraction`. -/
lemma isVerticalPhiContraction_def {q : ℕ} {N : Fin q → ℕ}
    (φ : ℝ → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) :
    IsVerticalPhiContraction φ F = (IsComparisonFunction φ ∧
      ∀ (idx : CellIndex N) (x : UnitCube q) (z₁ z₂ : ℝ),
        |F idx x z₁ - F idx x z₂| ≤ φ |z₁ - z₂|) := by rfl

/-- Characterization of `IsVerticalPhiContraction`. -/
@[grind =]
lemma isVerticalPhiContraction_iff {q : ℕ} {N : Fin q → ℕ}
    {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ} :
    IsVerticalPhiContraction φ F ↔ IsComparisonFunction φ ∧
      ∀ (idx : CellIndex N) (x : UnitCube q) (z₁ z₂ : ℝ),
        |F idx x z₁ - F idx x z₂| ≤ φ |z₁ - z₂| := by rfl

/-- Extract `IsComparisonFunction φ` from `IsVerticalPhiContraction φ F`. -/
lemma IsVerticalPhiContraction.isComparisonFunction {q : ℕ} {N : Fin q → ℕ}
    {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hV : IsVerticalPhiContraction φ F) : IsComparisonFunction φ := hV.1

/-- Vertical $\varphi$-contraction bound on `F idx`. -/
lemma IsVerticalPhiContraction.abs_sub_le {q : ℕ} {N : Fin q → ℕ}
    {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hV : IsVerticalPhiContraction φ F) (idx : CellIndex N) (x : UnitCube q) (z₁ z₂ : ℝ) :
    |F idx x z₁ - F idx x z₂| ≤ φ |z₁ - z₂| := hV.2 idx x z₁ z₂

section MultivariateMatkowski

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
  {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ} {φ : ℝ → ℝ}

/-- Uniform distance contraction $d_{\mathcal{C}}(Tg, Th) \le \varphi(d_{\mathcal{C}}(g, h))$ on
$\mathcal{C}^*(I^q)$. -/
theorem dist_fifRBOperator_le_phi (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F)
    (g h : cornerInterpSet zData) :
    dist (fifRBOperator hG hS hF hGlue g) (fifRBOperator hG hS hF hGlue h) ≤ φ (dist g h) := by
  obtain ⟨x₀, hx₀_dist⟩ :=
    exists_mem_dist_eq_abs_sub (fifRBOperator hG hS hF hGlue g) (fifRBOperator hG hS hF hGlue h)
  obtain ⟨idx, hx₀_mem⟩ := hG.exists_mem_subCell x₀
  rw [hx₀_dist, fifRBOperator_apply_of_mem_subCell hG hS hF hGlue g hx₀_mem,
    fifRBOperator_apply_of_mem_subCell hG hS hF hGlue h hx₀_mem]
  exact (hV.abs_sub_le idx _ _ _).trans (hV.isComparisonFunction.monotoneOn (abs_nonneg _)
    dist_nonneg (Subtype.dist_eq g h ▸ abs_sub_apply_le_dist g.1 h.1 (cellInvMap uInv idx x₀)))

/-- The Read–Bajraktarević operator on $\mathcal{C}^*(I^q)$ is a Matkowski $\varphi$-contraction. -/
theorem isPhiContraction_fifRBSelfCorner (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    IsPhiContraction φ (fifRBSelfCorner hG hS hF hGlue) :=
  ⟨hV.isComparisonFunction, fun g h ↦ by
    simpa only [Subtype.dist_eq, coe_fifRBSelfCorner] using
      dist_fifRBOperator_le_phi hG hS hF hGlue hV g h⟩

/-- The Read–Bajraktarević operator on $\mathcal{C}^{**}(I^q)$ is a Matkowski $\varphi$-contraction.
-/
theorem isPhiContraction_fifRBSelfGrid (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    IsPhiContraction φ (fifRBSelfGrid hG hS hF hGlue) :=
  ⟨hV.isComparisonFunction, fun g h ↦ by
    simpa only [Subtype.dist_eq, coe_fifRBSelfGrid] using
      dist_fifRBOperator_le_phi hG hS hF hGlue hV
        ⟨g.1, hG.gridInterpSet_subset_cornerInterpSet zData g.2⟩
        ⟨h.1, hG.gridInterpSet_subset_cornerInterpSet zData h.2⟩⟩

/-- **Existence and Uniqueness of the Matkowski Multivariate FIF**: $T$ admits a unique fixed point
$f^* \in \mathcal{C}^*(I^q)$. -/
theorem existsUnique_matkowskiFIF (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    ∃! fStar : C(UnitCube q, ℝ),
      ∃ hf : fStar ∈ cornerInterpSet zData, fifRBOperator hG hS hF hGlue ⟨fStar, hf⟩ = fStar := by
  let _ : Nonempty (cornerInterpSet zData) := (nonempty_cornerInterpSet zData).to_subtype
  obtain ⟨⟨fStar, hfStar⟩, hfp, huniq⟩ :=
    (isPhiContraction_fifRBSelfCorner hG hS hF hGlue hV).existsUnique_fixedPt
  exact ⟨fStar, ⟨hfStar, congr_arg Subtype.val hfp⟩, fun g ⟨hg, hg_fp⟩ ↦
    congr_arg Subtype.val (huniq ⟨g, hg⟩ (Subtype.ext hg_fp))⟩

/-- The Matkowski multivariate fractal interpolation function $f^* \in \mathcal{C}(I^q)$. -/
noncomputable def matkowskiFIF (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    C(UnitCube q, ℝ) :=
  (existsUnique_matkowskiFIF hG hS hF hGlue hV).choose

/-- Definitional unfolding of `matkowskiFIF`. -/
lemma matkowskiFIF_def (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (hV : IsVerticalPhiContraction φ F) :
    matkowskiFIF hG hS hF hGlue hV = (existsUnique_matkowskiFIF hG hS hF hGlue hV).choose := by rfl

/-- `matkowskiFIF` belongs to $\mathcal{C}^*(I^q)$. -/
theorem matkowskiFIF_mem_cornerInterpSet (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    matkowskiFIF hG hS hF hGlue hV ∈ cornerInterpSet zData :=
  (existsUnique_matkowskiFIF hG hS hF hGlue hV).choose_spec.1.choose

/-- Fixed-point equation $Tf^* = f^*$ for `matkowskiFIF`. -/
@[simp]
theorem fifRBOperator_matkowskiFIF (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    fifRBOperator hG hS hF hGlue
      ⟨matkowskiFIF hG hS hF hGlue hV, matkowskiFIF_mem_cornerInterpSet hG hS hF hGlue hV⟩ =
      matkowskiFIF hG hS hF hGlue hV :=
  (existsUnique_matkowskiFIF hG hS hF hGlue hV).choose_spec.1.choose_spec

/-- Uniqueness characterization of `matkowskiFIF`. -/
theorem eq_matkowskiFIF_of_fixedPt (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F)
    {g : C(UnitCube q, ℝ)} (hg : g ∈ cornerInterpSet zData)
    (hfp : fifRBOperator hG hS hF hGlue ⟨g, hg⟩ = g) :
    g = matkowskiFIF hG hS hF hGlue hV :=
  (existsUnique_matkowskiFIF hG hS hF hGlue hV).choose_spec.2 g ⟨hg, hfp⟩

/-- Full-grid interpolation: `matkowskiFIF` belongs to $\mathcal{C}^{**}(I^q)$. -/
theorem matkowskiFIF_mem_gridInterpSet (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    matkowskiFIF hG hS hF hGlue hV ∈ gridInterpSet xNode zData := by
  rw [← fifRBOperator_matkowskiFIF hG hS hF hGlue hV]
  exact fifRBOperator_mem_gridInterpSet hG hS hF hGlue _

/-- Exact node interpolation $f^*(x_{1, m_1}, \dots, x_{q, m_q}) = z_m$ at every grid vertex. -/
@[simp]
theorem matkowskiFIF_gridPoint (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F)
    (m : NodeIndex N) : matkowskiFIF hG hS hF hGlue hV (gridPoint xNode m) = zData m :=
  mem_gridInterpSet_iff.mp (matkowskiFIF_mem_gridInterpSet hG hS hF hGlue hV) m

/-- Self-referential functional equation $f^*(u_{\mathrm{idx}}(x)) = F_{\mathrm{idx}}(x, f^*(x))$.
-/
@[simp]
theorem matkowskiFIF_cellMap (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F)
    (idx : CellIndex N) (x : UnitCube q) :
    matkowskiFIF hG hS hF hGlue hV (cellMap u idx x) =
      F idx x (matkowskiFIF hG hS hF hGlue hV x) := by
  have hfp := DFunLike.congr_fun (fifRBOperator_matkowskiFIF hG hS hF hGlue hV) (cellMap u idx x)
  rw [fifRBOperator_cellMap] at hfp; exact hfp.symm

/-- **Graph Invariance of the Matkowski FIF**:
$\mathcal{G}(f^*) = \bigcup_{\mathrm{idx}} \Omega_{\mathrm{idx}}(\mathcal{G}(f^*))$. -/
theorem graphSet_matkowskiFIF_eq_iUnion (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (hF : SatisfiesCornerJoinUp zData F)
    (hGlue : SatisfiesSubcellGluing xNode uInv zData F) (hV : IsVerticalPhiContraction φ F) :
    graphSet (matkowskiFIF hG hS hF hGlue hV) =
      ⋃ idx : CellIndex N, fifIFSMap u F idx '' graphSet (matkowskiFIF hG hS hF hGlue hV) := by
  ext ⟨y, z⟩
  simp only [mem_graphSet_iff, mem_iUnion, mem_image, Prod.exists, fifIFSMap_apply, Prod.mk.injEq]
  constructor
  · rintro rfl; obtain ⟨idx, hy⟩ := hG.exists_mem_subCell y
    refine ⟨idx, cellInvMap uInv idx y, matkowskiFIF hG hS hF hGlue hV (cellInvMap uInv idx y),
      rfl, hS.cellMap_cellInvMap_of_mem hy, ?_⟩
    rw [← matkowskiFIF_cellMap hG hS hF hGlue hV idx, hS.cellMap_cellInvMap_of_mem hy]
  · rintro ⟨idx, x, _, rfl, rfl, rfl⟩; exact (matkowskiFIF_cellMap hG hS hF hGlue hV idx x).symm

end MultivariateMatkowski

/-- **Unconditional Univariate Matkowski FIF Theorem** ($q = 1$). -/
theorem existsUnique_matkowskiFIF_dim_one {N : Fin 1 → ℕ}
    {xNode : ∀ k : Fin 1, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k : Fin 1, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k : Fin 1, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {F : CellIndex N → UnitCube 1 → ℝ → ℝ} {φ : ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hV : IsVerticalPhiContraction φ F) :
    ∃! fStar : C(UnitCube 1, ℝ),
      (∃ hf : fStar ∈ cornerInterpSet zData, fifRBOperatorDimOne hG hS hF ⟨fStar, hf⟩ = fStar) ∧
        fStar ∈ gridInterpSet xNode zData ∧
        graphSet fStar = ⋃ idx : CellIndex N, fifIFSMap u F idx '' graphSet fStar := by
  have hGlue := satisfiesSubcellGluing_of_dim_one hG hS hF
  exact ⟨matkowskiFIF hG hS hF hGlue hV,
    ⟨⟨matkowskiFIF_mem_cornerInterpSet hG hS hF hGlue hV,
      fifRBOperator_matkowskiFIF hG hS hF hGlue hV⟩,
     matkowskiFIF_mem_gridInterpSet hG hS hF hGlue hV,
     graphSet_matkowskiFIF_eq_iUnion hG hS hF hGlue hV⟩,
    fun g ⟨⟨hg, hfp⟩, _, _⟩ ↦ eq_matkowskiFIF_of_fixedPt hG hS hF hGlue hV hg hfp⟩

end MatkowskiFIF

/-! ### 4. Multivariate Fractal Interpolation and Graph Attractors via Rakotch Contractions -/

section RakotchFIF

/-- Every nondecreasing Rakotch control function on $[0, \infty)$ is a Matkowski–Rus comparison
function. -/
theorem IsRakotchControl.isComparisonFunction_of_monotoneOn {φ : ℝ → ℝ}
    (hφ : IsRakotchControl φ) (hmono : MonotoneOn φ (Set.Ici 0)) : IsComparisonFunction φ := by
  have h0 : φ 0 = 0 := by
    by_contra hne; have hpos : 0 < φ 0 := lt_of_le_of_ne (hφ.apply_nonneg le_rfl) (Ne.symm hne)
    exact absurd (lt_of_le_of_lt (hmono le_rfl hpos.le hpos.le) (hφ.apply_lt_self hpos))
      (lt_irrefl _)
  refine ⟨hφ.mapsTo, hmono, fun t ht ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ (φ^[n]) t
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (hφ.mapsTo.iterate n) ht.le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    rw [show u (n + 1) = φ (u n) from Function.iterate_succ_apply' φ n t]
    rcases eq_or_lt_of_le (hu_nn n) with hzero | hpos
    · rw [← hzero, h0]
    · exact (hφ.apply_lt_self hpos).le
  have hbdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nn n⟩
  have htend : Tendsto u atTop (nhds (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hbdd
  have hL_zero : (⨅ n, u n) = 0 := by
    rcases eq_or_lt_of_le (le_ciInf hu_nn) with hzero | hL_pos
    · exact hzero.symm
    · exfalso; let L := ⨅ n, u n; let r := φ L / L
      have hstep : ∀ n, u (n + 1) ≤ r * u n := fun n ↦ by
        have hLn : L ≤ u n := ciInf_le hbdd n; have hu_pos : 0 < u n := lt_of_lt_of_le hL_pos hLn
        rw [show u (n + 1) = φ (u n) from Function.iterate_succ_apply' φ n t]
        exact (div_le_iff₀ hu_pos).mp (hφ.antitoneOn_div hL_pos hu_pos hLn)
      have hle : L ≤ r * L := le_of_tendsto_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr htend)
        (htend.const_mul r) (Eventually.of_forall hstep)
      linarith [mul_lt_of_lt_one_left hL_pos (hφ.div_lt_one hL_pos)]
  exact hL_zero ▸ htend

/-- Horizontal coordinate Lipschitz and vertical Rakotch contraction hypothesis on $F$. -/
def IsHorizontalLipschitzVerticalRakotch {q : ℕ} {N : Fin q → ℕ}
    (M : Fin q → ℝ) (φ : ℝ → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) : Prop :=
  IsRakotchControl φ ∧ MonotoneOn φ (Set.Ici 0) ∧
    ∀ (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ),
      |F idx x z₁ - F idx y z₂| ≤ (∑ k : Fin q, M k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|

/-- Definitional unfolding of `IsHorizontalLipschitzVerticalRakotch`. -/
lemma isHorizontalLipschitzVerticalRakotch_def {q : ℕ} {N : Fin q → ℕ}
    (M : Fin q → ℝ) (φ : ℝ → ℝ) (F : CellIndex N → UnitCube q → ℝ → ℝ) :
    IsHorizontalLipschitzVerticalRakotch M φ F =
      (IsRakotchControl φ ∧ MonotoneOn φ (Set.Ici 0) ∧
        ∀ (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ),
          |F idx x z₁ - F idx y z₂| ≤
            (∑ k : Fin q, M k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|) := by rfl

/-- Characterization of `IsHorizontalLipschitzVerticalRakotch`. -/
@[grind =]
lemma isHorizontalLipschitzVerticalRakotch_iff {q : ℕ} {N : Fin q → ℕ}
    {M : Fin q → ℝ} {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ} :
    IsHorizontalLipschitzVerticalRakotch M φ F ↔
      IsRakotchControl φ ∧ MonotoneOn φ (Set.Ici 0) ∧
        ∀ (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ),
          |F idx x z₁ - F idx y z₂| ≤
            (∑ k : Fin q, M k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂| := by rfl

/-- `IsHorizontalLipschitzVerticalRakotch` implies `IsVerticalPhiContraction`. -/
theorem IsHorizontalLipschitzVerticalRakotch.isVerticalPhiContraction {q : ℕ} {N : Fin q → ℕ}
    {M : Fin q → ℝ} {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hR : IsHorizontalLipschitzVerticalRakotch M φ F) : IsVerticalPhiContraction φ F :=
  ⟨hR.1.isComparisonFunction_of_monotoneOn hR.2.1, fun idx x z₁ z₂ ↦ by
    simpa using hR.2.2 idx x x z₁ z₂⟩

section MultivariateRakotch

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}

private noncomputable def coordMaxMu (μ : ∀ k, Fin (N k) → ℝ) (k : Fin q) : ℝ :=
  if h : (Finset.univ : Finset (Fin (N k))).Nonempty then Finset.univ.sup' h (μ k) else 0

private noncomputable def rakotchCoordWeight (μ : ∀ k, Fin (N k) → ℝ) (M : Fin q → ℝ)
    (k : Fin q) : ℝ := (1 - coordMaxMu μ k) / (2 * (max (M k) 0 + 1))

/-- Explicit vertical weight $\theta \in (0, 1)$ making all IFS maps Rakotch contractions on
`WeightedGraphSpace q θ`. -/
noncomputable def rakotchSkewWeight (μ : ∀ k, Fin (N k) → ℝ) (M : Fin q → ℝ) : ℝ :=
  if hq : (Finset.univ : Finset (Fin q)).Nonempty then Finset.univ.inf' hq (rakotchCoordWeight μ M)
  else 1 / 2

private noncomputable def rakotchLinearFactor (μ : ∀ k, Fin (N k) → ℝ) (M : Fin q → ℝ) : ℝ :=
  if hq : (Finset.univ : Finset (Fin q)).Nonempty then
    Finset.univ.sup' hq (fun k ↦ coordMaxMu μ k + rakotchSkewWeight μ M * (max (M k) 0 + 1))
  else 0

/-- Common Rakotch control function $\psi(t) = \max(c t, \varphi(t))$ on $[0, \infty)$. -/
noncomputable def rakotchSkewControl (μ : ∀ k, Fin (N k) → ℝ) (M : Fin q → ℝ) (φ : ℝ → ℝ)
    (t : ℝ) : ℝ := if 0 ≤ t then max (rakotchLinearFactor μ M * t) (φ t) else 0

private lemma coordMaxMu_bounds (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (k : Fin q) :
    0 < coordMaxMu μ k ∧ coordMaxMu μ k < 1 ∧ ∀ i : Fin (N k), μ k i ≤ coordMaxMu μ k := by
  let i₀ : Fin (N k) := ⟨0, hG.pos k⟩
  have hne : (Finset.univ : Finset (Fin (N k))).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  simp only [coordMaxMu, hne, ↓reduceDIte]
  exact ⟨lt_of_lt_of_le (hS.mu_pos k i₀) (Finset.le_sup' (f := μ k) (Finset.mem_univ i₀)),
    (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hS.mu_lt_one k i,
    fun i ↦ Finset.le_sup' (f := μ k) (Finset.mem_univ i)⟩

/-- Strict positivity and sub-unit bound $0 < \theta < 1$ for `rakotchSkewWeight μ M`. -/
theorem rakotchSkewWeight_bounds (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (M : Fin q → ℝ) :
    0 < rakotchSkewWeight μ M ∧ rakotchSkewWeight μ M < 1 := by
  unfold rakotchSkewWeight; split_ifs with hq
  · have hk_bounds : ∀ k : Fin q, 0 < rakotchCoordWeight μ M k ∧ rakotchCoordWeight μ M k < 1 :=
      fun k ↦ by
        obtain ⟨_, hlt1, _⟩ := coordMaxMu_bounds hG hS k
        have hden : 2 ≤ 2 * (max (M k) 0 + 1) := by linarith [le_max_right (M k) 0]
        unfold rakotchCoordWeight
        exact ⟨div_pos (sub_pos.mpr hlt1) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩
    have ⟨k₀, hk₀⟩ := hq
    exact ⟨(Finset.lt_inf'_iff hq).mpr fun k _ ↦ (hk_bounds k).1,
      lt_of_le_of_lt (Finset.inf'_le (f := rakotchCoordWeight μ M) hk₀) (hk_bounds k₀).2⟩
  · norm_num

private lemma rakotchLinearFactor_bounds (hG : IsGridPartition N xNode)
    (hS : IsSubintervalSystem xNode u uInv μ) (M : Fin q → ℝ) :
    0 ≤ rakotchLinearFactor μ M ∧ rakotchLinearFactor μ M < 1 ∧
      ∀ (k : Fin q) (i : Fin (N k)),
        μ k i + rakotchSkewWeight μ M * M k ≤
          rakotchLinearFactor μ M - rakotchSkewWeight μ M := by
  have hθ := rakotchSkewWeight_bounds hG hS M
  by_cases hq : (Finset.univ : Finset (Fin q)).Nonempty
  · simp only [rakotchLinearFactor, hq, ↓reduceDIte]; have ⟨k₀, hk₀⟩ := hq
    have hterm_lt : ∀ k : Fin q,
        coordMaxMu μ k + rakotchSkewWeight μ M * (max (M k) 0 + 1) < 1 := fun k ↦ by
      obtain ⟨_, hlt1, _⟩ := coordMaxMu_bounds hG hS k
      have hθ_le : rakotchSkewWeight μ M ≤ rakotchCoordWeight μ M k := by
        unfold rakotchSkewWeight; split_ifs
        exact Finset.inf'_le (f := rakotchCoordWeight μ M) (Finset.mem_univ k)
      have hm1 : 0 < max (M k) 0 + 1 := by linarith [le_max_right (M k) 0]
      have hmul : rakotchSkewWeight μ M * (max (M k) 0 + 1) ≤ (1 - coordMaxMu μ k) / 2 := by
        have := mul_le_mul_of_nonneg_right hθ_le hm1.le; unfold rakotchCoordWeight at this
        linarith [show (1 - coordMaxMu μ k) / (2 * (max (M k) 0 + 1)) * (max (M k) 0 + 1) =
          (1 - coordMaxMu μ k) / 2 by field_simp]
      linarith
    refine ⟨?_, (Finset.sup'_lt_iff hq).mpr fun k _ ↦ hterm_lt k, fun k i ↦ ?_⟩
    · obtain ⟨hpos, _, _⟩ := coordMaxMu_bounds hG hS k₀
      have hnn : 0 ≤ coordMaxMu μ k₀ + rakotchSkewWeight μ M * (max (M k₀) 0 + 1) := by
        have : 0 ≤ max (M k₀) 0 + 1 := by linarith [le_max_right (M k₀) 0]
        nlinarith [hθ.1]
      exact hnn.trans (Finset.le_sup'
        (f := fun j ↦ coordMaxMu μ j + rakotchSkewWeight μ M * (max (M j) 0 + 1)) hk₀)
    · obtain ⟨_, _, hle_max⟩ := coordMaxMu_bounds hG hS k
      have hsup := Finset.le_sup'
        (f := fun j ↦ coordMaxMu μ j + rakotchSkewWeight μ M * (max (M j) 0 + 1))
        (Finset.mem_univ k)
      linarith [hle_max i, mul_le_mul_of_nonneg_left (le_max_left (M k) 0) hθ.1.le]
  · exact ⟨by simp [rakotchLinearFactor, hq], by simp [rakotchLinearFactor, hq],
      fun k ↦ False.elim (hq ⟨k, Finset.mem_univ k⟩)⟩

/-- `rakotchSkewControl μ M φ` is a Rakotch control function whenever $\varphi$ is. -/
theorem isRakotchControl_rakotchSkewControl {M : Fin q → ℝ} {φ : ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hφ : IsRakotchControl φ) : IsRakotchControl (rakotchSkewControl μ M φ) := by
  obtain ⟨_, hc1, _⟩ := rakotchLinearFactor_bounds hG hS M
  have hslope : ∀ t > 0,
      rakotchSkewControl μ M φ t / t = max (rakotchLinearFactor μ M) (φ t / t) := fun t ht ↦ by
    simp only [rakotchSkewControl, ht.le, ↓reduceIte]
    rcases le_total (rakotchLinearFactor μ M * t) (φ t) with hle | hge
    · rw [max_eq_right hle, max_eq_right ((le_div_iff₀ ht).mpr hle)]
    · rw [max_eq_left hge, max_eq_left ((div_le_iff₀ ht).mpr hge), mul_div_cancel_right₀ _ ht.ne']
  rw [isRakotchControl_iff]
  refine ⟨fun t (ht : 0 ≤ t) ↦ by
      rw [mem_Ici, rakotchSkewControl, ite_eq_left ht]
      exact (hφ.apply_nonneg ht).trans (le_max_right _ _),
    fun t ht ↦ ?_, fun s (hs : 0 < s) t (ht : 0 < t) hst ↦ ?_⟩
  · rw [hslope t ht]; exact max_lt hc1 (hφ.div_lt_one ht)
  · dsimp only; rw [hslope s hs, hslope t ht]; exact max_le_max le_rfl (hφ.antitoneOn_div hs ht hst)

/-- **Weighted Rakotch Contractivity of the Multivariate IFS** on `WeightedGraphSpace q θ`. -/
theorem isRakotchContractionWith_fifWeightedIFSMap
    {M : Fin q → ℝ} {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hR : IsHorizontalLipschitzVerticalRakotch M φ F)
    [Fact (0 < rakotchSkewWeight μ M)] (idx : CellIndex N) :
    IsRakotchContractionWith (rakotchSkewControl μ M φ)
      (fifWeightedIFSMap (rakotchSkewWeight μ M) u F idx) := by
  let θ := rakotchSkewWeight μ M
  have hθ := rakotchSkewWeight_bounds hG hS M
  obtain ⟨_, _, hcoord⟩ := rakotchLinearFactor_bounds hG hS M
  have hcomp := hR.1.isComparisonFunction_of_monotoneOn hR.2.1
  rw [isRakotchContractionWith_iff]
  refine ⟨isRakotchControl_rakotchSkewControl hG hS hR.1, fun p₁ p₂ ↦ ?_⟩
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · simp [rakotchSkewControl, hcomp.map_zero]
  · have hD_pos : 0 < dist p₁ p₂ := dist_pos.mpr hne
    let dx : ℝ := ∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|
    let dz : ℝ := |p₁.toProd.2 - p₂.toProd.2|
    have hdx_nn : 0 ≤ dx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hdz_nn : 0 ≤ dz := abs_nonneg _
    have hD_eq : dist p₁ p₂ = dx + θ * dz := dist_weightedGraphSpace_eq p₁ p₂
    let S : ℝ := dx + dz
    have hD_le_S : dist p₁ p₂ ≤ S := by rw [hD_eq]; nlinarith [hθ.2]
    have hS_pos : 0 < S := lt_of_lt_of_le hD_pos hD_le_S
    rw [dist_weightedGraphSpace_eq]
    simp only [toProd_fifWeightedIFSMap, fifIFSMap_apply, cellMap_apply]
    have hhoriz : (∑ k : Fin q,
        |(u k (idx k) (p₁.toProd.1 k) : ℝ) - (u k (idx k) (p₂.toProd.1 k) : ℝ)|) +
        θ * (∑ k : Fin q, M k * |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|) ≤
        (rakotchLinearFactor μ M - θ) * dx := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      nlinarith [hS.abs_sub_le k (idx k) (p₁.toProd.1 k) (p₂.toProd.1 k), hcoord k (idx k),
        abs_nonneg ((p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)), hθ.1]
    have hvert := mul_le_mul_of_nonneg_left
      (hR.2.2 idx p₁.toProd.1 p₂.toProd.1 p₁.toProd.2 p₂.toProd.2) hθ.1.le
    have hφ_le_S : φ dz ≤ (φ S / S) * S := by
      rw [div_mul_cancel₀ _ hS_pos.ne']; exact hR.2.1 hdz_nn hS_pos.le (by linarith)
    have hθφ : θ * φ dz ≤ θ * dx + (φ (dist p₁ p₂) / dist p₁ p₂) * (θ * dz) := by
      have h1 : θ * φ dz ≤ θ * ((φ S / S) * dx) + (φ S / S) * (θ * dz) := by
        have := mul_le_mul_of_nonneg_left hφ_le_S hθ.1.le
        linarith [show θ * ((φ S / S) * S) = θ * ((φ S / S) * dx) + (φ S / S) * (θ * dz) by ring]
      have h2 : θ * ((φ S / S) * dx) ≤ θ * dx :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hdx_nn (hR.1.div_lt_one hS_pos).le) hθ.1.le
      have h3 : (φ S / S) * (θ * dz) ≤ (φ (dist p₁ p₂) / dist p₁ p₂) * (θ * dz) :=
        mul_le_mul_of_nonneg_right (hR.1.antitoneOn_div hD_pos hS_pos hD_le_S)
          (mul_nonneg hθ.1.le hdz_nn)
      linarith
    have hmax : rakotchLinearFactor μ M * dx + (φ (dist p₁ p₂) / dist p₁ p₂) * (θ * dz) ≤
        max (rakotchLinearFactor μ M) (φ (dist p₁ p₂) / dist p₁ p₂) * dist p₁ p₂ := by
      rw [hD_eq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx_nn)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hθ.1.le hdz_nn))
    have hrhs : max (rakotchLinearFactor μ M) (φ (dist p₁ p₂) / dist p₁ p₂) * dist p₁ p₂ =
        rakotchSkewControl μ M φ (dist p₁ p₂) := by
      simp only [rakotchSkewControl, hD_pos.le, ↓reduceIte, max_mul_of_nonneg _ _ hD_pos.le,
        div_mul_cancel₀ _ hD_pos.ne']
    linarith

/-- Graph of $f : C(\mathrm{UnitCube}\,q, \mathbb{R})$ in
`NonemptyCompacts (WeightedGraphSpace q θ)`. -/
noncomputable def weightedGraphCompacts (θ : ℝ) [Fact (0 < θ)] (f : C(UnitCube q, ℝ)) :
    NonemptyCompacts (WeightedGraphSpace q θ) :=
  (graphCompacts f.continuous).map (weightedGraphHomeomorphProd q θ).symm
    (weightedGraphHomeomorphProd q θ).symm.continuous

/-- Graph of $f : C(\mathrm{UnitCube}\,q, \mathbb{R})$ in `NonemptyCompacts (EuclidGraphSpace q)`.
-/
noncomputable def euclidGraphCompacts (f : C(UnitCube q, ℝ)) :
    NonemptyCompacts (EuclidGraphSpace q) :=
  (graphCompacts f.continuous).map (euclidGraphHomeomorphProd q).symm
    (euclidGraphHomeomorphProd q).symm.continuous

/-- Underlying set of `weightedGraphCompacts θ f`. -/
@[simp, grind =]
lemma coe_weightedGraphCompacts (θ : ℝ) [Fact (0 < θ)] (f : C(UnitCube q, ℝ)) :
    (weightedGraphCompacts θ f : Set (WeightedGraphSpace q θ)) =
      WeightedGraphSpace.ofProd '' graphSet f := by
  simp [weightedGraphCompacts]

/-- Underlying set of `euclidGraphCompacts f`. -/
@[simp, grind =]
lemma coe_euclidGraphCompacts (f : C(UnitCube q, ℝ)) :
    (euclidGraphCompacts f : Set (EuclidGraphSpace q)) = EuclidGraphSpace.ofProd '' graphSet f := by
  simp [euclidGraphCompacts]

/-- `weightedEuclidCompactsHomeomorph` sends `weightedGraphCompacts θ f` to
`euclidGraphCompacts f`. -/
@[simp]
theorem weightedEuclidCompactsHomeomorph_weightedGraphCompacts (θ : ℝ) [Fact (0 < θ)]
    (f : C(UnitCube q, ℝ)) :
    weightedEuclidCompactsHomeomorph q θ (weightedGraphCompacts θ f) = euclidGraphCompacts f := by
  ext p
  simp only [coe_weightedEuclidCompactsHomeomorph, weightedGraphCompacts, euclidGraphCompacts,
    NonemptyCompacts.coe_map, coe_graphCompacts, mem_image, weightedGraphHomeomorphProd_symm_apply,
    euclidGraphHomeomorphProd_symm_apply, weightedEuclidHomeomorph_apply,
    (EuclidGraphSpace.ofProd_injective q).eq_iff]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, h⟩,
    by rintro ⟨x, hx, h⟩; exact ⟨WeightedGraphSpace.ofProd x, ⟨x, hx, rfl⟩, h⟩⟩

/-- **Rakotch Multivariate FIF and Graph Attractor Theorem**: under horizontal Lipschitz continuity
and vertical Rakotch contraction, with $\theta = \mathrm{rakotchSkewWeight}\,\mu\,M \in (0, 1)$,
every $\Omega_{\mathrm{idx}}$ is a Rakotch contraction on $(X, \mathcal{D}_\theta)$, the IFS admits
a unique nonempty compact attractor $\mathcal{G}$ coinciding with the graph of the unique fixed
point $f^* = \mathrm{matkowskiFIF}$ of $T$, and Hutchinson iterates $\mathcal{W}^{[n]}(A)$ converge
to $\mathcal{G}$ in both $\mathcal{H}_{\mathcal{D}_\theta}$ and $\mathcal{H}_{\mathcal{D}_0}$. -/
theorem rakotchFIF_weightedAttractor_and_graph
    {zData : NodeIndex N → ℝ} {M : Fin q → ℝ} {φ : ℝ → ℝ}
    {F : CellIndex N → UnitCube q → ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (hR : IsHorizontalLipschitzVerticalRakotch M φ F) :
    let θ := rakotchSkewWeight μ M
    let _ : Fact (0 < θ) := ⟨(rakotchSkewWeight_bounds hG hS M).1⟩
    let _ : Nonempty (CellIndex N) := hG.nonempty_cellIndex
    let fStar := matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction
    (0 < θ ∧ θ < 1) ∧
      (∀ idx : CellIndex N, IsRakotchContraction (fifWeightedIFSMap θ u F idx)) ∧
      (∃! G : NonemptyCompacts (WeightedGraphSpace q θ),
        (G : Set (WeightedGraphSpace q θ)) =
          ⋃ idx : CellIndex N, fifWeightedIFSMap θ u F idx '' (G : Set _)) ∧
      (weightedGraphCompacts θ fStar : Set (WeightedGraphSpace q θ)) =
        ⋃ idx : CellIndex N,
          fifWeightedIFSMap θ u F idx '' (weightedGraphCompacts θ fStar : Set _) ∧
      (∀ A : NonemptyCompacts (WeightedGraphSpace q θ),
        Tendsto (fun n ↦ (matkowskiHutchinsonOp (fifWeightedIFSMap θ u F)
          (continuous_fifWeightedIFSMap hS hF))^[n] A)
          atTop (nhds (weightedGraphCompacts θ fStar))) ∧
      (∀ B : NonemptyCompacts (EuclidGraphSpace q),
        Tendsto (fun n ↦ (matkowskiHutchinsonOp (fifEuclidIFSMap u F)
          (continuous_fifEuclidIFSMap hS hF))^[n] B)
          atTop (nhds (euclidGraphCompacts fStar))) := by
  let θ := rakotchSkewWeight μ M
  let _ : Fact (0 < θ) := ⟨(rakotchSkewWeight_bounds hG hS M).1⟩
  let _ : Nonempty (CellIndex N) := hG.nonempty_cellIndex
  let fStar := matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction
  have hrak : ∀ idx : CellIndex N, IsRakotchContraction (fifWeightedIFSMap θ u F idx) :=
    fun idx ↦ (isRakotchContractionWith_fifWeightedIFSMap hG hS hR idx).isRakotchContraction
  have hmat : ∀ idx : CellIndex N, IsMatkowskiContraction (fifWeightedIFSMap θ u F idx) :=
    fun idx ↦ (hrak idx).isMatkowskiContraction
  have hgraph_inv : (weightedGraphCompacts θ fStar : Set (WeightedGraphSpace q θ)) =
      ⋃ idx : CellIndex N,
        fifWeightedIFSMap θ u F idx '' (weightedGraphCompacts θ fStar : Set _) := by
    ext p
    simp only [weightedGraphCompacts, NonemptyCompacts.coe_map, coe_graphCompacts, mem_image,
      weightedGraphHomeomorphProd_symm_apply, mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [graphSet_matkowskiFIF_eq_iUnion hG hS hF hGlue hR.isVerticalPhiContraction,
        mem_iUnion] at hx
      obtain ⟨idx, y, hy, rfl⟩ := hx
      exact ⟨idx, WeightedGraphSpace.ofProd y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨idx, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨fifIFSMap u F idx y, ?_, rfl⟩
      rw [graphSet_matkowskiFIF_eq_iUnion hG hS hF hGlue hR.isVerticalPhiContraction, mem_iUnion]
      exact ⟨idx, y, hy, rfl⟩
  have hconv_w : ∀ A : NonemptyCompacts (WeightedGraphSpace q θ),
      Tendsto (fun n ↦ (matkowskiHutchinsonOp (fifWeightedIFSMap θ u F)
        (continuous_fifWeightedIFSMap hS hF))^[n] A)
        atTop (nhds (weightedGraphCompacts θ fStar)) := fun A ↦ by
    have hop_eq : matkowskiHutchinsonOp (fifWeightedIFSMap θ u F)
        (continuous_fifWeightedIFSMap hS hF) =
        matkowskiHutchinsonOp (fifWeightedIFSMap θ u F) (fun idx ↦ (hmat idx).continuous) := rfl
    rw [hop_eq, eq_matkowskiAttractor_of_eq_iUnion hmat hgraph_inv]
    exact tendsto_iterate_matkowskiHutchinsonOp hmat A
  have hconv_e : ∀ B : NonemptyCompacts (EuclidGraphSpace q),
      Tendsto (fun n ↦ (matkowskiHutchinsonOp (fifEuclidIFSMap u F)
        (continuous_fifEuclidIFSMap hS hF))^[n] B)
        atTop (nhds (euclidGraphCompacts fStar)) := fun B ↦ by
    let e := weightedEuclidCompactsHomeomorph q θ
    let Wθ := matkowskiHutchinsonOp (fifWeightedIFSMap θ u F) (continuous_fifWeightedIFSMap hS hF)
    let W₀ := matkowskiHutchinsonOp (fifEuclidIFSMap u F) (continuous_fifEuclidIFSMap hS hF)
    have hconj : ∀ K, e (Wθ K) = W₀ (e K) := fun K ↦ by
      ext p; simp only [e, Wθ, W₀, coe_weightedEuclidCompactsHomeomorph, coe_matkowskiHutchinsonOp,
        image_iUnion, ← image_comp]
      simp_rw [Function.comp_def, weightedEuclidHomeomorph_fifWeightedIFSMap]
    have hiter : ∀ n, W₀^[n] B = e (Wθ^[n] (e.symm B)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
    change Tendsto (fun n ↦ W₀^[n] B) atTop (nhds (euclidGraphCompacts fStar))
    rw [funext hiter, ← weightedEuclidCompactsHomeomorph_weightedGraphCompacts θ fStar]
    exact (e.continuous.tendsto _).comp (hconv_w (e.symm B))
  exact ⟨rakotchSkewWeight_bounds hG hS M, hrak,
    existsUnique_attractor_of_isRakotchContraction hrak, hgraph_inv, hconv_w, hconv_e⟩

end MultivariateRakotch

/-- **Unconditional Univariate Rakotch FIF Theorem** ($q = 1$): requires no subcell gluing
assumption. -/
theorem rakotchFIF_dim_one {N : Fin 1 → ℕ} {xNode : ∀ k : Fin 1, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k : Fin 1, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k : Fin 1, Fin (N k) → ℝ}
    {zData : NodeIndex N → ℝ} {M : Fin 1 → ℝ} {φ : ℝ → ℝ} {F : CellIndex N → UnitCube 1 → ℝ → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hR : IsHorizontalLipschitzVerticalRakotch M φ F) :
    let θ := rakotchSkewWeight μ M
    let _ : Fact (0 < θ) := ⟨(rakotchSkewWeight_bounds hG hS M).1⟩
    let fStar := matkowskiFIF hG hS hF (satisfiesSubcellGluing_of_dim_one hG hS hF)
      hR.isVerticalPhiContraction
    (∀ idx : CellIndex N, IsRakotchContraction (fifWeightedIFSMap θ u F idx)) ∧
      fStar ∈ gridInterpSet xNode zData ∧
      (weightedGraphCompacts θ fStar : Set (WeightedGraphSpace 1 θ)) =
        ⋃ idx : CellIndex N,
          fifWeightedIFSMap θ u F idx '' (weightedGraphCompacts θ fStar : Set _) := by
  have hGlue := satisfiesSubcellGluing_of_dim_one hG hS hF
  have hmain := rakotchFIF_weightedAttractor_and_graph hG hS hF hGlue hR
  exact ⟨hmain.2.1, matkowskiFIF_mem_gridInterpSet hG hS hF hGlue hR.isVerticalPhiContraction,
    hmain.2.2.2.1⟩

private def bivarBubble (x : UnitCube 2) : ℝ :=
  (x 0 : ℝ) * (1 - (x 0 : ℝ)) * ((x 1 : ℝ) * (1 - (x 1 : ℝ)))

/-- Genuine bivariate nonlinear non-Banach vertical map family on the $2 \times 2$ dyadic grid of
$I^2$: $F_{\mathrm{idx}}(x_1, x_2, z) = 16 x_1(1 - x_1) x_2(1 - x_2) \frac{|z|}{|z| + 1} +
x_1(1 - x_1) x_2(1 - x_2)$. -/
noncomputable def bivariateNonlinearRakotchVerticalMap
    (_ : CellIndex dyadicBivariateCount) (x : UnitCube 2) (z : ℝ) : ℝ :=
  16 * bivarBubble x * absDivMap z + bivarBubble x

/-- **Joint Intended-Domain Non-Vacuity Witness on $I^2$**: `bivariateNonlinearRakotchVerticalMap`
on the $2 \times 2$ dyadic grid of $I^2$ simultaneously satisfies `IsGridPartition`,
`IsSubintervalSystem`, `SatisfiesCornerJoinUp`, `SatisfiesSubcellGluing`, and
`IsHorizontalLipschitzVerticalRakotch` (with `ratComparison`), yields a nonzero FIF ($f^*(1/4, 1/4)
\ge 1/16$), and is not a Banach linear contraction in $z$. -/
theorem exists_bivariate_nonBanach_rakotchFIF :
    let N := dyadicBivariateCount; let xNode := dyadicBivariateNode
    let u := affineSubMap xNode; let uInv := affineSubInvMap xNode; let μ := affineSubScale xNode
    let zData : NodeIndex N → ℝ := 0; let F := bivariateNonlinearRakotchVerticalMap
    let M : Fin 2 → ℝ := fun _ ↦ 5
    ∃ (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
      (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
      (hR : IsHorizontalLipschitzVerticalRakotch M ratComparison F),
      (1 / 16 : ℝ) ≤ matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction
        ![⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] ∧
      ¬ ∃ c < (1 : ℝ), ∀ (idx : CellIndex N) (x : UnitCube 2) (z₁ z₂ : ℝ),
        |F idx x z₁ - F idx x z₂| ≤ c * |z₁ - z₂| := by
  dsimp only
  have hG := isGridPartition_dyadicBivariate
  have hS := isSubintervalSystem_affine hG
  have hbub_bd : ∀ x : UnitCube 2, 0 ≤ bivarBubble x ∧ bivarBubble x ≤ 1 / 16 := fun x ↦ by
    obtain ⟨hq0, _⟩ := unitQuad_bounds_and_lip (x 0) (x 0)
    obtain ⟨hq1, _⟩ := unitQuad_bounds_and_lip (x 1) (x 1)
    unfold bivarBubble; exact ⟨mul_nonneg hq0.1 hq1.1, by nlinarith⟩
  have hbub_zero : ∀ {x : UnitCube 2}, x ∈ cubeBoundary 2 → bivarBubble x = 0 := by
    intro x hx; rw [mem_cubeBoundary_iff] at hx
    rcases hx with ⟨k, hk0 | hk1⟩
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [bivarBubble, hk0]
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [bivarBubble, hk1]
  have hF : SatisfiesCornerJoinUp 0 bivariateNonlinearRakotchVerticalMap := by
    refine ⟨fun _ ↦ ?_, fun _ ε ↦ ?_⟩
    · have hcb : Continuous (fun p : UnitCube 2 × ℝ ↦ bivarBubble p.1) :=
        ((continuous_bivarCoord 0).mul (continuous_const.sub (continuous_bivarCoord 0))).mul
          ((continuous_bivarCoord 1).mul (continuous_const.sub (continuous_bivarCoord 1)))
      exact ((continuous_const.mul hcb).mul
        (isPhiContraction_ratComparison_absDivMap.continuous.comp continuous_snd)).add hcb
    · simp [bivariateNonlinearRakotchVerticalMap,
        hbub_zero (cornerPoint_mem_cubeBoundary (by decide) ε)]
  have hGlue : SatisfiesSubcellGluing dyadicBivariateNode (affineSubInvMap dyadicBivariateNode)
      0 bivariateNonlinearRakotchVerticalMap := by
    intro f _ idx₁ idx₂ x hx₁ hx₂
    rcases eq_or_ne idx₁ idx₂ with rfl | hne
    · rfl
    · obtain ⟨hb₁, hb₂⟩ := hS.cellInvMap_mem_cubeBoundary_of_overlap hG hx₁ hx₂ hne
      simp [bivariateNonlinearRakotchVerticalMap, hbub_zero hb₁, hbub_zero hb₂]
  have hR : IsHorizontalLipschitzVerticalRakotch (fun _ ↦ 5) ratComparison
      bivariateNonlinearRakotchVerticalMap := by
    refine ⟨isRakotchControl_ratComparison, isComparisonFunction_ratComparison.monotoneOn,
      fun _ x y z₁ z₂ ↦ ?_⟩
    rw [Fin.sum_univ_two]
    obtain ⟨hqx0, hlip0⟩ := unitQuad_bounds_and_lip (x 0) (y 0)
    obtain ⟨hqx1, hlip1⟩ := unitQuad_bounds_and_lip (x 1) (y 1)
    obtain ⟨hqy0, _⟩ := unitQuad_bounds_and_lip (y 0) (x 0)
    have hbub_lip : |bivarBubble x - bivarBubble y| ≤
        (1 / 4 : ℝ) * |(x 0 : ℝ) - (y 0 : ℝ)| + (1 / 4 : ℝ) * |(x 1 : ℝ) - (y 1 : ℝ)| := by
      have hd : bivarBubble x - bivarBubble y =
          ((x 0 : ℝ) * (1 - (x 0 : ℝ)) - (y 0 : ℝ) * (1 - (y 0 : ℝ))) *
            ((x 1 : ℝ) * (1 - (x 1 : ℝ))) +
          ((y 0 : ℝ) * (1 - (y 0 : ℝ))) *
            ((x 1 : ℝ) * (1 - (x 1 : ℝ)) - (y 1 : ℝ) * (1 - (y 1 : ℝ))) := by
        unfold bivarBubble; ring
      rw [hd]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hqx1.1]
        nlinarith [abs_nonneg ((x 0 : ℝ) * (1 - (x 0 : ℝ)) - (y 0 : ℝ) * (1 - (y 0 : ℝ)))]
      · rw [abs_mul, abs_of_nonneg hqy0.1]
        nlinarith [abs_nonneg ((x 1 : ℝ) * (1 - (x 1 : ℝ)) - (y 1 : ℝ) * (1 - (y 1 : ℝ)))]
    have had1 : 0 ≤ absDivMap z₁ ∧ absDivMap z₁ ≤ 1 := by
      rw [absDivMap_apply]
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [abs_nonneg z₁])⟩
    have hsplit : bivariateNonlinearRakotchVerticalMap (fun _ ↦ 0) x z₁ -
        bivariateNonlinearRakotchVerticalMap (fun _ ↦ 0) y z₂ =
        (16 * absDivMap z₁ + 1) * (bivarBubble x - bivarBubble y) +
          16 * bivarBubble y * (absDivMap z₁ - absDivMap z₂) := by
      unfold bivariateNonlinearRakotchVerticalMap; ring
    change |bivariateNonlinearRakotchVerticalMap (fun _ ↦ 0) x z₁ -
      bivariateNonlinearRakotchVerticalMap (fun _ ↦ 0) y z₂| ≤ _
    rw [hsplit]
    have hterm1 : |(16 * absDivMap z₁ + 1) * (bivarBubble x - bivarBubble y)| ≤
        5 * |(x 0 : ℝ) - (y 0 : ℝ)| + 5 * |(x 1 : ℝ) - (y 1 : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by linarith [had1.1])]
      have := mul_le_mul (by linarith [had1.2] : 16 * absDivMap z₁ + 1 ≤ 17) hbub_lip
        (abs_nonneg _) (by norm_num)
      linarith [abs_nonneg ((x 0 : ℝ) - (y 0 : ℝ)), abs_nonneg ((x 1 : ℝ) - (y 1 : ℝ))]
    have hterm2 : |16 * bivarBubble y * (absDivMap z₁ - absDivMap z₂)| ≤
        ratComparison |z₁ - z₂| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hbub_bd y).1)]
      have hw : 16 * bivarBubble y ≤ 1 := by linarith [(hbub_bd y).2]
      have had_lip : |absDivMap z₁ - absDivMap z₂| ≤ ratComparison |z₁ - z₂| := by
        simpa [Real.dist_eq, ratComparison_apply] using dist_absDivMap_le z₁ z₂
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans had_lip
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  refine ⟨hG, hS, hF, hGlue, hR, ?_, ?_⟩
  · let mid : UnitCube 2 := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let idx₀₀ : CellIndex dyadicBivariateCount := fun _ ↦ 0
    have hcell_mid : cellMap (affineSubMap dyadicBivariateNode) idx₀₀ mid =
        ![⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] := by
      funext k; apply Subtype.ext; rw [cellMap_apply, hG.coe_affineSubMap k (idx₀₀ k) (mid k)]
      fin_cases k <;> simp [affineSubScale_apply, idx₀₀, mid, dyadicBivariateNode] <;> norm_num
    rw [← hcell_mid, matkowskiFIF_cellMap]
    have hbub_mid : bivarBubble mid = 1 / 16 := by simp [bivarBubble, mid]; norm_num
    have had_nn : 0 ≤ absDivMap
        (matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction mid) := by
      rw [absDivMap_apply]; positivity
    simp only [bivariateNonlinearRakotchVerticalMap, hbub_mid]; linarith
  · rintro ⟨c, hc1, hle⟩
    refine not_exists_lt_one_dist_absDivMap_le_mul ⟨c, hc1, fun z₁ z₂ ↦ ?_⟩
    let mid : UnitCube 2 := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    have hbub_mid : bivarBubble mid = 1 / 16 := by simp [bivarBubble, mid]; norm_num
    have hspec := hle (fun _ ↦ 0) mid z₁ z₂
    simp only [bivariateNonlinearRakotchVerticalMap, hbub_mid] at hspec
    have heq : 16 * (1 / 16 : ℝ) * absDivMap z₁ + 1 / 16 -
        (16 * (1 / 16 : ℝ) * absDivMap z₂ + 1 / 16) = absDivMap z₁ - absDivMap z₂ := by ring
    rw [heq] at hspec; simpa only [Real.dist_eq] using hspec

end RakotchFIF

end Papers.arxiv_2608_17991
