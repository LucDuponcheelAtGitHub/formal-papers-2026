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
# Generalized Multivariate $\alpha$-Fractal Functions

This module formalizes the generalized multivariate $\alpha$-fractal function theory of Pandey,
Singh, Katiyar, and Som (`arXiv:2608.17991v1`), proved under standard Lean axioms. Given
$f, b \in \mathcal{C}(I^q)$, a rectangular grid $\Delta$ on $I^q = [0, 1]^q$ with subinterval
contractions $u_{k, i_k}$, and vertical perturbations $r_{\mathrm{idx}} : I^q \times \mathbb{R} \to
\mathbb{R}$, we construct the Read–Bajraktarević operator $\mathbb{T}$ and the IFS
$\{W_{\mathrm{idx}}\}$ under Matkowski and Rakotch contractions.

## Main declarations

- `Papers.arxiv_2608_17991.AgreesOnCorners`, `Papers.arxiv_2608_17991.AgreesOnCubeBoundary`,
  `Papers.arxiv_2608_17991.agreesOnCubeBoundary_dim_one_iff`: corner vs. boundary agreement.
- `Papers.arxiv_2608_17991.alphaVerticalMap`, `Papers.arxiv_2608_17991.alphaIFSMap`,
  `Papers.arxiv_2608_17991.alphaEuclidIFSMap`, `Papers.arxiv_2608_17991.alphaWeightedIFSMap`,
  `Papers.arxiv_2608_17991.alphaSubIFSMap`: vertical maps and IFS branches.
- `Papers.arxiv_2608_17991.boundaryMatchSet`, `Papers.arxiv_2608_17991.cornerMatchSet`,
  `Papers.arxiv_2608_17991.alphaRawOp`, `Papers.arxiv_2608_17991.alphaRBOp`,
  `Papers.arxiv_2608_17991.alphaRBOperator`: interpolation subspaces, gluing, and $\mathbb{T}$.
- `Papers.arxiv_2608_17991.exists_bivariate_discontinuous_alphaRawOp_of_corners_only`: bivariate
  ($q = 2$) counterexample showing corner-only agreement fails to make $\mathbb{T}f$ continuous.
- `Papers.arxiv_2608_17991.isPhiContraction_alphaRBOperator`,
  `Papers.arxiv_2608_17991.alphaMatkowskiFractal`,
  `Papers.arxiv_2608_17991.existsUnique_alphaMatkowskiFractal`,
  `Papers.arxiv_2608_17991.existsUnique_alphaMatkowskiFractal_dim_one`: Matkowski $\alpha$-fractal
  functions, grid interpolation, self-referential equation, and graph invariance.
- `Papers.arxiv_2608_17991.exists_theta_isRakotchContraction_alphaWeightedIFSMap`,
  `Papers.arxiv_2608_17991.alphaRakotch_attractor_eq_graph`,
  `Papers.arxiv_2608_17991.alphaRakotch_attractor_dim_one`,
  `Papers.arxiv_2608_17991.exists_nonLipschitz_not_isRakotchContraction_alphaWeightedIFSMap`:
  weighted-metric Rakotch $\alpha$-IFS attractor theorem and non-Lipschitz counterexample.
- `Papers.arxiv_2608_17991.constScalePerturb`, `Papers.arxiv_2608_17991.varScalePerturb`,
  `Papers.arxiv_2608_17991.ratIdPerturb`, `Papers.arxiv_2608_17991.ratInvPerturb`,
  `Papers.arxiv_2608_17991.exists_bivariate_nonlinear_alphaRakotch_witness`: perturbation
  families and joint bivariate ($q = 2$) witness.

## Source correspondence

- Section 4 preamble (lines 536–553): `AgreesOnCorners`, `AgreesOnCubeBoundary`, `alphaVerticalMap`,
  `alphaIFSMap`, `alphaEuclidIFSMap`, `alphaWeightedIFSMap`, `alphaSubIFSMap`.
- Section 4.1 (Theorem 4.1, lines 554–599): `boundaryMatchSet`, `alphaRBOperator`,
  `isPhiContraction_alphaRBOperator`, `alphaMatkowskiFractal`, `existsUnique_alphaMatkowskiFractal`,
  `alphaMatkowskiFractal_gridPoint`, `graphSet_alphaMatkowskiFractal_eq_iUnion`.
- Section 4.2 (Theorem 4.2 and Remark 3, lines 600–655): `abs_alphaVerticalMap_sub_le`,
  `exists_theta_isRakotchContraction_alphaWeightedIFSMap`, `alphaRakotch_attractor_eq_graph`,
  `constScalePerturb`, `varScalePerturb`, `ratIdPerturb`, `ratInvPerturb`,
  `exists_bivariate_nonlinear_alphaRakotch_witness`.

## Formalization Notes

- Section 4 (lines 537, 565–575 of `arXiv:2608.17991v1`) imposes corner-only agreement of $b, g$
  with $f$, which suffices for $q = 1$ (`agreesOnCubeBoundary_dim_one_iff`) but fails for $q = 2$
  (`exists_bivariate_discontinuous_alphaRawOp_of_corners_only`); `AgreesOnCubeBoundary b f` restores
  continuity and full-grid interpolation.
- Section 4.2 (Theorem 4.2, lines 601–620 vs 627–633 of `arXiv:2608.17991v1`) uses
  horizontal Lipschitz constants $\mathcal{M}_1, \dots, \mathcal{M}_q$ without stating horizontal
  Lipschitz hypotheses (`exists_nonLipschitz_not_isRakotchContraction_alphaWeightedIFSMap`).
-/

public section

namespace Papers.arxiv_2608_17991

open Set TopologicalSpace Metric Filter
open scoped NNReal unitInterval

/-! ### 1. Base-Function Agreement, Vertical Maps, and $\alpha$-IFS Branches -/

section AlphaSetup

/-- Corner-agreement condition $b(c_\varepsilon) = f(c_\varepsilon)$ at all $2^q$ cube corners. -/
def AgreesOnCorners {q : ℕ} (b f : C(UnitCube q, ℝ)) : Prop :=
  ∀ ε : CornerIndex q, b (cornerPoint ε) = f (cornerPoint ε)

/-- Definitional unfolding of `AgreesOnCorners`. -/
lemma agreesOnCorners_def {q : ℕ} (b f : C(UnitCube q, ℝ)) :
    AgreesOnCorners b f = ∀ ε : CornerIndex q, b (cornerPoint ε) = f (cornerPoint ε) := by rfl

/-- Characterization of `AgreesOnCorners`. -/
@[simp, grind =] lemma agreesOnCorners_iff {q : ℕ} {b f : C(UnitCube q, ℝ)} :
    AgreesOnCorners b f ↔ ∀ ε : CornerIndex q, b (cornerPoint ε) = f (cornerPoint ε) := by rfl

/-- Boundary-agreement condition $b(x) = f(x)$ for all $x \in \partial I^q$. -/
def AgreesOnCubeBoundary {q : ℕ} (b f : C(UnitCube q, ℝ)) : Prop := ∀ x ∈ cubeBoundary q, b x = f x

/-- Definitional unfolding of `AgreesOnCubeBoundary`. -/
lemma agreesOnCubeBoundary_def {q : ℕ} (b f : C(UnitCube q, ℝ)) :
    AgreesOnCubeBoundary b f = ∀ x ∈ cubeBoundary q, b x = f x := by rfl

/-- Characterization of `AgreesOnCubeBoundary`. -/
@[simp, grind =] lemma agreesOnCubeBoundary_iff {q : ℕ} {b f : C(UnitCube q, ℝ)} :
    AgreesOnCubeBoundary b f ↔ ∀ x ∈ cubeBoundary q, b x = f x := by rfl

/-- When $0 < q$, agreement on `cubeBoundary q` implies agreement on all $2^q$ cube corners. -/
theorem AgreesOnCubeBoundary.agreesOnCorners {q : ℕ} (hq : 0 < q) {b f : C(UnitCube q, ℝ)}
    (h : AgreesOnCubeBoundary b f) : AgreesOnCorners b f :=
  fun ε ↦ h (cornerPoint ε) (cornerPoint_mem_cubeBoundary hq ε)

/-- In dimension $q = 1$, agreement on `cubeBoundary 1` is equivalent to corner agreement. -/
theorem agreesOnCubeBoundary_dim_one_iff (b f : C(UnitCube 1, ℝ)) :
    AgreesOnCubeBoundary b f ↔ AgreesOnCorners b f :=
  ⟨AgreesOnCubeBoundary.agreesOnCorners Nat.one_pos, fun hc x hx ↦ by
    obtain ⟨ε, rfl⟩ := (mem_cubeBoundary_dim_one_iff x).mp hx; exact hc ε⟩

section Maps

variable {q : ℕ} {N : Fin q → ℕ}

section RawMaps

variable (u : ∀ k, Fin (N k) → unitInterval → unitInterval) (f b : C(UnitCube q, ℝ))
  (r : CellIndex N → UnitCube q → ℝ → ℝ)

/-- Vertical $\alpha$-fractal map $F_{\mathrm{idx}}(x, y)$. -/
def alphaVerticalMap (idx : CellIndex N) (x : UnitCube q) (y : ℝ) : ℝ :=
  f (cellMap u idx x) + r idx x y - r idx x (b x)

/-- Definitional unfolding of `alphaVerticalMap`. -/
lemma alphaVerticalMap_def (idx : CellIndex N) (x : UnitCube q) (y : ℝ) :
    alphaVerticalMap u f b r idx x y = f (cellMap u idx x) + r idx x y - r idx x (b x) := by rfl

/-- Evaluation formula for `alphaVerticalMap`. -/
@[simp, grind =] lemma alphaVerticalMap_apply (idx : CellIndex N) (x : UnitCube q) (y : ℝ) :
    alphaVerticalMap u f b r idx x y = f (cellMap u idx x) + r idx x y - r idx x (b x) := by rfl

/-- IFS branch $W_{\mathrm{idx}}(x, y) = (u_{\mathrm{idx}}(x), F_{\mathrm{idx}}(x, y))$. -/
def alphaIFSMap (idx : CellIndex N) (p : UnitCube q × ℝ) : UnitCube q × ℝ :=
  (cellMap u idx p.1, alphaVerticalMap u f b r idx p.1 p.2)

/-- Definitional unfolding of `alphaIFSMap`. -/
lemma alphaIFSMap_def (idx : CellIndex N) (p : UnitCube q × ℝ) :
    alphaIFSMap u f b r idx p = (cellMap u idx p.1, alphaVerticalMap u f b r idx p.1 p.2) := by rfl

/-- Evaluation formula for `alphaIFSMap`. -/
@[simp, grind =] lemma alphaIFSMap_apply (idx : CellIndex N) (p : UnitCube q × ℝ) :
    alphaIFSMap u f b r idx p = (cellMap u idx p.1, alphaVerticalMap u f b r idx p.1 p.2) := by rfl

/-- Wrapper of `alphaIFSMap` on `EuclidGraphSpace q`. -/
def alphaEuclidIFSMap (idx : CellIndex N) (p : EuclidGraphSpace q) : EuclidGraphSpace q :=
  EuclidGraphSpace.ofProd (alphaIFSMap u f b r idx p.toProd)

/-- Definitional unfolding of `alphaEuclidIFSMap`. -/
lemma alphaEuclidIFSMap_def (idx : CellIndex N) (p : EuclidGraphSpace q) :
    alphaEuclidIFSMap u f b r idx p =
      EuclidGraphSpace.ofProd (alphaIFSMap u f b r idx p.toProd) := by rfl

/-- Underlying pair of `alphaEuclidIFSMap`. -/
@[simp, grind =] lemma toProd_alphaEuclidIFSMap (idx : CellIndex N) (p : EuclidGraphSpace q) :
    (alphaEuclidIFSMap u f b r idx p).toProd = alphaIFSMap u f b r idx p.toProd := by rfl

/-- Compact-strip invariance of `alphaIFSMap` on `Set.univ ×ˢ Set.Icc a c`. -/
theorem mapsTo_alphaIFSMap_prod_Icc (idx : CellIndex N) {a c : ℝ}
    (hK : ∀ x : UnitCube q, ∀ y ∈ Set.Icc a c, alphaVerticalMap u f b r idx x y ∈ Set.Icc a c) :
    Set.MapsTo (alphaIFSMap u f b r idx) (Set.univ ×ˢ Set.Icc a c) (Set.univ ×ˢ Set.Icc a c) :=
  fun p hp ↦ ⟨trivial, hK p.1 p.2 hp.2⟩

/-- Restriction of `alphaIFSMap` to an invariant compact strip `UnitCube q × Set.Icc a c`. -/
def alphaSubIFSMap (idx : CellIndex N) {a c : ℝ}
    (hK : ∀ x : UnitCube q, ∀ y ∈ Set.Icc a c, alphaVerticalMap u f b r idx x y ∈ Set.Icc a c)
    (p : UnitCube q × Set.Icc a c) : UnitCube q × Set.Icc a c :=
  (cellMap u idx p.1, ⟨alphaVerticalMap u f b r idx p.1 p.2.1, hK p.1 p.2.1 p.2.2⟩)

/-- Definitional unfolding of `alphaSubIFSMap`. -/
lemma alphaSubIFSMap_def (idx : CellIndex N) {a c : ℝ}
    (hK : ∀ x : UnitCube q, ∀ y ∈ Set.Icc a c, alphaVerticalMap u f b r idx x y ∈ Set.Icc a c)
    (p : UnitCube q × Set.Icc a c) : alphaSubIFSMap u f b r idx hK p =
      (cellMap u idx p.1, ⟨alphaVerticalMap u f b r idx p.1 p.2.1, hK p.1 p.2.1 p.2.2⟩) := by rfl

/-- Coerced second coordinate of `alphaSubIFSMap`. -/
@[simp, grind =] lemma coe_snd_alphaSubIFSMap (idx : CellIndex N) {a c : ℝ}
    (hK : ∀ x : UnitCube q, ∀ y ∈ Set.Icc a c, alphaVerticalMap u f b r idx x y ∈ Set.Icc a c)
    (p : UnitCube q × Set.Icc a c) :
    ((alphaSubIFSMap u f b r idx hK p).2 : ℝ) = alphaVerticalMap u f b r idx p.1 p.2.1 := by rfl

end RawMaps

/-- Wrapper of `alphaIFSMap` on `WeightedGraphSpace q θ`. -/
def alphaWeightedIFSMap (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (r : CellIndex N → UnitCube q → ℝ → ℝ)
    (idx : CellIndex N) (p : WeightedGraphSpace q θ) : WeightedGraphSpace q θ :=
  WeightedGraphSpace.ofProd (alphaIFSMap u f b r idx p.toProd)

/-- Definitional unfolding of `alphaWeightedIFSMap`. -/
lemma alphaWeightedIFSMap_def (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (r : CellIndex N → UnitCube q → ℝ → ℝ)
    (idx : CellIndex N) (p : WeightedGraphSpace q θ) : alphaWeightedIFSMap θ u f b r idx p =
      WeightedGraphSpace.ofProd (alphaIFSMap u f b r idx p.toProd) := by rfl

/-- Underlying pair of `alphaWeightedIFSMap`. -/
@[simp, grind =] lemma toProd_alphaWeightedIFSMap (θ : ℝ)
    (u : ∀ k, Fin (N k) → unitInterval → unitInterval) (f b : C(UnitCube q, ℝ))
    (r : CellIndex N → UnitCube q → ℝ → ℝ) (idx : CellIndex N) (p : WeightedGraphSpace q θ) :
    (alphaWeightedIFSMap θ u f b r idx p).toProd = alphaIFSMap u f b r idx p.toProd := by rfl

/-- Joint continuity of `(x, y) ↦ alphaVerticalMap u f b r idx x y`. -/
theorem continuous_alphaVerticalMap {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (f b : C(UnitCube q, ℝ))
    {r : CellIndex N → UnitCube q → ℝ → ℝ} {idx : CellIndex N}
    (hr : Continuous (Function.uncurry (r idx))) :
    Continuous (fun p : UnitCube q × ℝ ↦ alphaVerticalMap u f b r idx p.1 p.2) :=
  ((f.continuous.comp ((hS.continuous_cellMap idx).comp continuous_fst)).add hr).sub
    (hr.comp (continuous_fst.prodMk (b.continuous.comp continuous_fst)))

/-- Continuity of `alphaIFSMap u f b r idx` on `UnitCube q × ℝ`. -/
theorem continuous_alphaIFSMap {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (f b : C(UnitCube q, ℝ))
    {r : CellIndex N → UnitCube q → ℝ → ℝ} {idx : CellIndex N}
    (hr : Continuous (Function.uncurry (r idx))) : Continuous (alphaIFSMap u f b r idx) :=
  ((hS.continuous_cellMap idx).comp continuous_fst).prodMk (continuous_alphaVerticalMap hS f b hr)

/-- Continuity of `alphaEuclidIFSMap` on `EuclidGraphSpace q`. -/
theorem continuous_alphaEuclidIFSMap {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (f b : C(UnitCube q, ℝ))
    {r : CellIndex N → UnitCube q → ℝ → ℝ} {idx : CellIndex N}
    (hr : Continuous (Function.uncurry (r idx))) : Continuous (alphaEuclidIFSMap u f b r idx) := by
  have h_eq : alphaEuclidIFSMap u f b r idx = fun p ↦ (euclidGraphHomeomorphProd q).symm
      (alphaIFSMap u f b r idx (euclidGraphHomeomorphProd q p)) :=
    funext fun _ ↦ EuclidGraphSpace.ext (by simp)
  exact h_eq ▸ (euclidGraphHomeomorphProd q).symm.continuous.comp
    ((continuous_alphaIFSMap hS f b hr).comp (euclidGraphHomeomorphProd q).continuous)

/-- Continuity of `alphaWeightedIFSMap` on `WeightedGraphSpace q θ` when `0 < θ`. -/
theorem continuous_alphaWeightedIFSMap {θ : ℝ} [Fact (0 < θ)]
    {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hS : IsSubintervalSystem xNode u uInv μ) (f b : C(UnitCube q, ℝ))
    {r : CellIndex N → UnitCube q → ℝ → ℝ} {idx : CellIndex N}
    (hr : Continuous (Function.uncurry (r idx))) :
    Continuous (alphaWeightedIFSMap θ u f b r idx) := by
  have h_eq : alphaWeightedIFSMap θ u f b r idx = fun p ↦ (weightedGraphHomeomorphProd q θ).symm
      (alphaIFSMap u f b r idx (weightedGraphHomeomorphProd q θ p)) :=
    funext fun _ ↦ WeightedGraphSpace.ext (by simp)
  exact h_eq ▸ (weightedGraphHomeomorphProd q θ).symm.continuous.comp
    ((continuous_alphaIFSMap hS f b hr).comp (weightedGraphHomeomorphProd q θ).continuous)

end Maps

end AlphaSetup

/-! ### 2. Interpolation Subspaces, Read–Bajraktarević Operator, and Seam Gluing -/

section AlphaRBOperator

/-- Closed subspace of `C(UnitCube q, ℝ)` agreeing with `f` on `cubeBoundary q`. -/
def boundaryMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : Set C(UnitCube q, ℝ) :=
  {g | ∀ x ∈ cubeBoundary q, g x = f x}

/-- Definitional unfolding of `boundaryMatchSet`. -/
lemma boundaryMatchSet_def {q : ℕ} (f : C(UnitCube q, ℝ)) :
    boundaryMatchSet f = {g | ∀ x ∈ cubeBoundary q, g x = f x} := by rfl

/-- Membership characterization for `boundaryMatchSet`. -/
@[simp, grind =] lemma mem_boundaryMatchSet_iff {q : ℕ} {f g : C(UnitCube q, ℝ)} :
    g ∈ boundaryMatchSet f ↔ ∀ x ∈ cubeBoundary q, g x = f x := by rfl

/-- Closed subspace of `C(UnitCube q, ℝ)` agreeing with `f` at all $2^q$ cube corners. -/
def cornerMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : Set C(UnitCube q, ℝ) :=
  {g | ∀ ε : CornerIndex q, g (cornerPoint ε) = f (cornerPoint ε)}

/-- Definitional unfolding of `cornerMatchSet`. -/
lemma cornerMatchSet_def {q : ℕ} (f : C(UnitCube q, ℝ)) :
    cornerMatchSet f = {g | ∀ ε : CornerIndex q, g (cornerPoint ε) = f (cornerPoint ε)} := by rfl

/-- Membership characterization for `cornerMatchSet`. -/
@[simp, grind =] lemma mem_cornerMatchSet_iff {q : ℕ} {f g : C(UnitCube q, ℝ)} :
    g ∈ cornerMatchSet f ↔ ∀ ε : CornerIndex q, g (cornerPoint ε) = f (cornerPoint ε) := by rfl

/-- `f` belongs to `boundaryMatchSet f`. -/
theorem self_mem_boundaryMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : f ∈ boundaryMatchSet f :=
  fun _ _ ↦ rfl

/-- `f` belongs to `cornerMatchSet f`. -/
theorem self_mem_cornerMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : f ∈ cornerMatchSet f := fun _ ↦ rfl

/-- `boundaryMatchSet f` is nonempty. -/
theorem nonempty_boundaryMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : (boundaryMatchSet f).Nonempty :=
  ⟨f, self_mem_boundaryMatchSet f⟩

/-- `cornerMatchSet f` is nonempty. -/
theorem nonempty_cornerMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : (cornerMatchSet f).Nonempty :=
  ⟨f, self_mem_cornerMatchSet f⟩

/-- Nonemptiness instance for `boundaryMatchSet f`. -/
instance instNonemptyBoundaryMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) :
    Nonempty (boundaryMatchSet f) := ⟨⟨f, self_mem_boundaryMatchSet f⟩⟩

/-- Nonemptiness instance for `cornerMatchSet f`. -/
instance instNonemptyCornerMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : Nonempty (cornerMatchSet f) :=
  ⟨⟨f, self_mem_cornerMatchSet f⟩⟩

/-- `boundaryMatchSet f` is closed in `C(UnitCube q, ℝ)`. -/
theorem isClosed_boundaryMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) :
    IsClosed (boundaryMatchSet f) := by
  rw [show boundaryMatchSet f = ⋂ x : cubeBoundary q, {g : C(UnitCube q, ℝ) | g x.1 = f x.1} by
    ext g; simp only [mem_boundaryMatchSet_iff, mem_iInter, Subtype.forall, mem_ofPred_eq]]
  exact isClosed_iInter fun x ↦ isClosed_eq (continuous_eval_const x.1) continuous_const

/-- `cornerMatchSet f` is closed in `C(UnitCube q, ℝ)`. -/
theorem isClosed_cornerMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) : IsClosed (cornerMatchSet f) := by
  rw [show cornerMatchSet f = ⋂ ε, {g : C(UnitCube q, ℝ) | g (cornerPoint ε) = f (cornerPoint ε)} by
    ext g; simp only [mem_cornerMatchSet_iff, mem_iInter, mem_ofPred_eq]]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_eval_const _) continuous_const

/-- Completeness of `boundaryMatchSet f` under the uniform metric. -/
instance instCompleteSpaceBoundaryMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) :
    CompleteSpace (boundaryMatchSet f) := (isClosed_boundaryMatchSet f).completeSpace_coe

/-- Completeness of `cornerMatchSet f` under the uniform metric. -/
instance instCompleteSpaceCornerMatchSet {q : ℕ} (f : C(UnitCube q, ℝ)) :
    CompleteSpace (cornerMatchSet f) := (isClosed_cornerMatchSet f).completeSpace_coe

/-- When $0 < q$, `boundaryMatchSet f ⊆ cornerMatchSet f`. -/
theorem boundaryMatchSet_subset_cornerMatchSet {q : ℕ} (hq : 0 < q) (f : C(UnitCube q, ℝ)) :
    boundaryMatchSet f ⊆ cornerMatchSet f :=
  fun _ hg ε ↦ hg (cornerPoint ε) (cornerPoint_mem_cubeBoundary hq ε)

/-- In dimension $q = 1$, `boundaryMatchSet f` coincides with `cornerMatchSet f`. -/
theorem boundaryMatchSet_dim_one_eq_cornerMatchSet (f : C(UnitCube 1, ℝ)) :
    boundaryMatchSet f = cornerMatchSet f := Set.ext fun g ↦ agreesOnCubeBoundary_dim_one_iff g f

section LocalBranch

variable {q : ℕ} {N : Fin q → ℕ} (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
  (f b : C(UnitCube q, ℝ)) (r : CellIndex N → UnitCube q → ℝ → ℝ) (g : UnitCube q → ℝ)

/-- Local Read–Bajraktarević branch on subcell `idx`. -/
def alphaLocalBranch (idx : CellIndex N) (x : UnitCube q) : ℝ :=
  f x + r idx (cellInvMap uInv idx x) (g (cellInvMap uInv idx x)) -
    r idx (cellInvMap uInv idx x) (b (cellInvMap uInv idx x))

/-- Definitional unfolding of `alphaLocalBranch`. -/
lemma alphaLocalBranch_def (idx : CellIndex N) (x : UnitCube q) :
    alphaLocalBranch uInv f b r g idx x =
      f x + r idx (cellInvMap uInv idx x) (g (cellInvMap uInv idx x)) -
        r idx (cellInvMap uInv idx x) (b (cellInvMap uInv idx x)) := by rfl

/-- Evaluation formula for `alphaLocalBranch`. -/
@[simp, grind =] lemma alphaLocalBranch_apply (idx : CellIndex N) (x : UnitCube q) :
    alphaLocalBranch uInv f b r g idx x =
      f x + r idx (cellInvMap uInv idx x) (g (cellInvMap uInv idx x)) -
        r idx (cellInvMap uInv idx x) (b (cellInvMap uInv idx x)) := by rfl

end LocalBranch

/-- Pointwise Read–Bajraktarević operator $\mathbb{T}g$ glued across `subCell xNode`. -/
noncomputable def alphaRawOp {q : ℕ} {N : Fin q → ℕ} (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval) (f b : C(UnitCube q, ℝ))
    (r : CellIndex N → UnitCube q → ℝ → ℝ) (g : UnitCube q → ℝ) (x : UnitCube q) : ℝ :=
  Set.piecewiseCover (subCell xNode) (alphaLocalBranch uInv f b r g) g x

/-- Definitional unfolding of `alphaRawOp`. -/
lemma alphaRawOp_def {q : ℕ} {N : Fin q → ℕ} (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval) (f b : C(UnitCube q, ℝ))
    (r : CellIndex N → UnitCube q → ℝ → ℝ) (g : UnitCube q → ℝ) (x : UnitCube q) :
    alphaRawOp xNode uInv f b r g x =
      Set.piecewiseCover (subCell xNode) (alphaLocalBranch uInv f b r g) g x := by rfl

section GluingAPI

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
  (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
  {f b : C(UnitCube q, ℝ)} (hbf : AgreesOnCubeBoundary b f)

include hG hS hbf in
/-- **Exact Subcell-Seam Gluing Lemma**: under `AgreesOnCubeBoundary b f` and
`g ∈ boundaryMatchSet f`, any two local branches agree on `subCell xNode idx₁ ∩ subCell xNode idx₂`.
-/
theorem alphaLocalBranch_overlap_eq (r : CellIndex N → UnitCube q → ℝ → ℝ)
    {g : C(UnitCube q, ℝ)} (hg : g ∈ boundaryMatchSet f) {idx₁ idx₂ : CellIndex N} {x : UnitCube q}
    (hx₁ : x ∈ subCell xNode idx₁) (hx₂ : x ∈ subCell xNode idx₂) :
    alphaLocalBranch uInv f b r g idx₁ x = alphaLocalBranch uInv f b r g idx₂ x := by
  rcases eq_or_ne idx₁ idx₂ with rfl | hne
  · rfl
  · obtain ⟨hbd₁, hbd₂⟩ := hS.cellInvMap_mem_cubeBoundary_of_overlap hG hx₁ hx₂ hne
    simp [alphaLocalBranch_apply, (hg _ hbd₁).trans (hbf _ hbd₁).symm,
      (hg _ hbd₂).trans (hbf _ hbd₂).symm]

include hG hS hbf in
/-- Evaluation of `alphaRawOp` on `subCell xNode idx`. -/
theorem alphaRawOp_eq_of_mem_subCell (r : CellIndex N → UnitCube q → ℝ → ℝ)
    {g : C(UnitCube q, ℝ)} (hg : g ∈ boundaryMatchSet f) {idx : CellIndex N} {x : UnitCube q}
    (hx : x ∈ subCell xNode idx) :
    alphaRawOp xNode uInv f b r g x = alphaLocalBranch uInv f b r g idx x :=
  Set.piecewiseCover_of_mem
    (fun _ _ _ h₁ h₂ ↦ alphaLocalBranch_overlap_eq hG hS hbf r hg h₁ h₂) hx

include hG hS hbf in
/-- Evaluating `alphaRawOp` at `cellMap u idx x` yields `alphaVerticalMap u f b r idx x (g x)`. -/
theorem alphaRawOp_cellMap (r : CellIndex N → UnitCube q → ℝ → ℝ)
    {g : C(UnitCube q, ℝ)} (hg : g ∈ boundaryMatchSet f) (idx : CellIndex N) (x : UnitCube q) :
    alphaRawOp xNode uInv f b r g (cellMap u idx x) = alphaVerticalMap u f b r idx x (g x) := by
  rw [alphaRawOp_eq_of_mem_subCell hG hS hbf r hg (hS.cellMap_mem_subCell idx x),
    alphaLocalBranch_apply, hS.cellInvMap_cellMap idx x, alphaVerticalMap_apply]

section ContinuousOp

variable {r : CellIndex N → UnitCube q → ℝ → ℝ} (hr : ∀ idx, Continuous (Function.uncurry (r idx)))

include hG hS hbf hr in
/-- Global continuity of `alphaRawOp xNode uInv f b r g` on `UnitCube q`. -/
theorem continuous_alphaRawOp {g : C(UnitCube q, ℝ)} (hg : g ∈ boundaryMatchSet f) :
    Continuous (alphaRawOp xNode uInv f b r g) := by
  refine Set.continuous_piecewiseCover_of_iUnion_eq_univ
    (isClosed_subCell xNode) hG.iUnion_subCell_eq_univ
    (fun _ _ _ h₁ h₂ ↦ alphaLocalBranch_overlap_eq hG hS hbf r hg h₁ h₂) fun idx ↦ ?_
  have hinv := hS.continuousOn_cellInvMap idx
  exact (f.continuous.continuousOn.add
    ((hr idx).comp_continuousOn (hinv.prodMk (g.continuous.comp_continuousOn hinv)))).sub
    ((hr idx).comp_continuousOn (hinv.prodMk (b.continuous.comp_continuousOn hinv)))

/-- Bundled continuous Read–Bajraktarević image $\mathbb{T}g \in \mathcal{C}(I^q)$. -/
noncomputable def alphaRBOp (g : boundaryMatchSet f) : C(UnitCube q, ℝ) where
  toFun := alphaRawOp xNode uInv f b r g.1
  continuous_toFun := continuous_alphaRawOp hG hS hbf hr g.2

/-- Pointwise evaluation of `alphaRBOp`. -/
@[simp, grind =] lemma alphaRBOp_apply (g : boundaryMatchSet f) (x : UnitCube q) :
    alphaRBOp hG hS hbf hr g x = alphaRawOp xNode uInv f b r g.1 x := by rfl

/-- `alphaRBOp` maps `boundaryMatchSet f` into `boundaryMatchSet f`. -/
theorem alphaRBOp_mem_boundaryMatchSet (g : boundaryMatchSet f) :
    alphaRBOp hG hS hbf hr g ∈ boundaryMatchSet f := by
  intro x hbd
  obtain ⟨idx, hx⟩ := hG.exists_mem_subCell x
  have hy_bd := hS.cellInvMap_mem_cubeBoundary_of_mem_cubeBoundary hG hbd hx
  rw [alphaRBOp_apply, alphaRawOp_eq_of_mem_subCell hG hS hbf r g.2 hx, alphaLocalBranch_apply,
    (g.2 _ hy_bd).trans (hbf _ hy_bd).symm, add_sub_cancel_right]

/-- When $0 < q$, `alphaRBOp` interpolates `f` at every grid vertex `gridPoint xNode m` of $\Delta$.
-/
theorem alphaRBOp_gridPoint (hq : 0 < q) (g : boundaryMatchSet f) (m : NodeIndex N) :
    alphaRBOp hG hS hbf hr g (gridPoint xNode m) = f (gridPoint xNode m) := by
  obtain ⟨idx, hx⟩ := hG.exists_mem_subCell (gridPoint xNode m)
  obtain ⟨ε, rfl⟩ := (hG.gridPoint_mem_subCell_iff m idx).mp hx
  have hbd := cornerPoint_mem_cubeBoundary hq ε
  rw [alphaRBOp_apply, alphaRawOp_eq_of_mem_subCell hG hS hbf r g.2 hx, alphaLocalBranch_apply,
    hS.cellInvMap_gridPoint_cellEndpointNode idx ε, (g.2 _ hbd).trans (hbf _ hbd).symm,
    add_sub_cancel_right]

/-- Bundled Read–Bajraktarević self-operator on `boundaryMatchSet f`. -/
noncomputable def alphaRBOperator (g : boundaryMatchSet f) : boundaryMatchSet f :=
  ⟨alphaRBOp hG hS hbf hr g, alphaRBOp_mem_boundaryMatchSet hG hS hbf hr g⟩

/-- Definitional unfolding of `alphaRBOperator`. -/
lemma alphaRBOperator_def (g : boundaryMatchSet f) :
    alphaRBOperator hG hS hbf hr g =
      ⟨alphaRBOp hG hS hbf hr g, alphaRBOp_mem_boundaryMatchSet hG hS hbf hr g⟩ := by rfl

/-- Coercing `alphaRBOperator` to `C(UnitCube q, ℝ)` recovers `alphaRBOp`. -/
@[simp, norm_cast, grind =] lemma coe_alphaRBOperator (g : boundaryMatchSet f) :
    (alphaRBOperator hG hS hbf hr g : C(UnitCube q, ℝ)) = alphaRBOp hG hS hbf hr g := by rfl

/-- Compact-range preservation for `alphaRBOperator` on `Set.Icc a c`. -/
theorem range_alphaRBOperator_subset_Icc {a c : ℝ}
    (hK : ∀ idx x, ∀ y ∈ Set.Icc a c, alphaVerticalMap u f b r idx x y ∈ Set.Icc a c)
    {g : boundaryMatchSet f} (hg : Set.range g.1 ⊆ Set.Icc a c) :
    Set.range (alphaRBOperator hG hS hbf hr g).1 ⊆ Set.Icc a c := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨idx, hx⟩ := hG.exists_mem_subCell x
  rw [coe_alphaRBOperator, alphaRBOp_apply, alphaRawOp_eq_of_mem_subCell hG hS hbf r g.2 hx,
    alphaLocalBranch_apply]
  have hval : f x + r idx (cellInvMap uInv idx x) (g.1 (cellInvMap uInv idx x)) -
      r idx (cellInvMap uInv idx x) (b (cellInvMap uInv idx x)) =
      alphaVerticalMap u f b r idx (cellInvMap uInv idx x) (g.1 (cellInvMap uInv idx x)) := by
    simp [alphaVerticalMap_apply, hS.cellMap_cellInvMap_of_mem hx]
  exact hval ▸ hK idx (cellInvMap uInv idx x) _ (hg (Set.mem_range_self _))

end ContinuousOp

end GluingAPI

end AlphaRBOperator

/-! ### 3. Bivariate Counterexample for Corner-Only Base Agreement -/

section CornerOnlyCounterexample

private noncomputable def dyadicNode1D : Fin 3 → unitInterval
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ⟨1 / 2, by norm_num⟩
  | ⟨2, _⟩ => 1

private lemma isGridPartition_dyadic (q : ℕ) :
    IsGridPartition (fun _ : Fin q ↦ 2) (fun _ ↦ dyadicNode1D) := by
  rw [isGridPartition_iff]
  refine ⟨fun _ ↦ by decide, fun _ ↦ rfl, fun _ ↦ rfl, fun _ a b hab ↦ ?_⟩
  rw [← Subtype.coe_lt_coe]
  fin_cases a <;> fin_cases b <;> simp_all [dyadicNode1D]; norm_num

private lemma piecewiseCover_of_unique {ι X Y : Type*} {S : ι → Set X} {g : ι → X → Y}
    {f₀ : X → Y} {i : ι} {x : X} (hi : x ∈ S i) (huniq : ∀ j, x ∈ S j → j = i) :
    Set.piecewiseCover S g f₀ x = g i x := by
  rw [Set.piecewiseCover_def]
  split_ifs with hex
  · rw [huniq hex.choose hex.choose_spec]
  · exact False.elim (hex ⟨i, hi⟩)

/-- **Bivariate Corner-Only Counterexample**: on $I^2$ with the $2 \times 2$ dyadic grid, canonical
affine contractions, $f = 0$, $b(x_1, x_2) = x_1(1 - x_1)x_2 \ne f$ satisfying
`AgreesOnCorners b f`, and $r_{\mathrm{idx}}(x, y) = \frac{1}{2} y$ preserving $[-1, 1]$,
`alphaRawOp ... f` is discontinuous on $I^2$ across $x_2 = 1/2$. -/
theorem exists_bivariate_discontinuous_alphaRawOp_of_corners_only :
    ∃ (xNode : ∀ _ : Fin 2, Fin 3 → unitInterval) (f b : C(UnitCube 2, ℝ))
      (r : CellIndex (fun _ : Fin 2 ↦ 2) → UnitCube 2 → ℝ → ℝ),
      IsGridPartition (fun _ : Fin 2 ↦ 2) xNode ∧
      b ≠ f ∧ AgreesOnCorners b f ∧ f ∈ cornerMatchSet f ∧
      (∀ idx, Continuous (Function.uncurry (r idx))) ∧
      (∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ (1 / 2 : ℝ) * |y₁ - y₂|) ∧
      Set.range f ⊆ Set.Icc (-1 : ℝ) 1 ∧
      (∀ idx x, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        alphaVerticalMap (affineSubMap xNode) f b r idx x y ∈ Set.Icc (-1 : ℝ) 1) ∧
      ¬ Continuous (alphaRawOp xNode (affineSubInvMap xNode) f b r f) := by
  let xNode : ∀ _ : Fin 2, Fin 3 → unitInterval := fun _ ↦ dyadicNode1D
  have hG : IsGridPartition (fun _ : Fin 2 ↦ 2) xNode := isGridPartition_dyadic 2
  have hS := isSubintervalSystem_affine hG
  let f : C(UnitCube 2, ℝ) := ContinuousMap.const _ 0
  let hc0 : Continuous (fun x : UnitCube 2 ↦ (x 0 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 0)
  let hc1 : Continuous (fun x : UnitCube 2 ↦ (x 1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 1)
  let b : C(UnitCube 2, ℝ) :=
    ⟨fun x ↦ (x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ), (hc0.mul (continuous_const.sub hc0)).mul hc1⟩
  let r : CellIndex (fun _ : Fin 2 ↦ 2) → UnitCube 2 → ℝ → ℝ := fun _ _ y ↦ (1 / 2 : ℝ) * y
  have hbf_ne : b ≠ f := fun heq ↦ by
    have hval := DFunLike.congr_fun heq (fun _ ↦ ⟨1 / 2, by norm_num⟩); norm_num [b, f] at hval
  have hcorners : AgreesOnCorners b f := fun ε ↦ by
    change (cornerPoint ε 0 : ℝ) * (1 - (cornerPoint ε 0 : ℝ)) * (cornerPoint ε 1 : ℝ) = 0
    simp only [cornerPoint_apply]; cases ε 0 <;> norm_num
  have hr_lip : ∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ (1 / 2 : ℝ) * |y₁ - y₂| := by
    intro _ _ y₁ y₂
    rw [show (1 / 2 : ℝ) * y₁ - (1 / 2 : ℝ) * y₂ = (1 / 2 : ℝ) * (y₁ - y₂) by ring, abs_mul,
      abs_of_pos (by norm_num)]
  have hK : ∀ idx x, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      alphaVerticalMap (affineSubMap xNode) f b r idx x y ∈ Set.Icc (-1 : ℝ) 1 := by
    intro idx x y hy
    have hq0 : 0 ≤ (x 0 : ℝ) * (1 - (x 0 : ℝ)) ∧ (x 0 : ℝ) * (1 - (x 0 : ℝ)) ≤ 1 :=
      ⟨mul_nonneg (x 0).2.1 (by linarith [(x 0).2.2]), by nlinarith [(x 0).2.1, (x 0).2.2]⟩
    have hb0 : 0 ≤ (x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ) := mul_nonneg hq0.1 (x 1).2.1
    have hb1 : (x 0 : ℝ) * (1 - (x 0 : ℝ)) * (x 1 : ℝ) ≤ 1 := by nlinarith [hq0.2, (x 1).2.2]
    simp only [alphaVerticalMap_apply, f, ContinuousMap.const_apply, b, ContinuousMap.coe_mk, r,
      zero_add, Set.mem_Icc] at hy ⊢; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨xNode, f, b, r, hG, hbf_ne, hcorners, self_mem_cornerMatchSet f,
    fun _ ↦ continuous_const.mul continuous_snd, hr_lip,
    by rintro _ ⟨_, rfl⟩; norm_num [f], hK, fun hcont ↦ ?_⟩
  let qtr : unitInterval := ⟨1 / 4, by norm_num⟩; let hlf : unitInterval := ⟨1 / 2, by norm_num⟩
  let γ : unitInterval → UnitCube 2 := fun t k ↦ if k = 0 then qtr else t
  have hcomp := hcont.comp (continuous_pi fun k ↦ by
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    exacts [continuous_const, continuous_id] : Continuous γ)
  let c₀₀ : CellIndex (fun _ : Fin 2 ↦ 2) := fun _ ↦ 0
  let c₀₁ : CellIndex (fun _ : Fin 2 ↦ 2) := fun k ↦ if k = 0 then 0 else 1
  have hidx0 : ∀ (t : unitInterval) (idx : CellIndex (fun _ : Fin 2 ↦ 2)),
      γ t ∈ subCell xNode idx → (idx 0 : ℕ) = 0 := fun t idx hidx ↦ by
    have hk0 := (mem_subInterval_iff_coe.mp (mem_subCell_iff.mp hidx 0)).1
    rcases Fin.exists_fin_two.mp ⟨idx 0, rfl⟩ with h0 | h0
    · simp [h0]
    · simp [h0, γ, qtr, xNode, dyadicNode1D] at hk0; linarith
  have h_lo : ∀ t : unitInterval, (t : ℝ) < 1 / 2 →
      alphaRawOp xNode (affineSubInvMap xNode) f b r f (γ t) = -(1 / 4 : ℝ) * (t : ℝ) := by
    intro t ht
    have hmem : γ t ∈ subCell xNode c₀₀ := mem_subCell_iff.mpr fun k ↦ by
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> rw [mem_subInterval_iff_coe]
      · dsimp only [γ, qtr, c₀₀, xNode, dyadicNode1D]; norm_num
      · exact ⟨t.2.1, ht.le⟩
    have huniq : ∀ idx, γ t ∈ subCell xNode idx → idx = c₀₀ := fun idx hidx ↦ by
      ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · exact hidx0 t idx hidx
      · have hk1 := (mem_subInterval_iff_coe.mp (mem_subCell_iff.mp hidx 1)).1
        rcases Fin.exists_fin_two.mp ⟨idx 1, rfl⟩ with h1 | h1
        · simp [h1, c₀₀]
        · simp [h1, γ, xNode, dyadicNode1D] at hk1; linarith
    rw [alphaRawOp_def, piecewiseCover_of_unique hmem huniq, alphaLocalBranch_apply]
    have hz0 : ((cellInvMap (affineSubInvMap xNode) c₀₀ (γ t) 0) : ℝ) = 1 / 2 := by
      have h0 := congr_arg (fun p : UnitCube 2 ↦ (p 0 : ℝ)) (hS.cellMap_cellInvMap_of_mem hmem)
      simp [cellMap_apply, cellInvMap_apply, hG.coe_affineSubMap, affineSubScale_apply, c₀₀,
        xNode, dyadicNode1D, γ, qtr] at h0 ⊢; linarith
    have hz1 : ((cellInvMap (affineSubInvMap xNode) c₀₀ (γ t) 1) : ℝ) = 2 * (t : ℝ) := by
      have h1 := congr_arg (fun p : UnitCube 2 ↦ (p 1 : ℝ)) (hS.cellMap_cellInvMap_of_mem hmem)
      simp [cellMap_apply, cellInvMap_apply, hG.coe_affineSubMap, affineSubScale_apply, c₀₀,
        xNode, dyadicNode1D, γ] at h1 ⊢; linarith
    simp only [f, ContinuousMap.const_apply, b, ContinuousMap.coe_mk, r, hz0, hz1]; ring
  have h_hi : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      alphaRawOp xNode (affineSubInvMap xNode) f b r f (γ t) =
        -(1 / 8 : ℝ) * (2 * (t : ℝ) - 1) := by
    intro t ht
    have hmem : γ t ∈ subCell xNode c₀₁ := mem_subCell_iff.mpr fun k ↦ by
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> rw [mem_subInterval_iff_coe]
      · dsimp only [γ, qtr, c₀₁, xNode, dyadicNode1D]; norm_num
      · exact ⟨ht.le, t.2.2⟩
    have huniq : ∀ idx, γ t ∈ subCell xNode idx → idx = c₀₁ := fun idx hidx ↦ by
      ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · exact hidx0 t idx hidx
      · have hk1 := (mem_subInterval_iff_coe.mp (mem_subCell_iff.mp hidx 1)).2
        rcases Fin.exists_fin_two.mp ⟨idx 1, rfl⟩ with h1 | h1
        · simp [h1, γ, xNode, dyadicNode1D] at hk1; linarith
        · simp [h1, c₀₁]
    rw [alphaRawOp_def, piecewiseCover_of_unique hmem huniq, alphaLocalBranch_apply]
    have hw0 : ((cellInvMap (affineSubInvMap xNode) c₀₁ (γ t) 0) : ℝ) = 1 / 2 := by
      have h0 := congr_arg (fun p : UnitCube 2 ↦ (p 0 : ℝ)) (hS.cellMap_cellInvMap_of_mem hmem)
      simp [cellMap_apply, cellInvMap_apply, hG.coe_affineSubMap, affineSubScale_apply, c₀₁,
        xNode, dyadicNode1D, γ, qtr] at h0 ⊢; linarith
    have hw1 : ((cellInvMap (affineSubInvMap xNode) c₀₁ (γ t) 1) : ℝ) = 2 * (t : ℝ) - 1 := by
      have h1 := congr_arg (fun p : UnitCube 2 ↦ (p 1 : ℝ)) (hS.cellMap_cellInvMap_of_mem hmem)
      simp [cellMap_apply, cellInvMap_apply, hG.coe_affineSubMap, affineSubScale_apply, c₀₁,
        xNode, dyadicNode1D, γ] at h1 ⊢; linarith
    simp only [f, ContinuousMap.const_apply, b, ContinuousMap.coe_mk, r, hw0, hw1]; ring
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep_bd : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 4) ∧ 1 / ((n : ℝ) + 4) ≤ 1 / 4 := fun n ↦
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let tLo : ℕ → unitInterval := fun n ↦
    ⟨1 / 2 - 1 / ((n : ℝ) + 4), by linarith [(hstep_bd n).2], by linarith [(hstep_bd n).1]⟩
  let tHi : ℕ → unitInterval := fun n ↦
    ⟨1 / 2 + 1 / ((n : ℝ) + 4), by linarith [(hstep_bd n).1], by linarith [(hstep_bd n).2]⟩
  have htLo : Tendsto tLo atTop (nhds hlf) :=
    tendsto_subtype_rng.mpr (by simpa [tLo, hlf] using tendsto_const_nhds.sub hinv_tend)
  have htHi : Tendsto tHi atTop (nhds hlf) :=
    tendsto_subtype_rng.mpr (by simpa [tHi, hlf] using tendsto_const_nhds.add hinv_tend)
  have hlim_lo : Tendsto (fun n ↦ alphaRawOp xNode (affineSubInvMap xNode) f b r f (γ (tLo n)))
      atTop (nhds (-(1 / 8 : ℝ))) := by
    rw [funext fun n ↦ h_lo (tLo n) (by change 1 / 2 - _ < 1 / 2; linarith [(hstep_bd n).1]),
      ← show -(1 / 4 : ℝ) * (hlf : ℝ) = -(1 / 8 : ℝ) by norm_num [hlf]]
    exact tendsto_const_nhds.mul ((continuous_subtype_val.tendsto hlf).comp htLo)
  have hlim_hi : Tendsto (fun n ↦ alphaRawOp xNode (affineSubInvMap xNode) f b r f (γ (tHi n)))
      atTop (nhds (0 : ℝ)) := by
    rw [funext fun n ↦ h_hi (tHi n) (by change 1 / 2 < 1 / 2 + _; linarith [(hstep_bd n).1]),
      ← show -(1 / 8 : ℝ) * (2 * (hlf : ℝ) - 1) = 0 by norm_num [hlf]]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul ((continuous_subtype_val.tendsto hlf).comp htHi)).sub
        tendsto_const_nhds)
  linarith [tendsto_nhds_unique hlim_lo ((hcomp.tendsto hlf).comp htLo),
    tendsto_nhds_unique ((hcomp.tendsto hlf).comp htHi) hlim_hi]

end CornerOnlyCounterexample

/-! ### 4. Multivariate $\alpha$-Fractal Functions for Matkowski Contractions -/

section AlphaMatkowski

section GeneralDim

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}

/-- When $0 < q$, any continuous solution of the $\alpha$-fractal self-referential equation
automatically belongs to `boundaryMatchSet f`. -/
theorem mem_boundaryMatchSet_of_selfReferential (hq : 0 < q)
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube q, ℝ)} (hbf : AgreesOnCubeBoundary b f)
    {r : CellIndex N → UnitCube q → ℝ → ℝ} {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    (hr_phi : ∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ φ |y₁ - y₂|) {g : C(UnitCube q, ℝ)}
    (heq : ∀ idx x, g (cellMap u idx x) = alphaVerticalMap u f b r idx x (g x)) :
    g ∈ boundaryMatchSet f := by
  have hbd_ne : (cubeBoundary q).Nonempty :=
    ⟨cornerPoint (fun _ ↦ false), cornerPoint_mem_cubeBoundary hq _⟩
  obtain ⟨x₀, hx₀_bd, hx₀_max⟩ := (isClosed_cubeBoundary q).isCompact.exists_isMaxOn hbd_ne
    (continuous_abs.comp (g.continuous.sub f.continuous)).continuousOn
  obtain ⟨idx, hx₀_cell⟩ := hG.exists_mem_subCell x₀
  set y₀ := cellInvMap uInv idx x₀
  have hy₀_bd := hS.cellInvMap_mem_cubeBoundary_of_mem_cubeBoundary hG hx₀_bd hx₀_cell
  have hcell := hS.cellMap_cellInvMap_of_mem hx₀_cell
  have hstep : |g x₀ - f x₀| ≤ φ |g x₀ - f x₀| := by
    have hgx₀ := heq idx y₀
    rw [hcell, alphaVerticalMap_apply, hcell, hbf y₀ hy₀_bd] at hgx₀
    have hsub_eq : g x₀ - f x₀ = r idx y₀ (g y₀) - r idx y₀ (f y₀) := by linarith
    calc |g x₀ - f x₀| = |r idx y₀ (g y₀) - r idx y₀ (f y₀)| := by rw [hsub_eq]
      _ ≤ φ |g y₀ - f y₀| := hr_phi idx y₀ (g y₀) (f y₀)
      _ ≤ φ |g x₀ - f x₀| := hφ.monotoneOn (abs_nonneg _) (abs_nonneg _)
          (isMaxOn_iff.mp hx₀_max y₀ hy₀_bd)
  have hmax_zero : |g x₀ - f x₀| = 0 := by
    rcases eq_or_lt_of_le (abs_nonneg (g x₀ - f x₀)) with h0 | hpos
    · exact h0.symm
    · exact False.elim ((hφ.apply_lt_self hpos).not_ge hstep)
  exact fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (hmax_zero ▸ isMaxOn_iff.mp hx₀_max x hx) (abs_nonneg _)))

section FixedOperator

variable (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
  {f b : C(UnitCube q, ℝ)} (hbf : AgreesOnCubeBoundary b f)
  {r : CellIndex N → UnitCube q → ℝ → ℝ} (hr : ∀ idx, Continuous (Function.uncurry (r idx)))
  {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
  (hr_phi : ∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ φ |y₁ - y₂|)

include hφ hr_phi in
/-- `alphaRBOperator` is a Matkowski $\varphi$-contraction on `boundaryMatchSet f`. -/
theorem isPhiContraction_alphaRBOperator :
    IsPhiContraction φ (alphaRBOperator hG hS hbf hr) := by
  refine ⟨hφ, fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_alphaRBOperator, coe_alphaRBOperator]
  obtain ⟨x₀, hx₀⟩ := exists_mem_dist_eq_abs_sub (alphaRBOp hG hS hbf hr g₁)
    (alphaRBOp hG hS hbf hr g₂)
  obtain ⟨idx, hmem⟩ := hG.exists_mem_subCell x₀
  rw [hx₀, alphaRBOp_apply, alphaRBOp_apply,
    alphaRawOp_eq_of_mem_subCell hG hS hbf r g₁.2 hmem,
    alphaRawOp_eq_of_mem_subCell hG hS hbf r g₂.2 hmem,
    alphaLocalBranch_apply, alphaLocalBranch_apply]
  set y₀ := cellInvMap uInv idx x₀
  have hdiff : f x₀ + r idx y₀ (g₁.1 y₀) - r idx y₀ (b y₀) -
      (f x₀ + r idx y₀ (g₂.1 y₀) - r idx y₀ (b y₀)) = r idx y₀ (g₁.1 y₀) - r idx y₀ (g₂.1 y₀) := by
    ring
  exact hdiff ▸ (hr_phi idx y₀ (g₁.1 y₀) (g₂.1 y₀)).trans
    (hφ.monotoneOn (abs_nonneg _) dist_nonneg (abs_sub_apply_le_dist g₁.1 g₂.1 y₀))

/-- The unique Matkowski $\alpha$-fractal function $f^\varphi_{\Delta, b} \in \mathcal{C}(I^q)$. -/
noncomputable def alphaMatkowskiFractal : C(UnitCube q, ℝ) :=
  ((isPhiContraction_alphaRBOperator hG hS hbf hr hφ hr_phi).fixedPoint : boundaryMatchSet f).1

/-- `alphaMatkowskiFractal` belongs to `boundaryMatchSet f`. -/
theorem alphaMatkowskiFractal_mem_boundaryMatchSet :
    alphaMatkowskiFractal hG hS hbf hr hφ hr_phi ∈ boundaryMatchSet f :=
  ((isPhiContraction_alphaRBOperator hG hS hbf hr hφ hr_phi).fixedPoint : boundaryMatchSet f).2

/-- Fixed-point identity $\mathbb{T}(f^\varphi_{\Delta, b}) = f^\varphi_{\Delta, b}$. -/
@[simp] theorem alphaRBOp_alphaMatkowskiFractal :
    alphaRBOp hG hS hbf hr
      ⟨alphaMatkowskiFractal hG hS hbf hr hφ hr_phi,
        alphaMatkowskiFractal_mem_boundaryMatchSet hG hS hbf hr hφ hr_phi⟩ =
      alphaMatkowskiFractal hG hS hbf hr hφ hr_phi :=
  congr_arg Subtype.val
    (isPhiContraction_alphaRBOperator hG hS hbf hr hφ hr_phi).isFixedPt_fixedPoint

/-- Self-referential functional equation for `alphaMatkowskiFractal`. -/
theorem alphaMatkowskiFractal_cellMap (idx : CellIndex N) (x : UnitCube q) :
    alphaMatkowskiFractal hG hS hbf hr hφ hr_phi (cellMap u idx x) =
      alphaVerticalMap u f b r idx x (alphaMatkowskiFractal hG hS hbf hr hφ hr_phi x) := by
  calc alphaMatkowskiFractal hG hS hbf hr hφ hr_phi (cellMap u idx x)
      = alphaRBOp hG hS hbf hr
          ⟨alphaMatkowskiFractal hG hS hbf hr hφ hr_phi,
            alphaMatkowskiFractal_mem_boundaryMatchSet hG hS hbf hr hφ hr_phi⟩
          (cellMap u idx x) := by rw [alphaRBOp_alphaMatkowskiFractal]
    _ = alphaVerticalMap u f b r idx x (alphaMatkowskiFractal hG hS hbf hr hφ hr_phi x) :=
        alphaRawOp_cellMap hG hS hbf r
          (alphaMatkowskiFractal_mem_boundaryMatchSet hG hS hbf hr hφ hr_phi) idx x

/-- When $0 < q$, `alphaMatkowskiFractal` interpolates `f` at every grid node of $\Delta$. -/
theorem alphaMatkowskiFractal_gridPoint (hq : 0 < q) (m : NodeIndex N) :
    alphaMatkowskiFractal hG hS hbf hr hφ hr_phi (gridPoint xNode m) = f (gridPoint xNode m) := by
  simpa [alphaRBOp_alphaMatkowskiFractal hG hS hbf hr hφ hr_phi] using
    alphaRBOp_gridPoint hG hS hbf hr hq
      ⟨alphaMatkowskiFractal hG hS hbf hr hφ hr_phi,
        alphaMatkowskiFractal_mem_boundaryMatchSet hG hS hbf hr hφ hr_phi⟩ m

/-- Graph invariance $\mathcal{G}(f^\varphi_{\Delta, b}) =
\bigcup_{\mathrm{idx}} W_{\mathrm{idx}}(\mathcal{G}(f^\varphi_{\Delta, b}))$. -/
theorem graphSet_alphaMatkowskiFractal_eq_iUnion :
    graphSet (alphaMatkowskiFractal hG hS hbf hr hφ hr_phi) =
      ⋃ idx : CellIndex N,
        alphaIFSMap u f b r idx '' graphSet (alphaMatkowskiFractal hG hS hbf hr hφ hr_phi) := by
  set fStar := alphaMatkowskiFractal hG hS hbf hr hφ hr_phi
  ext ⟨x, z⟩
  simp only [mem_graphSet_iff, mem_iUnion, mem_image, Prod.exists, alphaIFSMap_apply, Prod.mk.injEq]
  refine ⟨fun hzx ↦ ?_, ?_⟩
  · obtain ⟨idx, hx_cell⟩ := hG.exists_mem_subCell x
    refine ⟨idx, cellInvMap uInv idx x, fStar (cellInvMap uInv idx x), rfl,
      hS.cellMap_cellInvMap_of_mem hx_cell, ?_⟩
    rw [← alphaMatkowskiFractal_cellMap hG hS hbf hr hφ hr_phi idx (cellInvMap uInv idx x),
      hS.cellMap_cellInvMap_of_mem hx_cell, hzx]
  · rintro ⟨idx, x₀, z₀, rfl, rfl, rfl⟩
    exact (alphaMatkowskiFractal_cellMap hG hS hbf hr hφ hr_phi idx x₀).symm

/-- Compact-interval range invariance for `alphaMatkowskiFractal` on `Set.Icc a c`. -/
theorem range_alphaMatkowskiFractal_subset_Icc {a c : ℝ} (hf_range : Set.range f ⊆ Set.Icc a c)
    (hK : ∀ idx x, ∀ y ∈ Set.Icc a c, alphaVerticalMap u f b r idx x y ∈ Set.Icc a c) :
    Set.range (alphaMatkowskiFractal hG hS hbf hr hφ hr_phi) ⊆ Set.Icc a c := by
  let hCon := isPhiContraction_alphaRBOperator hG hS hbf hr hφ hr_phi
  let g₀ : boundaryMatchSet f := ⟨f, self_mem_boundaryMatchSet f⟩
  have hiter : ∀ n : ℕ, Set.range ((alphaRBOperator hG hS hbf hr)^[n] g₀).1 ⊆ Set.Icc a c := by
    intro n; induction n with
    | zero => exact hf_range
    | succ k ih =>
      exact Function.iterate_succ_apply' _ k g₀ ▸
        range_alphaRBOperator_subset_Icc hG hS hbf hr hK ih
  have htend := (continuous_subtype_val.tendsto hCon.fixedPoint).comp (hCon.tendsto_iterate g₀)
  rintro _ ⟨x, rfl⟩
  exact isClosed_Icc.mem_of_tendsto (((continuous_eval_const x).tendsto _).comp htend)
    (Eventually.of_forall fun n ↦ hiter n (Set.mem_range_self x))

include hG hS hbf hr hφ hr_phi in
/-- **Multivariate Matkowski $\alpha$-Fractal Function Theorem**: existence and uniqueness of the
continuous solution to the $\alpha$-fractal self-referential equation on `UnitCube q` ($0 < q$). -/
theorem existsUnique_alphaMatkowskiFractal (hq : 0 < q) :
    ∃! g : C(UnitCube q, ℝ),
      ∀ idx x, g (cellMap u idx x) = alphaVerticalMap u f b r idx x (g x) := by
  refine ⟨alphaMatkowskiFractal hG hS hbf hr hφ hr_phi,
    alphaMatkowskiFractal_cellMap hG hS hbf hr hφ hr_phi, fun g hg_eq ↦ ?_⟩
  have hg_bd := mem_boundaryMatchSet_of_selfReferential hq hG hS hbf hφ hr_phi hg_eq
  have hg_fp : Function.IsFixedPt (alphaRBOperator hG hS hbf hr) ⟨g, hg_bd⟩ := by
    ext x; obtain ⟨idx, hx⟩ := hG.exists_mem_subCell x
    have hcell := hS.cellMap_cellInvMap_of_mem hx
    rw [coe_alphaRBOperator, alphaRBOp_apply, alphaRawOp_eq_of_mem_subCell hG hS hbf r hg_bd hx,
      alphaLocalBranch_apply]
    have hval := hg_eq idx (cellInvMap uInv idx x)
    rw [hcell, alphaVerticalMap_apply, hcell] at hval; linarith
  exact congr_arg Subtype.val
    ((isPhiContraction_alphaRBOperator hG hS hbf hr hφ hr_phi).eq_fixedPoint_of_isFixedPt hg_fp)

end FixedOperator

end GeneralDim

/-- **Univariate ($q = 1$) Matkowski $\alpha$-Fractal Function Theorem**: corner agreement
`AgreesOnCorners b f` alone suffices in dimension $q = 1$. -/
theorem existsUnique_alphaMatkowskiFractal_dim_one {N : Fin 1 → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube 1, ℝ)} (hcorners : AgreesOnCorners b f)
    {r : CellIndex N → UnitCube 1 → ℝ → ℝ} (hr : ∀ idx, Continuous (Function.uncurry (r idx)))
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    (hr_phi : ∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ φ |y₁ - y₂|) :
    ∃! g : C(UnitCube 1, ℝ),
      (∀ idx x, g (cellMap u idx x) = alphaVerticalMap u f b r idx x (g x)) ∧
      (∀ m : NodeIndex N, g (gridPoint xNode m) = f (gridPoint xNode m)) ∧
      graphSet g = ⋃ idx : CellIndex N, alphaIFSMap u f b r idx '' graphSet g := by
  have hbf := (agreesOnCubeBoundary_dim_one_iff b f).mpr hcorners
  obtain ⟨gStar, hg_eq, hg_uniq⟩ :=
    existsUnique_alphaMatkowskiFractal hG hS hbf hr hφ hr_phi Nat.one_pos
  have h_eq_star : gStar = alphaMatkowskiFractal hG hS hbf hr hφ hr_phi :=
    (hg_uniq _ (alphaMatkowskiFractal_cellMap hG hS hbf hr hφ hr_phi)).symm
  refine ⟨gStar, ⟨hg_eq,
      h_eq_star ▸ alphaMatkowskiFractal_gridPoint hG hS hbf hr hφ hr_phi Nat.one_pos,
      h_eq_star ▸ graphSet_alphaMatkowskiFractal_eq_iUnion hG hS hbf hr hφ hr_phi⟩,
    fun g hg ↦ hg_uniq g hg.1⟩

end AlphaMatkowski

/-! ### 5. Multivariate $\alpha$-Fractal Functions for Rakotch Contractions -/

section AlphaRakotch

/-- Any Rakotch control function that is monotone on $[0, \infty)$ vanishes at $0$. -/
theorem map_zero_of_rakotchControl_monotoneOn {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    (hmono : MonotoneOn φ (Set.Ici 0)) : φ 0 = 0 := by
  have h0 : 0 ≤ φ 0 := hφ.apply_nonneg le_rfl
  by_contra hne; have hpos : 0 < φ 0 := lt_of_le_of_ne h0 (Ne.symm hne)
  linarith [hmono le_rfl (half_pos hpos).le (show 0 ≤ φ 0 / 2 by linarith),
    hφ.apply_lt_self (half_pos hpos)]

/-- Any Rakotch control function monotone on $[0, \infty)$ satisfies $\varphi(t) \le t$. -/
theorem apply_le_self_of_rakotchControl_monotoneOn {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    (hmono : MonotoneOn φ (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) : φ t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [map_zero_of_rakotchControl_monotoneOn hφ hmono]
  · exact (hφ.apply_lt_self hpos).le

/-- Horizontal Lipschitz and vertical Rakotch bounds on $r_{\mathrm{idx}}$ imply joint continuity.
-/
theorem continuous_uncurry_of_horizontal_lipschitz_rakotch {q : ℕ} {N : Fin q → ℕ}
    {Lr : Fin q → ℝ} (hLr : ∀ k, 0 ≤ Lr k) {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    (hmono : MonotoneOn φ (Set.Ici 0)) {r : CellIndex N → UnitCube q → ℝ → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |r idx x z₁ - r idx y z₂| ≤ (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|)
    (idx : CellIndex N) : Continuous (Function.uncurry (r idx)) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(∑ k : Fin q, Lr k) + 1,
    add_nonneg (Finset.sum_nonneg fun k _ ↦ hLr k) zero_le_one⟩) fun p₁ p₂ ↦ ?_).continuous
  change |r idx p₁.1 p₁.2 - r idx p₂.1 p₂.2| ≤ ((∑ k : Fin q, Lr k) + 1) * dist p₁ p₂
  have hsum_le : ∑ k : Fin q, Lr k * |(p₁.1 k : ℝ) - (p₂.1 k : ℝ)| ≤
      (∑ k : Fin q, Lr k) * dist p₁ p₂ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (((Real.dist_eq _ _).symm ▸ dist_le_pi_dist p₁.1 p₂.1 k).trans (le_max_left _ _)) (hLr k)
  have hz : φ |p₁.2 - p₂.2| ≤ dist p₁ p₂ :=
    (apply_le_self_of_rakotchControl_monotoneOn hφ hmono (abs_nonneg _)).trans
      ((Real.dist_eq p₁.2 p₂.2).symm ▸ le_max_right _ _)
  linarith [hr_mixed idx p₁.1 p₂.1 p₁.2 p₂.2]

section GridRakotch

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}

/-- Horizontal-Lipschitz and vertical-Rakotch estimate for `alphaVerticalMap`. -/
theorem abs_alphaVerticalMap_sub_le (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube q, ℝ)} {Lf Lb Lr : Fin q → ℝ} (hLf : ∀ k, 0 ≤ Lf k)
    (hf_lip : ∀ x y : UnitCube q, |f x - f y| ≤ ∑ k : Fin q, Lf k * |(x k : ℝ) - (y k : ℝ)|)
    (hb_lip : ∀ x y : UnitCube q, |b x - b y| ≤ ∑ k : Fin q, Lb k * |(x k : ℝ) - (y k : ℝ)|)
    {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) (hmono : MonotoneOn φ (Set.Ici 0))
    {r : CellIndex N → UnitCube q → ℝ → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |r idx x z₁ - r idx y z₂| ≤ (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ) :
    |alphaVerticalMap u f b r idx x z₁ - alphaVerticalMap u f b r idx y z₂| ≤
      (∑ k : Fin q, (Lf k + 2 * Lr k + Lb k) * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂| := by
  have htri : |alphaVerticalMap u f b r idx x z₁ - alphaVerticalMap u f b r idx y z₂| ≤
      |f (cellMap u idx x) - f (cellMap u idx y)| + |r idx x z₁ - r idx y z₂| +
        |r idx x (b x) - r idx y (b y)| := by
    rw [show alphaVerticalMap u f b r idx x z₁ - alphaVerticalMap u f b r idx y z₂ =
      (f (cellMap u idx x) - f (cellMap u idx y)) + (r idx x z₁ - r idx y z₂) -
        (r idx x (b x) - r idx y (b y)) by simp only [alphaVerticalMap_apply]; ring]
    linarith [abs_sub ((f (cellMap u idx x) - f (cellMap u idx y)) + (r idx x z₁ - r idx y z₂))
      (r idx x (b x) - r idx y (b y)),
      abs_add_le (f (cellMap u idx x) - f (cellMap u idx y)) (r idx x z₁ - r idx y z₂)]
  have h1 : |f (cellMap u idx x) - f (cellMap u idx y)| ≤
      ∑ k : Fin q, Lf k * |(x k : ℝ) - (y k : ℝ)| :=
    (hf_lip (cellMap u idx x) (cellMap u idx y)).trans <| Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (by
        simpa only [cellMap_apply] using (hS.abs_sub_le k (idx k) (x k) (y k)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (hS.mu_lt_one k (idx k)).le)) (hLf k)
  have hcomb : (∑ k : Fin q, Lf k * |(x k : ℝ) - (y k : ℝ)|) +
      (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) +
      (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) +
      (∑ k : Fin q, Lb k * |(x k : ℝ) - (y k : ℝ)|) =
      ∑ k : Fin q, (Lf k + 2 * Lr k + Lb k) * |(x k : ℝ) - (y k : ℝ)| := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hr_mixed idx x y z₁ z₂, hr_mixed idx x y (b x) (b y),
    (apply_le_self_of_rakotchControl_monotoneOn hφ hmono (abs_nonneg _)).trans (hb_lip x y)]

/-- Rakotch contractivity of `alphaWeightedIFSMap θ u f b r idx` on `WeightedGraphSpace q θ`
whenever $\theta \in (0, 1)$, $c \in [0, 1)$, and $\mu_{k, i} + \theta M_k + \theta \le c$. -/
theorem isRakotchContraction_alphaWeightedIFSMap_of_theta (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube q, ℝ)} {r : CellIndex N → UnitCube q → ℝ → ℝ} {M : Fin q → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRakotchControl φ) (hmono : MonotoneOn φ (Set.Ici 0))
    {θ c : ℝ} [Fact (0 < θ)] (hθ1 : θ < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hF : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |alphaVerticalMap u f b r idx x z₁ - alphaVerticalMap u f b r idx y z₂| ≤
        (∑ k : Fin q, M k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|)
    (hθ_mu : ∀ k i, μ k i + θ * M k + θ ≤ c) (idx : CellIndex N) :
    IsRakotchContractionWith (fun t ↦ if 0 ≤ t then max (c * t) (φ t) else 0)
      (alphaWeightedIFSMap θ u f b r idx) := by
  have hθ0 : 0 < θ := Fact.out
  have hφ0 : φ 0 = 0 := map_zero_of_rakotchControl_monotoneOn hφ hmono
  let ψ : ℝ → ℝ := fun t ↦ if 0 ≤ t then max (c * t) (φ t) else 0
  have hψ_div : ∀ u > 0, ψ u / u = max c (φ u / u) := fun u hu ↦ by
    simp only [ψ, hu.le, ↓reduceIte]; rcases le_total (c * u) (φ u) with hle | hle
    · rw [max_eq_right hle, max_eq_right ((le_div_iff₀ hu).mpr hle)]
    · rw [max_eq_left hle, max_eq_left ((div_le_iff₀ hu).mpr hle), mul_div_cancel_right₀ c hu.ne']
  have hψ_ctrl : IsRakotchControl ψ := isRakotchControl_iff.mpr
    ⟨fun t (ht : 0 ≤ t) ↦ by
        simp only [ψ, ht, ↓reduceIte, mem_Ici]; exact (mul_nonneg hc0 ht).trans (le_max_left _ _),
      fun t ht ↦ by
        simp only [ψ, ht.le, ↓reduceIte]
        exact (_root_.div_lt_one ht).mpr (max_lt (by nlinarith) (hφ.apply_lt_self ht)),
      fun s hs t ht hst ↦ by
        dsimp only; rw [hψ_div s hs, hψ_div t ht]
        exact max_le_max le_rfl (hφ.antitoneOn_div hs ht hst)⟩
  refine isRakotchContractionWith_iff.mpr ⟨hψ_ctrl, fun p₁ p₂ ↦ ?_⟩
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · simp [hφ0]
  · set dx := ∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|
    set dz := |p₁.toProd.2 - p₂.toProd.2|
    have hdx0 : 0 ≤ dx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hdz0 : 0 ≤ dz := abs_nonneg _
    have hD_eq : dist p₁ p₂ = dx + θ * dz := dist_weightedGraphSpace_eq p₁ p₂
    have hD_pos : 0 < dist p₁ p₂ := dist_pos.mpr hne
    set S := dx + dz
    have hDS : dist p₁ p₂ ≤ S := by rw [hD_eq]; dsimp only [S]; nlinarith
    have hS_pos : 0 < S := lt_of_lt_of_le hD_pos hDS
    have hhor : ∑ k : Fin q,
        |((alphaWeightedIFSMap θ u f b r idx p₁).toProd.1 k : ℝ) -
          ((alphaWeightedIFSMap θ u f b r idx p₂).toProd.1 k : ℝ)| ≤
        ∑ k : Fin q, μ k (idx k) * |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)| :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [toProd_alphaWeightedIFSMap, alphaIFSMap_apply, cellMap_apply] using
          hS.abs_sub_le k (idx k) (p₁.toProd.1 k) (p₂.toProd.1 k)
    have hver : |(alphaWeightedIFSMap θ u f b r idx p₁).toProd.2 -
        (alphaWeightedIFSMap θ u f b r idx p₂).toProd.2| ≤
        (∑ k : Fin q, M k * |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|) + φ dz := by
      simpa only [toProd_alphaWeightedIFSMap, alphaIFSMap_apply] using
        hF idx p₁.toProd.1 p₂.toProd.1 p₁.toProd.2 p₂.toProd.2
    have hsum_c : (∑ k : Fin q, μ k (idx k) * |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|) +
        θ * (∑ k : Fin q, M k * |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|) ≤ (c - θ) * dx := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ by
        nlinarith [hθ_mu k (idx k), abs_nonneg ((p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ))]
    have hφ_le : φ dz ≤ φ S := hmono hdz0 hS_pos.le (by dsimp only [S]; linarith)
    set qS := φ S / S; set qD := φ (dist p₁ p₂) / dist p₁ p₂
    have hqS_lt : qS < 1 := hφ.div_lt_one hS_pos
    have hqS_mul : qS * S = φ S := div_mul_cancel₀ _ hS_pos.ne'
    have hqD_mul : qD * dist p₁ p₂ = φ (dist p₁ p₂) := div_mul_cancel₀ _ hD_pos.ne'
    have hq_anti : qS ≤ qD := hφ.antitoneOn_div hD_pos hS_pos hDS
    have hstep1 : dist (alphaWeightedIFSMap θ u f b r idx p₁)
        (alphaWeightedIFSMap θ u f b r idx p₂) ≤ (c - θ) * dx + θ * φ S := by
      rw [dist_weightedGraphSpace_eq]; nlinarith
    have hstep2 : (c - θ) * dx + θ * φ S ≤ c * dx + qD * (θ * dz) := by
      rw [show (c - θ) * dx + θ * φ S = (c - θ + θ * qS) * dx + qS * (θ * dz) by
        rw [← hqS_mul]; dsimp only [S]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hdx0)
        (mul_le_mul_of_nonneg_right hq_anti (by positivity))
    have hstep3 : c * dx + qD * (θ * dz) ≤ ψ (dist p₁ p₂) := by
      simp only [ψ, hD_pos.le, ↓reduceIte, le_max_iff]; rcases le_total c qD with hcq | hcq
      · exact Or.inr (by rw [← hqD_mul, hD_eq]; linarith [mul_le_mul_of_nonneg_right hcq hdx0])
      · exact Or.inl
          (by rw [hD_eq]; linarith [mul_le_mul_of_nonneg_right hcq (mul_nonneg hθ0.le hdz0)])
    linarith

/-- Existence of $\theta \in (0, 1)$ making all `alphaWeightedIFSMap` branches Rakotch contractions.
-/
theorem exists_theta_isRakotchContraction_alphaWeightedIFSMap (hq : 0 < q)
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube q, ℝ)} {r : CellIndex N → UnitCube q → ℝ → ℝ}
    {M : Fin q → ℝ} (hM : ∀ k, 0 ≤ M k) {φ : ℝ → ℝ}
    (hφ : IsRakotchControl φ) (hmono : MonotoneOn φ (Set.Ici 0))
    (hF : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |alphaVerticalMap u f b r idx x z₁ - alphaVerticalMap u f b r idx y z₂| ≤
        (∑ k : Fin q, M k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)), θ < 1 ∧
      ∀ idx, IsRakotchContraction (alphaWeightedIFSMap θ u f b r idx) := by
  have hne_q : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  let μMax : ℝ := Finset.univ.sup' hne_q fun k ↦
    Finset.univ.sup' ⟨⟨0, hG.pos k⟩, Finset.mem_univ _⟩ fun i ↦ μ k i
  let MMax : ℝ := Finset.univ.sup' hne_q M
  have hμ_le : ∀ k i, μ k i ≤ μMax := fun k i ↦
    (Finset.le_sup' (f := fun j ↦ μ k j) (Finset.mem_univ i)).trans
      (Finset.le_sup'
        (f := fun k' ↦ Finset.univ.sup' ⟨⟨0, hG.pos k'⟩, Finset.mem_univ _⟩ fun j ↦ μ k' j)
        (Finset.mem_univ k))
  have hμ0 : 0 < μMax := lt_of_lt_of_le (hS.mu_pos ⟨0, hq⟩ ⟨0, hG.pos _⟩) (hμ_le _ _)
  have hμ1 : μMax < 1 := (Finset.sup'_lt_iff hne_q).mpr fun k _ ↦
    (Finset.sup'_lt_iff _).mpr fun i _ ↦ hS.mu_lt_one k i
  have hM0 : 0 ≤ MMax := (hM ⟨0, hq⟩).trans (Finset.le_sup' (f := M) (Finset.mem_univ ⟨0, hq⟩))
  let θ : ℝ := (1 - μMax) / (2 * (MMax + 1))
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith : 0 < 2 * (MMax + 1))]; linarith
  let c : ℝ := (1 + μMax) / 2
  have hθ_mu : ∀ k i, μ k i + θ * M k + θ ≤ c := fun k i ↦ by
    have hk_M : M k ≤ MMax := Finset.le_sup' (f := M) (Finset.mem_univ k)
    have hθ_prod : θ * (M k + 1) ≤ (1 - μMax) / 2 :=
      (mul_le_mul_of_nonneg_left (show M k + 1 ≤ MMax + 1 by linarith) hθ0.le).trans_eq (by
        dsimp only [θ]; have hne_den : MMax + 1 ≠ 0 := by linarith
        field_simp [hne_den])
    dsimp only [c]; linarith [hμ_le k i]
  let _ : Fact (0 < θ) := ⟨hθ0⟩
  exact ⟨θ, inferInstance, hθ1, fun idx ↦
    (isRakotchContraction_alphaWeightedIFSMap_of_theta hS hφ hmono hθ1 (by dsimp [c]; linarith)
      (by dsimp [c]; linarith) hF hθ_mu idx).isRakotchContraction⟩

private lemma hr_mixed_of_rakotchControl {Lr : Fin q → ℝ} {φ Φ : ℝ → ℝ}
    (hφ : IsRakotchControl φ) (hΦ0 : Φ 0 = 0) (hΦ_ge : ∀ t > 0, φ t ≤ Φ t)
    {r : CellIndex N → UnitCube q → ℝ → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |r idx x z₁ - r idx y z₂| ≤ (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ) :
    |r idx x z₁ - r idx y z₂| ≤ (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + Φ |z₁ - z₂| := by
  rcases ne_or_eq z₁ z₂ with hne | rfl
  · linarith [hr_mixed idx x y z₁ z₂, hΦ_ge _ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  · simp only [sub_self, abs_zero, hΦ0, add_zero]
    by_contra! hlt
    set δ := |r idx x z₁ - r idx y z₁| - ∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|
    have hδ3 : 0 < δ / 3 := by dsimp only [δ]; linarith
    have h1 := hr_mixed idx x y z₁ (z₁ + δ / 3)
    have h2 := hr_mixed idx y y (z₁ + δ / 3) z₁
    rw [show z₁ - (z₁ + δ / 3) = -(δ / 3) by ring, abs_neg, abs_of_pos hδ3] at h1
    simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero, zero_add,
      add_sub_cancel_left, abs_of_pos hδ3] at h2
    dsimp only [δ] at h1 h2 hδ3
    linarith [abs_sub_le (r idx x z₁) (r idx y (z₁ + δ / 3)) (r idx y z₁),
      hφ.apply_lt_self hδ3]

/-- **Multivariate Rakotch $\alpha$-Fractal Function and Attractor Theorem**: existence of
$\theta \in (0, 1)$, unique $\alpha$-fractal function $f^\varphi_{\Delta, b}$, and unique compact
IFS attractor $G$ on `WeightedGraphSpace q θ` whose projection is
$\mathcal{G}(f^\varphi_{\Delta, b})$, with Hausdorff iterate convergence in
$\mathcal{H}_{\mathcal{D}_\theta}$ and $\mathcal{H}_{\mathcal{D}_0}$. -/
theorem alphaRakotch_attractor_eq_graph (hq : 0 < q)
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube q, ℝ)} (hbf : AgreesOnCubeBoundary b f)
    {Lf Lb Lr : Fin q → ℝ} (hLf : ∀ k, 0 ≤ Lf k) (hLb : ∀ k, 0 ≤ Lb k) (hLr : ∀ k, 0 ≤ Lr k)
    (hf_lip : ∀ x y : UnitCube q, |f x - f y| ≤ ∑ k : Fin q, Lf k * |(x k : ℝ) - (y k : ℝ)|)
    (hb_lip : ∀ x y : UnitCube q, |b x - b y| ≤ ∑ k : Fin q, Lb k * |(x k : ℝ) - (y k : ℝ)|)
    {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    {r : CellIndex N → UnitCube q → ℝ → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |r idx x z₁ - r idx y z₂| ≤ (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (_ : Nonempty (CellIndex N)) (fStar : C(UnitCube q, ℝ))
      (G : NonemptyCompacts (WeightedGraphSpace q θ)),
      θ < 1 ∧ (∀ idx, IsRakotchContraction (alphaWeightedIFSMap θ u f b r idx)) ∧
      (∀ idx x, fStar (cellMap u idx x) = alphaVerticalMap u f b r idx x (fStar x)) ∧
      (∀ g : C(UnitCube q, ℝ),
        (∀ idx x, g (cellMap u idx x) = alphaVerticalMap u f b r idx x (g x)) → g = fStar) ∧
      (∀ m : NodeIndex N, fStar (gridPoint xNode m) = f (gridPoint xNode m)) ∧
      (∀ H : NonemptyCompacts (WeightedGraphSpace q θ),
        ((H : Set (WeightedGraphSpace q θ)) =
          ⋃ idx, alphaWeightedIFSMap θ u f b r idx '' (H : Set (WeightedGraphSpace q θ))) ↔
          H = G) ∧
      WeightedGraphSpace.toProd '' (G : Set (WeightedGraphSpace q θ)) = graphSet fStar ∧
      ∀ (hcont : ∀ idx, Continuous (alphaWeightedIFSMap θ u f b r idx))
        (A : NonemptyCompacts (EuclidGraphSpace q)),
        Tendsto (fun n ↦ weightedEuclidCompactsHomeomorph q θ
          ((matkowskiHutchinsonOp (alphaWeightedIFSMap θ u f b r) hcont)^[n]
            ((weightedEuclidCompactsHomeomorph q θ).symm A)))
          atTop (nhds (weightedEuclidCompactsHomeomorph q θ G)) := by
  let hne_cell : Nonempty (CellIndex N) := hG.nonempty_cellIndex
  obtain ⟨Φ, hΦ0, _, _, hΦ_smono, _, hΦ_rak, hΦ_comp, hΦ_ge⟩ :=
    exists_concave_rakotchControl_ge hφ
  have hr_mixed_Φ := hr_mixed_of_rakotchControl hφ hΦ0 hΦ_ge hr_mixed
  have hr_Φ : ∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ Φ |y₁ - y₂| :=
    fun idx x y₁ y₂ ↦ by simpa using hr_mixed_Φ idx x x y₁ y₂
  have hr_cont :=
    continuous_uncurry_of_horizontal_lipschitz_rakotch hLr hΦ_rak hΦ_smono.monotoneOn hr_mixed_Φ
  have hF :=
    abs_alphaVerticalMap_sub_le hS hLf hf_lip hb_lip hΦ_rak hΦ_smono.monotoneOn hr_mixed_Φ
  obtain ⟨θ, hFact, hθ1, hRak⟩ := exists_theta_isRakotchContraction_alphaWeightedIFSMap hq hG hS
    (fun k ↦ by linarith [hLf k, hLb k, hLr k]) hΦ_rak hΦ_smono.monotoneOn hF
  let _ : Fact (0 < θ) := hFact
  have hMat : ∀ idx, IsMatkowskiContraction (alphaWeightedIFSMap θ u f b r idx) :=
    fun idx ↦ (hRak idx).isMatkowskiContraction
  let fStar := alphaMatkowskiFractal hG hS hbf hr_cont hΦ_comp hr_Φ
  have hfStar_eq := alphaMatkowskiFractal_cellMap hG hS hbf hr_cont hΦ_comp hr_Φ
  have huniq := existsUnique_alphaMatkowskiFractal hG hS hbf hr_cont hΦ_comp hr_Φ hq
  let Gw : NonemptyCompacts (WeightedGraphSpace q θ) :=
    (graphCompacts fStar.continuous).map (weightedGraphHomeomorphProd q θ).symm
      (weightedGraphHomeomorphProd q θ).symm.continuous
  have hGw_inv : (Gw : Set (WeightedGraphSpace q θ)) =
      ⋃ idx : CellIndex N,
        alphaWeightedIFSMap θ u f b r idx '' (Gw : Set (WeightedGraphSpace q θ)) := by
    have hG_set := graphSet_alphaMatkowskiFractal_eq_iUnion hG hS hbf hr_cont hΦ_comp hr_Φ
    ext p; simp only [Gw, NonemptyCompacts.coe_map, coe_graphCompacts,
      weightedGraphHomeomorphProd_symm_apply, mem_image, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨q0, hq0, rfl⟩
      obtain ⟨idx, r0, hr0, hr_eq⟩ := mem_iUnion.mp (hG_set ▸ hq0)
      exact ⟨idx, WeightedGraphSpace.ofProd r0, ⟨r0, hr0, rfl⟩,
        WeightedGraphSpace.ext (by simpa using hr_eq)⟩
    · rintro ⟨idx, _, ⟨r0, hr0, rfl⟩, rfl⟩
      exact ⟨alphaIFSMap u f b r idx r0, hG_set.symm ▸ mem_iUnion.mpr ⟨idx, r0, hr0, rfl⟩, rfl⟩
  have hGw_eq : Gw = matkowskiAttractor hMat := eq_matkowskiAttractor_of_eq_iUnion hMat hGw_inv
  have hproj :
      WeightedGraphSpace.toProd '' (matkowskiAttractor hMat : Set (WeightedGraphSpace q θ)) =
        graphSet fStar := by
    rw [← hGw_eq]; ext ⟨x0, z0⟩; simp [Gw, NonemptyCompacts.coe_map, eq_comm]
  refine ⟨θ, hFact, hne_cell, fStar, matkowskiAttractor hMat, hθ1, hRak, hfStar_eq,
    fun _ hg ↦ huniq.unique hg hfStar_eq,
    alphaMatkowskiFractal_gridPoint hG hS hbf hr_cont hΦ_comp hr_Φ hq,
    fun H ↦ ⟨eq_matkowskiAttractor_of_eq_iUnion hMat,
      fun hH ↦ hH ▸ coe_matkowskiAttractor_eq_iUnion hMat⟩,
    hproj, fun hcont A ↦ ?_⟩
  have hop_eq : matkowskiHutchinsonOp (alphaWeightedIFSMap θ u f b r) hcont =
      matkowskiHutchinsonOp (alphaWeightedIFSMap θ u f b r) (fun idx ↦ (hMat idx).continuous) := by
    ext K p; simp
  rw [hop_eq]
  exact ((weightedEuclidCompactsHomeomorph q θ).continuous.tendsto _).comp
    (tendsto_iterate_matkowskiHutchinsonOp hMat ((weightedEuclidCompactsHomeomorph q θ).symm A))

end GridRakotch

/-- **Univariate ($q = 1$) Rakotch $\alpha$-Fractal Function and Attractor Theorem**: corner
agreement `AgreesOnCorners b f` alone suffices in dimension $q = 1$. -/
theorem alphaRakotch_attractor_dim_one {N : Fin 1 → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {f b : C(UnitCube 1, ℝ)} (hcorners : AgreesOnCorners b f)
    {Lf Lb Lr : Fin 1 → ℝ} (hLf : ∀ k, 0 ≤ Lf k) (hLb : ∀ k, 0 ≤ Lb k) (hLr : ∀ k, 0 ≤ Lr k)
    (hf_lip : ∀ x y : UnitCube 1, |f x - f y| ≤ ∑ k : Fin 1, Lf k * |(x k : ℝ) - (y k : ℝ)|)
    (hb_lip : ∀ x y : UnitCube 1, |b x - b y| ≤ ∑ k : Fin 1, Lb k * |(x k : ℝ) - (y k : ℝ)|)
    {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    {r : CellIndex N → UnitCube 1 → ℝ → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube 1) (z₁ z₂ : ℝ),
      |r idx x z₁ - r idx y z₂| ≤ (∑ k : Fin 1, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂|) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (_ : Nonempty (CellIndex N)) (fStar : C(UnitCube 1, ℝ))
      (G : NonemptyCompacts (WeightedGraphSpace 1 θ)),
      θ < 1 ∧ (∀ idx, IsRakotchContraction (alphaWeightedIFSMap θ u f b r idx)) ∧
      (∀ idx x, fStar (cellMap u idx x) = alphaVerticalMap u f b r idx x (fStar x)) ∧
      (∀ g : C(UnitCube 1, ℝ),
        (∀ idx x, g (cellMap u idx x) = alphaVerticalMap u f b r idx x (g x)) → g = fStar) ∧
      (∀ m : NodeIndex N, fStar (gridPoint xNode m) = f (gridPoint xNode m)) ∧
      (∀ H : NonemptyCompacts (WeightedGraphSpace 1 θ),
        ((H : Set (WeightedGraphSpace 1 θ)) =
          ⋃ idx, alphaWeightedIFSMap θ u f b r idx '' (H : Set (WeightedGraphSpace 1 θ))) ↔
          H = G) ∧
      WeightedGraphSpace.toProd '' (G : Set (WeightedGraphSpace 1 θ)) = graphSet fStar ∧
      ∀ (hcont : ∀ idx, Continuous (alphaWeightedIFSMap θ u f b r idx))
        (A : NonemptyCompacts (EuclidGraphSpace 1)),
        Tendsto (fun n ↦ weightedEuclidCompactsHomeomorph 1 θ
          ((matkowskiHutchinsonOp (alphaWeightedIFSMap θ u f b r) hcont)^[n]
            ((weightedEuclidCompactsHomeomorph 1 θ).symm A)))
          atTop (nhds (weightedEuclidCompactsHomeomorph 1 θ G)) :=
  alphaRakotch_attractor_eq_graph Nat.one_pos hG hS
    ((agreesOnCubeBoundary_dim_one_iff b f).mpr hcorners) hLf hLb hLr hf_lip hb_lip hφ hr_mixed

/-- **Non-Lipschitz Counterexample for Rakotch $\alpha$-IFS**: on $I^1$ with dyadic grid,
$f(x) = \sqrt{x}$, $b(x) = x \ne f$ satisfying `AgreesOnCubeBoundary b f`, and $r \equiv 0$, for
every $\theta > 0$ the branch $W_0(x, y) = (x / 2, \sqrt{x / 2})$ fails to be a Rakotch contraction
on `WeightedGraphSpace 1 θ`. -/
theorem exists_nonLipschitz_not_isRakotchContraction_alphaWeightedIFSMap :
    ∃ (xNode : ∀ _ : Fin 1, Fin 3 → unitInterval) (f b : C(UnitCube 1, ℝ))
      (r : CellIndex (fun _ : Fin 1 ↦ 2) → UnitCube 1 → ℝ → ℝ),
      IsGridPartition (fun _ : Fin 1 ↦ 2) xNode ∧ b ≠ f ∧ AgreesOnCubeBoundary b f ∧
      (∀ idx, Continuous (Function.uncurry (r idx))) ∧
      (∀ idx x, IsRakotchContractionWith (fun _ ↦ 0) (r idx x)) ∧
      ∀ (θ : ℝ) [Fact (0 < θ)],
        ¬ IsRakotchContraction
          (alphaWeightedIFSMap θ (affineSubMap xNode) f b r (fun _ ↦ 0)) := by
  let xNode : ∀ _ : Fin 1, Fin 3 → unitInterval := fun _ ↦ dyadicNode1D
  have hG : IsGridPartition (fun _ : Fin 1 ↦ 2) xNode := isGridPartition_dyadic 1
  let f : C(UnitCube 1, ℝ) :=
    ⟨fun x ↦ Real.sqrt (x 0 : ℝ),
      Real.continuous_sqrt.comp (continuous_subtype_val.comp (continuous_apply 0))⟩
  let b : C(UnitCube 1, ℝ) :=
    ⟨fun x ↦ (x 0 : ℝ), continuous_subtype_val.comp (continuous_apply 0)⟩
  let r : CellIndex (fun _ : Fin 1 ↦ 2) → UnitCube 1 → ℝ → ℝ := fun _ _ _ ↦ 0
  have hbf_ne : b ≠ f := fun heq ↦ by
    have hval := DFunLike.congr_fun heq (fun _ ↦ ⟨1 / 4, by norm_num⟩)
    change (1 / 4 : ℝ) = Real.sqrt (1 / 4 : ℝ) at hval
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hval
    norm_num at hval
  have hcorners : AgreesOnCorners b f := fun ε ↦ by
    change (cornerPoint ε 0 : ℝ) = Real.sqrt (cornerPoint ε 0 : ℝ)
    simp only [cornerPoint_apply]; cases ε 0 <;> simp
  have hr_rak : ∀ idx x, IsRakotchContractionWith (fun _ ↦ 0) (r idx x) := fun _ _ ↦
    isRakotchContractionWith_iff.mpr
      ⟨by simpa using isRakotchControl_const_mul (c := 0) le_rfl zero_lt_one,
        fun _ _ ↦ by simp [r]⟩
  refine ⟨xNode, f, b, r, hG, hbf_ne, (agreesOnCubeBoundary_dim_one_iff b f).mpr hcorners,
    fun _ ↦ continuous_const, hr_rak, fun θ hFact hcon ↦ ?_⟩
  have hθ : 0 < θ := hFact.out
  obtain ⟨Φ, hΦ⟩ := isMatkowskiContraction_iff.mp hcon.isMatkowskiContraction
  let δ : ℝ := min 1 (θ ^ 2 / 8)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let p₁ : WeightedGraphSpace 1 θ :=
    WeightedGraphSpace.ofProd (fun _ ↦ ⟨δ, hδ_pos.le, min_le_left _ _⟩, 0)
  let p₂ : WeightedGraphSpace 1 θ := WeightedGraphSpace.ofProd (0, 0)
  have hdist12 : dist p₁ p₂ = δ := by
    rw [dist_weightedGraphSpace_eq]; simp [p₁, p₂, abs_of_pos hδ_pos]
  have hW_le : dist (alphaWeightedIFSMap θ (affineSubMap xNode) f b r (fun _ ↦ 0) p₁)
      (alphaWeightedIFSMap θ (affineSubMap xNode) f b r (fun _ ↦ 0) p₂) ≤ δ := by
    have h := hΦ.dist_le p₁ p₂; rw [hdist12] at h
    exact h.trans (hΦ.isComparisonFunction.apply_le_self hδ_pos.le)
  have hW_eq : dist (alphaWeightedIFSMap θ (affineSubMap xNode) f b r (fun _ ↦ 0) p₁)
      (alphaWeightedIFSMap θ (affineSubMap xNode) f b r (fun _ ↦ 0) p₂) =
      δ / 2 + θ * Real.sqrt (δ / 2) := by
    rw [dist_weightedGraphSpace_eq]
    simp [p₁, p₂, f, b, r, xNode, dyadicNode1D, hG.coe_affineSubMap, affineSubScale_apply,
      abs_of_pos hδ_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
  rw [hW_eq] at hW_le
  have hsq_le : (θ * Real.sqrt (δ / 2)) ^ 2 ≤ (δ / 2) ^ 2 :=
    sq_le_sq' (by linarith [mul_nonneg hθ.le (Real.sqrt_nonneg (δ / 2))]) (by linarith)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_le
  nlinarith [sq_pos_of_pos hθ, min_le_right 1 (θ ^ 2 / 8)]

end AlphaRakotch

/-! ### 6. Perturbation Specializations and Joint Bivariate Non-Vacuity Witness -/

section PerturbationSpecializations

section Families

variable {q : ℕ} {N : Fin q → ℕ}

/-- Constant-scaling $\alpha$-fractal perturbation
$r_{\mathrm{idx}}(x, y) = \alpha_{\mathrm{idx}} y$. -/
def constScalePerturb (α : CellIndex N → ℝ) (idx : CellIndex N) (_ : UnitCube q) (y : ℝ) : ℝ :=
  α idx * y

/-- Variable continuous-scaling perturbation
$r_{\mathrm{idx}}(x, y) = \alpha_{\mathrm{idx}}(x) y$. -/
def varScalePerturb (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N) (x : UnitCube q)
    (y : ℝ) : ℝ := α idx x * y

/-- Nonlinear rational perturbation $\alpha_{\mathrm{idx}}(x) \frac{\max(y, 0)}{1 + \max(y, 0)}$. -/
noncomputable def ratIdPerturb (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N)
    (x : UnitCube q) (y : ℝ) : ℝ := α idx x * (max y 0 / (1 + max y 0))

/-- Nonlinear rational perturbation $\alpha_{\mathrm{idx}}(x) \frac{1}{1 + \max(y, 0)}$. -/
noncomputable def ratInvPerturb (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N)
    (x : UnitCube q) (y : ℝ) : ℝ := α idx x * (1 / (1 + max y 0))

/-- Evaluation of `constScalePerturb`. -/
@[simp, grind =] lemma constScalePerturb_apply (α : CellIndex N → ℝ) (idx : CellIndex N)
    (x : UnitCube q) (y : ℝ) : constScalePerturb α idx x y = α idx * y := by rfl

/-- Evaluation of `varScalePerturb`. -/
@[simp, grind =] lemma varScalePerturb_apply (α : CellIndex N → C(UnitCube q, ℝ))
    (idx : CellIndex N) (x : UnitCube q) (y : ℝ) : varScalePerturb α idx x y = α idx x * y := by rfl

/-- On $[0, \infty)$, `ratIdPerturb α idx x y = α idx x * (y / (1 + y))`. -/
@[simp, grind =] lemma ratIdPerturb_of_nonneg (α : CellIndex N → C(UnitCube q, ℝ))
    (idx : CellIndex N) (x : UnitCube q) {y : ℝ} (hy : 0 ≤ y) :
    ratIdPerturb α idx x y = α idx x * (y / (1 + y)) := by simp [ratIdPerturb, max_eq_left hy]

/-- On $[0, \infty)$, `ratInvPerturb α idx x y = α idx x * (1 / (1 + y))`. -/
@[simp, grind =] lemma ratInvPerturb_of_nonneg (α : CellIndex N → C(UnitCube q, ℝ))
    (idx : CellIndex N) (x : UnitCube q) {y : ℝ} (hy : 0 ≤ y) :
    ratInvPerturb α idx x y = α idx x * (1 / (1 + y)) := by simp [ratInvPerturb, max_eq_left hy]

/-- Vertical contraction bound for `varScalePerturb`. -/
theorem abs_varScalePerturb_sub_le {α : CellIndex N → C(UnitCube q, ℝ)} {s : ℝ}
    (hα : ∀ idx x, |α idx x| ≤ s) (idx : CellIndex N) (x : UnitCube q) (y₁ y₂ : ℝ) :
    |varScalePerturb α idx x y₁ - varScalePerturb α idx x y₂| ≤ s * |y₁ - y₂| := by
  rw [varScalePerturb_apply, varScalePerturb_apply,
    show α idx x * y₁ - α idx x * y₂ = α idx x * (y₁ - y₂) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (hα idx x) (abs_nonneg _)

private lemma abs_max_zero_sub_le (z₁ z₂ : ℝ) : |max z₁ 0 - max z₂ 0| ≤ |z₁ - z₂| := by
  rw [abs_le]
  constructor <;> cases le_total z₁ 0 <;> cases le_total z₂ 0 <;> simp_all <;>
    linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]

private lemma abs_mul_bounded_sub_le {a₁ a₂ g₁ g₂ B C : ℝ} (ha_le : |a₂| ≤ 1) (hg_le : |g₁| ≤ 1)
    (ha_diff : |a₁ - a₂| ≤ B) (hg_diff : |g₁ - g₂| ≤ C) : |a₁ * g₁ - a₂ * g₂| ≤ B + C := by
  have h := abs_add_le ((a₁ - a₂) * g₁) (a₂ * (g₁ - g₂))
  rw [show (a₁ - a₂) * g₁ + a₂ * (g₁ - g₂) = a₁ * g₁ - a₂ * g₂ by ring, abs_mul, abs_mul] at h
  exact h.trans (by linarith [mul_le_of_le_one_right (abs_nonneg (a₁ - a₂)) hg_le,
    mul_le_of_le_one_left (abs_nonneg (g₁ - g₂)) ha_le])

/-- Global horizontal-Lipschitz and vertical-Rakotch bound for `ratIdPerturb`. -/
theorem abs_ratIdPerturb_sub_le {α : CellIndex N → C(UnitCube q, ℝ)} {L : Fin q → ℝ}
    (hα_le : ∀ idx x, |α idx x| ≤ 1)
    (hα_lip : ∀ idx (x y : UnitCube q),
      |α idx x - α idx y| ≤ ∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ) :
    |ratIdPerturb α idx x z₁ - ratIdPerturb α idx y z₂| ≤
      (∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|) + ratComparison |z₁ - z₂| := by
  set u₁ := max z₁ 0; set u₂ := max z₂ 0
  have hu₁ : 0 ≤ u₁ := le_max_right _ _; have hu₂ : 0 ≤ u₂ := le_max_right _ _
  have h1 : 0 < 1 + u₁ := by positivity
  have h2 : 0 < 1 + u₂ := by positivity
  have hg₁_le : |u₁ / (1 + u₁)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one h1).mpr (by linarith)
  have h_id_diff : |u₁ / (1 + u₁) - u₂ / (1 + u₂)| ≤ ratComparison |z₁ - z₂| := by
    have hq : |u₁ / (1 + u₁) - u₂ / (1 + u₂)| = |u₁ - u₂| / ((1 + u₁) * (1 + u₂)) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', show u₁ * (1 + u₂) - (1 + u₁) * u₂ = u₁ - u₂ by ring,
        abs_div, abs_of_pos (mul_pos h1 h2)]
    have hsum : |u₁ - u₂| ≤ u₁ + u₂ := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (hq.trans_le (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by nlinarith))).trans ((ratComparison_apply _).symm ▸
        isComparisonFunction_ratComparison.monotoneOn (abs_nonneg _) (abs_nonneg _)
          (abs_max_zero_sub_le z₁ z₂))
  exact abs_mul_bounded_sub_le (hα_le idx y) hg₁_le (hα_lip idx x y) h_id_diff

/-- Global horizontal-Lipschitz and vertical-Rakotch bound for `ratInvPerturb`. -/
theorem abs_ratInvPerturb_sub_le {α : CellIndex N → C(UnitCube q, ℝ)} {L : Fin q → ℝ}
    (hα_le : ∀ idx x, |α idx x| ≤ 1)
    (hα_lip : ∀ idx (x y : UnitCube q),
      |α idx x - α idx y| ≤ ∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ) :
    |ratInvPerturb α idx x z₁ - ratInvPerturb α idx y z₂| ≤
      (∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|) + ratComparison |z₁ - z₂| := by
  set u₁ := max z₁ 0; set u₂ := max z₂ 0
  have hu₁ : 0 ≤ u₁ := le_max_right _ _; have hu₂ : 0 ≤ u₂ := le_max_right _ _
  have hg₁_le : |1 / (1 + u₁)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by positivity)).mpr (by linarith)
  have h_inv_diff : |1 / (1 + u₁) - 1 / (1 + u₂)| ≤ ratComparison |z₁ - z₂| := by
    have hd := dist_invAddOneMap_le ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_invAddOneMap,
      coe_invAddOneMap] at hd
    exact hd.trans (isComparisonFunction_ratComparison.monotoneOn
      (abs_nonneg _) (abs_nonneg _) (abs_max_zero_sub_le z₁ z₂))
  exact abs_mul_bounded_sub_le (hα_le idx y) hg₁_le (hα_lip idx x y) h_inv_diff

end Families

/-- **Joint Bivariate ($q = 2$) Non-Vacuity Witness**: on $I^2$ with the $2 \times 2$ dyadic grid,
$f(x_1, x_2) = 1 + x_1 + x_2$, $b(x_1, x_2) = 1 + x_1 + x_2 + x_1(1 - x_1)x_2(1 - x_2) \ne f$
agreeing with $f$ on $\partial I^2$, and nonlinear perturbation $r_{\mathrm{idx}}(x, y) =
y / (1 + y)$ on $K = [0, 4]$, both the Matkowski and Rakotch $\alpha$-fractal theorems hold jointly.
-/
theorem exists_bivariate_nonlinear_alphaRakotch_witness :
    ∃ (xNode : ∀ _ : Fin 2, Fin 3 → unitInterval) (f b fStar : C(UnitCube 2, ℝ))
      (θ : ℝ) (_ : Fact (0 < θ)),
      IsGridPartition (fun _ : Fin 2 ↦ 2) xNode ∧
      b ≠ f ∧ AgreesOnCubeBoundary b f ∧ θ < 1 ∧
      Set.range fStar ⊆ Set.Icc (0 : ℝ) 4 ∧
      (∀ m : NodeIndex (fun _ : Fin 2 ↦ 2), fStar (gridPoint xNode m) = f (gridPoint xNode m)) ∧
      (∀ idx x, fStar (cellMap (affineSubMap xNode) idx x) =
        f (cellMap (affineSubMap xNode) idx x) + fStar x / (1 + fStar x) - b x / (1 + b x)) ∧
      ∀ idx, IsRakotchContraction
        (alphaWeightedIFSMap θ (affineSubMap xNode) f b
          (ratIdPerturb (fun _ ↦ ContinuousMap.const _ 1)) idx) := by
  let xNode : ∀ _ : Fin 2, Fin 3 → unitInterval := fun _ ↦ dyadicNode1D
  have hG : IsGridPartition (fun _ : Fin 2 ↦ 2) xNode := isGridPartition_dyadic 2
  have hS := isSubintervalSystem_affine hG
  let hc : ∀ k, Continuous (fun x : UnitCube 2 ↦ (x k : ℝ)) :=
    fun k ↦ continuous_subtype_val.comp (continuous_apply k)
  let f : C(UnitCube 2, ℝ) :=
    ⟨fun x ↦ 1 + (x 0 : ℝ) + (x 1 : ℝ), (continuous_const.add (hc 0)).add (hc 1)⟩
  let b : C(UnitCube 2, ℝ) :=
    ⟨fun x ↦
        1 + (x 0 : ℝ) + (x 1 : ℝ) + (x 0 : ℝ) * (1 - (x 0 : ℝ)) * ((x 1 : ℝ) * (1 - (x 1 : ℝ))),
      ((continuous_const.add (hc 0)).add (hc 1)).add
        (((hc 0).mul (continuous_const.sub (hc 0))).mul ((hc 1).mul (continuous_const.sub (hc 1))))⟩
  let r := ratIdPerturb (q := 2) (N := fun _ : Fin 2 ↦ 2) (fun _ ↦ ContinuousMap.const _ 1)
  have hbf_ne : b ≠ f := fun heq ↦ by
    have hval := DFunLike.congr_fun heq (fun _ ↦ ⟨1 / 2, by norm_num⟩); norm_num [f, b] at hval
  have hbf : AgreesOnCubeBoundary b f := fun x hx ↦ by
    obtain ⟨k, hk | hk⟩ := mem_cubeBoundary_iff.mp hx <;>
      (rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
        (simp only [f, b, ContinuousMap.coe_mk]; rw [hk]; ring))
  have hf_lip : ∀ x y : UnitCube 2, |f x - f y| ≤ ∑ k : Fin 2, 1 * |(x k : ℝ) - (y k : ℝ)| := by
    intro x y; rw [Fin.sum_univ_two, one_mul, one_mul]
    rw [show f x - f y = ((x 0 : ℝ) - (y 0 : ℝ)) + ((x 1 : ℝ) - (y 1 : ℝ)) by simp [f]; ring]
    exact abs_add_le _ _
  have hquad_lip : ∀ s t : unitInterval,
      |(s : ℝ) * (1 - (s : ℝ)) - (t : ℝ) * (1 - (t : ℝ))| ≤ |(s : ℝ) - (t : ℝ)| := fun s t ↦ by
    rw [show (s : ℝ) * (1 - (s : ℝ)) - (t : ℝ) * (1 - (t : ℝ)) =
      ((s : ℝ) - (t : ℝ)) * (1 - (s : ℝ) - (t : ℝ)) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [s.2.2, t.2.2], by linarith [s.2.1, t.2.1]⟩)
  have hb_nn : ∀ x : UnitCube 2, 0 ≤ b x := fun x ↦ by
    simp only [b, ContinuousMap.coe_mk]
    nlinarith [mul_nonneg (x 0).2.1 (show 0 ≤ 1 - (x 0 : ℝ) by linarith [(x 0).2.2]),
      mul_nonneg (x 1).2.1 (show 0 ≤ 1 - (x 1 : ℝ) by linarith [(x 1).2.2]), (x 0).2.1, (x 1).2.1]
  have hq_le : ∀ t : unitInterval, |(t : ℝ) * (1 - (t : ℝ))| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (mul_nonneg t.2.1 (by linarith [t.2.2]))]; nlinarith [t.2.1, t.2.2]
  have hb_lip : ∀ x y : UnitCube 2, |b x - b y| ≤ ∑ k : Fin 2, 2 * |(x k : ℝ) - (y k : ℝ)| := by
    intro x y; rw [Fin.sum_univ_two]
    set qx0 := (x 0 : ℝ) * (1 - (x 0 : ℝ)); set qy0 := (y 0 : ℝ) * (1 - (y 0 : ℝ))
    set qx1 := (x 1 : ℝ) * (1 - (x 1 : ℝ)); set qy1 := (y 1 : ℝ) * (1 - (y 1 : ℝ))
    have hdiff : b x - b y = ((f x - f y) + (qx0 - qy0) * qx1) + qy0 * (qx1 - qy1) := by
      simp only [f, b, ContinuousMap.coe_mk, qx0, qy0, qx1, qy1]; ring
    have hstep1 := abs_add_le ((f x - f y) + (qx0 - qy0) * qx1) (qy0 * (qx1 - qy1))
    have hstep2 := abs_add_le (f x - f y) ((qx0 - qy0) * qx1)
    rw [abs_mul] at hstep1 hstep2
    have hfl := hf_lip x y; rw [Fin.sum_univ_two, one_mul, one_mul] at hfl; rw [hdiff]
    linarith [(mul_le_of_le_one_right (abs_nonneg _) (hq_le (x 1))).trans (hquad_lip (x 0) (y 0)),
      (mul_le_of_le_one_left (abs_nonneg _) (hq_le (y 0))).trans (hquad_lip (x 1) (y 1))]
  have hr_mixed : ∀ idx (x y : UnitCube 2) (z₁ z₂ : ℝ),
      |r idx x z₁ - r idx y z₂| ≤
        (∑ k : Fin 2, (0 : ℝ) * |(x k : ℝ) - (y k : ℝ)|) + ratComparison |z₁ - z₂| :=
    abs_ratIdPerturb_sub_le (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by simp)
  have hr_cont := continuous_uncurry_of_horizontal_lipschitz_rakotch (fun _ ↦ le_rfl)
    isRakotchControl_ratComparison isComparisonFunction_ratComparison.monotoneOn hr_mixed
  have hr_phi : ∀ idx x y₁ y₂, |r idx x y₁ - r idx x y₂| ≤ ratComparison |y₁ - y₂| :=
    fun idx x y₁ y₂ ↦ by simpa using hr_mixed idx x x y₁ y₂
  have hf_range : Set.range f ⊆ Set.Icc (0 : ℝ) 4 := by
    rintro _ ⟨x, rfl⟩; simp only [f, ContinuousMap.coe_mk, Set.mem_Icc]
    exact ⟨by linarith [(x 0).2.1, (x 1).2.1], by linarith [(x 0).2.2, (x 1).2.2]⟩
  have hK : ∀ idx x, ∀ y ∈ Set.Icc (0 : ℝ) 4,
      alphaVerticalMap (affineSubMap xNode) f b r idx x y ∈ Set.Icc (0 : ℝ) 4 := by
    intro idx x y hy
    have hr_bd : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ r idx x z ∧ r idx x z ≤ 1 := fun hz ↦ by
      simp only [r, ratIdPerturb_of_nonneg _ _ _ hz, ContinuousMap.const_apply, one_mul]
      exact ⟨div_nonneg hz (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have u0 := (cellMap (affineSubMap xNode) idx x 0).2
    have u1 := (cellMap (affineSubMap xNode) idx x 1).2
    simp only [alphaVerticalMap_apply, f, ContinuousMap.coe_mk, Set.mem_Icc]
    exact ⟨by linarith [u0.1, u1.1, (hr_bd hy.1).1, (hr_bd (hb_nn x)).2],
      by linarith [u0.2, u1.2, (hr_bd hy.1).2, (hr_bd (hb_nn x)).1]⟩
  let fStar := alphaMatkowskiFractal hG hS hbf hr_cont isComparisonFunction_ratComparison hr_phi
  have hrange := range_alphaMatkowskiFractal_subset_Icc hG hS hbf hr_cont
    isComparisonFunction_ratComparison hr_phi hf_range hK
  obtain ⟨θ, hFact, _, _, _, hθ1, hRak, _, _, _, _, _, _⟩ :=
    alphaRakotch_attractor_eq_graph (by decide : 0 < 2) hG hS hbf (fun _ ↦ zero_le_one)
      (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) hf_lip hb_lip isRakotchControl_ratComparison hr_mixed
  refine ⟨xNode, f, b, fStar, θ, hFact, hG, hbf_ne, hbf, hθ1, hrange,
    alphaMatkowskiFractal_gridPoint hG hS hbf hr_cont isComparisonFunction_ratComparison hr_phi
      (by decide : 0 < 2), fun idx x ↦ ?_, hRak⟩
  have hfs_nn : 0 ≤ fStar x := (hrange (Set.mem_range_self x)).1
  have hcell_eq := alphaMatkowskiFractal_cellMap hG hS hbf hr_cont
    isComparisonFunction_ratComparison hr_phi idx x
  dsimp only [fStar] at hfs_nn ⊢; rw [hcell_eq, alphaVerticalMap_apply]; dsimp only [r]
  rw [ratIdPerturb_of_nonneg _ _ _ hfs_nn, ratIdPerturb_of_nonneg _ _ _ (hb_nn x),
    ContinuousMap.const_apply, one_mul, one_mul]
end PerturbationSpecializations
end Papers.arxiv_2608_17991
