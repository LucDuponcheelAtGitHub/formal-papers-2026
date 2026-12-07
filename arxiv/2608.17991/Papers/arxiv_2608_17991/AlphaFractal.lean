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

public import Papers.arxiv_2608_17991.AlphaFractalGlobal

/-!
# Generalized Multivariate $\alpha$-Fractal Functions on $I^q \times K$

This module re-exports the global $I^q \times \mathbb{R}$ $\alpha$-fractal formalization
(`Papers.arxiv_2608_17991.AlphaFractalGlobal`) and formalizes Section 4 of Pandey, Singh, Katiyar,
and Som (`arXiv:2608.17991v1`, lines 536–655) directly on the compact strip $I^q \times K$ for a
closed interval $K = [a, c] \subseteq \mathbb{R}$, where the perturbation maps
$r_{\mathrm{idx}} : I^q \times K \to \mathbb{R}$, vertical maps $F_{\mathrm{idx}} : I^q \times K
\to K$, IFS branches $W_{\mathrm{idx}} : I^q \times K \to I^q \times K$, and fractal functions
$f^\varphi_{\Delta, b} : I^q \to K$ live natively on $I^q \times K$.

## Main declarations

- `Papers.arxiv_2608_17991.EuclidGraphIccSpace`,
  `Papers.arxiv_2608_17991.WeightedGraphIccSpace`,
  `Papers.arxiv_2608_17991.weightedEuclidIccHomeomorph`,
  `Papers.arxiv_2608_17991.weightedEuclidIccCompactsHomeomorph`: metric and Hausdorff spaces on
  $I^q \times [a, c]$.
- `Papers.arxiv_2608_17991.alphaVerticalMapOnIcc`,
  `Papers.arxiv_2608_17991.alphaIFSMapOnIcc`,
  `Papers.arxiv_2608_17991.alphaEuclidIFSMapOnIcc`,
  `Papers.arxiv_2608_17991.alphaWeightedIFSMapOnIcc`,
  `Papers.arxiv_2608_17991.extendPerturbFromIcc`: $I^q \times K$ vertical maps, IFS branches, and
  clamped contraction-preserving extensions.
- `Papers.arxiv_2608_17991.existsUnique_alphaMatkowskiFractal_onIcc`,
  `Papers.arxiv_2608_17991.existsUnique_alphaMatkowskiFractal_dim_one_onIcc`: Section 4.1
  Matkowski $\alpha$-fractal theorem on $I^q \times K$.
- `Papers.arxiv_2608_17991.alphaRakotch_attractor_eq_graph_onIcc`,
  `Papers.arxiv_2608_17991.alphaRakotch_attractor_dim_one_onIcc`: Section 4.2 Rakotch
  $\alpha$-fractal and attractor theorem on $I^q \times K$.
- `Papers.arxiv_2608_17991.ratIdPerturbOnIcc`, `Papers.arxiv_2608_17991.ratInvPerturbOnIcc`,
  `Papers.arxiv_2608_17991.exists_bivariate_nonlinear_alphaRakotch_onIcc_witness`: literal
  rational perturbation families on $I^q \times K$ ($K \subseteq [0, \infty)$) and joint bivariate
  witness on $K = [0, 4]$.
-/

public section

namespace Papers.arxiv_2608_17991

open Set TopologicalSpace Metric Filter
open scoped NNReal unitInterval

/-! ### 1. Compact-Strip Metric Spaces $I^q \times K$ ($K = [a, c]$) -/

section CompactStripSpaces

/-- The compact strip $I^q \times K$ ($K = [a, c]$) endowed with the Euclidean metric
$\mathcal{D}_0$. -/
@[ext]
structure EuclidGraphIccSpace (q : ℕ) (a c : ℝ) where
  /-- Construct a point of `EuclidGraphIccSpace q a c` from a pair in
  `UnitCube q × Set.Icc a c`. -/
  ofProd ::
  /-- Underlying pair in `UnitCube q × Set.Icc a c`. -/
  toProd : UnitCube q × Set.Icc a c

/-- Underlying pair of `EuclidGraphIccSpace.ofProd p`. -/
@[simp]
lemma EuclidGraphIccSpace.toProd_ofProd {q : ℕ} {a c : ℝ} (p : UnitCube q × Set.Icc a c) :
    (EuclidGraphIccSpace.ofProd p : EuclidGraphIccSpace q a c).toProd = p := by rfl

/-- Eta rule for `EuclidGraphIccSpace`. -/
@[simp, grind =]
lemma EuclidGraphIccSpace.ofProd_toProd {q : ℕ} {a c : ℝ} (p : EuclidGraphIccSpace q a c) :
    EuclidGraphIccSpace.ofProd p.toProd = p := by rfl

/-- Embed `EuclidGraphIccSpace q a c` into `EuclidGraphSpace q`. -/
def EuclidGraphIccSpace.toEuclid {q : ℕ} {a c : ℝ} (p : EuclidGraphIccSpace q a c) :
    EuclidGraphSpace q :=
  EuclidGraphSpace.ofProd (p.toProd.1, p.toProd.2.1)

/-- Definitional unfolding of `EuclidGraphIccSpace.toEuclid`. -/
lemma EuclidGraphIccSpace.toEuclid_def {q : ℕ} {a c : ℝ} (p : EuclidGraphIccSpace q a c) :
    p.toEuclid = EuclidGraphSpace.ofProd (p.toProd.1, p.toProd.2.1) := by rfl

/-- Underlying pair of `EuclidGraphIccSpace.toEuclid`. -/
@[simp, grind =]
lemma EuclidGraphIccSpace.toProd_toEuclid {q : ℕ} {a c : ℝ} (p : EuclidGraphIccSpace q a c) :
    p.toEuclid.toProd = (p.toProd.1, p.toProd.2.1) := by rfl

/-- Injectivity of `EuclidGraphIccSpace.toEuclid`. -/
lemma EuclidGraphIccSpace.toEuclid_injective (q : ℕ) (a c : ℝ) :
    Function.Injective (EuclidGraphIccSpace.toEuclid (q := q) (a := a) (c := c)) := by
  intro p₁ p₂ h
  have h1 := congrArg (fun u : EuclidGraphSpace q ↦ u.toProd.1) h
  have h2 := congrArg (fun u : EuclidGraphSpace q ↦ u.toProd.2) h
  exact EuclidGraphIccSpace.ext (Prod.ext h1 (Subtype.ext h2))

/-- Euclidean metric space $\mathcal{D}_0$ on `EuclidGraphIccSpace q a c`. -/
noncomputable instance instMetricSpaceEuclidGraphIccSpace (q : ℕ) (a c : ℝ) :
    MetricSpace (EuclidGraphIccSpace q a c) :=
  MetricSpace.induced EuclidGraphIccSpace.toEuclid
    (EuclidGraphIccSpace.toEuclid_injective q a c) inferInstance

private noncomputable def euclidIccSubsetIso (q : ℕ) (a c : ℝ) :
    EuclidGraphIccSpace q a c ≃ᵢ {p : EuclidGraphSpace q // p.toProd.2 ∈ Set.Icc a c} where
  toFun p := ⟨p.toEuclid, p.toProd.2.2⟩
  invFun p := EuclidGraphIccSpace.ofProd (p.1.toProd.1, ⟨p.1.toProd.2, p.2⟩)
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  isometry_toFun _ _ := rfl

/-- Completeness of `EuclidGraphIccSpace q a c` under $\mathcal{D}_0$. -/
instance instCompleteSpaceEuclidGraphIccSpace (q : ℕ) (a c : ℝ) :
    CompleteSpace (EuclidGraphIccSpace q a c) := by
  have hcont : Continuous (fun p : EuclidGraphSpace q ↦ p.toProd.2) := by
    have h : (fun p : EuclidGraphSpace q ↦ p.toProd.2) =
        fun p ↦ (euclidGraphHomeomorphProd q p).2 := by
      ext p; simp
    rw [h]
    exact continuous_snd.comp (euclidGraphHomeomorphProd q).continuous
  have hclosed : IsClosed {p : EuclidGraphSpace q | p.toProd.2 ∈ Set.Icc a c} :=
    isClosed_Icc.preimage hcont
  have : CompleteSpace {p : EuclidGraphSpace q // p.toProd.2 ∈ Set.Icc a c} :=
    hclosed.completeSpace_coe
  exact (euclidIccSubsetIso q a c).completeSpace_iff.mpr inferInstance

/-- The compact strip $I^q \times K$ ($K = [a, c]$) endowed with the $\theta$-weighted $\ell^1$
metric $\mathcal{D}_\theta$. -/
@[ext]
structure WeightedGraphIccSpace (q : ℕ) (θ a c : ℝ) where
  /-- Construct a point of `WeightedGraphIccSpace q θ a c` from a pair in
  `UnitCube q × Set.Icc a c`. -/
  ofProd ::
  /-- Underlying pair in `UnitCube q × Set.Icc a c`. -/
  toProd : UnitCube q × Set.Icc a c

/-- Underlying pair of `WeightedGraphIccSpace.ofProd p`. -/
@[simp]
lemma WeightedGraphIccSpace.toProd_ofProd {q : ℕ} {θ a c : ℝ} (p : UnitCube q × Set.Icc a c) :
    (WeightedGraphIccSpace.ofProd p : WeightedGraphIccSpace q θ a c).toProd = p := by rfl

/-- Eta rule for `WeightedGraphIccSpace`. -/
@[simp, grind =]
lemma WeightedGraphIccSpace.ofProd_toProd {q : ℕ} {θ a c : ℝ}
    (p : WeightedGraphIccSpace q θ a c) : WeightedGraphIccSpace.ofProd p.toProd = p := by rfl

/-- Embed `WeightedGraphIccSpace q θ a c` into `WeightedGraphSpace q θ`. -/
def WeightedGraphIccSpace.toWeighted {q : ℕ} {θ a c : ℝ} (p : WeightedGraphIccSpace q θ a c) :
    WeightedGraphSpace q θ :=
  WeightedGraphSpace.ofProd (p.toProd.1, p.toProd.2.1)

/-- Definitional unfolding of `WeightedGraphIccSpace.toWeighted`. -/
lemma WeightedGraphIccSpace.toWeighted_def {q : ℕ} {θ a c : ℝ}
    (p : WeightedGraphIccSpace q θ a c) :
    p.toWeighted = WeightedGraphSpace.ofProd (p.toProd.1, p.toProd.2.1) := by rfl

/-- Underlying pair of `WeightedGraphIccSpace.toWeighted`. -/
@[simp, grind =]
lemma WeightedGraphIccSpace.toProd_toWeighted {q : ℕ} {θ a c : ℝ}
    (p : WeightedGraphIccSpace q θ a c) :
    p.toWeighted.toProd = (p.toProd.1, p.toProd.2.1) := by rfl

/-- Injectivity of `WeightedGraphIccSpace.toWeighted`. -/
lemma WeightedGraphIccSpace.toWeighted_injective (q : ℕ) (θ a c : ℝ) :
    Function.Injective (WeightedGraphIccSpace.toWeighted (q := q) (θ := θ) (a := a) (c := c)) := by
  intro p₁ p₂ h
  have h1 := congrArg (fun u : WeightedGraphSpace q θ ↦ u.toProd.1) h
  have h2 := congrArg (fun u : WeightedGraphSpace q θ ↦ u.toProd.2) h
  exact WeightedGraphIccSpace.ext (Prod.ext h1 (Subtype.ext h2))

/-- Weighted $\ell^1$ metric space $\mathcal{D}_\theta$ on `WeightedGraphIccSpace q θ a c` when
`0 < θ`. -/
noncomputable instance instMetricSpaceWeightedGraphIccSpace (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    MetricSpace (WeightedGraphIccSpace q θ a c) :=
  MetricSpace.induced WeightedGraphIccSpace.toWeighted
    (WeightedGraphIccSpace.toWeighted_injective q θ a c) inferInstance

private noncomputable def weightedIccSubsetIso (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    WeightedGraphIccSpace q θ a c ≃ᵢ {p : WeightedGraphSpace q θ // p.toProd.2 ∈ Set.Icc a c} where
  toFun p := ⟨p.toWeighted, p.toProd.2.2⟩
  invFun p := WeightedGraphIccSpace.ofProd (p.1.toProd.1, ⟨p.1.toProd.2, p.2⟩)
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  isometry_toFun _ _ := rfl

/-- Completeness of `WeightedGraphIccSpace q θ a c` under $\mathcal{D}_\theta$ when `0 < θ`. -/
instance instCompleteSpaceWeightedGraphIccSpace (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    CompleteSpace (WeightedGraphIccSpace q θ a c) := by
  have hcont : Continuous (fun p : WeightedGraphSpace q θ ↦ p.toProd.2) := by
    have h : (fun p : WeightedGraphSpace q θ ↦ p.toProd.2) =
        fun p ↦ (weightedGraphHomeomorphProd q θ p).2 := by
      ext p; simp
    rw [h]
    exact continuous_snd.comp (weightedGraphHomeomorphProd q θ).continuous
  have hclosed : IsClosed {p : WeightedGraphSpace q θ | p.toProd.2 ∈ Set.Icc a c} :=
    isClosed_Icc.preimage hcont
  have : CompleteSpace {p : WeightedGraphSpace q θ // p.toProd.2 ∈ Set.Icc a c} :=
    hclosed.completeSpace_coe
  exact (weightedIccSubsetIso q θ a c).completeSpace_iff.mpr inferInstance

/-- Distance formula on `WeightedGraphIccSpace q θ a c`. -/
theorem dist_weightedGraphIccSpace_eq {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (p₁ p₂ : WeightedGraphIccSpace q θ a c) :
    dist p₁ p₂ =
      (∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|) +
        θ * |(p₁.toProd.2 : ℝ) - (p₂.toProd.2 : ℝ)| :=
  dist_weightedGraphSpace_eq p₁.toWeighted p₂.toWeighted

/-- `WeightedGraphIccSpace.toWeighted` is an isometry. -/
lemma isometry_toWeighted (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    Isometry (WeightedGraphIccSpace.toWeighted (q := q) (θ := θ) (a := a) (c := c)) :=
  fun _ _ ↦ rfl

/-- `EuclidGraphIccSpace.toEuclid` is an isometry. -/
lemma isometry_toEuclid (q : ℕ) (a c : ℝ) :
    Isometry (EuclidGraphIccSpace.toEuclid (q := q) (a := a) (c := c)) :=
  fun _ _ ↦ rfl

/-- Bi-Lipschitz homeomorphism between `WeightedGraphIccSpace q θ a c` and
`EuclidGraphIccSpace q a c`. -/
noncomputable def weightedEuclidIccHomeomorph (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    WeightedGraphIccSpace q θ a c ≃ₜ EuclidGraphIccSpace q a c where
  toFun p := EuclidGraphIccSpace.ofProd p.toProd
  invFun p := WeightedGraphIccSpace.ofProd p.toProd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨max 1 θ⁻¹, le_trans zero_le_one (le_max_left _ _)⟩)
      fun p₁ p₂ ↦ dist_euclid_le_mul_dist_weighted p₁.toWeighted p₂.toWeighted).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul
      (K := ⟨(q : ℝ) + θ, (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) Fact.out).le⟩)
      fun p₁ p₂ ↦ dist_weighted_le_mul_dist_euclid p₁.toEuclid p₂.toEuclid).continuous

/-- Evaluation of `weightedEuclidIccHomeomorph`. -/
@[simp, grind =]
lemma weightedEuclidIccHomeomorph_apply {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (p : WeightedGraphIccSpace q θ a c) :
    weightedEuclidIccHomeomorph q θ a c p = EuclidGraphIccSpace.ofProd p.toProd := by rfl

/-- Evaluation of `(weightedEuclidIccHomeomorph q θ a c).symm`. -/
@[simp, grind =]
lemma weightedEuclidIccHomeomorph_symm_apply {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (p : EuclidGraphIccSpace q a c) :
    (weightedEuclidIccHomeomorph q θ a c).symm p = WeightedGraphIccSpace.ofProd p.toProd := by rfl

/-- `weightedEuclidIccHomeomorph` is Lipschitz with constant `max 1 θ⁻¹`. -/
theorem lipschitzWith_weightedEuclidIccHomeomorph (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨max 1 θ⁻¹, le_trans zero_le_one (le_max_left _ _)⟩
      (weightedEuclidIccHomeomorph q θ a c) :=
  LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦
    dist_euclid_le_mul_dist_weighted p₁.toWeighted p₂.toWeighted

/-- `(weightedEuclidIccHomeomorph q θ a c).symm` is Lipschitz with constant `q + θ`. -/
theorem lipschitzWith_weightedEuclidIccHomeomorph_symm (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨(q : ℝ) + θ, (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) Fact.out).le⟩
      (weightedEuclidIccHomeomorph q θ a c).symm :=
  LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦
    dist_weighted_le_mul_dist_euclid p₁.toEuclid p₂.toEuclid

/-- Bi-Lipschitz Hausdorff hyperspace homeomorphism between
`NonemptyCompacts (WeightedGraphIccSpace q θ a c)` and
`NonemptyCompacts (EuclidGraphIccSpace q a c)`. -/
noncomputable def weightedEuclidIccCompactsHomeomorph (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    NonemptyCompacts (WeightedGraphIccSpace q θ a c) ≃ₜ
      NonemptyCompacts (EuclidGraphIccSpace q a c) where
  toFun K :=
    K.map (weightedEuclidIccHomeomorph q θ a c) (weightedEuclidIccHomeomorph q θ a c).continuous
  invFun K :=
    K.map (weightedEuclidIccHomeomorph q θ a c).symm
      (weightedEuclidIccHomeomorph q θ a c).symm.continuous
  left_inv K := by ext p; simp
  right_inv K := by ext p; simp
  continuous_toFun :=
    (NonemptyCompacts.lipschitzWith_map
      (lipschitzWith_weightedEuclidIccHomeomorph q θ a c)).continuous
  continuous_invFun :=
    (NonemptyCompacts.lipschitzWith_map
      (lipschitzWith_weightedEuclidIccHomeomorph_symm q θ a c)).continuous

/-- Evaluation of `weightedEuclidIccCompactsHomeomorph`. -/
@[simp, grind =]
lemma weightedEuclidIccCompactsHomeomorph_apply {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (K : NonemptyCompacts (WeightedGraphIccSpace q θ a c)) :
    weightedEuclidIccCompactsHomeomorph q θ a c K =
      K.map (weightedEuclidIccHomeomorph q θ a c)
        (weightedEuclidIccHomeomorph q θ a c).continuous := by rfl

/-- Evaluation of `(weightedEuclidIccCompactsHomeomorph q θ a c).symm`. -/
@[simp, grind =]
lemma weightedEuclidIccCompactsHomeomorph_symm_apply {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (K : NonemptyCompacts (EuclidGraphIccSpace q a c)) :
    (weightedEuclidIccCompactsHomeomorph q θ a c).symm K =
      K.map (weightedEuclidIccHomeomorph q θ a c).symm
        (weightedEuclidIccHomeomorph q θ a c).symm.continuous := by rfl

/-- Homeomorphism between `WeightedGraphIccSpace q θ a c` and `UnitCube q × Set.Icc a c`. -/
noncomputable def weightedGraphIccHomeomorphProd (q : ℕ) (θ a c : ℝ) [Fact (0 < θ)] :
    WeightedGraphIccSpace q θ a c ≃ₜ UnitCube q × Set.Icc a c where
  toFun := WeightedGraphIccSpace.toProd
  invFun := WeightedGraphIccSpace.ofProd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hcomp : Continuous (fun p : WeightedGraphIccSpace q θ a c ↦ p.toWeighted.toProd) := by
      have h : (fun p : WeightedGraphIccSpace q θ a c ↦ p.toWeighted.toProd) =
          fun p ↦ weightedGraphHomeomorphProd q θ p.toWeighted := by
        ext p <;> simp
      rw [h]
      exact (weightedGraphHomeomorphProd q θ).continuous.comp
        (isometry_toWeighted q θ a c).continuous
    exact hcomp.fst.prodMk (hcomp.snd.subtype_mk _)
  continuous_invFun := by
    have hsub : Continuous (fun p : UnitCube q × Set.Icc a c ↦
        (⟨WeightedGraphSpace.ofProd (p.1, p.2.1), p.2.2⟩ :
          {p : WeightedGraphSpace q θ // p.toProd.2 ∈ Set.Icc a c})) := by
      have h : (fun p : UnitCube q × Set.Icc a c ↦
          (⟨WeightedGraphSpace.ofProd (p.1, p.2.1), p.2.2⟩ :
            {p : WeightedGraphSpace q θ // p.toProd.2 ∈ Set.Icc a c})) =
          fun p ↦ ⟨(weightedGraphHomeomorphProd q θ).symm (p.1, p.2.1), by simp⟩ := by
        ext p <;> simp
      rw [h]
      exact ((weightedGraphHomeomorphProd q θ).symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    exact (weightedIccSubsetIso q θ a c).symm.continuous.comp hsub

/-- Evaluation of `weightedGraphIccHomeomorphProd`. -/
@[simp, grind =]
lemma weightedGraphIccHomeomorphProd_apply {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (p : WeightedGraphIccSpace q θ a c) :
    weightedGraphIccHomeomorphProd q θ a c p = p.toProd := by rfl

/-- Evaluation of `(weightedGraphIccHomeomorphProd q θ a c).symm`. -/
@[simp, grind =]
lemma weightedGraphIccHomeomorphProd_symm_apply {q : ℕ} {θ a c : ℝ} [Fact (0 < θ)]
    (p : UnitCube q × Set.Icc a c) :
    (weightedGraphIccHomeomorphProd q θ a c).symm p = WeightedGraphIccSpace.ofProd p := by rfl

end CompactStripSpaces

/-! ### 2. Perturbation Maps, Vertical Maps, and IFS Branches on $I^q \times K$ -/

section CompactStripMaps

variable {q : ℕ} {N : Fin q → ℕ} {a c : ℝ}

/-- Clamped extension of a compact-interval perturbation $r_{\mathrm{idx}} : I^q \times K \to
\mathbb{R}$ ($K = [a, c]$) to $I^q \times \mathbb{R} \to \mathbb{R}$ via `Set.projIcc`. -/
noncomputable def extendPerturbFromIcc (hac : a ≤ c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ) :
    CellIndex N → UnitCube q → ℝ → ℝ :=
  fun idx x y ↦ r idx x (Set.projIcc a c hac y)

/-- On $K = [a, c]$, `extendPerturbFromIcc hac r` agrees with `r`. -/
@[simp, grind =]
lemma extendPerturbFromIcc_coe (hac : a ≤ c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (idx : CellIndex N) (x : UnitCube q) (y : Set.Icc a c) :
    extendPerturbFromIcc hac r idx x y = r idx x y := by
  simp [extendPerturbFromIcc]

private lemma abs_projIcc_sub_le (hac : a ≤ c) (y₁ y₂ : ℝ) :
    |(Set.projIcc a c hac y₁ : ℝ) - (Set.projIcc a c hac y₂ : ℝ)| ≤ |y₁ - y₂| := by
  simp only [Set.coe_projIcc]
  rw [abs_le]
  constructor
  · cases le_total y₁ c <;> cases le_total y₂ c <;> cases le_total a (min y₁ c) <;>
      cases le_total a (min y₂ c) <;> simp_all <;>
      linarith [neg_le_abs (y₁ - y₂), le_abs_self (y₁ - y₂)]
  · cases le_total y₁ c <;> cases le_total y₂ c <;> cases le_total a (min y₁ c) <;>
      cases le_total a (min y₂ c) <;> simp_all <;>
      linarith [neg_le_abs (y₁ - y₂), le_abs_self (y₁ - y₂)]

/-- Vertical $\alpha$-fractal map $F_{\mathrm{idx}} : I^q \times K \to \mathbb{R}$ defined directly
on $I^q \times K$ ($K = [a, c]$). -/
def alphaVerticalMapOnIcc (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (idx : CellIndex N) (x : UnitCube q) (y : Set.Icc a c) : ℝ :=
  f (cellMap u idx x) + r idx x y - r idx x ⟨b x, hb ⟨x, rfl⟩⟩

/-- Evaluation formula for `alphaVerticalMapOnIcc`. -/
@[simp, grind =]
lemma alphaVerticalMapOnIcc_apply (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (idx : CellIndex N) (x : UnitCube q) (y : Set.Icc a c) :
    alphaVerticalMapOnIcc u f b hb r idx x y =
      f (cellMap u idx x) + r idx x y - r idx x ⟨b x, hb ⟨x, rfl⟩⟩ := by rfl

/-- Agreement of `alphaVerticalMapOnIcc` with `alphaVerticalMap` for `extendPerturbFromIcc`. -/
lemma alphaVerticalMap_extendPerturbFromIcc (hac : a ≤ c)
    (u : ∀ k, Fin (N k) → unitInterval → unitInterval) (f b : C(UnitCube q, ℝ))
    (hb : Set.range b ⊆ Set.Icc a c) (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (idx : CellIndex N) (x : UnitCube q) (y : Set.Icc a c) :
    alphaVerticalMap u f b (extendPerturbFromIcc hac r) idx x y =
      alphaVerticalMapOnIcc u f b hb r idx x y := by
  simp only [alphaVerticalMap_apply, alphaVerticalMapOnIcc, extendPerturbFromIcc_coe]
  congr 2
  exact extendPerturbFromIcc_coe hac r idx x ⟨b x, hb ⟨x, rfl⟩⟩

/-- IFS branch $W_{\mathrm{idx}} : I^q \times K \to I^q \times K$ on `UnitCube q × Set.Icc a c`. -/
def alphaIFSMapOnIcc (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (hK : ∀ idx x (y : Set.Icc a c), alphaVerticalMapOnIcc u f b hb r idx x y ∈ Set.Icc a c)
    (idx : CellIndex N) (p : UnitCube q × Set.Icc a c) : UnitCube q × Set.Icc a c :=
  (cellMap u idx p.1, ⟨alphaVerticalMapOnIcc u f b hb r idx p.1 p.2, hK idx p.1 p.2⟩)

/-- Evaluation formula for `alphaIFSMapOnIcc`. -/
@[simp, grind =]
lemma alphaIFSMapOnIcc_apply (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (hK : ∀ idx x (y : Set.Icc a c), alphaVerticalMapOnIcc u f b hb r idx x y ∈ Set.Icc a c)
    (idx : CellIndex N) (p : UnitCube q × Set.Icc a c) :
    alphaIFSMapOnIcc u f b hb r hK idx p =
      (cellMap u idx p.1, ⟨alphaVerticalMapOnIcc u f b hb r idx p.1 p.2, hK idx p.1 p.2⟩) := by
  rfl

/-- IFS branch $W_{\mathrm{idx}} : I^q \times K \to I^q \times K$ on `EuclidGraphIccSpace q a c`. -/
def alphaEuclidIFSMapOnIcc (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (hK : ∀ idx x (y : Set.Icc a c), alphaVerticalMapOnIcc u f b hb r idx x y ∈ Set.Icc a c)
    (idx : CellIndex N) (p : EuclidGraphIccSpace q a c) : EuclidGraphIccSpace q a c :=
  EuclidGraphIccSpace.ofProd (alphaIFSMapOnIcc u f b hb r hK idx p.toProd)

/-- Underlying pair of `alphaEuclidIFSMapOnIcc`. -/
@[simp, grind =]
lemma toProd_alphaEuclidIFSMapOnIcc (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (hK : ∀ idx x (y : Set.Icc a c), alphaVerticalMapOnIcc u f b hb r idx x y ∈ Set.Icc a c)
    (idx : CellIndex N) (p : EuclidGraphIccSpace q a c) :
    (alphaEuclidIFSMapOnIcc u f b hb r hK idx p).toProd =
      alphaIFSMapOnIcc u f b hb r hK idx p.toProd := by rfl

/-- IFS branch $W_{\mathrm{idx}} : I^q \times K \to I^q \times K$ on
`WeightedGraphIccSpace q θ a c`. -/
def alphaWeightedIFSMapOnIcc (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (hK : ∀ idx x (y : Set.Icc a c), alphaVerticalMapOnIcc u f b hb r idx x y ∈ Set.Icc a c)
    (idx : CellIndex N) (p : WeightedGraphIccSpace q θ a c) :
    WeightedGraphIccSpace q θ a c :=
  WeightedGraphIccSpace.ofProd (alphaIFSMapOnIcc u f b hb r hK idx p.toProd)

/-- Underlying pair of `alphaWeightedIFSMapOnIcc`. -/
@[simp, grind =]
lemma toProd_alphaWeightedIFSMapOnIcc (θ : ℝ) (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (f b : C(UnitCube q, ℝ)) (hb : Set.range b ⊆ Set.Icc a c)
    (r : CellIndex N → UnitCube q → Set.Icc a c → ℝ)
    (hK : ∀ idx x (y : Set.Icc a c), alphaVerticalMapOnIcc u f b hb r idx x y ∈ Set.Icc a c)
    (idx : CellIndex N) (p : WeightedGraphIccSpace q θ a c) :
    (alphaWeightedIFSMapOnIcc θ u f b hb r hK idx p).toProd =
      alphaIFSMapOnIcc u f b hb r hK idx p.toProd := by rfl

/-- Continuity of `extendPerturbFromIcc hac r idx`. -/
theorem continuous_extendPerturbFromIcc {hac : a ≤ c}
    {r : CellIndex N → UnitCube q → Set.Icc a c → ℝ}
    (hr : ∀ idx, Continuous (Function.uncurry (r idx))) (idx : CellIndex N) :
    Continuous (Function.uncurry (extendPerturbFromIcc hac r idx)) := by
  change Continuous
    (fun p : UnitCube q × ℝ ↦ Function.uncurry (r idx) (p.1, Set.projIcc a c hac p.2))
  exact (hr idx).comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))

/-- Global vertical Matkowski bound for `extendPerturbFromIcc` from a vertical Matkowski bound on
$K = [a, c]$. -/
theorem abs_extendPerturbFromIcc_sub_le_phi {hac : a ≤ c}
    {r : CellIndex N → UnitCube q → Set.Icc a c → ℝ} {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Set.Ici 0))
    (hr_phi : ∀ idx x (y₁ y₂ : Set.Icc a c),
      |r idx x y₁ - r idx x y₂| ≤ φ |(y₁ : ℝ) - (y₂ : ℝ)|)
    (idx : CellIndex N) (x : UnitCube q) (z₁ z₂ : ℝ) :
    |extendPerturbFromIcc hac r idx x z₁ - extendPerturbFromIcc hac r idx x z₂| ≤ φ |z₁ - z₂| :=
  (hr_phi idx x (Set.projIcc a c hac z₁) (Set.projIcc a c hac z₂)).trans
    (hmono (abs_nonneg _) (abs_nonneg _) (abs_projIcc_sub_le hac z₁ z₂))

/-- Global horizontal-Lipschitz and vertical-Rakotch bound for `extendPerturbFromIcc`. -/
theorem abs_extendPerturbFromIcc_mixed_le {hac : a ≤ c}
    {r : CellIndex N → UnitCube q → Set.Icc a c → ℝ} {Lr : Fin q → ℝ} {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Set.Ici 0))
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : Set.Icc a c),
      |r idx x z₁ - r idx y z₂| ≤
        (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |(z₁ : ℝ) - (z₂ : ℝ)|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : ℝ) :
    |extendPerturbFromIcc hac r idx x z₁ - extendPerturbFromIcc hac r idx y z₂| ≤
      (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |z₁ - z₂| := by
  have h := hr_mixed idx x y (Set.projIcc a c hac z₁) (Set.projIcc a c hac z₂)
  exact h.trans (add_le_add_right
    (hmono (abs_nonneg _) (abs_nonneg _) (abs_projIcc_sub_le hac z₁ z₂)) _)

end CompactStripMaps

/-! ### 3. Section 4.1 & 4.2 Main Theorems on $I^q \times K$ -/

section CompactStripTheorems

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}

/-- **Multivariate Matkowski $\alpha$-Fractal Function Theorem on $I^q \times K$** (Section 4.1):
given a closed interval $K = [a, c]$, $f, b : I^q \to K$ agreeing on $\partial I^q$, and vertical
Matkowski contractions $r_{\mathrm{idx}} : I^q \times K \to \mathbb{R}$ such that
$F_{\mathrm{idx}} : I^q \times K \to K$, there exists a unique continuous function
$f^\varphi_{\Delta, b} : I^q \to K$ satisfying the self-referential equation, interpolating $f$ on
$\Delta$, and whose graph in $I^q \times K$ is invariant under $\{W_{\mathrm{idx}}\}$. -/
theorem existsUnique_alphaMatkowskiFractal_onIcc (hq : 0 < q)
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {a c : ℝ} (hac : a ≤ c) {f b : C(UnitCube q, ℝ)}
    (hf_range : Set.range f ⊆ Set.Icc a c) (hb_range : Set.range b ⊆ Set.Icc a c)
    (hbf : AgreesOnCubeBoundary b f)
    {r : CellIndex N → UnitCube q → Set.Icc a c → ℝ}
    (hr : ∀ idx, Continuous (Function.uncurry (r idx)))
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    (hr_phi : ∀ idx x (y₁ y₂ : Set.Icc a c),
      |r idx x y₁ - r idx x y₂| ≤ φ |(y₁ : ℝ) - (y₂ : ℝ)|)
    (hK : ∀ idx x (y : Set.Icc a c),
      alphaVerticalMapOnIcc u f b hb_range r idx x y ∈ Set.Icc a c) :
    ∃! fStar : C(UnitCube q, Set.Icc a c),
      (∀ idx x, fStar (cellMap u idx x) =
        ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (fStar x), hK idx x (fStar x)⟩) ∧
      (∀ m : NodeIndex N, (fStar (gridPoint xNode m) : ℝ) = f (gridPoint xNode m)) ∧
      graphSet fStar =
        ⋃ idx : CellIndex N, alphaIFSMapOnIcc u f b hb_range r hK idx '' graphSet fStar := by
  let rExt := extendPerturbFromIcc hac r
  have hr_ext := continuous_extendPerturbFromIcc (hac := hac) hr
  have hr_phi_ext := abs_extendPerturbFromIcc_sub_le_phi (hac := hac) hφ.monotoneOn hr_phi
  have hK_ext : ∀ idx x, ∀ y ∈ Set.Icc a c,
      alphaVerticalMap u f b rExt idx x y ∈ Set.Icc a c := fun idx x y hy ↦ by
    rw [alphaVerticalMap_extendPerturbFromIcc hac u f b hb_range r idx x ⟨y, hy⟩]
    exact hK idx x ⟨y, hy⟩
  let fStar0 := alphaMatkowskiFractal hG hS hbf hr_ext hφ hr_phi_ext
  have hrange := range_alphaMatkowskiFractal_subset_Icc hG hS hbf hr_ext hφ hr_phi_ext
    hf_range hK_ext
  let fStar : C(UnitCube q, Set.Icc a c) :=
    ⟨fun x ↦ ⟨fStar0 x, hrange (Set.mem_range_self x)⟩, fStar0.continuous.subtype_mk _⟩
  have hself : ∀ idx x, fStar (cellMap u idx x) =
      ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (fStar x), hK idx x (fStar x)⟩ := by
    intro idx x
    apply Subtype.ext
    change fStar0 (cellMap u idx x) = alphaVerticalMapOnIcc u f b hb_range r idx x (fStar x)
    rw [alphaMatkowskiFractal_cellMap hG hS hbf hr_ext hφ hr_phi_ext idx x]
    exact alphaVerticalMap_extendPerturbFromIcc hac u f b hb_range r idx x (fStar x)
  have hgrid : ∀ m : NodeIndex N, (fStar (gridPoint xNode m) : ℝ) = f (gridPoint xNode m) :=
    fun m ↦ alphaMatkowskiFractal_gridPoint hG hS hbf hr_ext hφ hr_phi_ext hq m
  have hgraph : graphSet fStar =
      ⋃ idx : CellIndex N, alphaIFSMapOnIcc u f b hb_range r hK idx '' graphSet fStar := by
    ext ⟨x, z⟩
    simp only [mem_graphSet_iff, mem_iUnion, mem_image, Prod.exists, alphaIFSMapOnIcc,
      Prod.mk.injEq]
    refine ⟨fun hzx ↦ ?_, ?_⟩
    · obtain ⟨idx, hx_cell⟩ := hG.exists_mem_subCell x
      refine ⟨idx, cellInvMap uInv idx x, fStar (cellInvMap uInv idx x), rfl,
        hS.cellMap_cellInvMap_of_mem hx_cell, ?_⟩
      rw [← hself idx (cellInvMap uInv idx x), hS.cellMap_cellInvMap_of_mem hx_cell, hzx]
    · rintro ⟨idx, x₀, z₀, rfl, rfl, rfl⟩
      exact (hself idx x₀).symm
  have huniq_raw := existsUnique_alphaMatkowskiFractal hG hS hbf hr_ext hφ hr_phi_ext hq
  refine ⟨fStar, ⟨hself, hgrid, hgraph⟩, fun g hg ↦ ?_⟩
  let g0 : C(UnitCube q, ℝ) := ⟨fun x ↦ (g x : ℝ), continuous_subtype_val.comp g.continuous⟩
  have hg0 : ∀ idx x, g0 (cellMap u idx x) = alphaVerticalMap u f b rExt idx x (g0 x) := by
    intro idx x
    have hval := congrArg Subtype.val (hg.1 idx x)
    change (g (cellMap u idx x) : ℝ) = alphaVerticalMapOnIcc u f b hb_range r idx x (g x) at hval
    rw [← alphaVerticalMap_extendPerturbFromIcc hac u f b hb_range r idx x (g x)] at hval
    exact hval
  have hg_eq : g0 = fStar0 :=
    huniq_raw.unique hg0 (alphaMatkowskiFractal_cellMap hG hS hbf hr_ext hφ hr_phi_ext)
  ext x
  exact congrArg (fun h : C(UnitCube q, ℝ) ↦ h x) hg_eq

/-- **Univariate ($q = 1$) Matkowski $\alpha$-Fractal Function Theorem on $I^1 \times K$**:
corner agreement `AgreesOnCorners b f` alone suffices in dimension $q = 1$. -/
theorem existsUnique_alphaMatkowskiFractal_dim_one_onIcc {N : Fin 1 → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {a c : ℝ} (hac : a ≤ c) {f b : C(UnitCube 1, ℝ)}
    (hf_range : Set.range f ⊆ Set.Icc a c) (hb_range : Set.range b ⊆ Set.Icc a c)
    (hcorners : AgreesOnCorners b f)
    {r : CellIndex N → UnitCube 1 → Set.Icc a c → ℝ}
    (hr : ∀ idx, Continuous (Function.uncurry (r idx)))
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    (hr_phi : ∀ idx x (y₁ y₂ : Set.Icc a c),
      |r idx x y₁ - r idx x y₂| ≤ φ |(y₁ : ℝ) - (y₂ : ℝ)|)
    (hK : ∀ idx x (y : Set.Icc a c),
      alphaVerticalMapOnIcc u f b hb_range r idx x y ∈ Set.Icc a c) :
    ∃! fStar : C(UnitCube 1, Set.Icc a c),
      (∀ idx x, fStar (cellMap u idx x) =
        ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (fStar x), hK idx x (fStar x)⟩) ∧
      (∀ m : NodeIndex N, (fStar (gridPoint xNode m) : ℝ) = f (gridPoint xNode m)) ∧
      graphSet fStar =
        ⋃ idx : CellIndex N, alphaIFSMapOnIcc u f b hb_range r hK idx '' graphSet fStar :=
  existsUnique_alphaMatkowskiFractal_onIcc Nat.one_pos hG hS hac hf_range hb_range
    ((agreesOnCubeBoundary_dim_one_iff b f).mpr hcorners) hr hφ hr_phi hK

private lemma hr_mixed_of_rakotchControl_onIcc {q : ℕ} {N : Fin q → ℕ} {a c : ℝ}
    (hac : a < c) {Lr : Fin q → ℝ} {φ Φ : ℝ → ℝ} (hφ : IsRakotchControl φ) (hΦ0 : Φ 0 = 0)
    (hΦ_ge : ∀ t > 0, φ t ≤ Φ t) {r : CellIndex N → UnitCube q → Set.Icc a c → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : Set.Icc a c),
      |r idx x z₁ - r idx y z₂| ≤
        (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |(z₁ : ℝ) - (z₂ : ℝ)|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : Set.Icc a c) :
    |r idx x z₁ - r idx y z₂| ≤
      (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + Φ |(z₁ : ℝ) - (z₂ : ℝ)| := by
  rcases ne_or_eq z₁ z₂ with hne | rfl
  · have hpos : 0 < |(z₁ : ℝ) - (z₂ : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (mt Subtype.ext hne))
    linarith [hr_mixed idx x y z₁ z₂, hΦ_ge _ hpos]
  · simp only [sub_self, abs_zero, hΦ0, add_zero]
    by_contra! hlt
    set δ := |r idx x z₁ - r idx y z₁| - ∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    set ε := min ((c - a) / 2) (δ / 3)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_half : ε ≤ (c - a) / 2 := min_le_left _ _
    have hε_δ : ε ≤ δ / 3 := min_le_right _ _
    obtain ⟨z', hz'_dist⟩ : ∃ z' : Set.Icc a c, |(z' : ℝ) - (z₁ : ℝ)| = ε := by
      by_cases hmid : (z₁ : ℝ) ≤ (a + c) / 2
      · refine ⟨⟨(z₁ : ℝ) + ε, by linarith [z₁.2.1], by linarith⟩, ?_⟩
        simp [abs_of_pos hε_pos]
      · refine ⟨⟨(z₁ : ℝ) - ε, by linarith, by linarith [z₁.2.2]⟩, ?_⟩
        rw [show (z₁ : ℝ) - ε - (z₁ : ℝ) = -ε by ring, abs_neg, abs_of_pos hε_pos]
    have h1 := hr_mixed idx x y z₁ z'
    have h2 := hr_mixed idx y y z' z₁
    rw [abs_sub_comm (z₁ : ℝ) (z' : ℝ), hz'_dist] at h1
    simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero, zero_add, hz'_dist] at h2
    dsimp only [δ] at h1 h2 hε_δ
    linarith [abs_sub_le (r idx x z₁) (r idx y z') (r idx y z₁), hφ.apply_lt_self hε_pos]

/-- **Multivariate Rakotch $\alpha$-Fractal Function and Attractor Theorem on $I^q \times K$**
(Section 4.2): on $I^q \times K$ ($K = [a, c]$ with $a < c$), there exist $\theta \in (0, 1)$, a
unique $\alpha$-fractal function $f^\varphi_{\Delta, b} : I^q \to K$, and a unique nonempty compact
IFS attractor $G \in \mathcal{K}(I^q \times K)$ of `alphaWeightedIFSMapOnIcc` whose projection is
$\mathcal{G}(f^\varphi_{\Delta, b})$, with Hausdorff iterate convergence in both
$\mathcal{H}_{\mathcal{D}_\theta}$ and $\mathcal{H}_{\mathcal{D}_0}$. -/
theorem alphaRakotch_attractor_eq_graph_onIcc (hq : 0 < q)
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {a c : ℝ} (hac : a < c) {f b : C(UnitCube q, ℝ)}
    (hf_range : Set.range f ⊆ Set.Icc a c) (hb_range : Set.range b ⊆ Set.Icc a c)
    (hbf : AgreesOnCubeBoundary b f)
    {Lf Lb Lr : Fin q → ℝ} (hLf : ∀ k, 0 ≤ Lf k) (hLb : ∀ k, 0 ≤ Lb k) (hLr : ∀ k, 0 ≤ Lr k)
    (hf_lip : ∀ x y : UnitCube q, |f x - f y| ≤ ∑ k : Fin q, Lf k * |(x k : ℝ) - (y k : ℝ)|)
    (hb_lip : ∀ x y : UnitCube q, |b x - b y| ≤ ∑ k : Fin q, Lb k * |(x k : ℝ) - (y k : ℝ)|)
    {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    {r : CellIndex N → UnitCube q → Set.Icc a c → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : Set.Icc a c),
      |r idx x z₁ - r idx y z₂| ≤
        (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |(z₁ : ℝ) - (z₂ : ℝ)|)
    (hK : ∀ idx x (y : Set.Icc a c),
      alphaVerticalMapOnIcc u f b hb_range r idx x y ∈ Set.Icc a c) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (_ : Nonempty (CellIndex N))
      (fStar : C(UnitCube q, Set.Icc a c)) (G : NonemptyCompacts (WeightedGraphIccSpace q θ a c)),
      θ < 1 ∧
      (∀ idx, IsRakotchContraction (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx)) ∧
      (∀ idx x, fStar (cellMap u idx x) =
        ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (fStar x), hK idx x (fStar x)⟩) ∧
      (∀ g : C(UnitCube q, Set.Icc a c),
        (∀ idx x, g (cellMap u idx x) =
          ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (g x), hK idx x (g x)⟩) → g = fStar) ∧
      (∀ m : NodeIndex N, (fStar (gridPoint xNode m) : ℝ) = f (gridPoint xNode m)) ∧
      (∀ H : NonemptyCompacts (WeightedGraphIccSpace q θ a c),
        ((H : Set (WeightedGraphIccSpace q θ a c)) =
          ⋃ idx, alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx ''
            (H : Set (WeightedGraphIccSpace q θ a c))) ↔ H = G) ∧
      WeightedGraphIccSpace.toProd '' (G : Set (WeightedGraphIccSpace q θ a c)) = graphSet fStar ∧
      ∀ (hcont : ∀ idx, Continuous (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx))
        (A : NonemptyCompacts (EuclidGraphIccSpace q a c)),
        Tendsto (fun n ↦ weightedEuclidIccCompactsHomeomorph q θ a c
          ((matkowskiHutchinsonOp (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK) hcont)^[n]
            ((weightedEuclidIccCompactsHomeomorph q θ a c).symm A)))
          atTop (nhds (weightedEuclidIccCompactsHomeomorph q θ a c G)) := by
  let hne_cell : Nonempty (CellIndex N) := hG.nonempty_cellIndex
  obtain ⟨Φ, hΦ0, _, _, hΦ_smono, _, hΦ_rak, hΦ_comp, hΦ_ge⟩ :=
    exists_concave_rakotchControl_ge hφ
  have hr_mixed_Φ := hr_mixed_of_rakotchControl_onIcc hac hφ hΦ0 hΦ_ge hr_mixed
  let rExt := extendPerturbFromIcc hac.le r
  have hr_ext_mixed : ∀ idx (x y : UnitCube q) (z₁ z₂ : ℝ),
      |rExt idx x z₁ - rExt idx y z₂| ≤
        (∑ k : Fin q, Lr k * |(x k : ℝ) - (y k : ℝ)|) + Φ |z₁ - z₂| :=
    abs_extendPerturbFromIcc_mixed_le (hac := hac.le) hΦ_smono.monotoneOn hr_mixed_Φ
  have hr_Φ : ∀ idx x (y₁ y₂ : Set.Icc a c),
      |r idx x y₁ - r idx x y₂| ≤ Φ |(y₁ : ℝ) - (y₂ : ℝ)| := fun idx x y₁ y₂ ↦ by
    simpa using hr_mixed_Φ idx x x y₁ y₂
  have hr_ext_cont : ∀ idx, Continuous (Function.uncurry (rExt idx)) :=
    continuous_uncurry_of_horizontal_lipschitz_rakotch hLr hΦ_rak hΦ_smono.monotoneOn hr_ext_mixed
  have hr_cont : ∀ idx, Continuous (Function.uncurry (r idx)) := fun idx ↦ by
    have hcomp : Function.uncurry (r idx) =
        (Function.uncurry (rExt idx)) ∘ (fun p : UnitCube q × Set.Icc a c ↦ (p.1, p.2.1)) := by
      ext ⟨x, y⟩; simp [rExt]
    rw [hcomp]
    exact (hr_ext_cont idx).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hF :=
    abs_alphaVerticalMap_sub_le hS hLf hf_lip hb_lip hΦ_rak hΦ_smono.monotoneOn hr_ext_mixed
  obtain ⟨θ, hFact, hθ1, hRak_ext⟩ := exists_theta_isRakotchContraction_alphaWeightedIFSMap hq hG hS
    (fun k ↦ by linarith [hLf k, hLb k, hLr k]) hΦ_rak hΦ_smono.monotoneOn hF
  let _ : Fact (0 < θ) := hFact
  let _ : Nonempty (WeightedGraphIccSpace q θ a c) :=
    ⟨WeightedGraphIccSpace.ofProd (0, ⟨a, Set.left_mem_Icc.mpr hac.le⟩)⟩
  have hRak : ∀ idx, IsRakotchContraction (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx) := by
    intro idx
    obtain ⟨ψ, hψ⟩ := isRakotchContraction_iff.mp (hRak_ext idx)
    obtain ⟨hψ_ctrl, hψ_le⟩ := isRakotchContractionWith_iff.mp hψ
    refine isRakotchContraction_iff.mpr
      ⟨ψ, isRakotchContractionWith_iff.mpr ⟨hψ_ctrl, fun p₁ p₂ ↦ ?_⟩⟩
    have hp1 : (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx p₁).toWeighted =
        alphaWeightedIFSMap θ u f b rExt idx p₁.toWeighted := by
      apply WeightedGraphSpace.ext
      simp only [toProd_alphaWeightedIFSMap, alphaIFSMap_apply]
      apply Prod.ext
      · rfl
      · exact (alphaVerticalMap_extendPerturbFromIcc hac.le u f b hb_range r idx p₁.toProd.1
          p₁.toProd.2).symm
    have hp2 : (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx p₂).toWeighted =
        alphaWeightedIFSMap θ u f b rExt idx p₂.toWeighted := by
      apply WeightedGraphSpace.ext
      simp only [toProd_alphaWeightedIFSMap, alphaIFSMap_apply]
      apply Prod.ext
      · rfl
      · exact (alphaVerticalMap_extendPerturbFromIcc hac.le u f b hb_range r idx p₂.toProd.1
          p₂.toProd.2).symm
    change dist (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx p₁).toWeighted
      (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx p₂).toWeighted ≤
      ψ (dist p₁.toWeighted p₂.toWeighted)
    rw [hp1, hp2]
    exact hψ_le p₁.toWeighted p₂.toWeighted
  have hMat : ∀ idx, IsMatkowskiContraction (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx) :=
    fun idx ↦ (hRak idx).isMatkowskiContraction
  obtain ⟨fStar, ⟨hfStar_eq, hfStar_grid, hfStar_graph⟩, hfStar_uniq⟩ :=
    existsUnique_alphaMatkowskiFractal_onIcc hq hG hS hac.le hf_range hb_range hbf hr_cont hΦ_comp
      hr_Φ hK
  let Gw : NonemptyCompacts (WeightedGraphIccSpace q θ a c) :=
    (graphCompacts fStar.continuous).map (weightedGraphIccHomeomorphProd q θ a c).symm
      (weightedGraphIccHomeomorphProd q θ a c).symm.continuous
  have hGw_inv : (Gw : Set (WeightedGraphIccSpace q θ a c)) =
      ⋃ idx : CellIndex N,
        alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx ''
          (Gw : Set (WeightedGraphIccSpace q θ a c)) := by
    ext p
    simp only [Gw, NonemptyCompacts.coe_map, coe_graphCompacts,
      weightedGraphIccHomeomorphProd_symm_apply, mem_image, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨q0, hq0, rfl⟩
      obtain ⟨idx, r0, hr0, hr_eq⟩ := mem_iUnion.mp (hfStar_graph ▸ hq0)
      exact ⟨idx, WeightedGraphIccSpace.ofProd r0, ⟨r0, hr0, rfl⟩,
        WeightedGraphIccSpace.ext (by simpa [alphaWeightedIFSMapOnIcc] using hr_eq)⟩
    · rintro ⟨idx, _, ⟨r0, hr0, rfl⟩, rfl⟩
      exact ⟨alphaIFSMapOnIcc u f b hb_range r hK idx r0,
        hfStar_graph.symm ▸ mem_iUnion.mpr ⟨idx, r0, hr0, rfl⟩, rfl⟩
  have hGw_eq : Gw = matkowskiAttractor hMat := eq_matkowskiAttractor_of_eq_iUnion hMat hGw_inv
  have hproj :
      WeightedGraphIccSpace.toProd ''
          (matkowskiAttractor hMat : Set (WeightedGraphIccSpace q θ a c)) = graphSet fStar := by
    rw [← hGw_eq]
    ext ⟨x0, z0⟩
    simp [Gw, NonemptyCompacts.coe_map, eq_comm]
  refine ⟨θ, hFact, hne_cell, fStar, matkowskiAttractor hMat, hθ1, hRak, hfStar_eq,
    fun g hg ↦ hfStar_uniq g ⟨hg, ?_⟩, hfStar_grid,
    fun H ↦ ⟨eq_matkowskiAttractor_of_eq_iUnion hMat,
      fun hH ↦ hH ▸ coe_matkowskiAttractor_eq_iUnion hMat⟩,
    hproj, fun hcont A ↦ ?_⟩
  · have hg_eq : g = fStar := by
      have huniq0 := existsUnique_alphaMatkowskiFractal hG hS hbf hr_ext_cont hΦ_comp
        (abs_extendPerturbFromIcc_sub_le_phi (hac := hac.le) hΦ_comp.monotoneOn hr_Φ) hq
      let fStar0 : C(UnitCube q, ℝ) :=
        ⟨fun x ↦ (fStar x : ℝ), continuous_subtype_val.comp fStar.continuous⟩
      let g0 : C(UnitCube q, ℝ) := ⟨fun x ↦ (g x : ℝ), continuous_subtype_val.comp g.continuous⟩
      have hf0 : ∀ idx x, fStar0 (cellMap u idx x) = alphaVerticalMap u f b rExt idx x (fStar0 x) :=
        fun idx x ↦ by
          have hv := congrArg Subtype.val (hfStar_eq idx x)
          exact hv.trans (alphaVerticalMap_extendPerturbFromIcc hac.le u f b hb_range r idx x
            (fStar x)).symm
      have hg0 : ∀ idx x, g0 (cellMap u idx x) = alphaVerticalMap u f b rExt idx x (g0 x) :=
        fun idx x ↦ by
          have hv := congrArg Subtype.val (hg idx x)
          exact hv.trans (alphaVerticalMap_extendPerturbFromIcc hac.le u f b hb_range r idx x
            (g x)).symm
      ext x
      exact congrArg (fun h : C(UnitCube q, ℝ) ↦ h x) (huniq0.unique hg0 hf0)
    exact ⟨hg_eq ▸ hfStar_grid, hg_eq ▸ hfStar_graph⟩
  · have hop_eq : matkowskiHutchinsonOp (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK) hcont =
        matkowskiHutchinsonOp (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK)
          (fun idx ↦ (hMat idx).continuous) := by
      ext K p; simp
    rw [hop_eq]
    exact ((weightedEuclidIccCompactsHomeomorph q θ a c).continuous.tendsto _).comp
      (tendsto_iterate_matkowskiHutchinsonOp hMat
        ((weightedEuclidIccCompactsHomeomorph q θ a c).symm A))

/-- **Univariate ($q = 1$) Rakotch $\alpha$-Fractal Function and Attractor Theorem on
$I^1 \times K$**: corner agreement `AgreesOnCorners b f` alone suffices in dimension $q = 1$. -/
theorem alphaRakotch_attractor_dim_one_onIcc {N : Fin 1 → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {a c : ℝ} (hac : a < c) {f b : C(UnitCube 1, ℝ)}
    (hf_range : Set.range f ⊆ Set.Icc a c) (hb_range : Set.range b ⊆ Set.Icc a c)
    (hcorners : AgreesOnCorners b f)
    {Lf Lb Lr : Fin 1 → ℝ} (hLf : ∀ k, 0 ≤ Lf k) (hLb : ∀ k, 0 ≤ Lb k) (hLr : ∀ k, 0 ≤ Lr k)
    (hf_lip : ∀ x y : UnitCube 1, |f x - f y| ≤ ∑ k : Fin 1, Lf k * |(x k : ℝ) - (y k : ℝ)|)
    (hb_lip : ∀ x y : UnitCube 1, |b x - b y| ≤ ∑ k : Fin 1, Lb k * |(x k : ℝ) - (y k : ℝ)|)
    {φ : ℝ → ℝ} (hφ : IsRakotchControl φ)
    {r : CellIndex N → UnitCube 1 → Set.Icc a c → ℝ}
    (hr_mixed : ∀ idx (x y : UnitCube 1) (z₁ z₂ : Set.Icc a c),
      |r idx x z₁ - r idx y z₂| ≤
        (∑ k : Fin 1, Lr k * |(x k : ℝ) - (y k : ℝ)|) + φ |(z₁ : ℝ) - (z₂ : ℝ)|)
    (hK : ∀ idx x (y : Set.Icc a c),
      alphaVerticalMapOnIcc u f b hb_range r idx x y ∈ Set.Icc a c) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (_ : Nonempty (CellIndex N))
      (fStar : C(UnitCube 1, Set.Icc a c)) (G : NonemptyCompacts (WeightedGraphIccSpace 1 θ a c)),
      θ < 1 ∧
      (∀ idx, IsRakotchContraction (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx)) ∧
      (∀ idx x, fStar (cellMap u idx x) =
        ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (fStar x), hK idx x (fStar x)⟩) ∧
      (∀ g : C(UnitCube 1, Set.Icc a c),
        (∀ idx x, g (cellMap u idx x) =
          ⟨alphaVerticalMapOnIcc u f b hb_range r idx x (g x), hK idx x (g x)⟩) → g = fStar) ∧
      (∀ m : NodeIndex N, (fStar (gridPoint xNode m) : ℝ) = f (gridPoint xNode m)) ∧
      (∀ H : NonemptyCompacts (WeightedGraphIccSpace 1 θ a c),
        ((H : Set (WeightedGraphIccSpace 1 θ a c)) =
          ⋃ idx, alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx ''
            (H : Set (WeightedGraphIccSpace 1 θ a c))) ↔ H = G) ∧
      WeightedGraphIccSpace.toProd '' (G : Set (WeightedGraphIccSpace 1 θ a c)) = graphSet fStar ∧
      ∀ (hcont : ∀ idx, Continuous (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK idx))
        (A : NonemptyCompacts (EuclidGraphIccSpace 1 a c)),
        Tendsto (fun n ↦ weightedEuclidIccCompactsHomeomorph 1 θ a c
          ((matkowskiHutchinsonOp (alphaWeightedIFSMapOnIcc θ u f b hb_range r hK) hcont)^[n]
            ((weightedEuclidIccCompactsHomeomorph 1 θ a c).symm A)))
          atTop (nhds (weightedEuclidIccCompactsHomeomorph 1 θ a c G)) :=
  alphaRakotch_attractor_eq_graph_onIcc Nat.one_pos hG hS hac hf_range hb_range
    ((agreesOnCubeBoundary_dim_one_iff b f).mpr hcorners) hLf hLb hLr hf_lip hb_lip hφ hr_mixed hK

end CompactStripTheorems

/-! ### 4. Literal Rational Perturbations on $I^q \times K$ and Bivariate Witness -/

section CompactStripWitness

variable {q : ℕ} {N : Fin q → ℕ} {a c : ℝ}

/-- Literal nonlinear rational perturbation $\alpha_{\mathrm{idx}}(x) \frac{y}{1 + y}$ on
$I^q \times K$ ($K = [a, c] \subseteq [0, \infty)$). -/
noncomputable def ratIdPerturbOnIcc (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N)
    (x : UnitCube q) (y : Set.Icc a c) : ℝ :=
  α idx x * ((y : ℝ) / (1 + (y : ℝ)))

/-- Evaluation formula for `ratIdPerturbOnIcc`. -/
@[simp, grind =]
lemma ratIdPerturbOnIcc_apply (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N)
    (x : UnitCube q) (y : Set.Icc a c) :
    ratIdPerturbOnIcc α idx x y = α idx x * ((y : ℝ) / (1 + (y : ℝ))) := by rfl

/-- Literal nonlinear rational perturbation $\alpha_{\mathrm{idx}}(x) \frac{1}{1 + y}$ on
$I^q \times K$ ($K = [a, c] \subseteq [0, \infty)$). -/
noncomputable def ratInvPerturbOnIcc (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N)
    (x : UnitCube q) (y : Set.Icc a c) : ℝ :=
  α idx x * (1 / (1 + (y : ℝ)))

/-- Evaluation formula for `ratInvPerturbOnIcc`. -/
@[simp, grind =]
lemma ratInvPerturbOnIcc_apply (α : CellIndex N → C(UnitCube q, ℝ)) (idx : CellIndex N)
    (x : UnitCube q) (y : Set.Icc a c) :
    ratInvPerturbOnIcc α idx x y = α idx x * (1 / (1 + (y : ℝ))) := by rfl

/-- Horizontal-Lipschitz and vertical-Rakotch bound for `ratIdPerturbOnIcc` when `0 ≤ a`. -/
theorem abs_ratIdPerturbOnIcc_sub_le (ha : 0 ≤ a)
    {α : CellIndex N → C(UnitCube q, ℝ)} {L : Fin q → ℝ}
    (hα_le : ∀ idx x, |α idx x| ≤ 1)
    (hα_lip : ∀ idx (x y : UnitCube q),
      |α idx x - α idx y| ≤ ∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : Set.Icc a c) :
    |ratIdPerturbOnIcc α idx x z₁ - ratIdPerturbOnIcc α idx y z₂| ≤
      (∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|) + ratComparison |(z₁ : ℝ) - (z₂ : ℝ)| := by
  have hz₁ : 0 ≤ (z₁ : ℝ) := ha.trans z₁.2.1
  have hz₂ : 0 ≤ (z₂ : ℝ) := ha.trans z₂.2.1
  simpa [ratIdPerturbOnIcc, ratIdPerturb_of_nonneg _ _ _ hz₁,
    ratIdPerturb_of_nonneg _ _ _ hz₂] using abs_ratIdPerturb_sub_le hα_le hα_lip idx x y z₁ z₂

/-- Horizontal-Lipschitz and vertical-Rakotch bound for `ratInvPerturbOnIcc` when `0 ≤ a`. -/
theorem abs_ratInvPerturbOnIcc_sub_le (ha : 0 ≤ a)
    {α : CellIndex N → C(UnitCube q, ℝ)} {L : Fin q → ℝ}
    (hα_le : ∀ idx x, |α idx x| ≤ 1)
    (hα_lip : ∀ idx (x y : UnitCube q),
      |α idx x - α idx y| ≤ ∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|)
    (idx : CellIndex N) (x y : UnitCube q) (z₁ z₂ : Set.Icc a c) :
    |ratInvPerturbOnIcc α idx x z₁ - ratInvPerturbOnIcc α idx y z₂| ≤
      (∑ k : Fin q, L k * |(x k : ℝ) - (y k : ℝ)|) + ratComparison |(z₁ : ℝ) - (z₂ : ℝ)| := by
  have hz₁ : 0 ≤ (z₁ : ℝ) := ha.trans z₁.2.1
  have hz₂ : 0 ≤ (z₂ : ℝ) := ha.trans z₂.2.1
  simpa [ratInvPerturbOnIcc, ratInvPerturb_of_nonneg _ _ _ hz₁,
    ratInvPerturb_of_nonneg _ _ _ hz₂] using abs_ratInvPerturb_sub_le hα_le hα_lip idx x y z₁ z₂

private noncomputable def dyadicNode1DIcc : Fin 3 → unitInterval
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ⟨1 / 2, by norm_num⟩
  | ⟨2, _⟩ => 1

private lemma isGridPartition_dyadicIcc (q : ℕ) :
    IsGridPartition (fun _ : Fin q ↦ 2) (fun _ ↦ dyadicNode1DIcc) := by
  rw [isGridPartition_iff]
  refine ⟨fun _ ↦ by decide, fun _ ↦ rfl, fun _ ↦ rfl, fun _ a b hab ↦ ?_⟩
  rw [← Subtype.coe_lt_coe]
  fin_cases a <;> fin_cases b <;> simp_all [dyadicNode1DIcc]; norm_num

/-- **Joint Bivariate ($q = 2$) Non-Vacuity Witness on $I^2 \times [0, 4]$**: on $I^2$ with the
$2 \times 2$ dyadic grid, $f(x_1, x_2) = 1 + x_1 + x_2$, $b(x_1, x_2) = 1 + x_1 + x_2 +
x_1(1 - x_1)x_2(1 - x_2) \ne f$ agreeing with $f$ on $\partial I^2$, and the literal rational
perturbation $r_{\mathrm{idx}}(x, y) = \frac{y}{1 + y}$ on $I^2 \times [0, 4]$, both the Matkowski
and Rakotch $\alpha$-fractal theorems on $I^2 \times K$ hold jointly. -/
theorem exists_bivariate_nonlinear_alphaRakotch_onIcc_witness :
    ∃ (xNode : ∀ _ : Fin 2, Fin 3 → unitInterval) (f b : C(UnitCube 2, ℝ))
      (hb_range : Set.range b ⊆ Set.Icc (0 : ℝ) 4)
      (hK : ∀ idx x (y : Set.Icc (0 : ℝ) 4),
        alphaVerticalMapOnIcc (affineSubMap xNode) f b hb_range
          (ratIdPerturbOnIcc (fun _ ↦ ContinuousMap.const _ 1)) idx x y ∈ Set.Icc (0 : ℝ) 4)
      (fStar : C(UnitCube 2, Set.Icc (0 : ℝ) 4)) (θ : ℝ) (_ : Fact (0 < θ)),
      IsGridPartition (fun _ : Fin 2 ↦ 2) xNode ∧
      b ≠ f ∧ AgreesOnCubeBoundary b f ∧ θ < 1 ∧
      (∀ m : NodeIndex (fun _ : Fin 2 ↦ 2),
        (fStar (gridPoint xNode m) : ℝ) = f (gridPoint xNode m)) ∧
      (∀ idx x, (fStar (cellMap (affineSubMap xNode) idx x) : ℝ) =
        f (cellMap (affineSubMap xNode) idx x) +
          (fStar x : ℝ) / (1 + (fStar x : ℝ)) - b x / (1 + b x)) ∧
      ∀ idx, IsRakotchContraction
        (alphaWeightedIFSMapOnIcc θ (affineSubMap xNode) f b hb_range
          (ratIdPerturbOnIcc (fun _ ↦ ContinuousMap.const _ 1)) hK idx) := by
  let xNode : ∀ _ : Fin 2, Fin 3 → unitInterval := fun _ ↦ dyadicNode1DIcc
  have hG : IsGridPartition (fun _ : Fin 2 ↦ 2) xNode := isGridPartition_dyadicIcc 2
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
  let r : CellIndex (fun _ : Fin 2 ↦ 2) → UnitCube 2 → Set.Icc (0 : ℝ) 4 → ℝ :=
    ratIdPerturbOnIcc (fun _ ↦ ContinuousMap.const _ 1)
  have hbf_ne : b ≠ f := fun heq ↦ by
    have hval := DFunLike.congr_fun heq (fun _ ↦ ⟨1 / 2, by norm_num⟩); norm_num [f, b] at hval
  have hbf : AgreesOnCubeBoundary b f := agreesOnCubeBoundary_iff.mpr fun x hx ↦ by
    obtain ⟨k, hk | hk⟩ := mem_cubeBoundary_iff.mp hx <;>
      (rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
        (simp only [f, b, ContinuousMap.coe_mk]; rw [hk]; ring))
  have hf_range : Set.range f ⊆ Set.Icc (0 : ℝ) 4 := by
    rintro _ ⟨x, rfl⟩; simp only [f, ContinuousMap.coe_mk, Set.mem_Icc]
    exact ⟨by linarith [(x 0).2.1, (x 1).2.1], by linarith [(x 0).2.2, (x 1).2.2]⟩
  have hb_range : Set.range b ⊆ Set.Icc (0 : ℝ) 4 := by
    rintro _ ⟨x, rfl⟩; simp only [b, ContinuousMap.coe_mk, Set.mem_Icc]
    have hq0 : 0 ≤ (x 0 : ℝ) * (1 - (x 0 : ℝ)) ∧ (x 0 : ℝ) * (1 - (x 0 : ℝ)) ≤ 1 :=
      ⟨mul_nonneg (x 0).2.1 (by linarith [(x 0).2.2]), by nlinarith [(x 0).2.1, (x 0).2.2]⟩
    have hq1 : 0 ≤ (x 1 : ℝ) * (1 - (x 1 : ℝ)) ∧ (x 1 : ℝ) * (1 - (x 1 : ℝ)) ≤ 1 :=
      ⟨mul_nonneg (x 1).2.1 (by linarith [(x 1).2.2]), by nlinarith [(x 1).2.1, (x 1).2.2]⟩
    exact ⟨by nlinarith [hq0.1, hq1.1, (x 0).2.1, (x 1).2.1],
      by nlinarith [hq0.2, hq1.2, (x 0).2.2, (x 1).2.2]⟩
  have hK : ∀ idx x (y : Set.Icc (0 : ℝ) 4),
      alphaVerticalMapOnIcc (affineSubMap xNode) f b hb_range r idx x y ∈ Set.Icc (0 : ℝ) 4 := by
    intro idx x y
    have hr_bd : ∀ z : Set.Icc (0 : ℝ) 4, 0 ≤ r idx x z ∧ r idx x z ≤ 1 := fun z ↦ by
      have hz := z.2.1
      simp only [r, ratIdPerturbOnIcc, ContinuousMap.const_apply, one_mul]
      exact ⟨div_nonneg hz (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have u0 := (cellMap (affineSubMap xNode) idx x 0).2
    have u1 := (cellMap (affineSubMap xNode) idx x 1).2
    simp only [alphaVerticalMapOnIcc, f, ContinuousMap.coe_mk, Set.mem_Icc]
    exact ⟨by linarith [u0.1, u1.1, (hr_bd y).1, (hr_bd ⟨b x, hb_range ⟨x, rfl⟩⟩).2],
      by linarith [u0.2, u1.2, (hr_bd y).2, (hr_bd ⟨b x, hb_range ⟨x, rfl⟩⟩).1]⟩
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
  have hr_mixed : ∀ idx (x y : UnitCube 2) (z₁ z₂ : Set.Icc (0 : ℝ) 4),
      |r idx x z₁ - r idx y z₂| ≤
        (∑ k : Fin 2, (0 : ℝ) * |(x k : ℝ) - (y k : ℝ)|) + ratComparison |(z₁ : ℝ) - (z₂ : ℝ)| :=
    abs_ratIdPerturbOnIcc_sub_le le_rfl (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by simp)
  obtain ⟨θ, hFact, _, fStar, G, hθ1, hRak, hfStar_eq, _, hfStar_grid, _, _, _⟩ :=
    alphaRakotch_attractor_eq_graph_onIcc (by decide : 0 < 2) hG hS (by norm_num : (0 : ℝ) < 4)
      hf_range hb_range hbf (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
      hf_lip hb_lip isRakotchControl_ratComparison hr_mixed hK
  refine ⟨xNode, f, b, hb_range, hK, fStar, θ, hFact, hG, hbf_ne, hbf, hθ1, hfStar_grid,
    fun idx x ↦ ?_, hRak⟩
  have hv := congrArg Subtype.val (hfStar_eq idx x)
  simpa [alphaVerticalMapOnIcc, r, ratIdPerturbOnIcc] using hv

end CompactStripWitness

end Papers.arxiv_2608_17991
