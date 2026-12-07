module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Michele Martino, Marcus
   Yim, Bamdad Hosseini, Amirhossein Taghvaei, "Conditional Sampling via Wasserstein
   Autoencoders and Triangular Transport", arXiv:2604.02644 (v2),
   https://arxiv.org/abs/2604.02644. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# Conditional Wasserstein Autoencoders: Core Definitions

Definitions and evaluation lemmas for conditional sampling via Wasserstein autoencoders and
block-triangular measure transport, following Section 2 (`sec:problem_formulation`),
Section 3 (`sec:CWAE`), and Section 4.1 (`sec:numerical_alg`) of Al-Jarrah, Martino, Yim,
Hosseini, and Taghvaei (`arXiv:2604.02644v2`).

## Main declarations

* `Papers.arxiv_2604_02644.blockTriangularMap` and `IsBlockTriangular`: block-triangular
  generative maps `G (z, u) = (G_Y z, G_X (G_Y z, u))`.
* `Papers.arxiv_2604_02644.HasLowDimRepresentation`: Assumption 1.
* `Papers.arxiv_2604_02644.IsLeftInverseOnSupport` and `HasInvertibleLowDimRep`: Assumption 2.
* `Papers.arxiv_2604_02644.nonCompositionalGenerator` and `nonCompositionalConditionalSampler`:
  non-compositional generator and conditional sampler.
* `Papers.arxiv_2604_02644.waeObjective`: regularized Wasserstein autoencoder objective.
* `separableJointCost` and `conditionalOTCost`: separable joint cost and conditional optimal
  transport cost.
* `Papers.arxiv_2604_02644.latentConditionalOTCost`, `evaluatedConditionalOTCost`, and
  `conditionalRepError`: latent conditional OT cost $\mathcal{R}_Z$, evaluated conditional OT
  cost $\mathcal{R}_Y$, and conditional representation error $\mathcal{E}$.
* `Papers.arxiv_2604_02644.waeConditionalObjective`, `marginalWaeObjective`,
  `blockTriangularEncoder`, `aggregatedLatentPosterior`, `cwaeStageTwoObjective`, and
  `compositionalReparam`: WAE-C objective, marginal WAE objective, constrained block-triangular
  encoder, stage-two CWAE objective,
  and compositional reparametrization.

## Source correspondence

* `arXiv:2604.02644v2`, `main-CDC-format.tex`, Sections 2–4.1 (`L233-1286`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2604_02644

section BlockTriangular

variable {Z U Y X : Type*}

/-- The block-triangular generative map `G (z, u) = (G_Y z, G_X (G_Y z, u))` formed from
component maps `G_Y : Z → Y` and `G_X : Y × U → X`. -/
@[expose] def blockTriangularMap (G_Y : Z → Y) (G_X : Y × U → X) (zu : Z × U) : Y × X :=
  (G_Y zu.1, G_X (G_Y zu.1, zu.2))

/-- Definitional unfolding of `blockTriangularMap`. -/
lemma blockTriangularMap_def (G_Y : Z → Y) (G_X : Y × U → X) (zu : Z × U) :
    blockTriangularMap G_Y G_X zu = (G_Y zu.1, G_X (G_Y zu.1, zu.2)) :=
  rfl

/-- Evaluation of `blockTriangularMap` on a pair `(z, u)`. -/
@[simp]
lemma blockTriangularMap_apply (G_Y : Z → Y) (G_X : Y × U → X) (z : Z) (u : U) :
    blockTriangularMap G_Y G_X (z, u) = (G_Y z, G_X (G_Y z, u)) :=
  rfl

/-- First coordinate of `blockTriangularMap`. -/
@[simp]
lemma fst_blockTriangularMap (G_Y : Z → Y) (G_X : Y × U → X) (zu : Z × U) :
    (blockTriangularMap G_Y G_X zu).1 = G_Y zu.1 :=
  rfl

/-- Second coordinate of `blockTriangularMap`. -/
@[simp]
lemma snd_blockTriangularMap (G_Y : Z → Y) (G_X : Y × U → X) (zu : Z × U) :
    (blockTriangularMap G_Y G_X zu).2 = G_X (G_Y zu.1, zu.2) :=
  rfl

/-- Measurability of `blockTriangularMap` when both components `G_Y` and `G_X` are measurable. -/
lemma measurable_blockTriangularMap [MeasurableSpace Z] [MeasurableSpace U]
    [MeasurableSpace Y] [MeasurableSpace X] {G_Y : Z → Y} {G_X : Y × U → X}
    (hGY : Measurable G_Y) (hGX : Measurable G_X) :
    Measurable (blockTriangularMap G_Y G_X) :=
  (hGY.comp measurable_fst).prodMk (hGX.comp ((hGY.comp measurable_fst).prodMk measurable_snd))

/-- A map `G : Z × U → Y × X` is block-triangular if there exist `G_Y : Z → Y` and
`G_X : Y × U → X` such that `G (z, u) = (G_Y z, G_X (G_Y z, u))` for all `z, u`. -/
@[expose] def IsBlockTriangular (G : Z × U → Y × X) : Prop :=
  ∃ (G_Y : Z → Y) (G_X : Y × U → X), ∀ z u, G (z, u) = (G_Y z, G_X (G_Y z, u))

/-- Every `blockTriangularMap` is block-triangular. -/
@[simp]
lemma isBlockTriangular_blockTriangularMap (G_Y : Z → Y) (G_X : Y × U → X) :
    IsBlockTriangular (blockTriangularMap G_Y G_X) :=
  ⟨G_Y, G_X, fun _ _ ↦ rfl⟩

/-- The non-compositional generator `G (z, u) = (G_Y z, G_bar_X (z, u))` operating directly on
the latent space `Z × U`. -/
@[expose] def nonCompositionalGenerator (G_Y : Z → Y) (G_bar_X : Z × U → X) (zu : Z × U) : Y × X :=
  (G_Y zu.1, G_bar_X zu)

/-- Evaluation of `nonCompositionalGenerator` on `(z, u)`. -/
@[simp]
lemma nonCompositionalGenerator_apply (G_Y : Z → Y) (G_bar_X : Z × U → X) (z : Z) (u : U) :
    nonCompositionalGenerator G_Y G_bar_X (z, u) = (G_Y z, G_bar_X (z, u)) :=
  rfl

/-- Compositional reparametrization `G_bar_X (z, u) = G_X (G_Y_star z, u)` connecting the
non-compositional and compositional conditional generators. -/
@[expose] def compositionalReparam (G_X : Y × U → X) (G_Y_star : Z → Y) (zu : Z × U) : X :=
  G_X (G_Y_star zu.1, zu.2)

/-- Evaluation of `compositionalReparam` on `(z, u)`. -/
@[simp]
lemma compositionalReparam_apply (G_X : Y × U → X) (G_Y_star : Z → Y) (z : Z) (u : U) :
    compositionalReparam G_X G_Y_star (z, u) = G_X (G_Y_star z, u) :=
  rfl

/-- Under compositional reparametrization, `nonCompositionalGenerator` coincides with
`blockTriangularMap`. -/
lemma nonCompositionalGenerator_compositionalReparam (G_Y_star : Z → Y) (G_X : Y × U → X) :
    nonCompositionalGenerator G_Y_star (compositionalReparam G_X G_Y_star) =
      blockTriangularMap G_Y_star G_X :=
  rfl

end BlockTriangular

section Assumptions

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- **Assumption 1 (Low-Dimensional Representation).** The joint distribution `P_YX` on `Y × X`
equals the pushforward of the independent latent product measure `P_Z.prod P_U` under the
measurable block-triangular map `blockTriangularMap G_Y_dag G_X_dag`. -/
@[expose] def HasLowDimRepresentation (P_YX : Measure (Y × X)) (P_Z : Measure Z) (P_U : Measure U)
    (G_Y_dag : Z → Y) (G_X_dag : Y × U → X) : Prop :=
  Measurable G_Y_dag ∧ Measurable G_X_dag ∧
    P_YX = (P_Z.prod P_U).map (blockTriangularMap G_Y_dag G_X_dag)

/-- **Assumption 2 (Left-Invertibility on Support).** There exists a measurable support set
`S_Y ⊆ Y` of full `P_Y`-measure (`P_Y S_Y = 1`) on which `Phi_Y` is a two-sided inverse to `G_Y`:
`Phi_Y (G_Y z) = z` whenever `G_Y z ∈ S_Y`, and `G_Y (Phi_Y y) = y` for all `y ∈ S_Y`. -/
@[expose] def IsLeftInverseOnSupport (P_Y : Measure Y) (G_Y : Z → Y) (Phi_Y : Y → Z) : Prop :=
  ∃ S_Y : Set Y, MeasurableSet S_Y ∧ P_Y S_Y = 1 ∧
    (∀ z : Z, G_Y z ∈ S_Y → Phi_Y (G_Y z) = z) ∧
    (∀ y ∈ S_Y, G_Y (Phi_Y y) = y)

/-- Combined standing assumptions of Problem 2: `G_Y_dag, G_X_dag` give a low-dimensional
block-triangular representation of `P_YX` and `Phi_Y_dag` is a measurable inverse of `G_Y_dag`
on a full-measure support of `P_YX.fst`. -/
@[expose] def HasInvertibleLowDimRep (P_YX : Measure (Y × X)) (P_Z : Measure Z) (P_U : Measure U)
    (G_Y_dag : Z → Y) (G_X_dag : Y × U → X) (Phi_Y_dag : Y → Z) : Prop :=
  HasLowDimRepresentation P_YX P_Z P_U G_Y_dag G_X_dag ∧
    Measurable Phi_Y_dag ∧ IsLeftInverseOnSupport P_YX.fst G_Y_dag Phi_Y_dag

end Assumptions

section SamplersAndCosts

variable {Z U Y X : Type*}

/-- Compositional conditional sampler `G_X (y, ·) # P_U`. -/
noncomputable def compositionalConditionalSampler [MeasurableSpace U] [MeasurableSpace X]
    (G_X : Y × U → X) (P_U : Measure U) (y : Y) : Measure X :=
  P_U.map (fun u ↦ G_X (y, u))

/-- Definitional unfolding of `compositionalConditionalSampler`. -/
lemma compositionalConditionalSampler_def [MeasurableSpace U] [MeasurableSpace X]
    (G_X : Y × U → X) (P_U : Measure U) (y : Y) :
    compositionalConditionalSampler G_X P_U y = P_U.map (fun u ↦ G_X (y, u)) := by
  rfl

/-- Non-compositional conditional sampler `G_bar_X (Phi_Y y, ·) # P_U`. -/
noncomputable def nonCompositionalConditionalSampler [MeasurableSpace U] [MeasurableSpace X]
    (G_bar_X : Z × U → X) (Phi_Y : Y → Z) (P_U : Measure U) (y : Y) : Measure X :=
  P_U.map (fun u ↦ G_bar_X (Phi_Y y, u))

/-- Definitional unfolding of `nonCompositionalConditionalSampler`. -/
lemma nonCompositionalConditionalSampler_def [MeasurableSpace U] [MeasurableSpace X]
    (G_bar_X : Z × U → X) (Phi_Y : Y → Z) (P_U : Measure U) (y : Y) :
    nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y =
      P_U.map (fun u ↦ G_bar_X (Phi_Y y, u)) := by
  rfl

/-- Separable additive joint cost `c((y, x), (y', x')) = c_Y(y, y') + c_X(x, x')`. -/
@[expose] def separableJointCost (c_Y : Y × Y → ℝ≥0∞) (c_X : X × X → ℝ≥0∞)
    (p q : Y × X) : ℝ≥0∞ :=
  c_Y (p.1, q.1) + c_X (p.2, q.2)

/-- Evaluation of `separableJointCost`. -/
@[simp]
lemma separableJointCost_apply (c_Y : Y × Y → ℝ≥0∞) (c_X : X × X → ℝ≥0∞)
    (y y' : Y) (x x' : X) :
    separableJointCost c_Y c_X (y, x) (y', x') = c_Y (y, y') + c_X (x, x') :=
  rfl

end SamplersAndCosts

section Objectives

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- Regularized Wasserstein Autoencoder (WAE) objective:
`𝔼_{X ~ P_X, U ~ Q_{U|X}}[c(X, G(U))] + λ D_U(Q_U, P_U)`. -/
noncomputable def waeObjective (c : X × X → ℝ≥0∞) (P_X : Measure X) (P_U : Measure U)
    (G : U → X) (Q : Kernel X U) (D_U : Measure U → Measure U → ℝ≥0∞) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ p : X × U, c (p.1, G p.2) ∂(P_X ⊗ₘ Q)) + lam * D_U (Q ∘ₘ P_X) P_U

/-- Definitional unfolding of `waeObjective`. -/
lemma waeObjective_def (c : X × X → ℝ≥0∞) (P_X : Measure X) (P_U : Measure U)
    (G : U → X) (Q : Kernel X U) (D_U : Measure U → Measure U → ℝ≥0∞) (lam : ℝ≥0∞) :
    waeObjective c P_X P_U G Q D_U lam =
      (∫⁻ p : X × U, c (p.1, G p.2) ∂(P_X ⊗ₘ Q)) + lam * D_U (Q ∘ₘ P_X) P_U := by
  rfl

/-- Conditional optimal transport cost `∫_Y W_{c_X}(P_{X|Y=y}, G_X(y, ·) # P_U) P_Y(dy)`. -/
noncomputable def conditionalOTCost [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (P_U : Measure U) (G_X : Y × U → X) : ℝ≥0∞ :=
  ∫⁻ y, TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX y)
    (compositionalConditionalSampler G_X P_U y) ∂P_YX.fst

/-- Definitional unfolding of `conditionalOTCost`. -/
lemma conditionalOTCost_def [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (P_U : Measure U) (G_X : Y × U → X) :
    conditionalOTCost c_X P_YX P_U G_X =
      ∫⁻ y, TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX y)
        (compositionalConditionalSampler G_X P_U y) ∂P_YX.fst := by
  rfl

/-- Joint distribution `P_{Z,X} = (Phi_Y × id) # P_{Y,X}` induced by an encoder `Phi_Y : Y → Z`. -/
noncomputable def encodedJointDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) : Measure (Z × X) :=
  P_YX.map (Prod.map Phi_Y id)

/-- Definitional unfolding of `encodedJointDist`. -/
lemma encodedJointDist_def (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) :
    encodedJointDist Phi_Y P_YX = P_YX.map (Prod.map Phi_Y id) := by
  rfl

/-- `encodedJointDist` preserves finiteness of the joint measure. -/
instance instIsFiniteMeasureEncodedJointDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] : IsFiniteMeasure (encodedJointDist Phi_Y P_YX) := by
  dsimp [encodedJointDist]
  infer_instance

/-- Latent marginal distribution `P_Z = Phi_Y # P_Y` induced by an encoder `Phi_Y : Y → Z`. -/
noncomputable def encodedLatentDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) : Measure Z :=
  P_YX.fst.map Phi_Y

/-- Definitional unfolding of `encodedLatentDist`. -/
lemma encodedLatentDist_def (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) :
    encodedLatentDist Phi_Y P_YX = P_YX.fst.map Phi_Y := by
  rfl

/-- `encodedLatentDist` preserves finiteness of the joint measure. -/
instance instIsFiniteMeasureEncodedLatentDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] : IsFiniteMeasure (encodedLatentDist Phi_Y P_YX) := by
  dsimp [encodedLatentDist]
  infer_instance

/-- The first marginal of `encodedJointDist Phi_Y P_YX` equals `encodedLatentDist Phi_Y P_YX`
whenever `Phi_Y` is measurable. -/
lemma fst_encodedJointDist {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y) (P_YX : Measure (Y × X)) :
    (encodedJointDist Phi_Y P_YX).fst = encodedLatentDist Phi_Y P_YX := by
  rw [encodedJointDist, encodedLatentDist, Measure.fst, Measure.fst,
    Measure.map_map measurable_fst (hPhi.prodMap measurable_id),
    Measure.map_map hPhi measurable_fst]
  rfl

/-- Latent conditional optimal transport cost
`R_Z(G_bar_X; Phi_Y) := ∫_Z W_{c_X}(P_{X|Z=z}, G_bar_X(z, ·) # P_U) P_Z(dz)`. -/
noncomputable def latentConditionalOTCost [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (P_U : Measure U) (G_bar_X : Z × U → X) (Phi_Y : Y → Z) : ℝ≥0∞ :=
  ∫⁻ z, TauCeti.transportCost c_X
    (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z)
    (P_U.map (fun u ↦ G_bar_X (z, u))) ∂(encodedLatentDist Phi_Y P_YX)

/-- Definitional unfolding of `latentConditionalOTCost`. -/
lemma latentConditionalOTCost_def [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (P_U : Measure U) (G_bar_X : Z × U → X) (Phi_Y : Y → Z) :
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y =
      ∫⁻ z, TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z)
        (P_U.map (fun u ↦ G_bar_X (z, u))) ∂(encodedLatentDist Phi_Y P_YX) := by
  rfl

omit [MeasurableSpace Z] in
/-- Evaluated conditional optimal transport cost
`R_Y(G_bar_X; Phi_Y) := ∫_Y W_{c_X}(P_{X|Y=y}, G_bar_X(Phi_Y(y), ·) # P_U) P_Y(dy)`. -/
noncomputable def evaluatedConditionalOTCost [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (P_U : Measure U) (G_bar_X : Z × U → X) (Phi_Y : Y → Z) : ℝ≥0∞ :=
  ∫⁻ y, TauCeti.transportCost c_X
    (condDistrib Prod.snd Prod.fst P_YX y)
    (nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y) ∂P_YX.fst

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `evaluatedConditionalOTCost`. -/
lemma evaluatedConditionalOTCost_def [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (P_U : Measure U) (G_bar_X : Z × U → X) (Phi_Y : Y → Z) :
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y =
      ∫⁻ y, TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst P_YX y)
        (nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y) ∂P_YX.fst := by
  rfl

/-- Conditional representation error
`E(Phi_Y) := ∫_Y W_{c_X}(P_{X|Y=y}, P_{X|Z=Phi_Y(y)}) P_Y(dy)`. -/
noncomputable def conditionalRepError [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (Phi_Y : Y → Z) : ℝ≥0∞ :=
  ∫⁻ y, TauCeti.transportCost c_X
    (condDistrib Prod.snd Prod.fst P_YX y)
    (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)) ∂P_YX.fst

/-- Definitional unfolding of `conditionalRepError`. -/
lemma conditionalRepError_def [StandardBorelSpace X] [Nonempty X]
    (c_X : X × X → ℝ≥0∞) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] (Phi_Y : Y → Z) :
    conditionalRepError c_X P_YX Phi_Y =
      ∫⁻ y, TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst P_YX y)
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)) ∂P_YX.fst := by
  rfl

/-- Regularized WAE-C objective on the joint space. -/
noncomputable def waeConditionalObjective (c : (Y × X) × (Y × X) → ℝ≥0∞)
    (P_YX : Measure (Y × X)) (P_Z : Measure Z) (P_U : Measure U)
    (G_Y : Z → Y) (G_X : Y × U → X) (Q : Kernel (Y × X) (Z × U))
    (D_ZU : Measure (Z × U) → Measure (Z × U) → ℝ≥0∞) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ p : (Y × X) × (Z × U), c (p.1, blockTriangularMap G_Y G_X p.2) ∂(P_YX ⊗ₘ Q)) +
    lam * D_ZU (Q ∘ₘ P_YX) (P_Z.prod P_U)

/-- Definitional unfolding of `waeConditionalObjective`. -/
lemma waeConditionalObjective_def (c : (Y × X) × (Y × X) → ℝ≥0∞)
    (P_YX : Measure (Y × X)) (P_Z : Measure Z) (P_U : Measure U)
    (G_Y : Z → Y) (G_X : Y × U → X) (Q : Kernel (Y × X) (Z × U))
    (D_ZU : Measure (Z × U) → Measure (Z × U) → ℝ≥0∞) (lam : ℝ≥0∞) :
    waeConditionalObjective c P_YX P_Z P_U G_Y G_X Q D_ZU lam =
      (∫⁻ p : (Y × X) × (Z × U), c (p.1, blockTriangularMap G_Y G_X p.2) ∂(P_YX ⊗ₘ Q)) +
        lam * D_ZU (Q ∘ₘ P_YX) (P_Z.prod P_U) := by
  rfl

/-- Stage-one marginal WAE objective on `P_Y`. -/
noncomputable def marginalWaeObjective (c_Y : Y × Y → ℝ≥0∞) (P_Y : Measure Y) (P_Z : Measure Z)
    (G_Y : Z → Y) (Phi_Y : Y → Z) (D_Z : Measure Z → Measure Z → ℝ≥0∞) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, c_Y (y, G_Y (Phi_Y y)) ∂P_Y) + lam * D_Z P_Z (P_Y.map Phi_Y)

/-- Definitional unfolding of `marginalWaeObjective`. -/
lemma marginalWaeObjective_def (c_Y : Y × Y → ℝ≥0∞) (P_Y : Measure Y) (P_Z : Measure Z)
    (G_Y : Z → Y) (Phi_Y : Y → Z) (D_Z : Measure Z → Measure Z → ℝ≥0∞) (lam : ℝ≥0∞) :
    marginalWaeObjective c_Y P_Y P_Z G_Y Phi_Y D_Z lam =
      (∫⁻ y, c_Y (y, G_Y (Phi_Y y)) ∂P_Y) + lam * D_Z P_Z (P_Y.map Phi_Y) := by
  rfl

/-- Block-triangular encoder `Q_{Z', U | Z, X} := δ_Z ⊗ Q_{U | Z, X}`. -/
noncomputable def blockTriangularEncoder (Q : Kernel (Z × X) U) : Kernel (Z × X) (Z × U) :=
  (Kernel.deterministic Prod.fst measurable_fst) ×ₖ Q

/-- Definitional unfolding of `blockTriangularEncoder`. -/
lemma blockTriangularEncoder_def (Q : Kernel (Z × X) U) :
    blockTriangularEncoder Q = (Kernel.deterministic Prod.fst measurable_fst) ×ₖ Q := by
  rfl

/-- Evaluation of `blockTriangularEncoder` at `(z, x)`. -/
@[simp]
lemma blockTriangularEncoder_apply (Q : Kernel (Z × X) U) [IsMarkovKernel Q] (z : Z) (x : X) :
    blockTriangularEncoder Q (z, x) = (Measure.dirac z).prod (Q (z, x)) := by
  simp [blockTriangularEncoder, Kernel.prod_apply, Kernel.deterministic_apply]

/-- Aggregated latent posterior `Q_{Z,U}` induced by `blockTriangularEncoder Q` and `P_ZX`. -/
noncomputable def aggregatedLatentPosterior (P_ZX : Measure (Z × X))
    (Q : Kernel (Z × X) U) : Measure (Z × U) :=
  blockTriangularEncoder Q ∘ₘ P_ZX

/-- Definitional unfolding of `aggregatedLatentPosterior`. -/
lemma aggregatedLatentPosterior_def (P_ZX : Measure (Z × X)) (Q : Kernel (Z × X) U) :
    aggregatedLatentPosterior P_ZX Q = blockTriangularEncoder Q ∘ₘ P_ZX := by
  rfl

/-- Stage-two CWAE objective. -/
noncomputable def cwaeStageTwoObjective (c_X : X × X → ℝ≥0∞) (P_ZX : Measure (Z × X))
    (P_Z : Measure Z) (P_U : Measure U) (G_bar_X : Z × U → X) (Q : Kernel (Z × X) U)
    (D_ZU : Measure (Z × U) → Measure (Z × U) → ℝ≥0∞) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q)) +
    lam * D_ZU (aggregatedLatentPosterior P_ZX Q) (P_Z.prod P_U)

/-- Definitional unfolding of `cwaeStageTwoObjective`. -/
lemma cwaeStageTwoObjective_def (c_X : X × X → ℝ≥0∞) (P_ZX : Measure (Z × X))
    (P_Z : Measure Z) (P_U : Measure U) (G_bar_X : Z × U → X) (Q : Kernel (Z × X) U)
    (D_ZU : Measure (Z × U) → Measure (Z × U) → ℝ≥0∞) (lam : ℝ≥0∞) :
    cwaeStageTwoObjective c_X P_ZX P_Z P_U G_bar_X Q D_ZU lam =
      (∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q)) +
        lam * D_ZU (aggregatedLatentPosterior P_ZX Q) (P_Z.prod P_U) := by
  rfl

/-- Conditional sampler for architectural variants CWAE1 and CWAE3
(`G_bar_X_star (Phi_Y_star y, ·) # P_U`, Section 4.1). -/
noncomputable def cwae13ConditionalSampler (G_bar_X_star : Z × U → X) (Phi_Y_star : Y → Z)
    (P_U : Measure U) (y : Y) : Measure X :=
  nonCompositionalConditionalSampler G_bar_X_star Phi_Y_star P_U y

omit [MeasurableSpace Z] [MeasurableSpace Y] in
/-- Definitional unfolding of `cwae13ConditionalSampler`. -/
lemma cwae13ConditionalSampler_def (G_bar_X_star : Z × U → X) (Phi_Y_star : Y → Z)
    (P_U : Measure U) (y : Y) :
    cwae13ConditionalSampler G_bar_X_star Phi_Y_star P_U y =
      nonCompositionalConditionalSampler G_bar_X_star Phi_Y_star P_U y := by
  rfl

/-- Conditional sampler for architectural variant CWAE2
(`G_X_star (y, ·) # P_U`, Section 4.1). -/
noncomputable def cwae2ConditionalSampler (G_X_star : Y × U → X) (P_U : Measure U)
    (y : Y) : Measure X :=
  compositionalConditionalSampler G_X_star P_U y

omit [MeasurableSpace Y] in
/-- Definitional unfolding of `cwae2ConditionalSampler`. -/
lemma cwae2ConditionalSampler_def (G_X_star : Y × U → X) (P_U : Measure U)
    (y : Y) :
    cwae2ConditionalSampler G_X_star P_U y =
      compositionalConditionalSampler G_X_star P_U y := by
  rfl

end Objectives

end Papers.arxiv_2604_02644
