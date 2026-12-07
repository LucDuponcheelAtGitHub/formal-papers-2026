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

public import Papers.arxiv_2604_02644.Defs

import PaperLib.MeasureTheory.OptimalTransport.FiberedTransport

/-!
# Block-Triangular Disintegration, WAE Representation, and Joint vs. Conditional OT Bounds

Formalizes the foundational measure-transport properties in Sections 2 and 3.1–3.3 of Al-Jarrah,
Martino, Yim, Hosseini, and Taghvaei (`arXiv:2604.02644v2`):

* `Papers.arxiv_2604_02644.fst_blockTriangular_pushforward` and
  `condDistrib_blockTriangular_pushforward_ae`: pushforward marginal and conditional
  disintegration of block-triangular maps.
* `Papers.arxiv_2604_02644.nonCompositionalConditionalSampler_ae_eq_condDistrib`: exact
  conditional recovery for the non-compositional generator under Assumptions 1 and 2.
* `Papers.arxiv_2604_02644.transportCost_pushforward_eq_iInf_wae` and
  `transportCost_pushforward_le_waeObjective`: WAE pushforward optimal transport representation
  and regularized objective lower bound.
* `Papers.arxiv_2604_02644.jointOTCost_le_conditionalOTCost`: separable joint optimal transport
  cost bounded above by the conditional optimal transport cost.
* `Papers.arxiv_2604_02644.encodedLatentDist_eq_of_hasInvertibleLowDimRep` and
  `marginal_wae_optimal_ae_left_inv`: marginal WAE pushforward constraint satisfaction and
  almost-everywhere left-invertibility at optimality.

## Source correspondence

* `arXiv:2604.02644v2`, `main-CDC-format.tex`, Sections 2–3 (`L245-509`, `L620-671`, `L843-853`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2604_02644

section BlockTriangularDisintegration

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- Markov kernel `y ↦ G_X (y, ·) # P_U` realizing `compositionalConditionalSampler`. -/
noncomputable def compositionalConditionalKernel (G_X : Y × U → X) (P_U : Measure U) :
    Kernel Y X :=
  ((Kernel.deterministic id measurable_id) ×ₖ Kernel.const Y P_U).map G_X

/-- `compositionalConditionalKernel` is a Markov kernel whenever `P_U` is a probability measure
and `G_X` is measurable. -/
lemma isMarkovKernel_compositionalConditionalKernel (G_X : Y × U → X) (P_U : Measure U)
    [IsProbabilityMeasure P_U] (hGX : Measurable G_X) :
    IsMarkovKernel (compositionalConditionalKernel G_X P_U) :=
  Kernel.IsMarkovKernel.map _ hGX

/-- Pointwise evaluation of `compositionalConditionalKernel` equals
`compositionalConditionalSampler`. -/
@[simp]
lemma compositionalConditionalKernel_apply (G_X : Y × U → X) (P_U : Measure U)
    [IsProbabilityMeasure P_U] (hGX : Measurable G_X) (y : Y) :
    compositionalConditionalKernel G_X P_U y =
      compositionalConditionalSampler G_X P_U y := by
  ext s hs
  have hmeas_sec : Measurable fun y' : Y ↦ P_U (Prod.mk y' ⁻¹' (G_X ⁻¹' s)) := by
    simpa [Kernel.const_apply] using
      (Kernel.const Y P_U).measurable_kernel_prodMk_left (hs.preimage hGX)
  rw [compositionalConditionalKernel, Kernel.map_apply _ hGX,
    Measure.map_apply hGX hs, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.prod_apply (hs.preimage hGX), lintegral_dirac' (id y) hmeas_sec,
    compositionalConditionalSampler_def]
  change P_U (Prod.mk y ⁻¹' (G_X ⁻¹' s)) = (P_U.map (G_X ∘ Prod.mk y)) s
  rw [Measure.map_apply (hGX.comp measurable_prodMk_left) hs]
  rfl

/-- First marginal identity in Eq. (3): pushing `P_Z × P_U` forward
through `blockTriangularMap G_Y G_X` yields `P_Z.map G_Y` on the first coordinate. -/
theorem fst_blockTriangular_pushforward {P_Z : Measure Z} {P_U : Measure U}
    [IsProbabilityMeasure P_U] {G_Y : Z → Y} {G_X : Y × U → X}
    (hGY : Measurable G_Y) (hGX : Measurable G_X) :
    ((P_Z.prod P_U).map (blockTriangularMap G_Y G_X)).fst = P_Z.map G_Y := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_blockTriangularMap hGY hGX)]
  have hcomp : (Prod.fst ∘ blockTriangularMap G_Y G_X) = G_Y ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map hGY measurable_fst, ← Measure.fst, Measure.fst_prod]

/-- Joint disintegration of the block-triangular pushforward `(P_Z × P_U).map (blockTriangularMap
G_Y G_X)` as `(P_Z.map G_Y) ⊗ₘ compositionalConditionalKernel G_X P_U`. -/
theorem blockTriangular_pushforward_eq_compProd {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U] {G_Y : Z → Y} {G_X : Y × U → X}
    (hGY : Measurable G_Y) (hGX : Measurable G_X) :
    (P_Z.prod P_U).map (blockTriangularMap G_Y G_X) =
      (P_Z.map G_Y) ⊗ₘ compositionalConditionalKernel G_X P_U := by
  ext s hs
  have := isMarkovKernel_compositionalConditionalKernel G_X P_U hGX
  rw [Measure.map_apply (measurable_blockTriangularMap hGY hGX) hs,
    Measure.compProd_apply hs,
    lintegral_map (f := fun y : Y ↦ compositionalConditionalKernel G_X P_U y (Prod.mk y ⁻¹' s))
      (Kernel.measurable_kernel_prodMk_left hs) hGY,
    Measure.prod_apply ((measurable_blockTriangularMap hGY hGX) hs)]
  refine lintegral_congr fun z ↦ ?_
  rw [compositionalConditionalKernel_apply G_X P_U hGX, compositionalConditionalSampler_def]
  change P_U (Prod.mk z ⁻¹' (blockTriangularMap G_Y G_X ⁻¹' s)) =
    (P_U.map (G_X ∘ Prod.mk (G_Y z))) (Prod.mk (G_Y z) ⁻¹' s)
  rw [Measure.map_apply (hGX.comp measurable_prodMk_left) (hs.preimage measurable_prodMk_left)]
  rfl

/-- **Block-triangular conditional disintegration.**
If `P_YX = (P_Z × P_U).map (blockTriangularMap G_Y G_X)`, then for `P_YX.fst`-almost every `y`,
the conditional distribution `P_{X | Y = y}` equals `G_X (y, ·) # P_U`. -/
theorem condDistrib_blockTriangular_pushforward_ae [StandardBorelSpace X] [Nonempty X]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z] {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y : Z → Y} {G_X : Y × U → X} (hGY : Measurable G_Y) (hGX : Measurable G_X) :
    ∀ᵐ y ∂(((P_Z.prod P_U).map (blockTriangularMap G_Y G_X)).fst),
      condDistrib Prod.snd Prod.fst ((P_Z.prod P_U).map (blockTriangularMap G_Y G_X)) y =
        compositionalConditionalSampler G_X P_U y := by
  set P_YX : Measure (Y × X) := (P_Z.prod P_U).map (blockTriangularMap G_Y G_X)
  have := isMarkovKernel_compositionalConditionalKernel G_X P_U hGX
  have hcomp : P_YX.map (fun p : Y × X ↦ (p.1, p.2)) =
      P_YX.fst ⊗ₘ compositionalConditionalKernel G_X P_U := by
    have hid : (fun p : Y × X ↦ (p.1, p.2)) = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id, fst_blockTriangular_pushforward hGY hGX]
    exact blockTriangular_pushforward_eq_compProd hGY hGX
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_fst measurable_snd hcomp
  rw [Measure.fst]
  refine hae.mono fun y hy ↦ ?_
  rw [hy, compositionalConditionalKernel_apply G_X P_U hGX]

/-- **Non-compositional conditional recovery.**
Under Assumptions 1 and 2 (`HasInvertibleLowDimRep`), defining
`G_bar_X_dag (z, u) := G_X_dag (G_Y_dag z, u)` recovers `P_{X | Y = y}` almost everywhere via
`G_bar_X_dag (Phi_Y_dag y, ·) # P_U`. -/
theorem nonCompositionalConditionalSampler_ae_eq_condDistrib [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y_dag : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y_dag) :
    ∀ᵐ y ∂P_YX.fst,
      nonCompositionalConditionalSampler
          (fun zu : Z × U ↦ G_X_dag (G_Y_dag zu.1, zu.2)) Phi_Y_dag P_U y =
        condDistrib Prod.snd Prod.fst P_YX y := by
  obtain ⟨⟨hGY, hGX, hP⟩, _, S_Y, hSY_meas, hSY_prob, _, hright⟩ := hrep
  have hae_SY : ∀ᵐ y ∂P_YX.fst, y ∈ S_Y := by
    rw [ae_iff]
    change P_YX.fst S_Yᶜ = 0
    rw [prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hae_cond : ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst P_YX y = compositionalConditionalSampler G_X_dag P_U y := by
    subst hP
    exact condDistrib_blockTriangular_pushforward_ae hGY hGX
  filter_upwards [hae_SY, hae_cond] with y hyS hyc
  rw [hyc, nonCompositionalConditionalSampler_def, compositionalConditionalSampler_def]
  dsimp only
  rw [hright y hyS]

end BlockTriangularDisintegration

section WAERepresentation

variable {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]

/-- **WAE pushforward optimal transport representation.** For probability
measures `P_X` on a measurable space `X` and `P_U` on a nonempty standard Borel space `U` and a
measurable generator `G : U → X` into a standard Borel space `X`,
`W_c(P_X, G # P_U) = inf_{Q : Q ∘ₘ P_X = P_U} E_{X ~ P_X, U ~ Q}[c(X, G(U))]`. -/
theorem transportCost_pushforward_eq_iInf_wae
    [StandardBorelSpace X] [StandardBorelSpace U] [Nonempty U]
    {P_X : Measure X} [IsProbabilityMeasure P_X] {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G : U → X} (hG : Measurable G) {c : X × X → ℝ≥0∞} (hc : Measurable c) :
    TauCeti.transportCost c P_X (P_U.map G) =
      ⨅ (Q : Kernel X U) (_ : IsMarkovKernel Q) (_ : Q ∘ₘ P_X = P_U),
        ∫⁻ p : X × U, c (p.1, G p.2) ∂(P_X ⊗ₘ Q) :=
  MeasureTheory.transportCost_map_eq_iInf_kernel hG hc

/-- Any feasible Markov encoder `Q : Kernel X U` with `Q ∘ₘ P_X = P_U` bounds the pushforward
optimal transport cost `W_c(P_X, G # P_U)` from above by `waeObjective`. -/
theorem transportCost_pushforward_le_waeObjective {P_X : Measure X} [IsProbabilityMeasure P_X]
    {P_U : Measure U} {G : U → X} (hG : Measurable G)
    {c : X × X → ℝ≥0∞} (hc : Measurable c) (Q : Kernel X U) [IsMarkovKernel Q]
    (hQ : Q ∘ₘ P_X = P_U) (D_U : Measure U → Measure U → ℝ≥0∞) (lam : ℝ≥0∞) :
    TauCeti.transportCost c P_X (P_U.map G) ≤ waeObjective c P_X P_U G Q D_U lam := by
  have hcoup : TauCeti.IsCoupling ((P_X ⊗ₘ Q).map (Prod.map id G)) P_X (P_U.map G) := by
    have h0 : TauCeti.IsCoupling (P_X ⊗ₘ Q) P_X P_U :=
      ⟨Measure.fst_compProd P_X Q, by rw [Measure.snd_compProd, hQ]⟩
    exact h0.map_right hG
  rw [waeObjective_def]
  calc
    TauCeti.transportCost c P_X (P_U.map G)
        ≤ ∫⁻ p, c p ∂((P_X ⊗ₘ Q).map (Prod.map id G)) :=
      TauCeti.transportCost_le_lintegral hcoup c
    _ = ∫⁻ p : X × U, c (p.1, G p.2) ∂(P_X ⊗ₘ Q) :=
      lintegral_map hc (measurable_id.prodMap hG)
    _ ≤ (∫⁻ p : X × U, c (p.1, G p.2) ∂(P_X ⊗ₘ Q)) + lam * D_U (Q ∘ₘ P_X) P_U :=
      le_self_add

end WAERepresentation

section JointVsConditionalOT

variable {Y U X : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace U]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]

/-- **Joint versus conditional optimal transport inequality.** Under an additive separable cost
`c_Y(y, y') + c_X(x, x')` with
`c_Y(y, y) = 0`, the joint transport cost between `P_{Y,X}` and `(id × G_X) # (P_Y ⊗ P_U)` is
bounded above by `conditionalOTCost c_X P_YX P_U G_X`. -/
theorem jointOTCost_le_conditionalOTCost {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_U : Measure U} [IsProbabilityMeasure P_U] {G_X : Y × U → X} (hGX : Measurable G_X)
    {c_Y : Y × Y → ℝ≥0∞} (hcY_diag : ∀ y : Y, c_Y (y, y) = 0)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X) :
    TauCeti.transportCost (Function.uncurry (separableJointCost c_Y c_X)) P_YX
        ((P_YX.fst.prod P_U).map (blockTriangularMap id G_X)) ≤
      conditionalOTCost c_X P_YX P_U G_X := by
  classical
  have := isMarkovKernel_compositionalConditionalKernel G_X P_U hGX
  have hPYX_dis : P_YX = P_YX.fst ⊗ₘ condDistrib Prod.snd Prod.fst P_YX := by
    simpa [Measure.fst] using
      (compProd_map_condDistrib (μ := P_YX) measurable_fst.aemeasurable
        measurable_snd.aemeasurable).symm
  have hgen_dis : (P_YX.fst.prod P_U).map (blockTriangularMap id G_X) =
      P_YX.fst ⊗ₘ compositionalConditionalKernel G_X P_U := by
    have h0 := blockTriangular_pushforward_eq_compProd (P_Z := P_YX.fst) (P_U := P_U)
      measurable_id hGX
    simpa only [Measure.map_id] using h0
  have hcost_eq : TauCeti.transportCost (Function.uncurry (separableJointCost c_Y c_X)) P_YX
      ((P_YX.fst.prod P_U).map (blockTriangularMap id G_X)) =
      TauCeti.transportCost (Function.uncurry (separableJointCost c_Y c_X))
        (P_YX.fst ⊗ₘ condDistrib Prod.snd Prod.fst P_YX)
        (P_YX.fst ⊗ₘ compositionalConditionalKernel G_X P_U) := by
    congr 1
  rw [hcost_eq]
  calc
    TauCeti.transportCost (Function.uncurry (separableJointCost c_Y c_X))
        (P_YX.fst ⊗ₘ condDistrib Prod.snd Prod.fst P_YX)
        (P_YX.fst ⊗ₘ compositionalConditionalKernel G_X P_U)
        ≤ ∫⁻ y, TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX y)
            (compositionalConditionalKernel G_X P_U y) ∂P_YX.fst :=
      MeasureTheory.transportCost_add_compProd_le
        (condDistrib Prod.snd Prod.fst P_YX)
        (compositionalConditionalKernel G_X P_U) hcY_diag hcX
    _ = conditionalOTCost c_X P_YX P_U G_X := by
      rw [conditionalOTCost_def]
      refine lintegral_congr fun y ↦ ?_
      rw [compositionalConditionalKernel_apply G_X P_U hGX]

end JointVsConditionalOT

section MarginalWAEOptimality

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- Under Assumptions 1 and 2 (`HasInvertibleLowDimRep`), the encoder `Phi_Y_dag` pushes the
marginal `P_YX.fst` forward onto `P_Z`. -/
theorem encodedLatentDist_eq_of_hasInvertibleLowDimRep {P_YX : Measure (Y × X)}
    [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y_dag : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y_dag) :
    encodedLatentDist Phi_Y_dag P_YX = P_Z := by
  obtain ⟨⟨hGY, hGX, hP⟩, hPhi, S_Y, hSY_meas, hSY_prob, hleft, _⟩ := hrep
  have hPY_eq : P_YX.fst = P_Z.map G_Y_dag := by
    rw [hP]
    exact fst_blockTriangular_pushforward hGY hGX
  have hae_Z : ∀ᵐ z ∂P_Z, G_Y_dag z ∈ S_Y := by
    rw [ae_iff]
    have hmap : P_Z (G_Y_dag ⁻¹' S_Yᶜ) = (P_Z.map G_Y_dag) S_Yᶜ :=
      (Measure.map_apply hGY hSY_meas.compl).symm
    change P_Z (G_Y_dag ⁻¹' S_Yᶜ) = 0
    rw [hmap, ← hPY_eq, prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  rw [encodedLatentDist_def, hPY_eq, Measure.map_map hPhi hGY]
  calc
    P_Z.map (Phi_Y_dag ∘ G_Y_dag) = P_Z.map id :=
      Measure.map_congr (hae_Z.mono fun z hz ↦ hleft z hz)
    _ = P_Z := Measure.map_id

/-- **Marginal WAE optimality.** Under Assumptions 1 and 2, the ground-truth
pair `(G_Y_dag, Phi_Y_dag)` achieves zero marginal reconstruction cost whenever `c_Y` vanishes on
the diagonal. -/
theorem marginal_wae_groundTruth_cost_zero {P_YX : Measure (Y × X)}
    [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} {P_U : Measure U}
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y_dag : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y_dag)
    {c_Y : Y × Y → ℝ≥0∞} (hcY_diag : ∀ y : Y, c_Y (y, y) = 0) :
    ∫⁻ y, c_Y (y, G_Y_dag (Phi_Y_dag y)) ∂P_YX.fst = 0 := by
  obtain ⟨_, _, S_Y, hSY_meas, hSY_prob, _, hright⟩ := hrep
  have hae_SY : ∀ᵐ y ∂P_YX.fst, y ∈ S_Y := by
    rw [ae_iff]
    change P_YX.fst S_Yᶜ = 0
    rw [prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hae_zero : (fun y : Y ↦ c_Y (y, G_Y_dag (Phi_Y_dag y))) =ᵐ[P_YX.fst] 0 :=
    hae_SY.mono fun y hy ↦ by simp [hright y hy, hcY_diag y]
  rw [lintegral_congr_ae hae_zero]
  simp

/-- Almost-everywhere left-invertibility `G_Y_star (Phi_Y_star y) = y` for any marginal WAE
minimizer achieving zero reconstruction cost under a point-separating cost `c_Y`. -/
theorem marginal_wae_optimal_ae_left_inv {P_Y : Measure Y}
    {G_Y_star : Z → Y} {Phi_Y_star : Y → Z}
    (hGY : Measurable G_Y_star) (hPhi : Measurable Phi_Y_star)
    {c_Y : Y × Y → ℝ≥0∞} (hcY : Measurable c_Y)
    (hcY_sep : ∀ y y' : Y, c_Y (y, y') = 0 → y = y')
    (hzero : ∫⁻ y, c_Y (y, G_Y_star (Phi_Y_star y)) ∂P_Y = 0) :
    ∀ᵐ y ∂P_Y, G_Y_star (Phi_Y_star y) = y := by
  have hmeas : Measurable fun y : Y ↦ c_Y (y, G_Y_star (Phi_Y_star y)) :=
    hcY.comp (measurable_id.prodMk (hGY.comp hPhi))
  have hae := (lintegral_eq_zero_iff hmeas).mp hzero
  exact hae.mono fun y hy ↦ (hcY_sep y (G_Y_star (Phi_Y_star y)) hy).symm

end MarginalWAEOptimality

end Papers.arxiv_2604_02644
