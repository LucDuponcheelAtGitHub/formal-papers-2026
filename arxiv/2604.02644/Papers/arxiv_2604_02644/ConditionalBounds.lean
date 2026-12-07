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

import Mathlib.Probability.Kernel.CompProdEqIff
import PaperLib.MeasureTheory.OptimalTransport.FiberedTransport
import Papers.arxiv_2604_02644.TransportProperties

/-!
# Conditional Error Bounds (Proposition 1)

Formalizes Proposition 1, its supporting conditional-expectation tower identity, and sharpness
counterexamples from Section 3.1 of Al-Jarrah, Martino, Yim, Hosseini, and Taghvaei
(`arXiv:2604.02644v2`):

* `Papers.arxiv_2604_02644.condDistrib_encoded_eq_bind_ae`: tower disintegration
  `P_{X | Z = z} = ∫_Y P_{X | Y = y} P_{Y | Z = z}(dy)`.
* `Papers.arxiv_2604_02644.latentConditionalOTCost_le_evaluatedConditionalOTCost`: lower bound
  `R_Z(G_bar_X; Phi_Y) ≤ R_Y(G_bar_X; Phi_Y)`.
* `Papers.arxiv_2604_02644.evaluatedConditionalOTCost_le_latent_add_error`: upper bound
  `R_Y(G_bar_X; Phi_Y) ≤ R_Z(G_bar_X; Phi_Y) + E(Phi_Y)` under a subadditive cost `c_X`.
* `Papers.arxiv_2604_02644.conditionalRepError_eq_zero_of_hasInvertibleLowDimRep`: vanishing of
  the conditional representation error `E(Phi_Y) = 0` when `Phi_Y` solves Problem 2 and `c_X`
  vanishes on the diagonal.
* `Papers.arxiv_2604_02644.evaluatedConditionalOTCost_eq_latent_of_hasInvertibleLowDimRep`: exact
  equality `R_Y(G_bar_X; Phi_Y) = R_Z(G_bar_X; Phi_Y)` when `Phi_Y` solves Problem 2, holding for
  an arbitrary nonnegative cost `c_X`.
* `Papers.arxiv_2604_02644.evaluatedConditionalOTCost_upper_bound_counterexample` and
  `conditionalRepError_eq_zero_counterexample`: counterexamples showing necessity of subadditivity
  for the upper bound (using `c_X(x, x') = (x - x')^2`) and diagonal vanishing for `E(Phi_Y) = 0`.

## Source correspondence

* `arXiv:2604.02644v2`, `main-CDC-format.tex`, Section 3.1, Proposition 1 (`L745-785`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2604_02644

section ConditionalErrorBounds

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- Joint distribution `P_{Z,Y} = (Phi_Y, id) # P_Y` induced by the encoder `Phi_Y : Y → Z`. -/
noncomputable def encodedObservationJointDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) :
    Measure (Z × Y) :=
  P_YX.fst.map (fun y : Y ↦ (Phi_Y y, y))

/-- Definitional unfolding of `encodedObservationJointDist`. -/
lemma encodedObservationJointDist_def (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) :
    encodedObservationJointDist Phi_Y P_YX = P_YX.fst.map (fun y : Y ↦ (Phi_Y y, y)) := by
  rfl

/-- `encodedObservationJointDist` preserves finiteness of the joint measure. -/
instance instIsFiniteMeasureEncodedObservationJointDist (Phi_Y : Y → Z)
    (P_YX : Measure (Y × X)) [IsFiniteMeasure P_YX] :
    IsFiniteMeasure (encodedObservationJointDist Phi_Y P_YX) := by
  dsimp [encodedObservationJointDist]
  infer_instance

/-- First marginal of `encodedObservationJointDist` equals `encodedLatentDist`. -/
lemma fst_encodedObservationJointDist {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    (P_YX : Measure (Y × X)) :
    (encodedObservationJointDist Phi_Y P_YX).fst = encodedLatentDist Phi_Y P_YX := by
  have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
  rw [encodedObservationJointDist, encodedLatentDist_def, Measure.fst,
    Measure.map_map measurable_fst hm]
  rfl

/-- Second marginal of `encodedObservationJointDist` equals `P_YX.fst`. -/
lemma snd_encodedObservationJointDist {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    (P_YX : Measure (Y × X)) :
    (encodedObservationJointDist Phi_Y P_YX).snd = P_YX.fst := by
  have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
  rw [encodedObservationJointDist, Measure.snd, Measure.map_map measurable_snd hm]
  exact Measure.map_id

/-- **Tower disintegration identity (Proposition 1 proof):** for
`P_Z`-almost every `z`, the latent conditional distribution `P_{X | Z = z}` equals the mixture
`(P_{X | Y}) ∘ₘ (P_{Y | Z = z})`. -/
theorem condDistrib_encoded_eq_bind_ae [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y) :
    ∀ᵐ z ∂(encodedLatentDist Phi_Y P_YX),
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z =
        (condDistrib Prod.snd Prod.fst P_YX) ∘ₘ
          (condDistrib Prod.snd Prod.fst (encodedObservationJointDist Phi_Y P_YX) z) := by
  set P_ZX : Measure (Z × X) := encodedJointDist Phi_Y P_YX
  set P_ZY : Measure (Z × Y) := encodedObservationJointDist Phi_Y P_YX
  set P_Z : Measure Z := encodedLatentDist Phi_Y P_YX
  have hPZY_fst : P_ZY.fst = P_Z := fst_encodedObservationJointDist hPhi P_YX
  have hPZY_dis : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZY = P_ZY := by
    rw [← hPZY_fst]
    simpa [Measure.fst] using
      compProd_map_condDistrib (μ := P_ZY) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hPYX_dis : P_YX.fst ⊗ₘ condDistrib Prod.snd Prod.fst P_YX = P_YX := by
    simpa [Measure.fst] using
      compProd_map_condDistrib (μ := P_YX) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hPZX_eq : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX =
      P_Z ⊗ₘ ((condDistrib Prod.snd Prod.fst P_YX).comp
        (condDistrib Prod.snd Prod.fst P_ZY)) := by
    have hlhs : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX = P_ZX := by
      change (encodedLatentDist Phi_Y P_YX) ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX = P_ZX
      rw [← fst_encodedJointDist hPhi P_YX]
      simpa [Measure.fst] using
        compProd_map_condDistrib (μ := P_ZX) measurable_fst.aemeasurable
          measurable_snd.aemeasurable
    rw [hlhs]
    ext s hs
    rw [Measure.compProd_apply hs]
    have hmeas_sec : Measurable fun p : Z × Y ↦
        condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s) := by
      have hs' : MeasurableSet ((fun q : (Y × Z) × X ↦ (q.1.2, q.2)) ⁻¹' s) :=
        hs.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have h0 := Kernel.measurable_kernel_prodMk_left
        (κ := (condDistrib Prod.snd Prod.fst P_YX).comap Prod.fst measurable_fst) hs'
      exact h0.comp measurable_swap
    have hcomp_eq : ∫⁻ z, ((condDistrib Prod.snd Prod.fst P_YX).comp
        (condDistrib Prod.snd Prod.fst P_ZY) z) (Prod.mk z ⁻¹' s) ∂P_Z =
        ∫⁻ p : Z × Y, condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s) ∂P_ZY := by
      conv_rhs => rw [← hPZY_dis]
      rw [Measure.lintegral_compProd hmeas_sec]
      refine lintegral_congr fun z ↦ ?_
      rw [Kernel.comp_apply' _ _ _ (hs.preimage measurable_prodMk_left)]
    have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
    rw [hcomp_eq]
    rw [show P_ZX = P_YX.map (Prod.map Phi_Y id) from encodedJointDist_def Phi_Y P_YX,
      show P_ZY = P_YX.fst.map (fun y : Y ↦ (Phi_Y y, y)) from
        encodedObservationJointDist_def Phi_Y P_YX,
      lintegral_map
        (f := fun p : Z × Y ↦ condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s))
        hmeas_sec hm,
      Measure.map_apply (hPhi.prodMap measurable_id) hs]
    conv_lhs => rw [← hPYX_dis]
    rw [Measure.compProd_apply ((hPhi.prodMap measurable_id) hs)]
    rfl
  exact (Kernel.ae_eq_of_compProd_eq hPZX_eq).mono fun z hz ↦ by
    rw [hz, Kernel.comp_apply]

/-- **Proposition 1 (Lower Bound).**
For any measurable encoder `Phi_Y : Y → Z` and generator `G_bar_X : Z × U → X`,
`R_Z(G_bar_X; Phi_Y) ≤ R_Y(G_bar_X; Phi_Y)`. -/
theorem latentConditionalOTCost_le_evaluatedConditionalOTCost [StandardBorelSpace Y] [Nonempty Y]
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X) :
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y ≤
      evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
  have := isMarkovKernel_compositionalConditionalKernel G_bar_X P_U hGbar
  set P_Z : Measure Z := encodedLatentDist Phi_Y P_YX
  set P_ZY : Measure (Z × Y) := encodedObservationJointDist Phi_Y P_YX
  have hPZY_fst : P_ZY.fst = P_Z := fst_encodedObservationJointDist hPhi P_YX
  have hPZY_dis : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZY = P_ZY := by
    rw [← hPZY_fst]
    simpa [Measure.fst] using
      compProd_map_condDistrib (μ := P_ZY) measurable_fst.aemeasurable measurable_snd.aemeasurable
  let κ_gen : Kernel Z X := compositionalConditionalKernel G_bar_X P_U
  have hmeas_inner : Measurable fun p : Z × Y ↦
      TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1) := by
    have h1 := MeasureTheory.measurable_transportCost_kernel hcX
      ((condDistrib Prod.snd Prod.fst P_YX).comap Prod.snd measurable_snd)
      (κ_gen.comap Prod.fst measurable_fst)
    simpa [Kernel.comap_apply] using h1
  have hae_tower := condDistrib_encoded_eq_bind_ae (P_YX := P_YX) hPhi
  have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
  calc
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y
        ≤ ∫⁻ z, ∫⁻ y, TauCeti.transportCost c_X
            (condDistrib Prod.snd Prod.fst P_YX y) (κ_gen z)
            ∂(condDistrib Prod.snd Prod.fst P_ZY z) ∂P_Z := by
          rw [latentConditionalOTCost_def]
          refine lintegral_mono_ae (hae_tower.mono fun z hz ↦ ?_)
          rw [hz]
          have hgen_z : P_U.map (fun u ↦ G_bar_X (z, u)) = κ_gen z := by
            dsimp only [κ_gen]
            rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar,
              compositionalConditionalSampler_def]
          rw [hgen_z]
          exact MeasureTheory.transportCost_bind_left_le
            (condDistrib Prod.snd Prod.fst P_YX) (κ_gen z) hcX
    _ = ∫⁻ p : Z × Y,
          TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1) ∂P_ZY := by
          conv_rhs => rw [← hPZY_dis]
          rw [Measure.lintegral_compProd hmeas_inner]
    _ = evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
          rw [evaluatedConditionalOTCost_def,
            show P_ZY = P_YX.fst.map (fun y : Y ↦ (Phi_Y y, y)) from
              encodedObservationJointDist_def Phi_Y P_YX,
            lintegral_map
              (f := fun p : Z × Y ↦
                TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1))
              hmeas_inner hm]
          refine lintegral_congr fun y ↦ ?_
          dsimp only [κ_gen]
          rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar,
            compositionalConditionalSampler_def, nonCompositionalConditionalSampler_def]

/-- **Proposition 1 (Upper Bound).**
Under a lower-semicontinuous subadditive cost `c_X`,
`R_Y(G_bar_X; Phi_Y) ≤ R_Z(G_bar_X; Phi_Y) + E(Phi_Y)`. -/
theorem evaluatedConditionalOTCost_le_latent_add_error
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X)
    (hcX_tri : ∀ x₁ x₂ x₃ : X, c_X (x₁, x₃) ≤ c_X (x₁, x₂) + c_X (x₂, x₃)) :
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y ≤
      latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y +
        conditionalRepError c_X P_YX Phi_Y := by
  have := isMarkovKernel_compositionalConditionalKernel G_bar_X P_U hGbar
  let κ_gen : Kernel Z X := compositionalConditionalKernel G_bar_X P_U
  have hmeas_second : Measurable fun z : Z ↦
      TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z)
        (P_U.map (fun u ↦ G_bar_X (z, u))) := by
    have h1 := MeasureTheory.measurable_transportCost_kernel hcX
      (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX)) κ_gen
    convert h1 using 1
    funext z
    dsimp only [κ_gen]
    rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar, compositionalConditionalSampler_def]
  have hmeas_err : Measurable fun y : Y ↦
      TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst P_YX y)
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)) := by
    have h1 := MeasureTheory.measurable_transportCost_kernel hcX
      (condDistrib Prod.snd Prod.fst P_YX)
      ((condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX)).comap Phi_Y hPhi)
    simpa [Kernel.comap_apply] using h1
  calc
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y
        ≤ ∫⁻ y, (TauCeti.transportCost c_X
              (condDistrib Prod.snd Prod.fst P_YX y)
              (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)) +
            TauCeti.transportCost c_X
              (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y))
              (P_U.map (fun u ↦ G_bar_X (Phi_Y y, u)))) ∂P_YX.fst := by
          rw [evaluatedConditionalOTCost_def]
          refine lintegral_mono fun y ↦ ?_
          have : IsProbabilityMeasure (nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y) := by
            rw [nonCompositionalConditionalSampler_def]
            exact (Measure.isProbabilityMeasure_map_iff
              (hGbar.comp measurable_prodMk_left).aemeasurable).mpr inferInstance
          rw [nonCompositionalConditionalSampler_def]
          exact MeasureTheory.transportCost_triangle hcX.measurable hcX_tri _ _ _
    _ = conditionalRepError c_X P_YX Phi_Y +
          ∫⁻ y, TauCeti.transportCost c_X
            (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y))
            (P_U.map (fun u ↦ G_bar_X (Phi_Y y, u))) ∂P_YX.fst := by
          rw [conditionalRepError_def]
          exact lintegral_add_left hmeas_err _
    _ = latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y +
          conditionalRepError c_X P_YX Phi_Y := by
          rw [add_comm, latentConditionalOTCost_def, encodedLatentDist_def,
            lintegral_map hmeas_second hPhi]

/-- Under Assumptions 1 and 2 (`HasInvertibleLowDimRep`), the encoded conditional distribution
`P_{X | Z = Phi_Y(y)}` coincides with `P_{X | Y = y}` for `P_Y`-almost every `y`. -/
theorem condDistrib_encodedJointDist_ae_eq [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y) :
    ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y) =
        condDistrib Prod.snd Prod.fst P_YX y := by
  obtain ⟨⟨hGY, hGX, hP⟩, hPhi, S_Y, hSY_meas, hSY_prob, hleft, hright⟩ := hrep
  let G_bar_dag : Z × U → X := fun zu ↦ G_X_dag (G_Y_dag zu.1, zu.2)
  have hGbar_meas : Measurable G_bar_dag :=
    hGX.comp ((hGY.comp measurable_fst).prodMk measurable_snd)
  have hPY_eq : P_YX.fst = P_Z.map G_Y_dag := by
    rw [hP]
    exact fst_blockTriangular_pushforward hGY hGX
  have hae_Z : ∀ᵐ z ∂P_Z, G_Y_dag z ∈ S_Y := by
    rw [ae_iff]
    have hmap : P_Z (G_Y_dag ⁻¹' S_Yᶜ) = (P_Z.map G_Y_dag) S_Yᶜ :=
      (Measure.map_apply hGY hSY_meas.compl).symm
    change P_Z (G_Y_dag ⁻¹' S_Yᶜ) = 0
    rw [hmap, ← hPY_eq, prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hPZX_push : encodedJointDist Phi_Y P_YX =
      (P_Z.prod P_U).map (blockTriangularMap id G_bar_dag) := by
    rw [encodedJointDist_def, hP,
      Measure.map_map (hPhi.prodMap measurable_id) (measurable_blockTriangularMap hGY hGX)]
    refine Measure.map_congr ?_
    have hae_ZU : ∀ᵐ zu : Z × U ∂(P_Z.prod P_U), G_Y_dag zu.1 ∈ S_Y := by
      rw [ae_iff]
      have hpre : {zu : Z × U | ¬ G_Y_dag zu.1 ∈ S_Y} = (G_Y_dag ⁻¹' S_Yᶜ) ×ˢ Set.univ := by
        ext zu
        simp
      rw [hpre, Measure.prod_prod]
      have h0 : P_Z (G_Y_dag ⁻¹' S_Yᶜ) = 0 := ae_iff.mp hae_Z
      rw [h0, zero_mul]
    exact hae_ZU.mono fun zu hzu ↦ by
      simp [blockTriangularMap_def, G_bar_dag, hleft zu.1 hzu]
  have hae_cond_Z : ∀ᵐ z ∂(encodedJointDist Phi_Y P_YX).fst,
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z =
        compositionalConditionalSampler G_bar_dag P_U z := by
    have := isMarkovKernel_compositionalConditionalKernel G_bar_dag P_U hGbar_meas
    have hcomp : (encodedJointDist Phi_Y P_YX).map (fun p : Z × X ↦ (p.1, p.2)) =
        (encodedJointDist Phi_Y P_YX).fst ⊗ₘ compositionalConditionalKernel G_bar_dag P_U := by
      have hid : (fun p : Z × X ↦ (p.1, p.2)) = id := funext fun _ ↦ rfl
      rw [hid, Measure.map_id, hPZX_push, fst_blockTriangular_pushforward measurable_id hGbar_meas]
      exact blockTriangular_pushforward_eq_compProd measurable_id hGbar_meas
    have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      measurable_fst measurable_snd hcomp
    rw [Measure.fst]
    refine hae.mono fun z hz ↦ ?_
    rw [hz, compositionalConditionalKernel_apply G_bar_dag P_U hGbar_meas]
  have hae_cond_PhiY : ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y) =
        compositionalConditionalSampler G_bar_dag P_U (Phi_Y y) := by
    have hfst : (encodedJointDist Phi_Y P_YX).fst = P_YX.fst.map Phi_Y := by
      rw [fst_encodedJointDist hPhi P_YX, encodedLatentDist_def]
    rw [hfst] at hae_cond_Z
    exact ae_of_ae_map hPhi.aemeasurable hae_cond_Z
  have hae_SY : ∀ᵐ y ∂P_YX.fst, y ∈ S_Y := by
    rw [ae_iff]
    change P_YX.fst S_Yᶜ = 0
    rw [prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hae_cond_Y : ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst P_YX y = compositionalConditionalSampler G_X_dag P_U y := by
    subst hP
    exact condDistrib_blockTriangular_pushforward_ae hGY hGX
  filter_upwards [hae_cond_PhiY, hae_SY, hae_cond_Y] with y hy1 hyS hy2
  rw [hy1, hy2, compositionalConditionalSampler_def, compositionalConditionalSampler_def]
  simp [G_bar_dag, hright y hyS]

private lemma lintegral_map_eq_of_isLeftInverseOnSupport
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {G_Y : Z → Y} {Phi_Y : Y → Z} (hGY : Measurable G_Y) (hPhi : Measurable Phi_Y)
    (hinv : IsLeftInverseOnSupport μ G_Y Phi_Y) (f : Z → ℝ≥0∞) :
    ∫⁻ z, f z ∂(μ.map Phi_Y) = ∫⁻ y, f (Phi_Y y) ∂μ := by
  refine le_antisymm (lintegral_map_le f hPhi.aemeasurable) ?_
  obtain ⟨S_Y, hSY_meas, hSY_prob, hleft, hright⟩ := hinv
  have hSY_compl : μ S_Yᶜ = 0 := by
    rw [prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hae_SY : ∀ᵐ y ∂μ, y ∈ S_Y := ae_iff.mpr hSY_compl
  have hmap_eq : (μ.map Phi_Y).map G_Y = μ := by
    rw [Measure.map_map hGY hPhi]
    exact (Measure.map_congr (hae_SY.mono fun y hy ↦ hright y hy)).trans Measure.map_id
  have hae_Z : ∀ᵐ z ∂(μ.map Phi_Y), G_Y z ∈ S_Y := by
    rw [ae_iff]
    change (μ.map Phi_Y) (G_Y ⁻¹' S_Yᶜ) = 0
    rw [Measure.map_apply hPhi (hSY_meas.compl.preimage hGY)]
    refine le_antisymm ?_ bot_le
    calc
      μ (Phi_Y ⁻¹' (G_Y ⁻¹' S_Yᶜ)) ≤ μ S_Yᶜ :=
        measure_mono fun y hy hmem ↦ hy (by simpa [hright y hmem] using hmem)
      _ = 0 := hSY_compl
  calc
    ∫⁻ y, f (Phi_Y y) ∂μ = ∫⁻ y, f (Phi_Y y) ∂((μ.map Phi_Y).map G_Y) := by rw [hmap_eq]
    _ ≤ ∫⁻ z, f (Phi_Y (G_Y z)) ∂(μ.map Phi_Y) :=
        lintegral_map_le (fun y ↦ f (Phi_Y y)) hGY.aemeasurable
    _ = ∫⁻ z, f z ∂(μ.map Phi_Y) :=
        lintegral_congr_ae (hae_Z.mono fun z hz ↦ congrArg f (hleft z hz))

/-- **Proposition 1 (Vanishing of Conditional Representation Error under Problem 2).**
When `Phi_Y` solves Problem 2 (`HasInvertibleLowDimRep`), the conditional representation error
vanishes (`E(Phi_Y) = 0`) for any nonnegative cost `c_X` vanishing on the diagonal. -/
theorem conditionalRepError_eq_zero_of_hasInvertibleLowDimRep
    [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y)
    {c_X : X × X → ℝ≥0∞}
    (hcX_diag : ∀ x : X, c_X (x, x) = 0) :
    conditionalRepError c_X P_YX Phi_Y = 0 := by
  have hae_eq := condDistrib_encodedJointDist_ae_eq hrep
  have hae_zero : (fun y : Y ↦ TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst P_YX y)
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)))
      =ᵐ[P_YX.fst] 0 := by
    refine hae_eq.mono fun y hy ↦ ?_
    dsimp only
    rw [hy]
    set μ := condDistrib Prod.snd Prod.fst P_YX y
    have hm_diag : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
    have hcoup : TauCeti.IsCoupling (μ.map fun x : X ↦ (x, x)) μ μ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hm_diag]
        exact Measure.map_id
      · rw [Measure.snd, Measure.map_map measurable_snd hm_diag]
        exact Measure.map_id
    refine le_antisymm ?_ bot_le
    calc
      TauCeti.transportCost c_X μ μ ≤ ∫⁻ p, c_X p ∂(μ.map fun x : X ↦ (x, x)) :=
        TauCeti.transportCost_le_lintegral hcoup c_X
      _ ≤ ∫⁻ x, c_X (x, x) ∂μ := lintegral_map_le c_X hm_diag.aemeasurable
      _ = 0 := by simp [hcX_diag]
  rw [conditionalRepError_def, lintegral_congr_ae hae_zero]
  simp

/-- **Proposition 1 (Exact-Encoding Equality under Problem 2).**
When `Phi_Y` solves Problem 2 (`HasInvertibleLowDimRep`),
`R_Y(G_bar_X; Phi_Y) = R_Z(G_bar_X; Phi_Y)` holds directly for an arbitrary nonnegative cost
`c_X : X × X → ℝ≥0∞` and arbitrary transport map `G_bar_X : Z × U → X`, without requiring
subadditivity, diagonal vanishing, or semicontinuity of `c_X`. -/
theorem evaluatedConditionalOTCost_eq_latent_of_hasInvertibleLowDimRep
    [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y)
    (G_bar_X : Z × U → X) (c_X : X × X → ℝ≥0∞) :
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y =
      latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
  rw [evaluatedConditionalOTCost_def, latentConditionalOTCost_def, encodedLatentDist_def,
    lintegral_map_eq_of_isLeftInverseOnSupport hrep.1.1 hrep.2.1 hrep.2.2]
  refine lintegral_congr_ae ((condDistrib_encodedJointDist_ae_eq hrep).mono fun y hy ↦ ?_)
  dsimp only
  rw [hy, nonCompositionalConditionalSampler_def]

end ConditionalErrorBounds

section PropositionOneSharpnessCounterexamples

private lemma isProbabilityMeasure_twoPoint (a b : ℝ) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- **Counterexample to Proposition 1's upper bound without subadditivity (`hcX_tri`).**
For the continuous, symmetric, zero-on-diagonal, point-separating quadratic cost
`c_X (x, x') = (x - x')^2` on `ℝ`, there exist probability measures `P_YX` on `ℝ × ℝ`
(satisfying Assumptions 1 and 2) and `P_U` on `ℝ`, together with continuous maps `G_bar_X` and
`Phi_Y`, such that `R_Z(G_bar_X; Phi_Y) + E(Phi_Y) < R_Y(G_bar_X; Phi_Y)` (`3 < 7 / 2`). -/
theorem evaluatedConditionalOTCost_upper_bound_counterexample :
    let c_X : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2)
    ∃ (P_YX : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P_YX)
      (P_Z P_U : Measure ℝ) (_ : IsProbabilityMeasure P_Z) (_ : IsProbabilityMeasure P_U)
      (G_Y_dag : ℝ → ℝ) (G_X_dag : ℝ × ℝ → ℝ) (Phi_Y_dag : ℝ → ℝ)
      (G_bar_X : ℝ × ℝ → ℝ) (Phi_Y : ℝ → ℝ),
      Continuous c_X ∧
        (∀ x : ℝ, c_X (x, x) = 0) ∧
        (∀ x y : ℝ, c_X (x, y) = c_X (y, x)) ∧
        (∀ x y : ℝ, c_X (x, y) = 0 ↔ x = y) ∧
        HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y_dag ∧
        Continuous G_bar_X ∧ Continuous Phi_Y ∧
        latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y +
          conditionalRepError c_X P_YX Phi_Y <
            evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
  let c_X : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2)
  let half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let P_Z : Measure ℝ := half • Measure.dirac (0 : ℝ) + half • Measure.dirac 1
  let P_U : Measure ℝ := half • Measure.dirac (1 : ℝ) + half • Measure.dirac 3
  have hPZ_prob : IsProbabilityMeasure P_Z := isProbabilityMeasure_twoPoint 0 1
  have hPU_prob : IsProbabilityMeasure P_U := isProbabilityMeasure_twoPoint 1 3
  let P_YX : Measure (ℝ × ℝ) := (P_Z.prod P_U).map (blockTriangularMap id Prod.fst)
  have hbt_meas : Measurable (blockTriangularMap (id : ℝ → ℝ) (Prod.fst : ℝ × ℝ → ℝ)) :=
    measurable_blockTriangularMap measurable_id measurable_fst
  have hPYX_prob : IsProbabilityMeasure P_YX :=
    (Measure.isProbabilityMeasure_map_iff hbt_meas.aemeasurable).mpr inferInstance
  let G_bar_X : ℝ × ℝ → ℝ := Prod.snd
  let Phi_Y : ℝ → ℝ := fun _ ↦ (0 : ℝ)
  have hc_cont : Continuous c_X :=
    ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).pow 2)
  have hc_meas : Measurable c_X := hc_cont.measurable
  have hPY_eq : P_YX.fst = P_Z := by
    simpa only [Measure.map_id] using
      fst_blockTriangular_pushforward (P_Z := P_Z) (P_U := P_U) measurable_id measurable_fst
  have hrep : HasInvertibleLowDimRep P_YX P_Z P_U id Prod.fst id := by
    refine ⟨⟨measurable_id, measurable_fst, rfl⟩, measurable_id,
      Set.univ, MeasurableSet.univ, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [hPY_eq]
    exact measure_univ
  have hcond_Y : ∀ᵐ y ∂P_YX.fst, condDistrib Prod.snd Prod.fst P_YX y = Measure.dirac y := by
    have hae := condDistrib_blockTriangular_pushforward_ae
      (P_Z := P_Z) (P_U := P_U) measurable_id measurable_fst
    refine hae.mono fun y hy ↦ ?_
    rw [hy, compositionalConditionalSampler_def]
    simp [Measure.map_const]
  have hPZ_enc : encodedLatentDist Phi_Y P_YX = Measure.dirac (0 : ℝ) := by
    rw [encodedLatentDist_def, hPY_eq, Measure.map_const]
    simp
  have hdiag_meas : Measurable fun y : ℝ ↦ (y, y) := measurable_id.prodMk measurable_id
  have hPZX_enc : encodedJointDist Phi_Y P_YX = (Measure.dirac (0 : ℝ)).prod P_Z := by
    have hPYX_diag : P_YX = P_Z.map (fun y : ℝ ↦ (y, y)) := by
      ext s hs
      rw [Measure.map_apply hbt_meas hs, Measure.map_apply hdiag_meas hs,
        Measure.prod_apply (hbt_meas hs)]
      have hsec : ∀ y : ℝ, P_U (Prod.mk y ⁻¹' (blockTriangularMap id Prod.fst ⁻¹' s)) =
          Set.indicator ((fun y : ℝ ↦ (y, y)) ⁻¹' s) 1 y := by
        intro y
        by_cases hy : (y, y) ∈ s
        · have hpre : (Prod.mk y : ℝ → ℝ × ℝ) ⁻¹' (blockTriangularMap id Prod.fst ⁻¹' s) =
              (Set.univ : Set ℝ) := by
            ext u
            simp [blockTriangularMap_def, hy]
          rw [hpre, measure_univ]
          simp [hy]
        · have hpre : (Prod.mk y : ℝ → ℝ × ℝ) ⁻¹' (blockTriangularMap id Prod.fst ⁻¹' s) =
              (∅ : Set ℝ) := by
            ext u
            simp [blockTriangularMap_def, hy]
          rw [hpre, measure_empty]
          simp [hy]
      simp_rw [hsec]
      rw [lintegral_indicator_one (hdiag_meas hs)]
    have hphi_id : Measurable (Prod.map Phi_Y (id : ℝ → ℝ)) :=
      measurable_const.prodMap measurable_id
    rw [encodedJointDist_def, hPYX_diag, Measure.map_map hphi_id hdiag_meas]
    ext s hs
    have hcomp_meas : Measurable fun y : ℝ ↦ ((0 : ℝ), y) := measurable_const.prodMk measurable_id
    change (P_Z.map (fun y : ℝ ↦ ((0 : ℝ), y))) s = ((Measure.dirac (0 : ℝ)).prod P_Z) s
    rw [Measure.map_apply hcomp_meas hs, Measure.prod_apply hs, lintegral_dirac]
  have hcond_Z0 : condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (0 : ℝ) = P_Z := by
    have hcomp : (encodedJointDist Phi_Y P_YX).map (fun p : ℝ × ℝ ↦ (p.1, p.2)) =
        (encodedJointDist Phi_Y P_YX).fst ⊗ₘ Kernel.const ℝ P_Z := by
      have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := funext fun _ ↦ rfl
      rw [hid, Measure.map_id, hPZX_enc, Measure.fst_prod, Measure.compProd_const]
    have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      measurable_fst measurable_snd hcomp
    have hfst_dirac : (encodedJointDist Phi_Y P_YX).map Prod.fst = Measure.dirac (0 : ℝ) := by
      rw [← Measure.fst, hPZX_enc, Measure.fst_prod]
    rw [hfst_dirac, Filter.EventuallyEq, ae_iff] at hae
    by_contra hne
    have hmem : (0 : ℝ) ∈ {z : ℝ |
        ¬ condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z =
          Kernel.const ℝ P_Z z} := by
      simpa [Kernel.const_apply] using hne
    have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac (0 : ℝ) {z : ℝ |
        ¬ condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z =
          Kernel.const ℝ P_Z z} := by
      calc
        (1 : ℝ≥0∞) = Measure.dirac (0 : ℝ) {(0 : ℝ)} := by simp
        _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [hae] at h1
    exact absurd h1 (by simp)
  refine ⟨P_YX, hPYX_prob, P_Z, P_U, hPZ_prob, hPU_prob,
    id, Prod.fst, id, G_bar_X, Phi_Y, hc_cont, ?_, ?_, ?_, hrep,
    continuous_snd, continuous_const, ?_⟩
  · intro x
    simp
  · intro x y
    dsimp only [c_X]
    rw [← neg_sub, neg_sq]
  · intro x y
    simp only [ENNReal.ofReal_eq_zero]
    constructor
    · intro h
      have h0 : (x - y) ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rintro rfl
      simp
  · have hsampler : ∀ y : ℝ, nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y = P_U := by
      intro y
      rw [nonCompositionalConditionalSampler_def]
      exact Measure.map_id
    have hRY : evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y = ENNReal.ofReal (7 / 2) := by
      rw [evaluatedConditionalOTCost_def]
      have hcongr : (fun y : ℝ ↦ TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX y)
            (nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y)) =ᵐ[P_YX.fst]
          (fun y : ℝ ↦ ∫⁻ x, c_X (y, x) ∂P_U) := by
        refine hcond_Y.mono fun y hy ↦ ?_
        dsimp only
        rw [hy, hsampler y, TauCeti.transportCost_dirac_left hc_meas]
      rw [lintegral_congr_ae hcongr, hPY_eq]
      simp only [P_Z, P_U, half, c_X, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, smul_eq_mul]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      norm_num
    have hE : conditionalRepError c_X P_YX Phi_Y = ENNReal.ofReal (1 / 2) := by
      rw [conditionalRepError_def]
      have hcongr : (fun y : ℝ ↦ TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX y)
            (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y))) =ᵐ[P_YX.fst]
          (fun y : ℝ ↦ ∫⁻ x, c_X (y, x) ∂P_Z) := by
        refine hcond_Y.mono fun y hy ↦ ?_
        dsimp only
        rw [hy, show Phi_Y y = 0 from rfl, hcond_Z0, TauCeti.transportCost_dirac_left hc_meas]
      rw [lintegral_congr_ae hcongr, hPY_eq]
      simp only [P_Z, half, c_X, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, smul_eq_mul]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      norm_num
    have hRZ : latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y ≤ ENNReal.ofReal (5 / 2) := by
      rw [latentConditionalOTCost_def, hPZ_enc, lintegral_dirac]
      have hgen0 : P_U.map (fun u : ℝ ↦ G_bar_X (0, u)) = P_U := Measure.map_id
      rw [hcond_Z0, hgen0]
      let π : Measure (ℝ × ℝ) :=
        half • Measure.dirac ((0 : ℝ), (1 : ℝ)) + half • Measure.dirac ((1 : ℝ), (3 : ℝ))
      have hcoup : TauCeti.IsCoupling π P_Z P_U := by
        refine ⟨?_, ?_⟩
        · ext s hs
          simp [π, P_Z, Measure.fst, Measure.map_apply measurable_fst hs,
            Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs,
            Set.indicator]
          rfl
        · ext s hs
          simp [π, P_U, Measure.snd, Measure.map_apply measurable_snd hs,
            Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs,
            Set.indicator]
          rfl
      calc
        TauCeti.transportCost c_X P_Z P_U ≤ ∫⁻ p, c_X p ∂π :=
          TauCeti.transportCost_le_lintegral hcoup c_X
        _ = ENNReal.ofReal (5 / 2) := by
          simp only [π, half, c_X, lintegral_add_measure, lintegral_smul_measure,
            lintegral_dirac, smul_eq_mul]
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          norm_num
    rw [hRY, hE]
    calc
      latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y + ENNReal.ofReal (1 / 2)
          ≤ ENNReal.ofReal (5 / 2) + ENNReal.ofReal (1 / 2) := by gcongr
      _ = ENNReal.ofReal 3 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1
        norm_num
      _ < ENNReal.ofReal (7 / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- **Counterexample to `E(Phi_Y) = 0` without diagonal vanishing (`hcX_diag`).**
For the constant continuous, symmetric, subadditive cost `c_X ≡ 1` on `ℝ`, even an exact
solution of Problem 2 (`HasInvertibleLowDimRep`) has `E(Phi_Y) = 1 ≠ 0`, whereas `R_Y = R_Z`
still holds by `evaluatedConditionalOTCost_eq_latent_of_hasInvertibleLowDimRep`. -/
theorem conditionalRepError_eq_zero_counterexample :
    let c_X : ℝ × ℝ → ℝ≥0∞ := fun _ ↦ 1
    ∃ (P_YX : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P_YX)
      (P_Z P_U : Measure ℝ) (_ : IsProbabilityMeasure P_Z) (_ : IsProbabilityMeasure P_U)
      (G_Y_dag : ℝ → ℝ) (G_X_dag : ℝ × ℝ → ℝ) (Phi_Y : ℝ → ℝ),
      Continuous c_X ∧
        (∀ x y : ℝ, c_X (x, y) = c_X (y, x)) ∧
        (∀ x₁ x₂ x₃ : ℝ, c_X (x₁, x₃) ≤ c_X (x₁, x₂) + c_X (x₂, x₃)) ∧
        HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y ∧
        conditionalRepError c_X P_YX Phi_Y = 1 := by
  let half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let P_Z : Measure ℝ := half • Measure.dirac (0 : ℝ) + half • Measure.dirac 1
  let P_U : Measure ℝ := half • Measure.dirac (1 : ℝ) + half • Measure.dirac 3
  have hPZ_prob : IsProbabilityMeasure P_Z := isProbabilityMeasure_twoPoint 0 1
  have hPU_prob : IsProbabilityMeasure P_U := isProbabilityMeasure_twoPoint 1 3
  let G_X_dag : ℝ × ℝ → ℝ := fun yu ↦ yu.1 + yu.2
  let P_YX : Measure (ℝ × ℝ) := (P_Z.prod P_U).map (blockTriangularMap id G_X_dag)
  have hbt_meas : Measurable (blockTriangularMap (id : ℝ → ℝ) G_X_dag) :=
    measurable_blockTriangularMap measurable_id (measurable_fst.add measurable_snd)
  have hPYX_prob : IsProbabilityMeasure P_YX :=
    (Measure.isProbabilityMeasure_map_iff hbt_meas.aemeasurable).mpr inferInstance
  have hrep : HasInvertibleLowDimRep P_YX P_Z P_U id G_X_dag id := by
    refine ⟨⟨measurable_id, measurable_fst.add measurable_snd, rfl⟩, measurable_id,
      Set.univ, MeasurableSet.univ, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  refine ⟨P_YX, hPYX_prob, P_Z, P_U, hPZ_prob, hPU_prob,
    id, G_X_dag, id, continuous_const, fun _ _ ↦ rfl, ?_, hrep, ?_⟩
  · intro _ _ _
    simp
  · rw [conditionalRepError_def]
    have hconst : ∀ y : ℝ, TauCeti.transportCost (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))
        (condDistrib Prod.snd Prod.fst P_YX y)
        (condDistrib Prod.snd Prod.fst (encodedJointDist id P_YX) y) = 1 := by
      intro y
      have hcoup : ∃ π, TauCeti.IsCoupling π
          (condDistrib Prod.snd Prod.fst P_YX y)
          (condDistrib Prod.snd Prod.fst (encodedJointDist id P_YX) y) :=
        ⟨(condDistrib Prod.snd Prod.fst P_YX y).prod
            (condDistrib Prod.snd Prod.fst (encodedJointDist id P_YX) y),
          ⟨Measure.fst_prod, Measure.snd_prod⟩⟩
      rw [TauCeti.transportCost_const hcoup 1, one_mul, measure_univ]
    simp_rw [id_eq, hconst]
    rw [lintegral_const, measure_univ, mul_one]

end PropositionOneSharpnessCounterexamples

end Papers.arxiv_2604_02644
