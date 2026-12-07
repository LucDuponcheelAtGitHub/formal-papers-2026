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

public import PaperLib.MeasureTheory.OptimalTransport.FiberedTransport
public import Papers.arxiv_2604_02644.Defs

import Papers.arxiv_2604_02644.TransportProperties

/-!
# Main CWAE Representation Theorem (Theorem 1), Compositional Parametrization, and Examples

Formalizes Theorem 1, Remark 3, and the CWAE1/2/3 conditional sampler equivalence from Sections
3.3–4.1 of
Al-Jarrah, Martino, Yim, Hosseini, and Taghvaei (`arXiv:2604.02644v2`), together with a concrete
instantiation on `ℝ`:

* `Papers.arxiv_2604_02644.latentLiftMap` and
  `latentConditionalOTCost_eq_transportCost_fiberedCost`: lifted map `G_tilde(z, u) =
  (z, G_bar_X(z, u))` and fibered optimal transport identity
  `R_Z(G_bar_X; Phi_Y^*) = W_{c_tilde}(P_{Z,X}, G_tilde # P_{Z,U})`.
* `cwae_latentConditionalOTCost_eq_iInf`: Theorem 1, representing `R_Z(G_bar_X; Phi_Y^*)` as the
  infimum of
  `E[c_X(X, G_bar_X(Z, U))]` over block-triangular encoders `Q_{Z', U | Z, X} = δ_Z ⊗ Q_{U | Z, X}`
  satisfying `Q_{Z, U} = P_{Z, U}`.
* `Papers.arxiv_2604_02644.cwae_compositional_reparam_eq` and
  `cwae13ConditionalSampler_ae_eq_cwae2`: Remark 3 and
  equivalence of CWAE1/3 and CWAE2 samplers under almost-everywhere left-invertibility.
* `Papers.arxiv_2604_02644.realAffineTest_hasInvertibleLowDimRep`: concrete instantiation on `ℝ`
  verifying joint satisfiability of Assumptions 1 and 2.

## Source correspondence

* `arXiv:2604.02644v2`, `main-CDC-format.tex`, Sections 3.3–4.1 (`L855-906`, `L1214-1286`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2604_02644

section LatentLiftDef

variable {Z U X : Type*}

/-- Lifted joint map `G_tilde(z, u) = (z, G_bar_X(z, u))` used in the proof of Theorem 1
(`main-CDC-format.tex`, Section 3.3). -/
@[expose] def latentLiftMap (G_bar_X : Z × U → X) (zu : Z × U) : Z × X :=
  (zu.1, G_bar_X zu)

/-- Evaluation of `latentLiftMap` on `(z, u)`. -/
@[simp]
lemma latentLiftMap_apply (G_bar_X : Z × U → X) (z : Z) (u : U) :
    latentLiftMap G_bar_X (z, u) = (z, G_bar_X (z, u)) :=
  rfl

/-- `latentLiftMap G_bar_X` coincides definitionally with `blockTriangularMap id G_bar_X`. -/
lemma latentLiftMap_eq_blockTriangularMap (G_bar_X : Z × U → X) :
    latentLiftMap G_bar_X = blockTriangularMap id G_bar_X :=
  rfl

/-- Measurability of `latentLiftMap`. -/
lemma measurable_latentLiftMap [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace X]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X) :
    Measurable (latentLiftMap G_bar_X) :=
  measurable_fst.prodMk hGbar

end LatentLiftDef

section LatentLiftAndFiberedCost

variable {Z U X Y : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- **Fibered optimal transport representation of `R_Z` (Theorem 1 proof, Step 1):**
`R_Z(G_bar_X; Phi_Y^*) = W_{c_tilde}(P_{Z,X}, G_tilde # (P_Z ⊗ P_U))`. -/
theorem latentConditionalOTCost_eq_transportCost_fiberedCost
    [StandardBorelSpace Z] [DecidableEq Z] [MeasurableEq Z]
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {Phi_Y_star : Y → Z} (hPhi : Measurable Phi_Y_star)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X) :
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y_star =
      TauCeti.transportCost (MeasureTheory.fiberedCost (Z := Z) c_X)
        (encodedJointDist Phi_Y_star P_YX)
        (((encodedLatentDist Phi_Y_star P_YX).prod P_U).map (latentLiftMap G_bar_X)) := by
  have := isMarkovKernel_compositionalConditionalKernel G_bar_X P_U hGbar
  set P_Z : Measure Z := encodedLatentDist Phi_Y_star P_YX
  set P_ZX : Measure (Z × X) := encodedJointDist Phi_Y_star P_YX
  have : IsProbabilityMeasure P_Z := by
    rw [show P_Z = P_YX.fst.map Phi_Y_star from encodedLatentDist_def _ _]
    exact (Measure.isProbabilityMeasure_map_iff hPhi.aemeasurable).mpr inferInstance
  have hPZX_dis : P_ZX = P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX := by
    have h0 : P_ZX.fst ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX = P_ZX := by
      simpa [Measure.fst] using
        compProd_map_condDistrib (μ := P_ZX) measurable_fst.aemeasurable
          measurable_snd.aemeasurable
    rw [fst_encodedJointDist hPhi P_YX] at h0
    exact h0.symm
  have hlift_dis : ((P_Z.prod P_U).map (latentLiftMap G_bar_X)) =
      P_Z ⊗ₘ compositionalConditionalKernel G_bar_X P_U := by
    rw [latentLiftMap_eq_blockTriangularMap]
    simpa only [Measure.map_id] using
      blockTriangular_pushforward_eq_compProd (P_Z := P_Z) (P_U := P_U) measurable_id hGbar
  have hcost_eq : TauCeti.transportCost (MeasureTheory.fiberedCost (Z := Z) c_X)
      P_ZX (((encodedLatentDist Phi_Y_star P_YX).prod P_U).map (latentLiftMap G_bar_X)) =
      TauCeti.transportCost (MeasureTheory.fiberedCost (Z := Z) c_X)
        (P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX)
        (P_Z ⊗ₘ compositionalConditionalKernel G_bar_X P_U) := by
    congr 1
  rw [hcost_eq, MeasureTheory.transportCost_fiberedCost_eq_lintegral
    (condDistrib Prod.snd Prod.fst P_ZX)
    (compositionalConditionalKernel G_bar_X P_U) hcX, latentConditionalOTCost_def]
  refine lintegral_congr fun z ↦ ?_
  rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar, compositionalConditionalSampler_def]

end LatentLiftAndFiberedCost

section BlockTriangularEncoderLemmas

variable {Z U X : Type*} [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace X]

/-- `blockTriangularEncoder Q` is a Markov kernel whenever `Q : Kernel (Z × X) U` is a Markov
kernel. -/
lemma isMarkovKernel_blockTriangularEncoder (Q : Kernel (Z × X) U) [IsMarkovKernel Q] :
    IsMarkovKernel (blockTriangularEncoder Q) := by
  rw [blockTriangularEncoder_def]
  infer_instance

/-- Joint composition `P_ZX ⊗ₘ blockTriangularEncoder Q` equals the pushforward of `P_ZX ⊗ₘ Q`
under `p ↦ (p.1, (p.1.1, p.2))`. -/
lemma compProd_blockTriangularEncoder_eq_map (P_ZX : Measure (Z × X)) [IsFiniteMeasure P_ZX]
    (Q : Kernel (Z × X) U) [IsMarkovKernel Q] :
    P_ZX ⊗ₘ blockTriangularEncoder Q =
      (P_ZX ⊗ₘ Q).map (fun p : (Z × X) × U ↦ (p.1, (p.1.1, p.2))) := by
  have := isMarkovKernel_blockTriangularEncoder Q
  have hm_lift : Measurable (fun p : (Z × X) × U ↦ (p.1, (p.1.1, p.2))) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm_lift hs, Measure.compProd_apply (hm_lift hs)]
  refine lintegral_congr fun zx ↦ ?_
  have hbt : blockTriangularEncoder Q zx = (Measure.dirac zx.1).prod (Q zx) :=
    blockTriangularEncoder_apply Q zx.1 zx.2
  rw [hbt, Measure.prod_apply (hs.preimage measurable_prodMk_left)]
  have hmeas_sec : Measurable fun x : Z ↦ (Q zx) (Prod.mk x ⁻¹' (Prod.mk zx ⁻¹' s)) := by
    simpa [Kernel.const_apply] using
      (Kernel.const Z (Q zx)).measurable_kernel_prodMk_left (hs.preimage measurable_prodMk_left)
  rw [lintegral_dirac' zx.1 hmeas_sec]
  rfl

/-- Reconstruction cost under `P_ZX ⊗ₘ blockTriangularEncoder Q` with `fiberedCost` equals the
stage-two reconstruction cost `∫⁻ p, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q)`. -/
lemma lintegral_fiberedCost_blockTriangularEncoder [DecidableEq Z] [MeasurableEq Z]
    (P_ZX : Measure (Z × X)) [IsFiniteMeasure P_ZX]
    (Q : Kernel (Z × X) U) [IsMarkovKernel Q]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {c_X : X × X → ℝ≥0∞} (hcX : Measurable c_X) :
    ∫⁻ q : (Z × X) × (Z × U),
        MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
        ∂(P_ZX ⊗ₘ blockTriangularEncoder Q) =
      ∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q) := by
  have := isMarkovKernel_blockTriangularEncoder Q
  have hm_lift : Measurable (fun p : (Z × X) × U ↦ (p.1, (p.1.1, p.2))) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hfib_meas : Measurable fun q : (Z × X) × (Z × U) ↦
      MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2) :=
    (MeasureTheory.measurable_fiberedCost hcX).comp
      (measurable_fst.prodMk ((measurable_latentLiftMap hGbar).comp measurable_snd))
  rw [compProd_blockTriangularEncoder_eq_map P_ZX Q, lintegral_map hfib_meas hm_lift]
  refine lintegral_congr fun p ↦ ?_
  simp [latentLiftMap, MeasureTheory.fiberedCost_def]

end BlockTriangularEncoderLemmas

section MainCWAETheorem

variable {Z U Y X : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MeasurableSpace Y]

/-- **Theorem 1.** For any encoder `Phi_Y_star : Y → Z` pushing
`P_YX.fst` forward onto `P_Z`, the latent conditional optimal transport cost
`R_Z(G_bar_X; Phi_Y_star)` equals the infimum of
`𝔼_{(Z,X) ~ P_{Z,X}, U ~ Q_{U|Z,X}}[c_X(X, G_bar_X(Z, U))]` over all Markov kernels
`Q : Kernel (Z × X) U` whose block-triangular extension `Q_{Z', U | Z, X} = δ_Z ⊗ Q_{U | Z, X}`
has aggregated latent posterior `Q_{Z, U} = P_Z ⊗ P_U`. -/
theorem cwae_latentConditionalOTCost_eq_iInf
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {Phi_Y_star : Y → Z} (hPhi : Measurable Phi_Y_star)
    (hPZ : encodedLatentDist Phi_Y_star P_YX = P_Z)
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X) :
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y_star =
      ⨅ (Q : Kernel (Z × X) U) (_ : IsMarkovKernel Q)
        (_ : aggregatedLatentPosterior (encodedJointDist Phi_Y_star P_YX) Q = P_Z.prod P_U),
        ∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2))
          ∂((encodedJointDist Phi_Y_star P_YX) ⊗ₘ Q) := by
  classical
  set P_ZX : Measure (Z × X) := encodedJointDist Phi_Y_star P_YX
  have : IsProbabilityMeasure P_ZX := by
    rw [show P_ZX = P_YX.map (Prod.map Phi_Y_star id) from encodedJointDist_def _ _]
    exact (Measure.isProbabilityMeasure_map_iff (hPhi.prodMap measurable_id).aemeasurable).mpr
      inferInstance
  rw [latentConditionalOTCost_eq_transportCost_fiberedCost
    (P_YX := P_YX) (P_U := P_U) hGbar hPhi hcX]
  have hcost_rep : TauCeti.transportCost (MeasureTheory.fiberedCost (Z := Z) c_X) P_ZX
      (((encodedLatentDist Phi_Y_star P_YX).prod P_U).map (latentLiftMap G_bar_X)) =
      ⨅ (Q_joint : Kernel (Z × X) (Z × U)) (_ : IsMarkovKernel Q_joint)
        (_ : Q_joint ∘ₘ P_ZX = P_Z.prod P_U),
        ∫⁻ q : (Z × X) × (Z × U),
          MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
          ∂(P_ZX ⊗ₘ Q_joint) := by
    have h0 := MeasureTheory.transportCost_map_eq_iInf_kernel
      (μ := P_ZX) (ν := P_Z.prod P_U)
      (measurable_latentLiftMap hGbar) (MeasureTheory.measurable_fiberedCost hcX.measurable)
    convert h0 using 2
    rw [hPZ]
  rw [hcost_rep]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Q ↦ le_iInf fun hQ_markov ↦ le_iInf fun hQ_marg ↦ ?_
    have hbt_markov : IsMarkovKernel (blockTriangularEncoder Q) :=
      isMarkovKernel_blockTriangularEncoder Q
    have hbt_marg : blockTriangularEncoder Q ∘ₘ P_ZX = P_Z.prod P_U := by
      rwa [aggregatedLatentPosterior_def] at hQ_marg
    calc
      ⨅ (Q_joint : Kernel (Z × X) (Z × U)) (_ : IsMarkovKernel Q_joint)
          (_ : Q_joint ∘ₘ P_ZX = P_Z.prod P_U),
          ∫⁻ q : (Z × X) × (Z × U),
            MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
            ∂(P_ZX ⊗ₘ Q_joint)
          ≤ ∫⁻ q : (Z × X) × (Z × U),
              MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
              ∂(P_ZX ⊗ₘ blockTriangularEncoder Q) :=
        iInf_le_of_le (blockTriangularEncoder Q)
          (iInf_le_of_le hbt_markov (iInf_le_of_le hbt_marg le_rfl))
      _ = ∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q) :=
        lintegral_fiberedCost_blockTriangularEncoder P_ZX Q hGbar hcX.measurable
  · refine le_iInf fun Q_joint ↦ le_iInf fun hQj_markov ↦ le_iInf fun hQj_marg ↦ ?_
    by_cases htop : ∫⁻ q : (Z × X) × (Z × U),
        MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
        ∂(P_ZX ⊗ₘ Q_joint) = ⊤
    · rw [htop]
      exact le_top
    · have hae_diag : ∀ᵐ q : (Z × X) × (Z × U) ∂(P_ZX ⊗ₘ Q_joint), q.1.1 = q.2.1 := by
        have hnull : (P_ZX ⊗ₘ Q_joint) {q : (Z × X) × (Z × U) | ¬ q.1.1 = q.2.1} = 0 := by
          by_contra hne
          have hmeas_ne : MeasurableSet {q : (Z × X) × (Z × U) | ¬ q.1.1 = q.2.1} :=
            (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
              (measurable_fst.comp measurable_snd)).compl
          have hinf : ∫⁻ q : (Z × X) × (Z × U),
              MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
              ∂(P_ZX ⊗ₘ Q_joint) = ⊤ := by
            have hge : ⊤ * (P_ZX ⊗ₘ Q_joint) {q : (Z × X) × (Z × U) | ¬ q.1.1 = q.2.1} ≤
                ∫⁻ q : (Z × X) × (Z × U),
                  MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
                  ∂(P_ZX ⊗ₘ Q_joint) := by
              rw [← setLIntegral_const]
              refine (setLIntegral_mono' hmeas_ne fun q hq ↦ ?_).trans
                (setLIntegral_le_lintegral _ _)
              have hne_q : q.1.1 ≠ q.2.1 := hq
              simp [MeasureTheory.fiberedCost_def, latentLiftMap, hne_q]
            rw [ENNReal.top_mul hne, top_le_iff] at hge
            exact hge
          exact htop hinf
        exact ae_iff.mpr hnull
      let Q : Kernel (Z × X) U := Q_joint.map Prod.snd
      have hQ_markov : IsMarkovKernel Q := Kernel.IsMarkovKernel.map Q_joint measurable_snd
      have := isMarkovKernel_blockTriangularEncoder Q
      have hjoint_eq : P_ZX ⊗ₘ blockTriangularEncoder Q = P_ZX ⊗ₘ Q_joint := by
        have hm1 : Measurable (fun q : (Z × X) × (Z × U) ↦ (q.1, q.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have hm2 : Measurable (fun p : (Z × X) × U ↦ (p.1, (p.1.1, p.2))) :=
          measurable_fst.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        have hmap_Q : P_ZX ⊗ₘ Q =
            (P_ZX ⊗ₘ Q_joint).map (fun q : (Z × X) × (Z × U) ↦ (q.1, q.2.2)) := by
          ext s hs
          rw [Measure.compProd_apply hs, Measure.map_apply hm1 hs,
            Measure.compProd_apply (hm1 hs)]
          refine lintegral_congr fun zx ↦ ?_
          rw [Kernel.map_apply _ measurable_snd,
            Measure.map_apply measurable_snd (hs.preimage measurable_prodMk_left)]
          rfl
        rw [compProd_blockTriangularEncoder_eq_map P_ZX Q, hmap_Q, Measure.map_map hm2 hm1]
        calc
          (P_ZX ⊗ₘ Q_joint).map ((fun p : (Z × X) × U ↦ (p.1, (p.1.1, p.2))) ∘
              (fun q : (Z × X) × (Z × U) ↦ (q.1, q.2.2)))
              = (P_ZX ⊗ₘ Q_joint).map id :=
            Measure.map_congr (hae_diag.mono fun q hq ↦ by
              ext <;> simp [hq])
          _ = P_ZX ⊗ₘ Q_joint := Measure.map_id
      have hQ_marg : aggregatedLatentPosterior P_ZX Q = P_Z.prod P_U := by
        rw [aggregatedLatentPosterior_def, ← Measure.snd_compProd P_ZX (blockTriangularEncoder Q),
          hjoint_eq, Measure.snd_compProd, hQj_marg]
      calc
        ⨅ (Q' : Kernel (Z × X) U) (_ : IsMarkovKernel Q')
            (_ : aggregatedLatentPosterior P_ZX Q' = P_Z.prod P_U),
            ∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q')
            ≤ ∫⁻ p : (Z × X) × U, c_X (p.1.2, G_bar_X (p.1.1, p.2)) ∂(P_ZX ⊗ₘ Q) :=
          iInf_le_of_le Q (iInf_le_of_le hQ_markov (iInf_le_of_le hQ_marg le_rfl))
        _ = ∫⁻ q : (Z × X) × (Z × U),
              MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
              ∂(P_ZX ⊗ₘ blockTriangularEncoder Q) :=
          (lintegral_fiberedCost_blockTriangularEncoder P_ZX Q hGbar hcX.measurable).symm
        _ = ∫⁻ q : (Z × X) × (Z × U),
              MeasureTheory.fiberedCost (Z := Z) c_X (q.1, latentLiftMap G_bar_X q.2)
              ∂(P_ZX ⊗ₘ Q_joint) := by
          rw [hjoint_eq]

/-- **Remark 3 (Compositional reparametrization).**
Substituting `G_bar_X = G_X ∘ (G_Y_star × Id_U)` (`compositionalReparam G_X G_Y_star`) into
Theorem 1 yields the compositional conditional representation. -/
theorem cwae_compositional_reparam_eq
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {Phi_Y_star : Y → Z} (hPhi : Measurable Phi_Y_star)
    (hPZ : encodedLatentDist Phi_Y_star P_YX = P_Z)
    {G_Y_star : Z → Y} (hGY : Measurable G_Y_star)
    {G_X : Y × U → X} (hGX : Measurable G_X)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X) :
    latentConditionalOTCost c_X P_YX P_U (compositionalReparam G_X G_Y_star) Phi_Y_star =
      ⨅ (Q : Kernel (Z × X) U) (_ : IsMarkovKernel Q)
        (_ : aggregatedLatentPosterior (encodedJointDist Phi_Y_star P_YX) Q = P_Z.prod P_U),
        ∫⁻ p : (Z × X) × U, c_X (p.1.2, G_X (G_Y_star p.1.1, p.2))
          ∂((encodedJointDist Phi_Y_star P_YX) ⊗ₘ Q) := by
  have hGbar : Measurable (compositionalReparam G_X G_Y_star) :=
    hGX.comp ((hGY.comp measurable_fst).prodMk measurable_snd)
  exact cwae_latentConditionalOTCost_eq_iInf hPhi hPZ hGbar hcX

end MainCWAETheorem

section ArchitecturalVariantsAndExample

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

omit [MeasurableSpace Z] in
/-- **Section 4.1 CWAE1/2/3 sampler coincidence:** under compositional reparametrization
`G_bar_X_star = compositionalReparam G_X_star G_Y_star`, whenever `G_Y_star (Phi_Y_star y) = y`
for `P_Y`-almost every `y`, the CWAE1/3 conditional sampler coincides `P_Y`-almost everywhere
with the CWAE2 conditional sampler `G_X_star (y, ·) # P_U`. -/
theorem cwae13ConditionalSampler_ae_eq_cwae2 {P_Y : Measure Y} {P_U : Measure U}
    {G_Y_star : Z → Y} {G_X_star : Y × U → X} {Phi_Y_star : Y → Z}
    (hinv : ∀ᵐ y ∂P_Y, G_Y_star (Phi_Y_star y) = y) :
    ∀ᵐ y ∂P_Y,
      cwae13ConditionalSampler (compositionalReparam G_X_star G_Y_star) Phi_Y_star P_U y =
        cwae2ConditionalSampler G_X_star P_U y := by
  refine hinv.mono fun y hy ↦ ?_
  simp [cwae13ConditionalSampler_def, cwae2ConditionalSampler_def,
    nonCompositionalConditionalSampler_def, compositionalConditionalSampler_def,
    compositionalReparam_apply, hy]

/-- Concrete real-valued joint measure on `ℝ × ℝ` generated by the identity observation map
`G_Y_dag = id` and additive conditional transport `G_X_dag (y, u) = y + u`. -/
noncomputable def realAffineTestJoint : Measure (ℝ × ℝ) :=
  ((Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))).map
    (blockTriangularMap id fun yu : ℝ × ℝ ↦ yu.1 + yu.2)

/-- Definitional unfolding of `realAffineTestJoint`. -/
lemma realAffineTestJoint_def :
    realAffineTestJoint =
      ((Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))).map
        (blockTriangularMap id fun yu : ℝ × ℝ ↦ yu.1 + yu.2) := by
  rfl

/-- Non-vacuity witness on `ℝ`: `realAffineTestJoint` satisfies both Assumption 1 and
Assumption 2 (`HasInvertibleLowDimRep`) with full-measure support `Set.univ`. -/
theorem realAffineTest_hasInvertibleLowDimRep :
    HasInvertibleLowDimRep realAffineTestJoint
      (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ))
      id (fun yu : ℝ × ℝ ↦ yu.1 + yu.2) id := by
  refine ⟨⟨measurable_id, measurable_fst.add measurable_snd, rfl⟩, measurable_id,
    Set.univ, MeasurableSet.univ, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hprob : IsProbabilityMeasure
      ((Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))) := inferInstance
  have hmap_prob : IsProbabilityMeasure realAffineTestJoint :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_blockTriangularMap measurable_id
        (measurable_fst.add measurable_snd)).aemeasurable).mpr hprob
  rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

end ArchitecturalVariantsAndExample

end Papers.arxiv_2604_02644
