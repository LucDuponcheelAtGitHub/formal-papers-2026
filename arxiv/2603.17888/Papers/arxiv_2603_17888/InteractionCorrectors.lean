module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_17888.InteractionAveraging

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Explicit Eckhaus--Sanchez-Palencia Correctors for the Maxwell--Bloch Interaction Picture

Explicit near-identity trigonometric antiderivative correctors `intNorthCorrector` and
`intSphereCorrector` and their continuous spatial Fréchet derivatives, supplying the exact inputs
needed by `ODE.exists_exp_attracting_averaging_of_isHurwitzStable` in Section 6.2 of
A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations:
pure states* (`arXiv:2603.17888v5`, 2026-03-30).

## Main declarations

- `intNorthTrigDA`, `intNorthTrigDB`, `intNorthCorrector`, `intNorthCorrectorFDeriv`,
  `hasFDerivAt_uncurry_intNorthCorrector`, `exists_bounds_intNorthCorrector`.
- `SphereState`, `intSphereTrigDA`, `intSphereTrigDB`, `intSphereCorrector`,
  `intSphereCorrectorFDeriv`, `withRatio_intSphereCorrector`, `withRatio_intSphereCorrectorFDeriv`,
  `hasFDerivAt_uncurry_intSphereCorrector`, `exists_bounds_intSphereCorrector`.

## Source correspondence

- Supports Theorem `\ref{t1}`(iii) (Section `\ref{sing}`) via explicit `ODE.trigAntideriv`
  correctors on `ℂ × ℂ` and `ℂ × ℝ³`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

section EckhausCorrectors

/-! #### Explicit Eckhaus Correctors (`intNorthCorrector`, `intSphereCorrector`) and `FDeriv` -/

/-- Real-linear continuous operator of left complex multiplication by `c`. -/
noncomputable def cmulCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  { toFun := fun z ↦ c * z, map_add' := mul_add c,
    map_smul' := fun (r : ℝ) z ↦ by simp [Complex.real_smul]; ring,
    cont := continuous_const.mul continuous_id }

@[simp] lemma cmulCLM_apply (c z : ℂ) : cmulCLM c z = c * z := rfl

private lemma hasFDerivAt_cmul_sq (c Q : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ c * z ^ 2) (cmulCLM (2 * c * Q)) Q := by
  have hd : HasDerivAt (fun z : ℂ ↦ c * z ^ 2) (2 * c * Q) Q :=
    (((hasDerivAt_id Q).pow 2).const_mul c).congr_deriv (by simp; ring)
  refine (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by simp [cmulCLM, smul_eq_mul]; ring)

private lemma hasFDerivAt_conj_div_normSq_add_one (Q : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ starRingEnd ℂ z / ((‖z‖ ^ 2 + 1 : ℝ) : ℂ))
      ((-(‖Q‖ ^ 2 + 1)⁻¹ ^ 2 • ((2 * Q.re) • Complex.reCLM +
        (2 * Q.im) • Complex.imCLM)).smulRight (starRingEnd ℂ Q) +
        (‖Q‖ ^ 2 + 1)⁻¹ • Complex.conjCLE.toContinuousLinearMap) Q := by
  have hnorm : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2 + 1)
      ((2 * Q.re) • Complex.reCLM + (2 * Q.im) • Complex.imCLM) Q := by
    have h := (((Complex.reCLM.hasFDerivAt (x := Q)).pow 2).add
      ((Complex.imCLM.hasFDerivAt (x := Q)).pow 2)).add_const (1 : ℝ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq])).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [smul_eq_mul])
  have hinv : HasFDerivAt (fun z : ℂ ↦ (‖z‖ ^ 2 + 1)⁻¹)
      (-(‖Q‖ ^ 2 + 1)⁻¹ ^ 2 • ((2 * Q.re) • Complex.reCLM + (2 * Q.im) • Complex.imCLM)) Q :=
    ((hasDerivAt_inv (by positivity : ‖Q‖ ^ 2 + 1 ≠ 0)).hasFDerivAt.comp Q hnorm).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [smul_eq_mul]; ring)
  refine (hinv.smul (Complex.conjCLE.hasFDerivAt (x := Q))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [Complex.real_smul, div_eq_inv_mul])
    |>.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp [smul_eq_mul]; ring)

/-- Real Fréchet derivative of `z ↦ conj z / (‖z‖² + 1)` at `Q`. -/
noncomputable def ddivCLM (Q : ℂ) : ℂ →L[ℝ] ℂ :=
  (-(‖Q‖ ^ 2 + 1)⁻¹ ^ 2 • ((2 * Q.re) • Complex.reCLM + (2 * Q.im) • Complex.imCLM)).smulRight
    (starRingEnd ℂ Q) + (‖Q‖ ^ 2 + 1)⁻¹ • Complex.conjCLE.toContinuousLinearMap

/-- Real Fréchet derivative of the `2Ω` North Pole trigonometric mode coefficient at `Y`. -/
noncomputable def northTrigDInl (c₁ c₂ c₃ : ℂ) (sgn : ℝ) (res : ℂ) (Y : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  let dfst : (ℂ × ℂ) →L[ℝ] ℂ :=
    ((cmulCLM c₁).comp Complex.conjCLE.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ) -
    ((cmulCLM c₂).comp (ddivCLM Y.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let dmul : (ℂ × ℂ) →L[ℝ] ℂ :=
    (cmulCLM (Y.2 ^ 2)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      (cmulCLM (2 * (Y.1 + res) * Y.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let dsnd : (ℂ × ℂ) →L[ℝ] ℂ := (cmulCLM c₃).comp
    ((Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) + sgn • dmul)
  dfst.prod dsnd

/-- Spatial Fréchet derivative `da_i` of `intNorthTrigA` on `ℂ × ℂ`. -/
noncomputable def intNorthTrigDA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → ℂ × ℂ → ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
  | Sum.inl () => northTrigDInl ((P.γ₁ / 2 : ℝ) : ℂ) ((P.vka₁ / 2 : ℝ) : ℂ)
      (-((P.b₁ / 2 : ℝ) : ℂ)) 1 pumping.resAmp
  | Sum.inr (Sum.inl k) => fun Y ↦ (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod
      ((cmulCLM (2 * (-((P.b₁ / 2 : ℝ) : ℂ) * pumping.amps k) * Y.2)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ))
  | Sum.inr (Sum.inr k) => fun Y ↦ (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod
      ((cmulCLM (2 * (-((P.b₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ (pumping.amps k)) * Y.2)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- Spatial Fréchet derivative `db_i` of `intNorthTrigB` on `ℂ × ℂ`. -/
noncomputable def intNorthTrigDB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → ℂ × ℂ → ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
  | Sum.inl () => northTrigDInl (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I)
      (((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I) (-(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ))) (-1)
      pumping.resAmp
  | Sum.inr (Sum.inl k) => fun Y ↦ (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod
      ((cmulCLM (2 * (Complex.I * ((P.b₁ / 2 : ℝ) : ℂ) * pumping.amps k) * Y.2)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ))
  | Sum.inr (Sum.inr k) => fun Y ↦ (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod
      ((cmulCLM (2 * (-(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
        starRingEnd ℂ (pumping.amps k)) * Y.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

private lemma hasFDerivAt_northQuad (c₀ c₁ : ℂ) (Y : ℂ × ℂ) :
    HasFDerivAt (fun Z : ℂ × ℂ ↦ (0, c₀ + c₁ * Z.2 ^ 2))
      ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod ((cmulCLM (2 * c₁ * Y.2)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ))) Y :=
  (hasFDerivAt_const (0 : ℂ) Y).prodMk
    ((((hasFDerivAt_const c₀ Y).add ((hasFDerivAt_cmul_sq c₁ Y.2).comp Y
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)).congr_fderiv
      (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))

private lemma hasFDerivAt_northInl (c₁ c₂ c₃ : ℂ) (sgn : ℝ) (res : ℂ) (Y : ℂ × ℂ) :
    HasFDerivAt (fun Z : ℂ × ℂ ↦ (c₁ * starRingEnd ℂ Z.1 -
        c₂ * (starRingEnd ℂ Z.2 / ((‖Z.2‖ ^ 2 + 1 : ℝ) : ℂ)),
        c₃ * (starRingEnd ℂ (Z.1 + res) + sgn • ((Z.1 + res) * Z.2 ^ 2))))
      (northTrigDInl c₁ c₂ c₃ sgn res Y) Y := by
  have hdiv : HasFDerivAt (fun Z : ℂ × ℂ ↦ starRingEnd ℂ Z.2 / ((‖Z.2‖ ^ 2 + 1 : ℝ) : ℂ))
      ((ddivCLM Y.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) Y :=
    (hasFDerivAt_conj_div_normSq_add_one Y.2).comp Y (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
  have hconj1 := Complex.conjCLE.hasFDerivAt.comp Y (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have hfst : HasFDerivAt (fun Z : ℂ × ℂ ↦ c₁ * starRingEnd ℂ Z.1 -
      c₂ * (starRingEnd ℂ Z.2 / ((‖Z.2‖ ^ 2 + 1 : ℝ) : ℂ)))
      (((cmulCLM c₁).comp Complex.conjCLE.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ) -
        ((cmulCLM c₂).comp (ddivCLM Y.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) Y :=
    (((cmulCLM c₁).hasFDerivAt.comp Y hconj1).sub
      ((cmulCLM c₂).hasFDerivAt.comp Y hdiv)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [cmulCLM])
  have hM := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt (x := Y) |>.add_const res
  have hQ2 := (hasFDerivAt_cmul_sq 1 Y.2).comp Y (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
  have hmul : HasFDerivAt (fun Z : ℂ × ℂ ↦ (Z.1 + res) * (1 * Z.2 ^ 2))
      ((cmulCLM (Y.2 ^ 2)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
        (cmulCLM (2 * (Y.1 + res) * Y.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) Y :=
    (hM.mul hQ2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp [cmulCLM, smul_eq_mul]; ring)
  have hsnd : HasFDerivAt (fun Z : ℂ × ℂ ↦ c₃ *
      (starRingEnd ℂ (Z.1 + res) + sgn • ((Z.1 + res) * Z.2 ^ 2)))
      ((cmulCLM c₃).comp ((Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ)) + sgn •
          ((cmulCLM (Y.2 ^ 2)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
            (cmulCLM (2 * (Y.1 + res) * Y.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) Y :=
    (((cmulCLM c₃).hasFDerivAt.comp Y ((Complex.conjCLE.hasFDerivAt.comp Y hM).add
      (hmul.const_smul sgn))).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [cmulCLM])
  exact hfst.prodMk hsnd

private lemma hasFDerivAt_intNorthTrigA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) (Y : ℂ × ℂ) :
    HasFDerivAt (intNorthTrigA P pumping i) (intNorthTrigDA P pumping i Y) Y := by
  rcases i with u | (k | k)
  · cases u
    refine (hasFDerivAt_northInl ((P.γ₁ / 2 : ℝ) : ℂ) ((P.vka₁ / 2 : ℝ) : ℂ)
      (-((P.b₁ / 2 : ℝ) : ℂ)) 1 pumping.resAmp Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); simp only [intNorthTrigA_inl, one_smul]
  · refine (hasFDerivAt_northQuad (-((P.b₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ (pumping.amps k))
      (-((P.b₁ / 2 : ℝ) : ℂ) * pumping.amps k) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); simp only [intNorthTrigA_inr_inl]; ring
  · refine (hasFDerivAt_northQuad (-((P.b₁ / 2 : ℝ) : ℂ) * pumping.amps k)
      (-((P.b₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ (pumping.amps k)) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); simp only [intNorthTrigA_inr_inr]; ring

private lemma hasFDerivAt_intNorthTrigB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) (Y : ℂ × ℂ) :
    HasFDerivAt (intNorthTrigB P pumping i) (intNorthTrigDB P pumping i Y) Y := by
  rcases i with u | (k | k)
  · cases u
    refine (hasFDerivAt_northInl (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I)
      (((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I) (-(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ))) (-1)
      pumping.resAmp Y).congr_of_eventuallyEq (Eventually.of_forall fun Z ↦ ?_)
    simp only [intNorthTrigB_inl, neg_smul, one_smul, sub_eq_add_neg]
  · refine (hasFDerivAt_northQuad
      (-(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) * starRingEnd ℂ (pumping.amps k))
      (Complex.I * ((P.b₁ / 2 : ℝ) : ℂ) * pumping.amps k) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); simp only [intNorthTrigB_inr_inl]; ring
  · refine (hasFDerivAt_northQuad (Complex.I * ((P.b₁ / 2 : ℝ) : ℂ) * pumping.amps k)
      (-(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) * starRingEnd ℂ (pumping.amps k))
      Y).congr_of_eventuallyEq (Eventually.of_forall fun Z ↦ ?_)
    simp only [intNorthTrigB_inr_inr]; ring

/-- Explicit `ODE.trigAntideriv` corrector for `northIntField` (`ℂ × ℂ`). -/
noncomputable def intNorthCorrector (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    ℝ → (ℂ × ℂ) → (ℂ × ℂ) :=
  ODE.trigAntideriv (intNorthTrigA P pumping) (intNorthTrigB P pumping)
    (intTrigFreq P.Ω pumping.freqs)

/-- Spatial Fréchet derivative of `intNorthCorrector`. -/
noncomputable def intNorthCorrectorFDeriv (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    ℝ → (ℂ × ℂ) → ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
  ODE.trigAntiderivFDeriv (intNorthTrigDA P pumping) (intNorthTrigDB P pumping)
    (intTrigFreq P.Ω pumping.freqs)

/-- Space-time Fréchet derivative of `Function.uncurry (intNorthCorrector P pumping)`. -/
theorem hasFDerivAt_uncurry_intNorthCorrector {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (t : ℝ) (Y : ℂ × ℂ) :
    HasFDerivAt (Function.uncurry (intNorthCorrector P pumping))
      ((ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).smulRight
        (northIntField P pumping.eval t Y - avgResField P pumping.resAmp Y) +
        (intNorthCorrectorFDeriv P pumping t Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)))
      (t, Y) := by
  have h := ODE.hasFDerivAt_uncurry_trigAntideriv (t := t) (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (fun i ↦ hasFDerivAt_intNorthTrigA P pumping i Y)
    (fun i ↦ hasFDerivAt_intNorthTrigB P pumping i Y)
  refine h.congr_fderiv ?_; congr 2; rw [northIntField_sub_avgResField_eq_trigSum hres pumping t Y]
  abel

private lemma continuous_cmulCLM : Continuous cmulCLM := by
  have heq : cmulCLM = (ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) := by ext c z; rfl
  rw [heq]; exact ContinuousLinearMap.continuous _

private lemma continuous_clm_prod {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → (E →L[ℝ] F)} {g : X → (E →L[ℝ] G)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ (f x).prod (g x) := by
  have heq : (fun x ↦ (f x).prod (g x)) = fun x ↦
      (ContinuousLinearMap.inl ℝ F G).comp (f x) + (ContinuousLinearMap.inr ℝ F G).comp (g x) := by
    funext x; ext v <;> simp
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E F (F × G)
      (ContinuousLinearMap.inl ℝ F G)).continuous.comp hf).add
    ((ContinuousLinearMap.compL ℝ E G (F × G)
      (ContinuousLinearMap.inr ℝ F G)).continuous.comp hg)

private lemma continuous_clm_comp {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → (F →L[ℝ] G)} {g : X → (E →L[ℝ] F)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ (f x).comp (g x) :=
  (ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.continuous.comp (hf.prodMk hg)

private lemma continuous_ddivCLM : Continuous ddivCLM := by
  have hne : ∀ Q : ℂ, ‖Q‖ ^ 2 + 1 ≠ 0 :=
    fun Q ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  have h1 : Continuous fun Q : ℂ ↦ -(‖Q‖ ^ 2 + 1)⁻¹ ^ 2 •
      ((2 * Q.re) • Complex.reCLM + (2 * Q.im) • Complex.imCLM) :=
    ((continuous_id.norm.pow 2 |>.add continuous_const).inv₀ hne |>.pow 2 |>.neg).smul
      (((continuous_const.mul Complex.continuous_re).smul continuous_const).add
        ((continuous_const.mul Complex.continuous_im).smul continuous_const))
  have h2 : Continuous fun Q : ℂ ↦ (‖Q‖ ^ 2 + 1)⁻¹ • Complex.conjCLE.toContinuousLinearMap :=
    ((continuous_id.norm.pow 2 |>.add continuous_const).inv₀ hne).smul continuous_const
  exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ).isBoundedBilinearMap.continuous.comp
    (h1.prodMk Complex.continuous_conj)).add h2

private lemma continuous_northTrigDInl (c₁ c₂ c₃ : ℂ) (sgn : ℝ) (res : ℂ) :
    Continuous (northTrigDInl c₁ c₂ c₃ sgn res) := by
  have hf : Continuous fun Y : ℂ × ℂ ↦ Y.1 := continuous_fst
  have hs : Continuous fun Y : ℂ × ℂ ↦ Y.2 := continuous_snd
  refine continuous_clm_prod
    (continuous_const.sub (continuous_clm_comp (continuous_clm_comp
      (continuous_const : Continuous fun _ : ℂ × ℂ ↦ cmulCLM c₂)
      (continuous_ddivCLM.comp hs)) continuous_const))
    (continuous_clm_comp (continuous_const : Continuous fun _ : ℂ × ℂ ↦ cmulCLM c₃)
      (continuous_const.add ((continuous_const : Continuous fun _ : ℂ × ℂ ↦ sgn).smul
        ((continuous_clm_comp (continuous_cmulCLM.comp (hs.pow 2)) continuous_const).add
          (continuous_clm_comp (continuous_cmulCLM.comp ((continuous_const.mul
            (hf.add continuous_const)).mul hs)) continuous_const)))))


private lemma continuous_intNorthTrigDA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intNorthTrigDA P pumping i) := by
  have hs : Continuous fun Y : ℂ × ℂ ↦ Y.2 := continuous_snd
  rcases i with ⟨⟨⟩⟩ | (k | k) <;> dsimp [intNorthTrigDA]
  · exact continuous_northTrigDInl _ _ _ _ _
  · exact continuous_clm_prod continuous_const
      (continuous_clm_comp (continuous_cmulCLM.comp (continuous_const.mul hs)) continuous_const)
  · exact continuous_clm_prod continuous_const
      (continuous_clm_comp (continuous_cmulCLM.comp (continuous_const.mul hs)) continuous_const)

private lemma continuous_intNorthTrigDB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intNorthTrigDB P pumping i) := by
  have hs : Continuous fun Y : ℂ × ℂ ↦ Y.2 := continuous_snd
  rcases i with ⟨⟨⟩⟩ | (k | k) <;> dsimp [intNorthTrigDB]
  · exact continuous_northTrigDInl _ _ _ _ _
  · exact continuous_clm_prod continuous_const
      (continuous_clm_comp (continuous_cmulCLM.comp (continuous_const.mul hs)) continuous_const)
  · exact continuous_clm_prod continuous_const
      (continuous_clm_comp (continuous_cmulCLM.comp (continuous_const.mul hs)) continuous_const)

private lemma exists_bounds_trigAntideriv_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {ι : Type*} [Fintype ι] {a b : ι → E → E}
    {da db : ι → E → (E →L[ℝ] E)} {ν : ι → ℝ} (_hν : ∀ i, ν i ≠ 0)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    (hda : ∀ i, Continuous (da i)) (hdb : ∀ i, Continuous (db i)) (R : ℝ) :
    (∃ M₀ ≥ (0 : ℝ), ∀ t : ℝ, ∀ Y ∈ closedBall (0 : E) R,
      ‖ODE.trigAntideriv a b ν t Y‖ ≤ M₀) ∧
    (∃ M₁ ≥ (0 : ℝ), ∀ t : ℝ, ∀ Y ∈ closedBall (0 : E) R,
      ‖ODE.trigAntiderivFDeriv da db ν t Y‖ ≤ M₁) := by
  obtain ⟨Ma, hMa⟩ := Classical.axiom_of_choice fun i ↦
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (ha i).continuousOn
  obtain ⟨Mb, hMb⟩ := Classical.axiom_of_choice fun i ↦
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (hb i).continuousOn
  obtain ⟨Mda, hdaB⟩ := Classical.axiom_of_choice fun i ↦
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (hda i).continuousOn
  obtain ⟨Mdb, hdbB⟩ := Classical.axiom_of_choice fun i ↦
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (hdb i).continuousOn
  exact ⟨⟨max 0 (∑ i, (Ma i + Mb i) / |ν i|), le_max_left _ _,
      fun t Y hY ↦ (ODE.norm_trigAntideriv_le hMa hMb t hY).trans (le_max_right _ _)⟩,
    ⟨max 0 (∑ i, (Mda i + Mdb i) / |ν i|), le_max_left _ _,
      fun t Y hY ↦ (ODE.norm_trigAntiderivFDeriv_le hdaB hdbB t hY).trans (le_max_right _ _)⟩⟩

/-- Uniform norm & derivative bounds for `intNorthCorrector` on `closedBall 0 R`. -/
theorem exists_bounds_intNorthCorrector {P : MBEParams} (pumping : QuasiperiodicPumping P.Ω)
    (R : ℝ) :
    (∃ M₀ ≥ (0 : ℝ), ∀ t : ℝ, ∀ Y ∈ closedBall (0 : ℂ × ℂ) R,
      ‖intNorthCorrector P pumping t Y‖ ≤ M₀) ∧
    (∃ M₁ ≥ (0 : ℝ), ∀ t : ℝ, ∀ Y ∈ closedBall (0 : ℂ × ℂ) R,
      ‖intNorthCorrectorFDeriv P pumping t Y‖ ≤ M₁) :=
  exists_bounds_trigAntideriv_on_closedBall (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (continuous_intNorthTrigA P pumping) (continuous_intNorthTrigB P pumping)
    (continuous_intNorthTrigDA P pumping) (continuous_intNorthTrigDB P pumping) R

/-- Ambient real state space `ℂ × ℝ³` carrying `(𝔐, 𝔷)`. -/
abbrev SphereState := ℂ × EuclideanSpace ℝ (Fin 3)
/-- Standard Euclidean basis vector `e_j` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def e3 (j : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ j
private lemma toLp3_eq_sum (x₀ x₁ x₂ : ℝ) :
    WithLp.toLp 2 ![x₀, x₁, x₂] = x₀ • e3 0 + x₁ • e3 1 + x₂ • e3 2 := by
  ext j; fin_cases j <;> simp [e3]
/-- Continuous projection onto `Re 𝔐` on `SphereState`. -/
noncomputable def reFst : SphereState →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3)))
/-- Continuous projection onto `Im 𝔐` on `SphereState`. -/
noncomputable def imFst : SphereState →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3)))
/-- Continuous projection onto the `j`-th coordinate of `𝔷` on `SphereState`. -/
noncomputable def projSnd (j : Fin 3) : SphereState →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3)))

/-- Real-linear Maxwell component derivative in the `2Ω` sphere corrector mode. -/
noncomputable def sphereFstD (c₁ c₂ : ℂ) : SphereState →L[ℝ] ℂ :=
  ((cmulCLM c₁).comp Complex.conjCLE.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ ℂ _) -
  (cmulCLM c₂).comp (Complex.ofRealCLM.comp (projSnd 0) -
    (cmulCLM Complex.I).comp (Complex.ofRealCLM.comp (projSnd 1)))

/-- Real-linear Bloch component derivative in the non-resonant sphere corrector modes. -/
noncomputable def sphereLinD (a₀ a₁ b₀ b₁ : ℝ) : SphereState →L[ℝ] SphereState :=
  (0 : SphereState →L[ℝ] ℂ).prod ((a₀ • projSnd 2).smulRight (e3 0) +
    (a₁ • projSnd 2).smulRight (e3 1) + (b₀ • projSnd 0 + b₁ • projSnd 1).smulRight (e3 2))

/-- Spatial Fréchet derivative `da_i` of `intSphereTrigA` on `ℂ × ℝ³`. -/
noncomputable def intSphereTrigDA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → SphereState → (SphereState →L[ℝ] SphereState)
  | Sum.inl () => fun Y ↦
      let d0 : SphereState →L[ℝ] ℝ :=
        P.b₁ • (Y.2 2 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 2)
      let d1 : SphereState →L[ℝ] ℝ :=
        (-P.b₁) • (Y.2 2 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 2)
      let d2 : SphereState →L[ℝ] ℝ := (-P.b₁) •
        ((Y.2 0 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 0) -
         (Y.2 1 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 1))
      (sphereFstD ((P.γ₁ / 2 : ℝ) : ℂ) ((P.vka₁ / 4 : ℝ) : ℂ)).prod
        (d0.smulRight (e3 0) + d1.smulRight (e3 1) + d2.smulRight (e3 2))
  | Sum.inr (Sum.inl k) => fun _ ↦ sphereLinD (P.b₁ * (pumping.amps k).re)
      (-P.b₁ * (pumping.amps k).im) (-P.b₁ * (pumping.amps k).re) (P.b₁ * (pumping.amps k).im)
  | Sum.inr (Sum.inr k) => fun _ ↦ sphereLinD (P.b₁ * (pumping.amps k).re)
      (P.b₁ * (pumping.amps k).im) (-P.b₁ * (pumping.amps k).re) (-P.b₁ * (pumping.amps k).im)

/-- Spatial Fréchet derivative `db_i` of `intSphereTrigB` on `ℂ × ℝ³`. -/
noncomputable def intSphereTrigDB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → SphereState → (SphereState →L[ℝ] SphereState)
  | Sum.inl () => fun Y ↦
      let d0 : SphereState →L[ℝ] ℝ :=
        P.b₁ • (Y.2 2 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 2)
      let d1 : SphereState →L[ℝ] ℝ :=
        P.b₁ • (Y.2 2 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 2)
      let d2 : SphereState →L[ℝ] ℝ := (-P.b₁) •
        ((Y.2 0 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 0) +
         (Y.2 1 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 1))
      (sphereFstD (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I)
          (((P.vka₁ / 4 : ℝ) : ℂ) * Complex.I)).prod
        (d0.smulRight (e3 0) + d1.smulRight (e3 1) + d2.smulRight (e3 2))
  | Sum.inr (Sum.inl k) => fun _ ↦ sphereLinD (P.b₁ * (pumping.amps k).im)
      (P.b₁ * (pumping.amps k).re) (-P.b₁ * (pumping.amps k).im) (-P.b₁ * (pumping.amps k).re)
  | Sum.inr (Sum.inr k) => fun _ ↦ sphereLinD (P.b₁ * (pumping.amps k).im)
      (-P.b₁ * (pumping.amps k).re) (-P.b₁ * (pumping.amps k).im) (P.b₁ * (pumping.amps k).re)

private lemma hasFDerivAt_sphereFst (c₁ c₂ : ℂ) (Y : SphereState) :
    HasFDerivAt (fun Z : SphereState ↦ c₁ * starRingEnd ℂ Z.1 -
        c₂ * ((Z.2 0 : ℂ) - Complex.I * (Z.2 1 : ℂ))) (sphereFstD c₁ c₂) Y := by
  refine (((cmulCLM c₁).hasFDerivAt.comp Y (Complex.conjCLE.hasFDerivAt.comp Y
      (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt)).sub
    ((cmulCLM c₂).hasFDerivAt.comp Y ((Complex.ofRealCLM.hasFDerivAt.comp Y
      (projSnd 0).hasFDerivAt).sub ((cmulCLM Complex.I).hasFDerivAt.comp Y
      (Complex.ofRealCLM.hasFDerivAt.comp Y (projSnd 1).hasFDerivAt))))).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [sphereFstD, cmulCLM, projSnd]

private lemma hasFDerivAt_sphereLin (a₀ a₁ b₀ b₁ : ℝ) (Y : SphereState) :
    HasFDerivAt (fun Z : SphereState ↦
        ((0 : ℂ), WithLp.toLp 2 ![a₀ * Z.2 2, a₁ * Z.2 2, b₀ * Z.2 0 + b₁ * Z.2 1]))
      (sphereLinD a₀ a₁ b₀ b₁) Y := by
  let L : SphereState →L[ℝ] EuclideanSpace ℝ (Fin 3) := (a₀ • projSnd 2).smulRight (e3 0) +
    (a₁ • projSnd 2).smulRight (e3 1) + (b₀ • projSnd 0 + b₁ • projSnd 1).smulRight (e3 2)
  refine (hasFDerivAt_const (0 : ℂ) Y).prodMk (L.hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun Z ↦ ?_))
  dsimp only; rw [toLp3_eq_sum]; ext j; fin_cases j <;> simp [L, e3, projSnd]

private lemma hasFDerivAt_intSphereTrigA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) (Y : SphereState) :
    HasFDerivAt (intSphereTrigA P pumping i) (intSphereTrigDA P pumping i Y) Y := by
  have hpj (j : Fin 3) : HasFDerivAt (fun Z : SphereState ↦ Z.2 j) (projSnd j) Y :=
    (projSnd j).hasFDerivAt
  rcases i with u | (k | k)
  · cases u; simp only [intSphereTrigDA]
    have hre : HasFDerivAt (fun Z : SphereState ↦ Z.1.re + pumping.resAmp.re) reFst Y :=
      reFst.hasFDerivAt.add_const _
    have him : HasFDerivAt (fun Z : SphereState ↦ Z.1.im + pumping.resAmp.im) imFst Y :=
      imFst.hasFDerivAt.add_const _
    have hm0 : HasFDerivAt (fun Z : SphereState ↦ P.b₁ * ((Z.1.re + pumping.resAmp.re) * Z.2 2))
        (P.b₁ • (Y.2 2 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 2)) Y :=
      ((hre.mul (hpj 2)).const_mul P.b₁).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by simp [reFst, projSnd]; ring)
    have hm1 : HasFDerivAt (fun Z : SphereState ↦
        (-P.b₁) * ((Z.1.im + pumping.resAmp.im) * Z.2 2))
        ((-P.b₁) • (Y.2 2 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 2)) Y :=
      ((him.mul (hpj 2)).const_mul (-P.b₁)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by simp [imFst, projSnd]; ring)
    have hm2 : HasFDerivAt (fun Z : SphereState ↦
        (-P.b₁) * ((Z.1.re + pumping.resAmp.re) * Z.2 0 -
          (Z.1.im + pumping.resAmp.im) * Z.2 1))
        ((-P.b₁) • ((Y.2 0 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 0) -
          (Y.2 1 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 1))) Y :=
      (((hre.mul (hpj 0)).sub (him.mul (hpj 1))).const_mul (-P.b₁)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by
          simp only [smul_apply, sub_apply, add_apply, reFst, imFst, projSnd,
            ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
            Complex.imCLM_apply]
          dsimp; ring)
    have hsnd : HasFDerivAt (fun Z : SphereState ↦ WithLp.toLp 2
        ![P.b₁ * (Z.1.re + pumping.resAmp.re) * Z.2 2,
          -P.b₁ * (Z.1.im + pumping.resAmp.im) * Z.2 2,
          -P.b₁ * ((Z.1.re + pumping.resAmp.re) * Z.2 0 -
            (Z.1.im + pumping.resAmp.im) * Z.2 1)])
        ((P.b₁ • (Y.2 2 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 2)).smulRight (e3 0) +
          ((-P.b₁) • (Y.2 2 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 2)).smulRight
            (e3 1) +
          ((-P.b₁) • ((Y.2 0 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 0) -
            (Y.2 1 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 1))).smulRight
            (e3 2)) Y :=
      (((hm0.smul_const (e3 0)).add (hm1.smul_const (e3 1))).add
        (hm2.smul_const (e3 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun Z ↦ by
          dsimp only; ext j; fin_cases j <;> simp [e3]
          · ring
          · ring)
    exact (hasFDerivAt_sphereFst ((P.γ₁ / 2 : ℝ) : ℂ) ((P.vka₁ / 4 : ℝ) : ℂ) Y).prodMk hsnd
  · simp only [intSphereTrigDA]
    refine (hasFDerivAt_sphereLin (P.b₁ * (pumping.amps k).re) (-P.b₁ * (pumping.amps k).im)
      (-P.b₁ * (pumping.amps k).re) (P.b₁ * (pumping.amps k).im) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); ext <;> simp; ring
  · simp only [intSphereTrigDA]
    refine (hasFDerivAt_sphereLin (P.b₁ * (pumping.amps k).re) (P.b₁ * (pumping.amps k).im)
      (-P.b₁ * (pumping.amps k).re) (-P.b₁ * (pumping.amps k).im) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); ext <;> simp; ring

private lemma hasFDerivAt_intSphereTrigB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) (Y : SphereState) :
    HasFDerivAt (intSphereTrigB P pumping i) (intSphereTrigDB P pumping i Y) Y := by
  have hpj (j : Fin 3) : HasFDerivAt (fun Z : SphereState ↦ Z.2 j) (projSnd j) Y :=
    (projSnd j).hasFDerivAt
  rcases i with u | (k | k)
  · cases u; simp only [intSphereTrigDB]
    have hre : HasFDerivAt (fun Z : SphereState ↦ Z.1.re + pumping.resAmp.re) reFst Y :=
      reFst.hasFDerivAt.add_const _
    have him : HasFDerivAt (fun Z : SphereState ↦ Z.1.im + pumping.resAmp.im) imFst Y :=
      imFst.hasFDerivAt.add_const _
    have hm0 : HasFDerivAt (fun Z : SphereState ↦ P.b₁ * ((Z.1.im + pumping.resAmp.im) * Z.2 2))
        (P.b₁ • (Y.2 2 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 2)) Y :=
      ((him.mul (hpj 2)).const_mul P.b₁).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by simp [imFst, projSnd]; ring)
    have hm1 : HasFDerivAt (fun Z : SphereState ↦ P.b₁ * ((Z.1.re + pumping.resAmp.re) * Z.2 2))
        (P.b₁ • (Y.2 2 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 2)) Y :=
      ((hre.mul (hpj 2)).const_mul P.b₁).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by simp [reFst, projSnd]; ring)
    have hm2 : HasFDerivAt (fun Z : SphereState ↦
        (-P.b₁) * ((Z.1.im + pumping.resAmp.im) * Z.2 0 +
          (Z.1.re + pumping.resAmp.re) * Z.2 1))
        ((-P.b₁) • ((Y.2 0 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 0) +
          (Y.2 1 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 1))) Y :=
      (((him.mul (hpj 0)).add (hre.mul (hpj 1))).const_mul (-P.b₁)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by
          simp only [smul_apply, add_apply, reFst, imFst, projSnd,
            ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
            Complex.imCLM_apply]
          dsimp; ring)
    have hsnd : HasFDerivAt (fun Z : SphereState ↦ WithLp.toLp 2
        ![P.b₁ * (Z.1.im + pumping.resAmp.im) * Z.2 2,
          P.b₁ * (Z.1.re + pumping.resAmp.re) * Z.2 2,
          -P.b₁ * ((Z.1.im + pumping.resAmp.im) * Z.2 0 +
            (Z.1.re + pumping.resAmp.re) * Z.2 1)])
        ((P.b₁ • (Y.2 2 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 2)).smulRight (e3 0) +
          (P.b₁ • (Y.2 2 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 2)).smulRight (e3 1) +
          ((-P.b₁) • ((Y.2 0 • imFst + (Y.1.im + pumping.resAmp.im) • projSnd 0) +
            (Y.2 1 • reFst + (Y.1.re + pumping.resAmp.re) • projSnd 1))).smulRight
            (e3 2)) Y :=
      (((hm0.smul_const (e3 0)).add (hm1.smul_const (e3 1))).add
        (hm2.smul_const (e3 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun Z ↦ by
          dsimp only; ext j; fin_cases j <;> simp [e3]
          · ring
          · ring)
    exact (hasFDerivAt_sphereFst (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I)
      (((P.vka₁ / 4 : ℝ) : ℂ) * Complex.I) Y).prodMk hsnd
  · simp only [intSphereTrigDB]
    refine (hasFDerivAt_sphereLin (P.b₁ * (pumping.amps k).im) (P.b₁ * (pumping.amps k).re)
      (-P.b₁ * (pumping.amps k).im) (-P.b₁ * (pumping.amps k).re) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); ext <;> simp; ring
  · simp only [intSphereTrigDB]
    refine (hasFDerivAt_sphereLin (P.b₁ * (pumping.amps k).im) (-P.b₁ * (pumping.amps k).re)
      (-P.b₁ * (pumping.amps k).im) (P.b₁ * (pumping.amps k).re) Y).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_); ext <;> simp; ring

/-- Explicit `ODE.trigAntideriv` corrector for `sphereIntField` (`ℂ × ℝ³`). -/
noncomputable def intSphereCorrector (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    ℝ → SphereState → SphereState :=
  ODE.trigAntideriv (intSphereTrigA P pumping) (intSphereTrigB P pumping)
    (intTrigFreq P.Ω pumping.freqs)

/-- Spatial Fréchet derivative of `intSphereCorrector`. -/
noncomputable def intSphereCorrectorFDeriv (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    ℝ → SphereState → (SphereState →L[ℝ] SphereState) :=
  ODE.trigAntiderivFDeriv (intSphereTrigDA P pumping) (intSphereTrigDB P pumping)
    (intTrigFreq P.Ω pumping.freqs)

@[simp, grind =] lemma withRatio_intSphereCorrector (P : MBEParams)
    (pumping : QuasiperiodicPumping P.Ω) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r') :
    intSphereCorrector (P.withRatio p' r' hp' hr') pumping =
      intSphereCorrector (P.withRatio 1 r' one_pos hr') pumping := by
  simp [intSphereCorrector, withRatio_intSphereTrigA, withRatio_intSphereTrigB]

@[simp, grind =] lemma withRatio_intSphereCorrectorFDeriv (P : MBEParams)
    (pumping : QuasiperiodicPumping P.Ω) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r') :
    intSphereCorrectorFDeriv (P.withRatio p' r' hp' hr') pumping =
      intSphereCorrectorFDeriv (P.withRatio 1 r' one_pos hr') pumping := by
  have hγ : (P.withRatio p' r' hp' hr').γ₁ = (P.withRatio 1 r' one_pos hr').γ₁ := by
    simp [MBEParams.γ₁_def]; field_simp [hp'.ne']
  have hv : (P.withRatio p' r' hp' hr').vka₁ = (P.withRatio 1 r' one_pos hr').vka₁ := by
    simp [MBEParams.vka₁_def]
  have hb : (P.withRatio p' r' hp' hr').b₁ = (P.withRatio 1 r' one_pos hr').b₁ := by
    simp [MBEParams.b₁_def]
  have hA : intSphereTrigDA (P.withRatio p' r' hp' hr') pumping =
      intSphereTrigDA (P.withRatio 1 r' one_pos hr') pumping := by
    funext i Y; rcases i with ⟨⟨⟩⟩ | (k | k) <;> simp [intSphereTrigDA, hγ, hv, hb]
  have hB : intSphereTrigDB (P.withRatio p' r' hp' hr') pumping =
      intSphereTrigDB (P.withRatio 1 r' one_pos hr') pumping := by
    funext i Y; rcases i with ⟨⟨⟩⟩ | (k | k) <;> simp [intSphereTrigDB, hγ, hv, hb]
  dsimp [intSphereCorrectorFDeriv]; rw [hA, hB]

/-- Space-time Fréchet derivative of `Function.uncurry (intSphereCorrector P pumping)`. -/
theorem hasFDerivAt_uncurry_intSphereCorrector {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (t : ℝ) (Y : SphereState) :
    HasFDerivAt (Function.uncurry (intSphereCorrector P pumping))
      ((ContinuousLinearMap.fst ℝ ℝ SphereState).smulRight
        (sphereIntField P pumping.eval t Y.1 Y.2 - avgSphereField P pumping.resAmp Y) +
        (intSphereCorrectorFDeriv P pumping t Y).comp (ContinuousLinearMap.snd ℝ ℝ SphereState))
      (t, Y) := by
  have h := ODE.hasFDerivAt_uncurry_trigAntideriv (t := t) (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (fun i ↦ hasFDerivAt_intSphereTrigA P pumping i Y)
    (fun i ↦ hasFDerivAt_intSphereTrigB P pumping i Y)
  refine h.congr_fderiv ?_; congr 2
  rw [sphereIntField_sub_avgSphereField_eq_trigSum hres pumping t Y]; abel

private lemma continuous_sphereTerm {g : SphereState → ℝ} (hg : Continuous g)
    (L : SphereState →L[ℝ] ℝ) : Continuous fun Y : SphereState ↦ g Y • L :=
  hg.smul (continuous_const : Continuous fun _ : SphereState ↦ L)

private lemma continuous_sphereSmulRight (v : EuclideanSpace ℝ (Fin 3))
    {f : SphereState → (SphereState →L[ℝ] ℝ)} (hf : Continuous f) :
    Continuous fun Y ↦ (f Y).smulRight v :=
  (ContinuousLinearMap.smulRightL ℝ SphereState
      (EuclideanSpace ℝ (Fin 3))).isBoundedBilinearMap.continuous.comp (hf.prodMk continuous_const)

private lemma continuous_intSphereTrigDA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intSphereTrigDA P pumping i) := by
  have hyi (j : Fin 3) : Continuous fun Y : SphereState ↦ Y.2 j :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd
  have hre : Continuous fun Y : SphereState ↦ Y.1.re + pumping.resAmp.re :=
    (Complex.continuous_re.comp continuous_fst).add continuous_const
  have him : Continuous fun Y : SphereState ↦ Y.1.im + pumping.resAmp.im :=
    (Complex.continuous_im.comp continuous_fst).add continuous_const
  rcases i with ⟨⟨⟩⟩ | (k | k) <;> dsimp [intSphereTrigDA]
  · refine continuous_clm_prod continuous_const ?_
    have hd0 := (continuous_const : Continuous fun _ : SphereState ↦ P.b₁).smul
      ((continuous_sphereTerm (hyi 2) reFst).add (continuous_sphereTerm hre (projSnd 2)))
    have hd1 := (continuous_const : Continuous fun _ : SphereState ↦ -P.b₁).smul
      ((continuous_sphereTerm (hyi 2) imFst).add (continuous_sphereTerm him (projSnd 2)))
    have hd2 := (continuous_const : Continuous fun _ : SphereState ↦ -P.b₁).smul
      (((continuous_sphereTerm (hyi 0) reFst).add (continuous_sphereTerm hre (projSnd 0))).sub
        ((continuous_sphereTerm (hyi 1) imFst).add (continuous_sphereTerm him (projSnd 1))))
    exact ((continuous_sphereSmulRight (e3 0) hd0).add
      (continuous_sphereSmulRight (e3 1) hd1)).add (continuous_sphereSmulRight (e3 2) hd2)
  · exact continuous_const
  · exact continuous_const

private lemma continuous_intSphereTrigDB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intSphereTrigDB P pumping i) := by
  have hyi (j : Fin 3) : Continuous fun Y : SphereState ↦ Y.2 j :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd
  have hre : Continuous fun Y : SphereState ↦ Y.1.re + pumping.resAmp.re :=
    (Complex.continuous_re.comp continuous_fst).add continuous_const
  have him : Continuous fun Y : SphereState ↦ Y.1.im + pumping.resAmp.im :=
    (Complex.continuous_im.comp continuous_fst).add continuous_const
  rcases i with ⟨⟨⟩⟩ | (k | k) <;> dsimp [intSphereTrigDB]
  · refine continuous_clm_prod continuous_const ?_
    have hd0 := (continuous_const : Continuous fun _ : SphereState ↦ P.b₁).smul
      ((continuous_sphereTerm (hyi 2) imFst).add (continuous_sphereTerm him (projSnd 2)))
    have hd1 := (continuous_const : Continuous fun _ : SphereState ↦ P.b₁).smul
      ((continuous_sphereTerm (hyi 2) reFst).add (continuous_sphereTerm hre (projSnd 2)))
    have hd2 := (continuous_const : Continuous fun _ : SphereState ↦ -P.b₁).smul
      (((continuous_sphereTerm (hyi 0) imFst).add (continuous_sphereTerm him (projSnd 0))).add
        ((continuous_sphereTerm (hyi 1) reFst).add (continuous_sphereTerm hre (projSnd 1))))
    exact ((continuous_sphereSmulRight (e3 0) hd0).add
      (continuous_sphereSmulRight (e3 1) hd1)).add (continuous_sphereSmulRight (e3 2) hd2)
  · exact continuous_const
  · exact continuous_const

/-- Uniform norm & derivative bounds for `intSphereCorrector` on `closedBall 0 R`. -/
theorem exists_bounds_intSphereCorrector {P : MBEParams} (pumping : QuasiperiodicPumping P.Ω)
    (R : ℝ) :
    (∃ M₀ ≥ (0 : ℝ), ∀ t : ℝ, ∀ Y ∈ closedBall (0 : SphereState) R,
      ‖intSphereCorrector P pumping t Y‖ ≤ M₀) ∧
    (∃ M₁ ≥ (0 : ℝ), ∀ t : ℝ, ∀ Y ∈ closedBall (0 : SphereState) R,
      ‖intSphereCorrectorFDeriv P pumping t Y‖ ≤ M₁) :=
  exists_bounds_trigAntideriv_on_closedBall (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (continuous_intSphereTrigA P pumping) (continuous_intSphereTrigB P pumping)
    (continuous_intSphereTrigDA P pumping) (continuous_intSphereTrigDB P pumping) R

end EckhausCorrectors

end Papers.arxiv_2603_17888

