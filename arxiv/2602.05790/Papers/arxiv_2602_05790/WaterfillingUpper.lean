module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.RateDistortionCurves
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Oracle Waterfilling Achievability and Single-Shot Random Coding

This module formalizes the oracle waterfilling upper bound and its single-shot Gaussian
random-coding proof (Appendix F
`\label{sec:ub_wf}`, `\label{eq:uwf_1}`–`\label{eq:uwf_3}`) from Alina Harbuzova, Or Ordentlich,
and Yury Polyanskiy, *"Price of metric universality in vector quantization is at most 0.11 bit"*,
`arXiv:2602.05790v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_05790.oracleQuantizer_exists_distortion_le_wfDistortion_param_general`
* `Papers.arxiv_2602_05790.oracleQuantizer_exists_distortion_le_wfDistortion_param`
* `Papers.arxiv_2602_05790.oracleQuantizer_exists_distortion_le_wfDistortion`

## Source correspondence

* `intro.tex` (`\label{prop:oracle_wf}`,
  lines 153–159) and `proofs.tex` (`\label{sec:ub_wf}`,
  `\label{eq:uwf_1}`–`\label{eq:uwf_3}`, lines 97–163).

## Formalization Notes: None. -/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Finite Sum / Infimum Measurability and Orthogonal Gaussian Rotation -/

private noncomputable def stdG : Measure ℝ := gaussianReal 0 1
private instance : IsProbabilityMeasure stdG :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
private noncomputable def stdPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ stdG
private instance (n : ℕ) : IsProbabilityMeasure (stdPi n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ stdG))
private noncomputable def codePi {n : ℕ} (D : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ gaussianReal 0 (1 - D i).toNNReal
private instance {n : ℕ} (D : Fin n → ℝ) : IsProbabilityMeasure (codePi D) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun i : Fin n ↦ gaussianReal 0 (1 - D i).toNNReal))
private noncomputable def coupledMeas {n : ℕ} (D : Fin n → ℝ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) := (codePi D).prod (stdPi n)
private instance {n : ℕ} (D : Fin n → ℝ) : IsProbabilityMeasure (coupledMeas D) :=
  inferInstanceAs (IsProbabilityMeasure ((codePi D).prod (stdPi n)))

private lemma map_eval_stdPi {n : ℕ} (i : Fin n) :
    (stdPi n).map (fun w : Fin n → ℝ ↦ w i) = stdG := by
  rw [stdPi]; exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ stdG) i).map_eq

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    simp only [Finset.sum_insert hb]
    rw [lintegral_add_left (hf b (Finset.mem_insert_self b t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_finset_inf' {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ b, Measurable (f b)) :
    Measurable (fun a ↦ s.inf' hs fun b ↦ f b a) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hf b
  | cons b t _ hne ih =>
    rw [show (fun a ↦ (t.cons b ‹_›).inf' (t.cons_nonempty _) fun x ↦ f x a) =
      fun a ↦ min (f b a) (t.inf' hne fun x ↦ f x a) from funext fun _ ↦ Finset.inf'_cons hne _]
    exact (hf b).min ih

private noncomputable def orthEquiv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  have hUUt : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (Matrix.toEuclideanLin U) (Matrix.toEuclideanLin Uᵀ)
        (by ext x i; change (U *ᵥ (Uᵀ *ᵥ x.ofLp)) i = x.ofLp i; simp [Matrix.mulVec_mulVec, hUUt])
        (by ext x i; change (Uᵀ *ᵥ (U *ᵥ x.ofLp)) i = x.ofLp i; simp [Matrix.mulVec_mulVec, hUtU])
      norm_map' := fun x ↦ ?_ }
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  change ⟪Matrix.toEuclideanLin U x, Matrix.toEuclideanLin U x⟫ = ⟪x, x⟫
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change dotProduct (U *ᵥ x.ofLp) (U *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hUtU, Matrix.vecMul_one]

private lemma transpose_mem_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  exact Matrix.mem_unitaryGroup_iff.mpr (by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU)

private lemma measurable_orthTranspose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp) :=
  (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable.comp
    (orthEquiv (transpose_mem_orth hU)).continuous.measurable

private lemma map_orthTranspose_stdGaussian' {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun w ↦ Uᵀ *ᵥ w.ofLp) = stdPi n := by
  have hm_to : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable
  have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp) =
      WithLp.ofLp ∘ orthEquiv (transpose_mem_orth hU) from rfl,
    ← Measure.map_map hm_of (orthEquiv (transpose_mem_orth hU)).continuous.measurable,
    ProbabilityTheory.stdGaussian_map (orthEquiv (transpose_mem_orth hU)),
    ← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n), Measure.map_map hm_of hm_to,
    show (WithLp.ofLp ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) = id from rfl,
    Measure.map_id, stdPi, stdG]

private lemma continuous_quadDistortion {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      quadDistortion SigmaX p.1 p.2) := by
  let L := (Matrix.toEuclideanLin SigmaX).toContinuousLinearMap
  have hsub := continuous_fst.sub (continuous_snd (X := EuclideanSpace ℝ (Fin n)))
  simpa [quadDistortion_apply, L] using hsub.inner (L.continuous.comp hsub)

private lemma measurable_quadDistortion_reconstruct {n M : ℕ}
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Q : OracleQuantizer n M) :
    Measurable (fun w ↦ quadDistortion SigmaX w (Q.reconstruct w)) := by
  rw [show (fun w ↦ quadDistortion SigmaX w (Q.reconstruct w)) =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        quadDistortion SigmaX p.1 p.2) ∘ fun w ↦ (w, Q.dec (Q.enc w)) from
    funext fun w ↦ by rw [Function.comp_apply, OracleQuantizer.reconstruct_apply]]
  exact (continuous_quadDistortion SigmaX).measurable.comp
    (measurable_id.prodMk ((measurable_of_countable Q.dec).comp Q.measurable_enc))

private noncomputable def bestIndexUpTo {n M : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (dec : Fin M → EuclideanSpace ℝ (Fin n)) (hM : 0 < M) :
    (r : ℕ) → r < M → EuclideanSpace ℝ (Fin n) → Fin M
  | 0, _, _ => ⟨0, hM⟩
  | r + 1, hr, w =>
    let prev := bestIndexUpTo SigmaX dec hM r (Nat.lt_of_succ_lt hr) w
    let cand : Fin M := ⟨r + 1, hr⟩
    if quadDistortion SigmaX w (dec cand) < quadDistortion SigmaX w (dec prev) then cand else prev

private lemma measurable_bestIndexUpTo {n M : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (dec : Fin M → EuclideanSpace ℝ (Fin n)) (hM : 0 < M) :
    ∀ (r : ℕ) (hr : r < M), Measurable (bestIndexUpTo SigmaX dec hM r hr) := by
  intro r; induction r with
  | zero => intro _; exact measurable_const
  | succ r ih =>
    intro hr
    have hq := (continuous_quadDistortion SigmaX).measurable
    exact Measurable.ite
      (measurableSet_lt (hq.comp (measurable_id.prodMk measurable_const))
        (hq.comp (measurable_id.prodMk
          ((measurable_of_countable dec).comp (ih (Nat.lt_of_succ_lt hr))))))
      measurable_const (ih (Nat.lt_of_succ_lt hr))

private lemma bestIndexUpTo_le {n M : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (dec : Fin M → EuclideanSpace ℝ (Fin n)) (hM : 0 < M) :
    ∀ (r : ℕ) (hr : r < M) (w : EuclideanSpace ℝ (Fin n)) (j : Fin M), j.val ≤ r →
      quadDistortion SigmaX w (dec (bestIndexUpTo SigmaX dec hM r hr w)) ≤
        quadDistortion SigmaX w (dec j) := by
  intro r; induction r with
  | zero => intro _ _ j hj; rw [show j = ⟨0, hM⟩ from Fin.ext (Nat.eq_zero_of_le_zero hj)]; rfl
  | succ r ih =>
    intro hr w j hj; dsimp only [bestIndexUpTo]
    rcases Nat.of_le_succ hj with hj_le | hj_eq
    · have hprev := ih (Nat.lt_of_succ_lt hr) w j hj_le
      split_ifs with hlt; · exact hlt.le.trans hprev
      · exact hprev
    · rw [show j = ⟨r + 1, hr⟩ from Fin.ext hj_eq]
      split_ifs with hlt; · exact le_rfl
      · exact not_lt.mp hlt

private noncomputable def nearestNeighborQuantizer {n M : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (hM : 0 < M) (dec : Fin M → EuclideanSpace ℝ (Fin n)) : OracleQuantizer n M where
  enc := bestIndexUpTo SigmaX dec hM (M - 1) (Nat.sub_lt hM zero_lt_one)
  dec := dec
  measurable_enc := measurable_bestIndexUpTo SigmaX dec hM (M - 1) (Nat.sub_lt hM zero_lt_one)

private lemma nearestNeighborQuantizer_reconstruct_le {n M : ℕ}
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (hM : 0 < M)
    (dec : Fin M → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) (m : Fin M) :
    quadDistortion SigmaX w ((nearestNeighborQuantizer SigmaX hM dec).reconstruct w) ≤
      quadDistortion SigmaX w (dec m) := by
  rw [OracleQuantizer.reconstruct_apply]
  exact bestIndexUpTo_le SigmaX dec hM (M - 1) (Nat.sub_lt hM zero_lt_one) w m
    (Nat.le_sub_one_of_lt m.isLt)

/-! ### Univariate and Product Gaussian Coupling Identities -/

private noncomputable def info1d (D w y : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 / D) - (w - y) ^ 2 / (2 * D) + w ^ 2 / 2

private noncomputable def infoNat {n : ℕ} (D w y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, info1d (D i) (w i) (y i)

private noncomputable def coupledVec {n : ℕ} (D : Fin n → ℝ)
    (yz : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ := fun i ↦ yz.1 i + √(D i) * yz.2 i

@[local fun_prop]
private lemma measurable_coupledVec {n : ℕ} (D : Fin n → ℝ) : Measurable (coupledVec D) := by
  unfold coupledVec; fun_prop

@[local fun_prop]
private lemma measurable_infoNat {n : ℕ} (D : Fin n → ℝ) :
    Measurable (fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦ infoNat D wy.1 wy.2) := by
  unfold infoNat info1d; fun_prop

private lemma map_shift_scale_gaussianReal {D : ℝ} (hD : 0 ≤ D) (y : ℝ) :
    stdG.map (fun z ↦ y + √D * z) = gaussianReal y D.toNNReal := by
  rw [stdG, show (fun z : ℝ ↦ y + √D * z) = (fun u ↦ u + y) ∘ (fun z ↦ √D * z) from
      funext fun z ↦ add_comm y _,
    ← Measure.map_map (measurable_add_const y) (measurable_const_mul _),
    ProbabilityTheory.gaussianReal_map_const_mul (√D),
    ProbabilityTheory.gaussianReal_map_add_const y]
  congr 1; · ring
  · ext; simp [Real.sq_sqrt hD, Real.coe_toNNReal D hD]

private lemma map_coupled1d_gaussianReal {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    ((gaussianReal 0 (1 - D).toNNReal).prod stdG).map
      (fun yz : ℝ × ℝ ↦ yz.1 + √D * yz.2) = stdG := by
  let μY := gaussianReal 0 (1 - D).toNNReal; let P₁ := μY.prod stdG
  have hind_fs : IndepFun Prod.fst Prod.snd P₁ := by
    refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr ?_
    rw [show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
    change P₁ = P₁.fst.prod P₁.snd; rw [Measure.fst_prod, Measure.snd_prod]
  have hind : IndepFun Prod.fst (fun yz : ℝ × ℝ ↦ √D * yz.2) P₁ :=
    hind_fs.comp measurable_id (measurable_const_mul _)
  have hlaw2 : HasLaw (fun yz : ℝ × ℝ ↦ √D * yz.2) (gaussianReal 0 D.toNNReal) P₁ := by
    refine ⟨(by fun_prop), ?_⟩
    rw [show (fun yz : ℝ × ℝ ↦ √D * yz.2) = (fun z ↦ √D * z) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_const_mul _) measurable_snd,
      show P₁.map Prod.snd = stdG from Measure.snd_prod]
    simpa using map_shift_scale_gaussianReal hD0 0
  have hsum := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ hlaw2
  rw [← show (Prod.fst + fun yz : ℝ × ℝ ↦ √D * yz.2) = fun yz ↦ yz.1 + √D * yz.2 from rfl,
    hsum, stdG]
  congr 1; · ring
  · ext; simp [Real.coe_toNNReal (1 - D) (sub_nonneg.mpr hD1), Real.coe_toNNReal D hD0]

private lemma lintegral_shift_scale_gaussianReal {D : ℝ} (hD : 0 < D) (y : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (y + √D * z) ∂stdG =
      ∫⁻ w, ENNReal.ofReal (Real.exp (info1d D w y)) * g w ∂stdG := by
  set v : ℝ≥0 := D.toNNReal
  have hv_coe : (v : ℝ) = D := Real.coe_toNNReal D hD.le
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have : (v : ℝ) = 0 := congr_arg NNReal.toReal hv0; linarith
  let Gy := gaussianReal y v
  rw [← lintegral_map (f := g) hg (by fun_prop), map_shift_scale_gaussianReal hD.le y, stdG,
    ← MeasureTheory.lintegral_rnDeriv_mul
      (gaussianReal_absolutelyContinuous_gaussianReal y 0 hv_ne one_ne_zero) hg.aemeasurable]
  refine lintegral_congr_ae ?_
  have hac0 : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hrn_vol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
    (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous y hv_ne) hac0)
  filter_upwards [hac0.ae_le hrn_vol, hac0.ae_le (rnDeriv_gaussianReal y v),
    hac0.ae_le (rnDeriv_gaussianReal 0 1),
    hac0.ae_le (llr_gaussianReal_ae_volume y 0 hv_ne one_ne_zero)] with w hdiv h1 h2 hllr
  have hp1 : 0 < gaussianPDFReal y v w := gaussianPDFReal_pos y v w hv_ne
  have hp2 : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  have hrn_eq : Gy.rnDeriv (gaussianReal 0 1) w =
      ENNReal.ofReal (gaussianPDFReal y v w / gaussianPDFReal 0 1 w) := by
    rw [hdiv, h1, h2, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDF,
      ENNReal.ofReal_div_of_pos hp2]
  have hexp_llr : Real.exp (llr Gy (gaussianReal 0 1) w) =
      gaussianPDFReal y v w / gaussianPDFReal 0 1 w := by
    simp only [MeasureTheory.llr_def]
    rw [hrn_eq, ENNReal.toReal_ofReal (div_pos hp1 hp2).le, Real.exp_log (div_pos hp1 hp2)]
  rw [hrn_eq, ← hexp_llr, hllr]; simp [info1d, hv_coe]

private lemma lintegral_shift_scale_pi_gaussianReal {n : ℕ} {D : Fin n → ℝ}
    (hD : ∀ i, 0 < D i) (y : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (fun i ↦ y i + √(D i) * z i) ∂stdPi n =
      ∫⁻ w, ENNReal.ofReal (Real.exp (infoNat D w y)) * g w ∂stdPi n := by
  induction n with
  | zero =>
    have hsub : ∀ z : Fin 0 → ℝ, (fun i ↦ y i + √(D i) * z i) = z := fun _ ↦ Subsingleton.elim _ _
    simp [infoNat, hsub]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (stdG.prod (stdPi n)) (stdPi (n + 1)) := by
      rw [stdPi, stdPi]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ stdG) 0).symm
    have he_shift : ∀ (z₀ : ℝ) (zt : Fin n → ℝ),
        (fun i : Fin (n + 1) ↦ y i + √(D i) * e (z₀, zt) i) =
          e (y 0 + √(D 0) * z₀, fun j : Fin n ↦ y j.succ + √(D j.succ) * zt j) := by
      intro z₀ zt; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
    have hg_e : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ g (e p)) := hg.comp e.measurable
    have hmeas_lhs_pair : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
        g (fun i ↦ y i + √(D i) * e p i)) := by
      rw [show (fun p : ℝ × (Fin n → ℝ) ↦ g (fun i ↦ y i + √(D i) * e p i)) =
        fun p ↦ g (e (y 0 + √(D 0) * p.1, fun j ↦ y j.succ + √(D j.succ) * p.2 j)) from
          funext fun p ↦ congr_arg g (he_shift p.1 p.2)]
      exact hg_e.comp (by fun_prop)
    have hinfo_meas_t : Measurable (fun wt : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (infoNat (fun j ↦ D j.succ) wt (fun j ↦ y j.succ)))) := by
      fun_prop
    have hinner_meas : Measurable (fun w₀ : ℝ ↦
        ∫⁻ wt, ENNReal.ofReal (Real.exp (infoNat (fun j ↦ D j.succ) wt (fun j ↦ y j.succ))) *
          g (e (w₀, wt)) ∂stdPi n) :=
      ((hinfo_meas_t.comp measurable_snd).mul hg_e).lintegral_prod_right'
    have hinfo_split : ∀ (w₀ : ℝ) (wt : Fin n → ℝ),
        ENNReal.ofReal (Real.exp (info1d (D 0) w₀ (y 0))) *
          ENNReal.ofReal (Real.exp (infoNat (fun j ↦ D j.succ) wt (fun j ↦ y j.succ))) =
          ENNReal.ofReal (Real.exp (infoNat D (e (w₀, wt)) y)) := fun w₀ wt ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; simp [infoNat, Fin.sum_univ_succ, e]
    have hmeas_rhs_e : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
        ENNReal.ofReal (Real.exp (infoNat D (e p) y)) * g (e p)) :=
      ((by fun_prop : Measurable fun w ↦ ENNReal.ofReal (Real.exp (infoNat D w y))).comp
        e.measurable).mul hg_e
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding
        (f := fun z ↦ g (fun i ↦ y i + √(D i) * z i)),
      lintegral_prod _ hmeas_lhs_pair.aemeasurable]
    have hstep1 : ∀ z₀ : ℝ,
        ∫⁻ zt, g (fun i ↦ y i + √(D i) * e (z₀, zt) i) ∂stdPi n =
          ∫⁻ wt, ENNReal.ofReal (Real.exp (infoNat (fun j ↦ D j.succ) wt (fun j ↦ y j.succ))) *
            g (e (y 0 + √(D 0) * z₀, wt)) ∂stdPi n := fun z₀ ↦ by
      simp_rw [he_shift z₀]
      exact ih (fun j ↦ hD j.succ) (fun j ↦ y j.succ)
        (hg_e.comp (measurable_const.prodMk measurable_id))
    simp_rw [hstep1]; rw [lintegral_shift_scale_gaussianReal (hD 0) (y 0) hinner_meas]
    have hpull : ∀ w₀ : ℝ,
        ENNReal.ofReal (Real.exp (info1d (D 0) w₀ (y 0))) *
          (∫⁻ wt, ENNReal.ofReal (Real.exp (infoNat (fun j ↦ D j.succ) wt (fun j ↦ y j.succ))) *
            g (e (w₀, wt)) ∂stdPi n) =
          ∫⁻ wt, ENNReal.ofReal (Real.exp (infoNat D (e (w₀, wt)) y)) * g (e (w₀, wt)) ∂stdPi n :=
      fun w₀ ↦ by
        have hm_wt : Measurable (fun wt : Fin n → ℝ ↦
            ENNReal.ofReal (Real.exp (infoNat (fun j ↦ D j.succ) wt (fun j ↦ y j.succ))) *
              g (e (w₀, wt))) :=
          hinfo_meas_t.mul (hg_e.comp (measurable_const.prodMk measurable_id))
        rw [← lintegral_const_mul _ hm_wt]
        exact lintegral_congr fun wt ↦ by rw [← mul_assoc, hinfo_split]
    simp_rw [hpull]
    rw [← lintegral_prod (fun p ↦ ENNReal.ofReal (Real.exp (infoNat D (e p) y)) * g (e p))
        hmeas_rhs_e.aemeasurable,
      hmp.lintegral_comp_emb e.measurableEmbedding
        (f := fun w ↦ ENNReal.ofReal (Real.exp (infoNat D w y)) * g w)]

private lemma lintegral_coupled_eq_exp_infoNat {n : ℕ} {D : Fin n → ℝ} (hD0 : ∀ i, 0 < D i)
    {H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ yz, H (coupledVec D yz, yz.1) ∂coupledMeas D =
      ∫⁻ w, ∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) * H (w, y) ∂codePi D ∂stdPi n := by
  rw [coupledMeas, lintegral_prod (fun yz ↦ H (coupledVec D yz, yz.1))
    (hH.comp ((measurable_coupledVec D).prodMk measurable_fst)).aemeasurable]
  have hinner : ∀ y : Fin n → ℝ, ∫⁻ z, H (coupledVec D (y, z), y) ∂stdPi n =
      ∫⁻ w, ENNReal.ofReal (Real.exp (infoNat D w y)) * H (w, y) ∂stdPi n := fun y ↦
    lintegral_shift_scale_pi_gaussianReal hD0 y (hH.comp (measurable_id.prodMk measurable_const))
  simp_rw [hinner]
  exact MeasureTheory.lintegral_lintegral_swap
    (f := fun y w ↦ ENNReal.ofReal (Real.exp (infoNat D w y)) * H (w, y))
    ((by fun_prop : Measurable fun yw : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ENNReal.ofReal (Real.exp (infoNat D yw.2 yw.1))).mul (hH.comp measurable_swap)).aemeasurable

private lemma map_coupled_pi_gaussianReal {n : ℕ} {D : Fin n → ℝ}
    (hD0 : ∀ i, 0 < D i) (hD1 : ∀ i, D i ≤ 1) :
    (coupledMeas D).map (coupledVec D) = stdPi n := by
  rw [coupledMeas, codePi, stdPi]
  let μY : Fin n → Measure ℝ := fun i ↦ gaussianReal 0 (1 - D i).toNNReal
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μY (fun _ ↦ stdG)
  rw [← hmp.map_eq, Measure.map_map (measurable_coupledVec D) e.measurable]
  let φ : Fin n → ℝ × ℝ → ℝ := fun i yz ↦ yz.1 + √(D i) * yz.2
  have h1d : ∀ i : Fin n, ((μY i).prod stdG).map (φ i) = stdG :=
    fun i ↦ map_coupled1d_gaussianReal (hD0 i).le (hD1 i)
  have _ : ∀ i : Fin n, SigmaFinite (((μY i).prod stdG).map (φ i)) := fun i ↦ by
    rw [h1d i]; infer_instance
  rw [show (coupledVec D ∘ e) = fun p : Fin n → ℝ × ℝ ↦ fun i : Fin n ↦ φ i (p i) from rfl,
    Measure.pi_map_pi (f := φ) fun i ↦ (by fun_prop)]
  simp_rw [h1d]

private lemma ae_lintegral_exp_infoNat_eq_one {n : ℕ} {D : Fin n → ℝ}
    (hD0 : ∀ i, 0 < D i) (hD1 : ∀ i, D i ≤ 1) :
    (fun w : Fin n → ℝ ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D) =ᵐ[stdPi n] fun _ ↦ 1 := by
  have hf_meas : Measurable (fun w : Fin n → ℝ ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D) :=
    (by fun_prop : Measurable fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ENNReal.ofReal (Real.exp (infoNat D wy.1 wy.2))).lintegral_prod_right'
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf_meas measurable_const fun s hs _ ↦ ?_
  let H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun wy ↦ s.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) wy.1
  have hid := lintegral_coupled_eq_exp_infoNat (H := H) hD0
    ((measurable_one.indicator hs).comp measurable_fst)
  have hlhs : ∫⁻ yz, H (coupledVec D yz, yz.1) ∂coupledMeas D = ∫⁻ _ in s, 1 ∂stdPi n := by
    change ∫⁻ yz, s.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (coupledVec D yz) ∂coupledMeas D = _
    rw [← lintegral_map (f := s.indicator 1) (measurable_one.indicator hs)
      (measurable_coupledVec D), map_coupled_pi_gaussianReal hD0 hD1, lintegral_indicator_one hs,
      setLIntegral_one]
  have hrhs : (∫⁻ w, ∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) * H (w, y)
      ∂codePi D ∂stdPi n) =
      ∫⁻ w in s, (∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D) ∂stdPi n := by
    rw [← lintegral_indicator hs]
    exact lintegral_congr fun w ↦ by dsimp only [H]; by_cases hw : w ∈ s <;> simp [hw]
  rw [← hrhs, ← hid, hlhs]

/-! ### Subgaussian Information-Density Concentration -/

private lemma lintegral_fin_prod_pi {n : ℕ} {β : Type*} [MeasurableSpace β]
    (μ : Fin n → Measure β) [∀ i, SigmaFinite (μ i)]
    {f : Fin n → β → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, (∏ i : Fin n, f i (x i)) ∂Measure.pi μ = ∏ i : Fin n, ∫⁻ a, f i a ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm
    have hmp : MeasurePreserving e ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ))
        (Measure.pi μ) := (measurePreserving_piFinSuccAbove μ 0).symm
    have hprod_e : Measurable (fun p : β × (Fin n → β) ↦ ∏ i : Fin (n + 1), f i (e p i)) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)).comp
        e.measurable
    have htail_meas : Measurable (fun xt : Fin n → β ↦ ∏ j : Fin n, f j.succ (xt j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding (f := fun x ↦ ∏ i, f i (x i)),
      lintegral_prod (fun p ↦ ∏ i, f i (e p i)) hprod_e.aemeasurable]
    have hsplit : ∀ p : β × (Fin n → β),
        (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [e]
    simp_rw [hsplit, lintegral_const_mul _ htail_meas]
    rw [lintegral_mul_const _ (hf 0), ih (fun j ↦ μ j.succ) (fun j ↦ hf j.succ)]
    exact (Fin.prod_univ_succ fun i ↦ ∫⁻ a, f i a ∂μ i).symm

private lemma mgf_sq_diff_coupled1d_le {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1)
    {z : ℝ} (hz : |z| ≤ 1 / 5) :
    ∫⁻ yz, ENNReal.ofReal (Real.exp (z * ((yz.1 + √D * yz.2) ^ 2 - yz.2 ^ 2)))
        ∂((gaussianReal 0 (1 - D).toNNReal).prod stdG) ≤
      ENNReal.ofReal (Real.exp (24 * z ^ 2)) := by
  let P₁ := (gaussianReal 0 (1 - D).toNNReal).prod stdG
  have hz_ub : z ≤ 1 / 5 := (le_abs_self z).trans hz
  have hz_lb : -1 / 5 ≤ z := by linarith [(neg_le_abs z).trans hz]
  have h1m : 2 * (2 * z) * (1 : ℝ) < 1 := by linarith
  have h1p : 2 * (-2 * z) * (1 : ℝ) < 1 := by linarith
  have hmgf1 := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := 2 * z) h1m
  have hmgf2 := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := -2 * z) h1p
  have hmeas_w : Measurable (fun yz : ℝ × ℝ ↦ yz.1 + √D * yz.2) := by fun_prop
  have hw_map : P₁.map (fun yz : ℝ × ℝ ↦ yz.1 + √D * yz.2) = stdG :=
    map_coupled1d_gaussianReal hD0.le hD1
  have hz_map : P₁.map Prod.snd = stdG := Measure.snd_prod
  have hint_m1 : Integrable (fun x : ℝ ↦ Real.exp ((2 * z) * (1 * x ^ 2)))
      (P₁.map (fun yz : ℝ × ℝ ↦ yz.1 + √D * yz.2)) := by
    rw [hw_map, stdG]
    exact (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 _).mpr h1m
  have hint_m2 : Integrable (fun x : ℝ ↦ Real.exp ((-2 * z) * (1 * x ^ 2)))
      (P₁.map Prod.snd) := by
    rw [hz_map, stdG]
    exact (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 _).mpr h1p
  have hint1 : Integrable (fun yz : ℝ × ℝ ↦ Real.exp ((2 * z) * (yz.1 + √D * yz.2) ^ 2)) P₁ := by
    simpa only [Function.comp_def, one_mul] using
      (integrable_map_measure hint_m1.aestronglyMeasurable hmeas_w.aemeasurable).mp hint_m1
  have hint2 : Integrable (fun yz : ℝ × ℝ ↦ Real.exp ((-2 * z) * yz.2 ^ 2)) P₁ := by
    simpa only [Function.comp_def, one_mul] using
      (integrable_map_measure hint_m2.aestronglyMeasurable measurable_snd.aemeasurable).mp hint_m2
  have hval1 : ∫ yz, Real.exp ((2 * z) * (yz.1 + √D * yz.2) ^ 2) ∂P₁ =
      (1 - 4 * z) ^ (-1 / 2 : ℝ) := by
    have h := (integral_map hmeas_w.aemeasurable hint_m1.aestronglyMeasurable).symm
    rw [hw_map, stdG] at h
    simpa only [one_mul, mul_one, show 2 * (2 * z) = 4 * z by ring] using h.trans hmgf1
  have hval2 : ∫ yz, Real.exp ((-2 * z) * yz.2 ^ 2) ∂P₁ = (1 + 4 * z) ^ (-1 / 2 : ℝ) := by
    have h := (integral_map measurable_snd.aemeasurable hint_m2.aestronglyMeasurable).symm
    rw [hz_map, stdG] at h
    simpa only [one_mul, mul_one, show 1 - 2 * (-2 * z) = 1 + 4 * z by ring] using h.trans hmgf2
  have hpt : ∀ yz : ℝ × ℝ, Real.exp (z * ((yz.1 + √D * yz.2) ^ 2 - yz.2 ^ 2)) ≤
      (Real.exp ((2 * z) * (yz.1 + √D * yz.2) ^ 2) + Real.exp ((-2 * z) * yz.2 ^ 2)) / 2 := by
    intro yz
    set u := Real.exp (z * (yz.1 + √D * yz.2) ^ 2)
    set v := Real.exp (-z * yz.2 ^ 2)
    have huv : Real.exp (z * ((yz.1 + √D * yz.2) ^ 2 - yz.2 ^ 2)) = u * v := by
      simp only [u, v, ← Real.exp_add]; congr 1; ring
    have hu2 : Real.exp ((2 * z) * (yz.1 + √D * yz.2) ^ 2) = u ^ 2 := by
      simp only [u, sq, ← Real.exp_add]; congr 1; ring
    have hv2 : Real.exp ((-2 * z) * yz.2 ^ 2) = v ^ 2 := by
      simp only [v, sq, ← Real.exp_add]; congr 1; ring
    rw [huv, hu2, hv2]; linarith [sq_nonneg (u - v)]
  have hdom_int : Integrable (fun yz : ℝ × ℝ ↦
      (Real.exp ((2 * z) * (yz.1 + √D * yz.2) ^ 2) + Real.exp ((-2 * z) * yz.2 ^ 2)) / 2) P₁ :=
    (hint1.add hint2).div_const 2
  calc
    ∫⁻ yz, ENNReal.ofReal (Real.exp (z * ((yz.1 + √D * yz.2) ^ 2 - yz.2 ^ 2))) ∂P₁
      ≤ ∫⁻ yz, ENNReal.ofReal ((Real.exp ((2 * z) * (yz.1 + √D * yz.2) ^ 2) +
          Real.exp ((-2 * z) * yz.2 ^ 2)) / 2) ∂P₁ :=
        lintegral_mono fun yz ↦ ENNReal.ofReal_le_ofReal (hpt yz)
    _ = ENNReal.ofReal (((1 - 4 * z) ^ (-1 / 2 : ℝ) + (1 + 4 * z) ^ (-1 / 2 : ℝ)) / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hdom_int
          (Filter.Eventually.of_forall fun _ ↦ by positivity),
          integral_div, integral_add hint1 hint2, hval1, hval2]
    _ ≤ ENNReal.ofReal (Real.exp (24 * z ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        set p := (1 - 4 * z) ^ (-1 / 2 : ℝ); set q := (1 + 4 * z) ^ (-1 / 2 : ℝ)
        have hm_pos : 0 < 1 - 4 * z := by linarith
        have hp_pos : 0 < 1 + 4 * z := by linarith
        have hp_sq : p ^ 2 = (1 - 4 * z)⁻¹ := by
          rw [← Real.rpow_natCast p 2, ← Real.rpow_mul hm_pos.le]; norm_num
          exact Real.rpow_neg_one _
        have hq_sq : q ^ 2 = (1 + 4 * z)⁻¹ := by
          rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hp_pos.le]; norm_num
          exact Real.rpow_neg_one _
        have hden_ge : 9 / 25 ≤ 1 - 16 * z ^ 2 := by nlinarith
        have hden_pos : 0 < 1 - 16 * z ^ 2 := by linarith
        have hden_le1 : 1 - 16 * z ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
        have hpq_sq : (p * q) ^ 2 = (1 - 16 * z ^ 2)⁻¹ := by
          rw [mul_pow, hp_sq, hq_sq, ← mul_inv]; congr 1; ring
        have hinv_ge1 : 1 ≤ (1 - 16 * z ^ 2)⁻¹ := by
          rw [inv_eq_one_div]; exact (one_le_div hden_pos).mpr hden_le1
        have hpq_le : p * q ≤ (1 - 16 * z ^ 2)⁻¹ :=
          (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hp_pos.le _))
            (by positivity)).mp (by rw [hpq_sq]; nlinarith)
        have hp2q2 : p ^ 2 + q ^ 2 = 2 * (1 - 16 * z ^ 2)⁻¹ := by
          rw [hp_sq, hq_sq, ← show (1 - 4 * z) * (1 + 4 * z) = 1 - 16 * z ^ 2 by ring, mul_inv]
          field_simp [hm_pos.ne', hp_pos.ne']; ring
        have h1 : ((p + q) / 2) ^ 2 ≤ (1 - 16 * z ^ 2)⁻¹ := by
          rw [show ((p + q) / 2) ^ 2 = (p ^ 2 + q ^ 2 + 2 * (p * q)) / 4 by ring, hp2q2]; linarith
        have h2 : (1 - 16 * z ^ 2)⁻¹ ≤ 1 + 48 * z ^ 2 := by
          rw [inv_eq_one_div, div_le_iff₀ hden_pos]; nlinarith [sq_nonneg z]
        have h3 : 1 + 48 * z ^ 2 ≤ (Real.exp (24 * z ^ 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          simpa [show (2 : ℝ) * (24 * z ^ 2) = 48 * z ^ 2 by ring, add_comm] using
            Real.add_one_le_exp (48 * z ^ 2)
        exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mp (h1.trans (h2.trans h3))

private lemma tail_sq_diff_coupled_pi_le {n : ℕ} {D : Fin n → ℝ}
    (hD0 : ∀ i, 0 < D i) (hD1 : ∀ i, D i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (coupledMeas D).real {yz | 2 * Real.log 2 * (n : ℝ) * ε <
        ∑ i : Fin n, ((coupledVec D yz i) ^ 2 - (yz.2 i) ^ 2)} ≤
      Real.exp (-(n : ℝ) * min (((Real.log 2) ^ 2 / 24) * ε ^ 2) ((Real.log 2 / 5) * ε)) := by
  let μY : Fin n → Measure ℝ := fun i ↦ gaussianReal 0 (1 - D i).toNNReal
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u : ℝ := 2 * Real.log 2 * ε; have hu_pos : 0 < u := by positivity
  set z : ℝ := min (1 / 5) (u / 48)
  have hz_pos : 0 < z := lt_min (by norm_num) (by positivity)
  have hz_abs : |z| ≤ 1 / 5 := by rw [abs_of_pos hz_pos]; exact min_le_left _ _
  set S : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun yz ↦ ∑ i : Fin n, ((coupledVec D yz i) ^ 2 - (yz.2 i) ^ 2)
  have hS_meas : Measurable S := by unfold S; fun_prop
  have hmgf_pi : ∫⁻ yz, ENNReal.ofReal (Real.exp (z * S yz)) ∂coupledMeas D ≤
      ENNReal.ofReal (Real.exp (24 * (n : ℝ) * z ^ 2)) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μY (fun _ ↦ stdG)
    rw [coupledMeas, codePi, stdPi, ← hmp.lintegral_comp_emb e.measurableEmbedding
      (f := fun yz ↦ ENNReal.ofReal (Real.exp (z * S yz)))]
    have hprod_eq : ∀ p : Fin n → ℝ × ℝ,
        (fun yz ↦ ENNReal.ofReal (Real.exp (z * S yz))) (e p) =
        ∏ i : Fin n, ENNReal.ofReal
          (Real.exp (z * (((p i).1 + √(D i) * (p i).2) ^ 2 - (p i).2 ^ 2))) := fun p ↦ by
      simp only [S, coupledVec, e, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Finset.mul_sum, Real.exp_sum]
      exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rw [lintegral_congr hprod_eq, lintegral_fin_prod_pi (fun i ↦ (μY i).prod stdG)
      (f := fun i (q : ℝ × ℝ) ↦
        ENNReal.ofReal (Real.exp (z * ((q.1 + √(D i) * q.2) ^ 2 - q.2 ^ 2))))
      (fun _ ↦ by fun_prop)]
    calc ∏ i : Fin n, ∫⁻ q, ENNReal.ofReal
            (Real.exp (z * ((q.1 + √(D i) * q.2) ^ 2 - q.2 ^ 2))) ∂((μY i).prod stdG)
        ≤ ∏ _ : Fin n, ENNReal.ofReal (Real.exp (24 * z ^ 2)) := by
          gcongr with i _; exact mgf_sq_diff_coupled1d_le (hD0 i) (hD1 i) hz_abs
      _ = ENNReal.ofReal (Real.exp (24 * (n : ℝ) * z ^ 2)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
  set E : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {yz | (n : ℝ) * u < S yz}
  have hsub : E ⊆ {yz | ENNReal.ofReal (Real.exp (z * ((n : ℝ) * u))) ≤
      ENNReal.ofReal (Real.exp (z * S yz))} := fun _ hyz ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyz.le hz_pos.le))
  have hmarkov : ENNReal.ofReal (Real.exp (z * ((n : ℝ) * u))) * coupledMeas D E ≤
      ∫⁻ yz, ENNReal.ofReal (Real.exp (z * S yz)) ∂coupledMeas D :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (MeasureTheory.mul_meas_ge_le_lintegral₀ (by fun_prop) _)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov.trans hmgf_pi)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
  have hprob_le : (coupledMeas D).real E ≤ Real.exp (-(n : ℝ) * (z * u - 24 * z ^ 2)) := by
    rw [measureReal_def]
    have hdiv : (coupledMeas D E).toReal ≤
        Real.exp (24 * (n : ℝ) * z ^ 2) / Real.exp (z * ((n : ℝ) * u)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
    refine hdiv.trans_eq ?_; rw [← Real.exp_sub]; congr 1; ring
  rw [show {yz | 2 * Real.log 2 * (n : ℝ) * ε < S yz} = E by ext yz; simp [E, u]; ring_nf]
  refine hprob_le.trans (Real.exp_le_exp.mpr ?_)
  have hrate : min (((Real.log 2) ^ 2 / 24) * ε ^ 2) ((Real.log 2 / 5) * ε) ≤
      z * u - 24 * z ^ 2 := by
    by_cases hcase : u / 48 ≤ 1 / 5
    · rw [show z = u / 48 from min_eq_right hcase, show (u / 48) * u - 24 * (u / 48) ^ 2 =
        ((Real.log 2) ^ 2 / 24) * ε ^ 2 by simp only [u]; ring]; exact min_le_left _ _
    · push Not at hcase; rw [show z = 1 / 5 from min_eq_left hcase.le]
      exact (min_le_right _ _).trans (by simp only [u]; linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Single-Shot Random Coding Bound -/

private noncomputable def distDiag {n : ℕ} (lam w y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, lam i * (w i - y i) ^ 2

@[local fun_prop]
private lemma measurable_distDiag {n : ℕ} (lam : Fin n → ℝ) :
    Measurable (fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦ distDiag lam wy.1 wy.2) := by
  unfold distDiag; fun_prop

private noncomputable def codeMinDist {n K : ℕ} (hK : 0 < K) (lam w : Fin n → ℝ)
    (c : Fin K → (Fin n → ℝ)) : ℝ :=
  min (distDiag lam w 0)
    (Finset.univ.inf' (@Finset.univ_nonempty (Fin K) _ ⟨⟨0, hK⟩⟩)
      fun k : Fin K ↦ distDiag lam w (c k))

@[local fun_prop]
private lemma measurable_codeMinDist {n K : ℕ} (hK : 0 < K) (lam : Fin n → ℝ) :
    Measurable (fun wc : (Fin n → ℝ) × (Fin K → (Fin n → ℝ)) ↦ codeMinDist hK lam wc.1 wc.2) := by
  have h0 : Measurable (fun wc : (Fin n → ℝ) × (Fin K → (Fin n → ℝ)) ↦ distDiag lam wc.1 0) := by
    unfold distDiag; fun_prop
  have hk : ∀ k : Fin K, Measurable
      (fun wc : (Fin n → ℝ) × (Fin K → (Fin n → ℝ)) ↦ distDiag lam wc.1 (wc.2 k)) := fun k ↦ by
    unfold distDiag; fun_prop
  exact h0.min (measurable_finset_inf' Finset.univ (@Finset.univ_nonempty (Fin K) _ ⟨⟨0, hK⟩⟩) hk)

private lemma mem_Ioo_codeMinDist_iff {n K : ℕ} (hK : 0 < K) (lam w : Fin n → ℝ)
    (c : Fin K → (Fin n → ℝ)) (u : ℝ) :
    u ∈ Set.Ioo 0 (codeMinDist hK lam w c) ↔
      u ∈ Set.Ioo 0 (distDiag lam w 0) ∧ ∀ k : Fin K, u < distDiag lam w (c k) := by
  rw [Set.mem_Ioo, Set.mem_Ioo, codeMinDist, lt_min_iff, Finset.lt_inf'_iff]
  exact ⟨fun ⟨hu0, hd0, hall⟩ ↦ ⟨⟨hu0, hd0⟩, fun k ↦ hall k (Finset.mem_univ k)⟩,
    fun ⟨⟨hu0, hd0⟩, hall⟩ ↦ ⟨hu0, hd0, fun k _ ↦ hall k⟩⟩

private lemma one_sub_pow_le_one_sub_add_exp {K : ℕ} {γ q r : ℝ}
    (hγ : 0 < γ) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hrq : r ≤ γ * q) :
    (1 - q) ^ K ≤ (1 - r) + Real.exp (-(K : ℝ) / γ) := by
  have hle_exp : 1 - q ≤ Real.exp (-q) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q)
  have hpow : (1 - q) ^ K ≤ Real.exp (-(K : ℝ) * q) := by
    calc (1 - q) ^ K ≤ (Real.exp (-q)) ^ K := pow_le_pow_left₀ (sub_nonneg.mpr hq1) hle_exp K
      _ = Real.exp (-(K : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hq_ge : r / γ ≤ q := (div_le_iff₀ hγ).mpr (by linarith)
  have hexp_mono : Real.exp (-(K : ℝ) * q) ≤ Real.exp ((-(K : ℝ) / γ) * r) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg K)
    linarith [show (K : ℝ) * (r / γ) = ((K : ℝ) / γ) * r by ring,
      show (-(K : ℝ) / γ) * r = -(((K : ℝ) / γ) * r) by ring]
  have hgm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr1) hr0 zero_le_one
    (Real.exp_pos (-(K : ℝ) / γ)).le (by ring)
  rw [Real.one_rpow, one_mul, ← Real.exp_mul] at hgm
  linarith [mul_le_of_le_one_left (Real.exp_pos (-(K : ℝ) / γ)).le hr1]

private lemma exists_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ≥0∞} (hF : Measurable F) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hle : ∫⁻ c, F c ∂μ ≤ B) : ∃ c, F c ≤ B := by
  by_contra! hgt
  set g : α → ℝ≥0∞ := fun c ↦ F c - B
  have hB1 : ∫⁻ _ : α, B ∂μ = B := by rw [lintegral_const, measure_univ, mul_one]
  have hint : B + ∫⁻ c, g c ∂μ ≤ B + 0 := by
    calc B + ∫⁻ c, g c ∂μ = ∫⁻ _ : α, B ∂μ + ∫⁻ c, g c ∂μ := by rw [hB1]
      _ = ∫⁻ c, B + g c ∂μ := (lintegral_add_left measurable_const g).symm
      _ = ∫⁻ c, F c ∂μ := lintegral_congr fun c ↦ add_tsub_cancel_of_le (hgt c).le
      _ ≤ B + 0 := by rw [add_zero]; exact hle
  have hg0 : ∫⁻ c, g c ∂μ = 0 := nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hB).mp hint)
  have hae : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff (hF.sub measurable_const)).mp hg0
  have _ : Filter.NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨c₀, hc₀⟩ := hae.exists
  exact (tsub_pos_iff_lt.mpr (hgt c₀)).ne' hc₀

private lemma single_shot_random_coding_lintegral {n K : ℕ} (hK : 0 < K)
    {D lam : Fin n → ℝ} (hD0 : ∀ i, 0 < D i) (hD1 : ∀ i, D i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ c, (∫⁻ w, ENNReal.ofReal (codeMinDist hK lam w c) ∂stdPi n)
        ∂(Measure.pi fun _ : Fin K ↦ codePi D) ≤
      ∫⁻ yz, ENNReal.ofReal (distDiag lam (coupledVec D yz) yz.1) ∂coupledMeas D +
      ENNReal.ofReal (Real.exp (-(K : ℝ) / γ)) *
        ∫⁻ w, ENNReal.ofReal (distDiag lam w 0) ∂stdPi n +
      ∫⁻ yz in {yz | γ < Real.exp (infoNat D (coupledVec D yz) yz.1)},
        ENNReal.ofReal (distDiag lam (coupledVec D yz) 0) ∂coupledMeas D := by
  let P_C : Measure (Fin K → (Fin n → ℝ)) := Measure.pi fun _ : Fin K ↦ codePi D
  rw [MeasureTheory.lintegral_lintegral_swap
    (f := fun c w ↦ ENNReal.ofReal (codeMinDist hK lam w c)) (by fun_prop)]
  have hpt_w : ∀ᵐ w ∂stdPi n,
      ∫⁻ c, ENNReal.ofReal (codeMinDist hK lam w c) ∂P_C ≤
        ENNReal.ofReal (Real.exp (-(K : ℝ) / γ)) * ENNReal.ofReal (distDiag lam w 0) +
          ∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) *
            (ENNReal.ofReal (distDiag lam w y) +
              Set.indicator {y | γ < Real.exp (infoNat D w y)}
                (fun _ ↦ ENNReal.ofReal (distDiag lam w 0)) y) ∂codePi D := by
    filter_upwards [ae_lintegral_exp_infoNat_eq_one hD0 hD1] with w hw_one
    have hlayer : ∀ c : Fin K → (Fin n → ℝ), ENNReal.ofReal (codeMinDist hK lam w c) =
        ∫⁻ u, Set.indicator (Set.Ioo 0 (codeMinDist hK lam w c)) 1 u ∂volume := fun c ↦ by
      rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    simp_rw [hlayer]
    have hind_meas : Measurable (fun cu : (Fin K → (Fin n → ℝ)) × ℝ ↦
        Set.indicator (Set.Ioo 0 (codeMinDist hK lam w cu.1)) (1 : ℝ → ℝ≥0∞) cu.2) := by
      have hms : MeasurableSet {cu : (Fin K → (Fin n → ℝ)) × ℝ |
          cu.2 ∈ Set.Ioo 0 (codeMinDist hK lam w cu.1)} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (by fun_prop))
      rw [show (fun cu : (Fin K → (Fin n → ℝ)) × ℝ ↦
          Set.indicator (Set.Ioo 0 (codeMinDist hK lam w cu.1)) (1 : ℝ → ℝ≥0∞) cu.2) =
          {cu | cu.2 ∈ Set.Ioo 0 (codeMinDist hK lam w cu.1)}.indicator 1 by
        ext cu; simp only [Set.indicator_apply, Pi.one_apply]; rfl]
      exact measurable_one.indicator hms
    rw [MeasureTheory.lintegral_lintegral_swap
      (f := fun c u ↦ Set.indicator (Set.Ioo 0 (codeMinDist hK lam w c)) 1 u)
      hind_meas.aemeasurable]
    have hu_inner : ∀ u : ℝ,
        ∫⁻ c, Set.indicator (Set.Ioo 0 (codeMinDist hK lam w c)) 1 u ∂P_C =
          Set.indicator (Set.Ioo 0 (distDiag lam w 0))
            (fun u ↦ (codePi D {y | u < distDiag lam w y}) ^ K) u := fun u ↦ by
      by_cases hu : u ∈ Set.Ioo 0 (distDiag lam w 0)
      · rw [Set.indicator_of_mem hu]
        have hprod_ind : ∀ c : Fin K → (Fin n → ℝ),
            Set.indicator (Set.Ioo 0 (codeMinDist hK lam w c)) (1 : ℝ → ℝ≥0∞) u =
              ∏ k : Fin K,
                Set.indicator {y | u < distDiag lam w y} (1 : (Fin n → ℝ) → ℝ≥0∞) (c k) := by
          intro c; by_cases hall : ∀ k : Fin K, u < distDiag lam w (c k)
          · rw [Set.indicator_of_mem ((mem_Ioo_codeMinDist_iff hK lam w c u).mpr ⟨hu, hall⟩),
              Pi.one_apply,
              Finset.prod_eq_one fun k _ ↦ by rw [Set.indicator_of_mem (hall k)]; rfl]
          · have hm : u ∉ Set.Ioo 0 (codeMinDist hK lam w c) :=
              fun h ↦ hall ((mem_Ioo_codeMinDist_iff hK lam w c u).mp h).2
            push Not at hall; rcases hall with ⟨k₀, hk₀⟩
            rw [Set.indicator_of_notMem hm]
            exact (Finset.prod_eq_zero (Finset.mem_univ k₀)
              (Set.indicator_of_notMem (not_lt.mpr hk₀ : c k₀ ∉ _) _)).symm
        simp_rw [hprod_ind]
        have hmeas_y : MeasurableSet {y : Fin n → ℝ | u < distDiag lam w y} :=
          measurableSet_lt measurable_const (by fun_prop)
        rw [lintegral_fin_prod_pi (fun _ : Fin K ↦ codePi D)
          (fun _ ↦ measurable_one.indicator hmeas_y)]
        simp [lintegral_indicator_one hmeas_y]
      · rw [Set.indicator_of_notMem hu]
        simp [fun c ↦ Set.indicator_of_notMem
          (fun hm ↦ hu ((mem_Ioo_codeMinDist_iff hK lam w c u).mp hm).1) (1 : ℝ → ℝ≥0∞)]
    simp_rw [hu_inner]
    set G_set : ℝ → Set (Fin n → ℝ) := fun u ↦
      {y | distDiag lam w y ≤ u ∧ Real.exp (infoNat D w y) ≤ γ}
    have hsub_meas : ∀ u : ℝ, MeasurableSet {y : Fin n → ℝ | distDiag lam w y ≤ u} :=
      fun _ ↦ measurableSet_le (by fun_prop) measurable_const
    have hinfo_meas : MeasurableSet {y : Fin n → ℝ | Real.exp (infoNat D w y) ≤ γ} :=
      measurableSet_le (by unfold infoNat info1d; fun_prop) measurable_const
    have hG_meas : ∀ u : ℝ, MeasurableSet (G_set u) := fun u ↦ (hsub_meas u).inter hinfo_meas
    have hpt_u : ∀ u : ℝ,
        Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun u ↦ (codePi D {y | u < distDiag lam w y}) ^ K) u ≤
          Set.indicator (Set.Ioo 0 (distDiag lam w 0))
            (fun u ↦ ENNReal.ofReal (Real.exp (-(K : ℝ) / γ)) +
              ∫⁻ y in (G_set u)ᶜ, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D) u := by
      intro u; by_cases hu : u ∈ Set.Ioo 0 (distDiag lam w 0)
      · simp only [Set.indicator_of_mem hu]
        have hcompl : {y : Fin n → ℝ | u < distDiag lam w y} = {y | distDiag lam w y ≤ u}ᶜ := by
          ext y; simp
        set q_enn := codePi D {y | distDiag lam w y ≤ u}
        set r_enn := ∫⁻ y in G_set u, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D
        set r_compl := ∫⁻ y in (G_set u)ᶜ, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D
        have hr_sum : r_enn + r_compl = 1 := by
          dsimp only [r_enn, r_compl]; rw [lintegral_add_compl _ (hG_meas u), hw_one]
        have hr_le1 : r_enn ≤ 1 := le_iff_exists_add.mpr ⟨r_compl, hr_sum.symm⟩
        have hr_le_γq : r_enn ≤ ENNReal.ofReal γ * q_enn := by
          have hsub_G : G_set u ⊆ {y | distDiag lam w y ≤ u} := fun _ hy ↦ hy.1
          calc r_enn ≤ ∫⁻ _ in G_set u, ENNReal.ofReal γ ∂codePi D :=
              setLIntegral_mono' (hG_meas u) fun _ hy ↦ ENNReal.ofReal_le_ofReal hy.2
            _ = ENNReal.ofReal γ * codePi D (G_set u) := by simp
            _ ≤ ENNReal.ofReal γ * q_enn := mul_le_mul_right (measure_mono hsub_G) _
        have hq_tr : q_enn.toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : q_enn ≤ 1)
        have hr_tr : r_enn.toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr_le1
        have hrq_tr : r_enn.toReal ≤ γ * q_enn.toReal := by
          have h := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (codePi D) _)) hr_le_γq
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le] at h
        have hreal := one_sub_pow_le_one_sub_add_exp (K := K) hγ hq_tr ENNReal.toReal_nonneg hr_tr
          hrq_tr
        have hlhs_eq : (codePi D {y | u < distDiag lam w y}) ^ K =
            ENNReal.ofReal ((1 - q_enn.toReal) ^ K) := by
          rw [hcompl, prob_compl_eq_one_sub (hsub_meas u),
            ENNReal.ofReal_pow (sub_nonneg.mpr hq_tr)]
          congr 1; rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal (measure_ne_top (codePi D) _)]
        have h1mr : ENNReal.ofReal (1 - r_enn.toReal) = r_compl := by
          have hrc_eq : r_compl = 1 - r_enn := by
            rw [← hr_sum,
              ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top hr_le1)]
          rw [hrc_eq, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hr_le1)]
        rw [hlhs_eq]
        calc ENNReal.ofReal ((1 - q_enn.toReal) ^ K)
            ≤ ENNReal.ofReal ((1 - r_enn.toReal) + Real.exp (-(K : ℝ) / γ)) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal (Real.exp (-(K : ℝ) / γ)) + r_compl := by
              rw [ENNReal.ofReal_add (sub_nonneg.mpr hr_tr) (Real.exp_pos _).le, h1mr, add_comm]
      · simp [Set.indicator_of_notMem hu]
    refine (lintegral_mono hpt_u).trans ?_
    have hsplit_ind : ∀ u : ℝ,
        Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun u ↦ ENNReal.ofReal (Real.exp (-(K : ℝ) / γ)) +
            ∫⁻ y in (G_set u)ᶜ, ENNReal.ofReal (Real.exp (infoNat D w y)) ∂codePi D) u =
        Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun _ ↦ ENNReal.ofReal (Real.exp (-(K : ℝ) / γ))) u +
        ∫⁻ y, Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun u ↦ Set.indicator (G_set u)ᶜ
            (fun y ↦ ENNReal.ofReal (Real.exp (infoNat D w y))) y) u ∂codePi D := fun u ↦ by
      by_cases hu : u ∈ Set.Ioo 0 (distDiag lam w 0)
      · simp only [Set.indicator_of_mem hu, lintegral_indicator (hG_meas u).compl]
      · simp [Set.indicator_of_notMem hu]
    simp_rw [hsplit_ind]
    have hjoint_uy_meas : Measurable (fun uy : ℝ × (Fin n → ℝ) ↦
        Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun u ↦ Set.indicator (G_set u)ᶜ
            (fun y' ↦ ENNReal.ofReal (Real.exp (infoNat D w y'))) uy.2) uy.1) := by
      let S₁ : Set (ℝ × (Fin n → ℝ)) := {uy | uy.1 ∈ Set.Ioo 0 (distDiag lam w 0)}
      let S₂ : Set (ℝ × (Fin n → ℝ)) := {uy | uy.2 ∈ (G_set uy.1)ᶜ}
      have hS1 : MeasurableSet S₁ := measurableSet_Ioo.preimage measurable_fst
      have h1 : MeasurableSet {uy : ℝ × (Fin n → ℝ) | distDiag lam w uy.2 ≤ uy.1} :=
        measurableSet_le (by unfold distDiag; fun_prop) measurable_fst
      have h2 : MeasurableSet {uy : ℝ × (Fin n → ℝ) | Real.exp (infoNat D w uy.2) ≤ γ} :=
        measurableSet_le (by unfold infoNat info1d; fun_prop) measurable_const
      have hS2 : MeasurableSet S₂ := (h1.inter h2).compl
      have hind_eq : (fun uy : ℝ × (Fin n → ℝ) ↦ Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun u ↦ Set.indicator (G_set u)ᶜ
            (fun y' ↦ ENNReal.ofReal (Real.exp (infoNat D w y'))) uy.2) uy.1) =
          (S₁ ∩ S₂).indicator (fun uy ↦ ENNReal.ofReal (Real.exp (infoNat D w uy.2))) := by
        ext uy; by_cases h1' : uy.1 ∈ Set.Ioo 0 (distDiag lam w 0)
        · by_cases h2' : uy.2 ∈ (G_set uy.1)ᶜ
          · rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2',
              Set.indicator_of_mem (⟨h1', h2'⟩ : uy ∈ S₁ ∩ S₂)]
          · rw [Set.indicator_of_mem h1', Set.indicator_of_notMem h2',
              Set.indicator_of_notMem (fun hm : uy ∈ S₁ ∩ S₂ ↦ h2' hm.2)]
        · rw [Set.indicator_of_notMem h1',
            Set.indicator_of_notMem (fun hm : uy ∈ S₁ ∩ S₂ ↦ h1' hm.1)]
      rw [hind_eq]
      exact (by unfold infoNat info1d; fun_prop : Measurable fun uy : ℝ × (Fin n → ℝ) ↦
        ENNReal.ofReal (Real.exp (infoNat D w uy.2))).indicator (hS1.inter hS2)
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo),
      lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero,
      MeasureTheory.lintegral_lintegral_swap
        (f := fun u y ↦ Set.indicator (Set.Ioo 0 (distDiag lam w 0))
          (fun u ↦ Set.indicator (G_set u)ᶜ
            (fun y' ↦ ENNReal.ofReal (Real.exp (infoNat D w y'))) y) u)
        hjoint_uy_meas.aemeasurable]
    refine add_le_add le_rfl (lintegral_mono fun y ↦ ?_)
    let A_u : Set ℝ := {u | u ∈ Set.Ioo 0 (distDiag lam w 0) ∧ y ∈ (G_set u)ᶜ}
    have hy_pull : ∀ u : ℝ, Set.indicator (Set.Ioo 0 (distDiag lam w 0))
        (fun u ↦ Set.indicator (G_set u)ᶜ
          (fun y ↦ ENNReal.ofReal (Real.exp (infoNat D w y))) y) u =
        ENNReal.ofReal (Real.exp (infoNat D w y)) * Set.indicator A_u 1 u := fun u ↦ by
      by_cases h1 : u ∈ Set.Ioo 0 (distDiag lam w 0)
      · by_cases h2 : y ∈ (G_set u)ᶜ
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (⟨h1, h2⟩ : u ∈ A_u), Pi.one_apply, mul_one]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (fun hm : u ∈ A_u ↦ h2 hm.2), mul_zero]
      · rw [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (fun hm : u ∈ A_u ↦ h1 hm.1), mul_zero]
    simp_rw [hy_pull]
    have hset_u : MeasurableSet {u : ℝ | u ∈ Set.Ioo 0 (distDiag lam w 0) ∧ y ∈ (G_set u)ᶜ} := by
      have hu1 : MeasurableSet {u : ℝ | distDiag lam w y ≤ u} :=
        measurableSet_le measurable_const measurable_id
      have hu2 : MeasurableSet {u : ℝ | Real.exp (infoNat D w y) ≤ γ} :=
        measurableSet_le measurable_const measurable_const
      have heq : {u : ℝ | u ∈ Set.Ioo 0 (distDiag lam w 0) ∧ y ∈ (G_set u)ᶜ} =
          Set.Ioo 0 (distDiag lam w 0) ∩ ({u | distDiag lam w y ≤ u} ∩
            {u | Real.exp (infoNat D w y) ≤ γ})ᶜ := rfl
      rw [heq]; exact measurableSet_Ioo.inter (hu1.inter hu2).compl
    rw [lintegral_const_mul _ (measurable_one.indicator hset_u), lintegral_indicator_one hset_u]
    refine mul_le_mul_right ?_ _
    by_cases hγ_lt : γ < Real.exp (infoNat D w y)
    · rw [Set.indicator_of_mem hγ_lt]
      calc volume {u : ℝ | u ∈ Set.Ioo 0 (distDiag lam w 0) ∧ y ∈ (G_set u)ᶜ}
          ≤ volume (Set.Ioo 0 (distDiag lam w 0)) := measure_mono fun _ hu ↦ hu.1
        _ = ENNReal.ofReal (distDiag lam w 0) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ ENNReal.ofReal (distDiag lam w y) + ENNReal.ofReal (distDiag lam w 0) := le_add_self
    · rw [Set.indicator_of_notMem hγ_lt, add_zero]
      have hsub_u : {u : ℝ | u ∈ Set.Ioo 0 (distDiag lam w 0) ∧ y ∈ (G_set u)ᶜ} ⊆
          Set.Ioo 0 (distDiag lam w y) := fun u ⟨⟨hu0, _⟩, hnotG⟩ ↦
        ⟨hu0, by by_contra! hle; exact hnotG ⟨hle, not_lt.mp hγ_lt⟩⟩
      exact (measure_mono hsub_u).trans_eq (by rw [Real.volume_Ioo, sub_zero])
  refine (lintegral_mono_ae hpt_w).trans_eq ?_
  have hH1_meas : Measurable (fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ENNReal.ofReal (distDiag lam wy.1 wy.2)) := by fun_prop
  have hH2_meas : Measurable (fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Set.indicator {wy : (Fin n → ℝ) × (Fin n → ℝ) | γ < Real.exp (infoNat D wy.1 wy.2)}
        (fun wy ↦ ENNReal.ofReal (distDiag lam wy.1 0)) wy) :=
    (by fun_prop : Measurable fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ENNReal.ofReal (distDiag lam wy.1 0)).indicator
      (measurableSet_lt measurable_const (by fun_prop))
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have hsplit_wy : ∀ w : Fin n → ℝ,
      (∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) *
        (ENNReal.ofReal (distDiag lam w y) + Set.indicator {y | γ < Real.exp (infoNat D w y)}
          (fun _ ↦ ENNReal.ofReal (distDiag lam w 0)) y) ∂codePi D) =
      (∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) *
        ENNReal.ofReal (distDiag lam w y) ∂codePi D) +
      (∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) *
        Set.indicator {wy : (Fin n → ℝ) × (Fin n → ℝ) | γ < Real.exp (infoNat D wy.1 wy.2)}
          (fun wy ↦ ENNReal.ofReal (distDiag lam wy.1 0)) (w, y) ∂codePi D) := fun w ↦ by
    simp_rw [mul_add]; rw [lintegral_add_left (by fun_prop)]; rfl
  simp_rw [hsplit_wy]
  have hmeas_int1 : Measurable (fun w : Fin n → ℝ ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (infoNat D w y)) *
        ENNReal.ofReal (distDiag lam w y) ∂codePi D) :=
    ((by fun_prop : Measurable fun wy : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ENNReal.ofReal (Real.exp (infoNat D wy.1 wy.2))).mul hH1_meas).lintegral_prod_right'
  rw [lintegral_add_left hmeas_int1, ← lintegral_coupled_eq_exp_infoNat hD0 hH1_meas,
    ← lintegral_coupled_eq_exp_infoNat hD0 hH2_meas]
  have hout_set : MeasurableSet
      {yz : (Fin n → ℝ) × (Fin n → ℝ) | γ < Real.exp (infoNat D (coupledVec D yz) yz.1)} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← lintegral_indicator hout_set, show (fun yz : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Set.indicator {wy : (Fin n → ℝ) × (Fin n → ℝ) | γ < Real.exp (infoNat D wy.1 wy.2)}
        (fun wy ↦ ENNReal.ofReal (distDiag lam wy.1 0)) (coupledVec D yz, yz.1)) =
      Set.indicator {yz | γ < Real.exp (infoNat D (coupledVec D yz) yz.1)}
        (fun yz ↦ ENNReal.ofReal (distDiag lam (coupledVec D yz) 0)) by
    ext yz; by_cases h : γ < Real.exp (infoNat D (coupledVec D yz) yz.1) <;> simp [h]]
  abel

private lemma lintegral_sq_stdG : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂stdG = 1 := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [stdG, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    TauCeti.Probability.integral_sq_gaussianReal 0 1]; simp

private lemma lintegral_distDiag_zero_pi {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ w, ENNReal.ofReal (distDiag lam w 0) ∂stdPi n = ENNReal.ofReal (∑ i : Fin n, lam i) := by
  simp_rw [show ∀ w : Fin n → ℝ, ENNReal.ofReal (distDiag lam w 0) =
      ∑ i : Fin n, ENNReal.ofReal (lam i) * ENNReal.ofReal ((w i) ^ 2) from fun w ↦ by
    simp only [distDiag, Pi.zero_apply, sub_zero]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hlam i)]
  rw [lintegral_sum_finset (stdPi n) Finset.univ
    (fun i w ↦ ENNReal.ofReal (lam i) * ENNReal.ofReal ((w i) ^ 2)) (by intro i _; fun_prop)]
  have hcoord : ∀ i : Fin n, ∫⁻ w, ENNReal.ofReal (lam i) * ENNReal.ofReal ((w i) ^ 2) ∂stdPi n =
      ENNReal.ofReal (lam i) := fun i ↦ by
    rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map
      (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) (by fun_prop) (measurable_pi_apply i),
      map_eval_stdPi i, lintegral_sq_stdG, mul_one]
  simp_rw [hcoord, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hlam i]

private lemma lintegral_distDiag_sq_zero_pi_le {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ w, ENNReal.ofReal ((distDiag lam w 0) ^ 2) ∂stdPi n ≤
      ENNReal.ofReal (3 * (∑ i : Fin n, lam i) ^ 2) := by
  set S_lam : ℝ := ∑ i : Fin n, lam i
  have hS_nn : 0 ≤ S_lam := Finset.sum_nonneg fun i _ ↦ hlam i
  have hpow4_G0 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂stdG = ENNReal.ofReal 3 := by
    rw [stdG]
    have hint : Integrable (fun x : ℝ ↦ (x - 0) ^ 4) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)).congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)])
    have h := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
    rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1] at h; simpa using h.symm
  have hpt : ∀ w : Fin n → ℝ, ENNReal.ofReal ((distDiag lam w 0) ^ 2) ≤
      ENNReal.ofReal S_lam * ∑ i : Fin n, ENNReal.ofReal (lam i) * ENNReal.ofReal ((w i) ^ 4) :=
    fun w ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin n ↦ √(lam i)) (fun i : Fin n ↦ √(lam i) * (w i) ^ 2)
      rw [show ∑ i : Fin n, √(lam i) * (√(lam i) * (w i) ^ 2) = distDiag lam w 0 from by
          simp only [distDiag, Pi.zero_apply, sub_zero]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← sq, Real.sq_sqrt (hlam i)],
        show ∑ i : Fin n, (√(lam i)) ^ 2 = S_lam from
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hlam i),
        show ∑ i : Fin n, (√(lam i) * (w i) ^ 2) ^ 2 = ∑ i : Fin n, lam i * (w i) ^ 4 from
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam i)]; ring] at hcs
      refine (ENNReal.ofReal_le_ofReal hcs).trans_eq ?_
      rw [ENNReal.ofReal_mul hS_nn,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hlam i) (by positivity)]
      exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hlam i))
  calc ∫⁻ w, ENNReal.ofReal ((distDiag lam w 0) ^ 2) ∂stdPi n
      ≤ ∫⁻ w, ENNReal.ofReal S_lam *
          (∑ i : Fin n, ENNReal.ofReal (lam i) * ENNReal.ofReal ((w i) ^ 4)) ∂stdPi n :=
        lintegral_mono hpt
    _ = ENNReal.ofReal S_lam * ∑ i : Fin n, ENNReal.ofReal (lam i) * ENNReal.ofReal 3 := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_sum_finset (stdPi n) Finset.univ
          (fun i w ↦ ENNReal.ofReal (lam i) * ENNReal.ofReal ((w i) ^ 4))
          (by intro i _; fun_prop)]
        refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [lintegral_const_mul _ (by fun_prop),
          ← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 4)) (by fun_prop)
            (measurable_pi_apply i), map_eval_stdPi i, hpow4_G0]
    _ = ENNReal.ofReal (3 * S_lam ^ 2) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hlam i,
          ← ENNReal.ofReal_mul hS_nn, ← ENNReal.ofReal_mul hS_nn]; congr 1; ring

/-- **Single-Shot Oracle Waterfilling Bound (`\label{eq:uwf_1}`, general $\varepsilon > 0$)**:
for any $n \ge 1$, waterfilling level $t > 0$, gap $\varepsilon > 0$, positive semidefinite
$\Sigma_X \in \mathbb{S}_+^n$, and codebook size
$M \ge 1 + \lceil 2^{n (R_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), t) + 2\varepsilon)} \rceil$,
there exists an $(n, M)$ oracle quantizer attaining the single-shot Gaussian random-coding bound
with subgaussian-to-subexponential tail exponent. -/
theorem oracleQuantizer_exists_distortion_le_wfDistortion_param_general {n M : ℕ} (hn : 0 < n)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef)
    (hM : 1 + Nat.ceil
        ((2 : ℝ) ^ ((n : ℝ) * (wfRateParam (symmSpectrum SigmaX) t + 2 * ε))) ≤ M) :
    ∃ Q : OracleQuantizer n M,
      ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        (n : ℝ) * wfDistortionParam (symmSpectrum SigmaX) t +
          (Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε)) + √3 * Real.exp (-(n : ℝ) *
            min (((Real.log 2) ^ 2 / 48) * ε ^ 2) ((Real.log 2 / 10) * ε))) * SigmaX.trace := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam : Fin n → ℝ := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  have htr_lam : ∑ i : Fin n, lam i = SigmaX.trace := sum_symmSpectrum_eq_trace hSigma.isHermitian
  have htr_nn : 0 ≤ SigmaX.trace := by rw [← htr_lam]; exact Finset.sum_nonneg fun i _ ↦ hlam i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set R₀ : ℝ := wfRateParam lam t
  set K : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (R₀ + 2 * ε)))
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hM_pos : 0 < M := by omega
  set γ : ℝ := (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
  have hK_div_γ : (2 : ℝ) ^ ((n : ℝ) * ε) ≤ (K : ℝ) / γ := by
    rw [le_div_iff₀ hγ_pos]
    calc (2 : ℝ) ^ ((n : ℝ) * ε) * γ = (2 : ℝ) ^ ((n : ℝ) * (R₀ + 2 * ε)) := by
          simp only [γ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ ≤ (K : ℝ) := Nat.le_ceil _
  set D : Fin n → ℝ := fun i ↦ if lam i ≤ t then 1 else t / lam i
  have hD0 : ∀ i : Fin n, 0 < D i := fun i ↦ by
    dsimp only [D]; split_ifs with hle; · exact zero_lt_one
    · exact div_pos ht (lt_of_lt_of_le ht (not_le.mp hle).le)
  have hD1 : ∀ i : Fin n, D i ≤ 1 := fun i ↦ by
    dsimp only [D]; split_ifs with hle; · exact le_rfl
    · exact (div_le_one (lt_of_lt_of_le ht (not_le.mp hle).le)).mpr (not_le.mp hle).le
  have hlamD : ∀ i : Fin n, lam i * D i = min (lam i) t := fun i ↦ by
    dsimp only [D]; split_ifs with hle; · rw [mul_one, min_eq_left hle]
    · have hlt := not_le.mp hle; rw [mul_div_cancel₀ _ (lt_trans ht hlt).ne', min_eq_right hlt.le]
  have hsum_logD : ∑ i : Fin n, 2⁻¹ * Real.log (1 / D i) = (n : ℝ) * Real.log 2 * R₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ i : Fin n,
        Real.log (1 / D i) = Real.log 2 * max 0 (Real.logb 2 (lam i / t)) := fun i ↦ by
      dsimp only [D]; split_ifs with hle
      · have hle0 : Real.logb 2 (lam i / t) ≤ 0 := by
          rw [Real.logb]; rcases eq_or_lt_of_le (hlam i) with hi0 | hi_pos
          · simp [← hi0]
          · exact div_nonpos_of_nonpos_of_nonneg
              (Real.log_nonpos (div_pos hi_pos ht).le ((div_le_one ht).mpr hle)) hlog2.le
        simp [max_eq_left hle0]
      · have hge0 : 0 ≤ Real.logb 2 (lam i / t) := by
          rw [Real.logb]
          exact div_nonneg (Real.log_pos ((one_lt_div ht).mpr (not_le.mp hle))).le hlog2.le
        rw [one_div_div, max_eq_right hge0, Real.logb, mul_div_cancel₀ _ hlog2.ne']
    simp_rw [hterm, ← mul_assoc]; dsimp only [R₀]
    rw [← Finset.mul_sum, wfRateParam_apply]; field_simp [hn_ne]
  have havg_c := single_shot_random_coding_lintegral hK_pos (lam := lam) hD0 hD1 hγ_pos
  have hterm1 : ∫⁻ yz, ENNReal.ofReal (distDiag lam (coupledVec D yz) yz.1) ∂coupledMeas D =
      ENNReal.ofReal ((n : ℝ) * wfDistortionParam lam t) := by
    have hpt : ∀ yz : (Fin n → ℝ) × (Fin n → ℝ),
        ENNReal.ofReal (distDiag lam (coupledVec D yz) yz.1) =
          ∑ i : Fin n, ENNReal.ofReal (min (lam i) t) * ENNReal.ofReal ((yz.2 i) ^ 2) :=
      fun yz ↦ by
      simp only [distDiag, coupledVec, add_sub_cancel_left, mul_pow, Real.sq_sqrt (hD0 _).le,
        ← mul_assoc, hlamD]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (le_min (hlam i) ht.le) (sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (le_min (hlam i) ht.le)
    simp_rw [hpt]
    rw [lintegral_sum_finset (coupledMeas D) Finset.univ
      (fun i yz ↦ ENNReal.ofReal (min (lam i) t) * ENNReal.ofReal ((yz.2 i) ^ 2))
      (by intro i _; fun_prop)]
    have hcoord : ∀ i : Fin n,
        ∫⁻ yz, ENNReal.ofReal (min (lam i) t) * ENNReal.ofReal ((yz.2 i) ^ 2) ∂coupledMeas D =
          ENNReal.ofReal (min (lam i) t) := fun i ↦ by
      rw [lintegral_const_mul _ (by fun_prop)]
      have hsnd : (coupledMeas D).map Prod.snd = stdPi n := by
        rw [coupledMeas]; exact Measure.snd_prod
      have hmap_i : (coupledMeas D).map (fun yz ↦ yz.2 i) = stdG := by
        rw [show (fun yz : (Fin n → ℝ) × (Fin n → ℝ) ↦ yz.2 i) = Function.eval i ∘ Prod.snd
            from rfl, ← Measure.map_map (measurable_pi_apply i) measurable_snd, hsnd,
          map_eval_stdPi i]
      rw [← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) (by fun_prop) (by fun_prop),
        hmap_i, lintegral_sq_stdG, mul_one]
    simp_rw [hcoord, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_min (hlam i) ht.le]
    rw [wfDistortionParam_apply, ← mul_assoc, mul_one_div_cancel hn_ne, one_mul]
  have hterm2 : ENNReal.ofReal (Real.exp (-(K : ℝ) / γ)) *
      ∫⁻ w, ENNReal.ofReal (distDiag lam w 0) ∂stdPi n ≤
      ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε)) * SigmaX.trace) := by
    rw [lintegral_distDiag_zero_pi hlam, htr_lam, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) htr_nn)
    rw [neg_div]; linarith
  set E_out : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {yz | γ < Real.exp (infoNat D (coupledVec D yz) yz.1)}
  have hE_out_eq : E_out = {yz | 2 * Real.log 2 * (n : ℝ) * ε <
      ∑ i : Fin n, ((coupledVec D yz i) ^ 2 - (yz.2 i) ^ 2)} := by
    ext yz
    change γ < Real.exp (infoNat D (coupledVec D yz) yz.1) ↔
      2 * Real.log 2 * (n : ℝ) * ε < ∑ i : Fin n, ((coupledVec D yz i) ^ 2 - (yz.2 i) ^ 2)
    have hinfo_yz : infoNat D (coupledVec D yz) yz.1 = (n : ℝ) * Real.log 2 * R₀ +
        2⁻¹ * ∑ i : Fin n, ((coupledVec D yz i) ^ 2 - (yz.2 i) ^ 2) := by
      have hcoord : ∀ i : Fin n, info1d (D i) (coupledVec D yz i) (yz.1 i) =
          2⁻¹ * Real.log (1 / D i) + 2⁻¹ * ((coupledVec D yz i) ^ 2 - (yz.2 i) ^ 2) := fun i ↦ by
        simp only [info1d, coupledVec, add_sub_cancel_left, mul_pow, Real.sq_sqrt (hD0 i).le]
        field_simp [(hD0 i).ne']; ring
      simp only [infoNat, hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_logD]
    have hγ_exp : γ = Real.exp ((n : ℝ) * Real.log 2 * (R₀ + ε)) := by
      simp only [γ, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hinfo_yz, hγ_exp, Real.exp_lt_exp]; constructor <;> intro h <;> linarith
  have hterm3 : ∫⁻ yz in E_out, ENNReal.ofReal (distDiag lam (coupledVec D yz) 0) ∂coupledMeas D ≤
      ENNReal.ofReal (√3 * Real.exp (-(n : ℝ) *
        min (((Real.log 2) ^ 2 / 48) * ε ^ 2) ((Real.log 2 / 10) * ε)) * SigmaX.trace) := by
    have htail := tail_sq_diff_coupled_pi_le hD0 hD1 hε; rw [← hE_out_eq] at htail
    rcases eq_or_lt_of_le htr_nn with htr0 | htr_pos
    · have hall0 : ∀ i : Fin n, lam i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp (htr_lam.trans htr0.symm) i
          (Finset.mem_univ i)
      simp [distDiag, hall0, ← htr0]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := coupledMeas D) (s := E_out)) with hp0 | hp_pos
    · have hnull : coupledMeas D E_out = 0 :=
        (ENNReal.toReal_eq_zero_iff (coupledMeas D E_out)).mp hp0.symm |>.resolve_right
          (measure_ne_top (coupledMeas D) _)
      rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]; exact bot_le
    · set p_e : ℝ := (coupledMeas D).real E_out; set a : ℝ := √3 * SigmaX.trace / √p_e
      have ha_pos : 0 < a := div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) htr_pos)
        (Real.sqrt_pos.mpr hp_pos)
      have hpt_amgm : ∀ yz : (Fin n → ℝ) × (Fin n → ℝ),
          ENNReal.ofReal (distDiag lam (coupledVec D yz) 0) ≤
            ENNReal.ofReal ((2 * a)⁻¹) * ENNReal.ofReal ((distDiag lam (coupledVec D yz) 0) ^ 2) +
            ENNReal.ofReal (a / 2) := fun yz ↦ by
        set x := distDiag lam (coupledVec D yz) 0
        have hx_le : x ≤ (2 * a)⁻¹ * x ^ 2 + a / 2 := by
          have hdiv := div_nonneg (sq_nonneg (x - a)) (by positivity : 0 ≤ 2 * a)
          have hcalc : (x - a) ^ 2 / (2 * a) = (2 * a)⁻¹ * x ^ 2 + a / 2 - x := by
            field_simp [ha_pos.ne']; ring
          linarith
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hx_le
      have hsq_push :
          ∫⁻ yz, ENNReal.ofReal ((distDiag lam (coupledVec D yz) 0) ^ 2) ∂coupledMeas D =
            ∫⁻ w, ENNReal.ofReal ((distDiag lam w 0) ^ 2) ∂stdPi n := by
        rw [← lintegral_map (f := fun w ↦ ENNReal.ofReal ((distDiag lam w 0) ^ 2)) (by fun_prop)
          (measurable_coupledVec D), map_coupled_pi_gaussianReal hD0 hD1]
      calc ∫⁻ yz in E_out, ENNReal.ofReal (distDiag lam (coupledVec D yz) 0) ∂coupledMeas D
          ≤ ∫⁻ yz in E_out, (ENNReal.ofReal ((2 * a)⁻¹) *
              ENNReal.ofReal ((distDiag lam (coupledVec D yz) 0) ^ 2) +
              ENNReal.ofReal (a / 2)) ∂coupledMeas D := lintegral_mono hpt_amgm
        _ = ENNReal.ofReal ((2 * a)⁻¹) *
              (∫⁻ yz in E_out, ENNReal.ofReal ((distDiag lam (coupledVec D yz) 0) ^ 2)
                ∂coupledMeas D) + ENNReal.ofReal (a / 2) * coupledMeas D E_out := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
              setLIntegral_const]
        _ ≤ ENNReal.ofReal ((2 * a)⁻¹) * ENNReal.ofReal (3 * SigmaX.trace ^ 2) +
              ENNReal.ofReal (a / 2) * ENNReal.ofReal p_e := by
            refine add_le_add (mul_le_mul_right ?_ _) ?_
            · have hsq_le := lintegral_distDiag_sq_zero_pi_le hlam; rw [htr_lam] at hsq_le
              exact (setLIntegral_le_lintegral _ _).trans (hsq_push.trans_le hsq_le)
            · dsimp only [p_e]
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (coupledMeas D) _)]
        _ = ENNReal.ofReal (√3 * √p_e * SigmaX.trace) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; have hpe_ne : √p_e ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
            have h3_ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hpart1 : (2 * a)⁻¹ * (3 * SigmaX.trace ^ 2) = √3 * √p_e * SigmaX.trace / 2 := by
              dsimp only [a]; rw [show (3 : ℝ) * SigmaX.trace ^ 2 = (√3 * √3) * SigmaX.trace ^ 2
                by rw [Real.mul_self_sqrt (by norm_num)]]; field_simp [hpe_ne, h3_ne, htr_pos.ne']
            have hpart2 : a / 2 * p_e = √3 * √p_e * SigmaX.trace / 2 := by
              dsimp only [a]; nth_rw 2 [← Real.mul_self_sqrt hp_pos.le]; field_simp [hpe_ne]
            rw [hpart1, hpart2]; ring
        _ ≤ ENNReal.ofReal (√3 * Real.exp (-(n : ℝ) *
              min (((Real.log 2) ^ 2 / 48) * ε ^ 2) ((Real.log 2 / 10) * ε)) * SigmaX.trace) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt htail).trans_eq ?_)
                (Real.sqrt_nonneg 3)) htr_nn)
            have h2exp : Real.exp (-(n : ℝ) *
                min (((Real.log 2) ^ 2 / 24) * ε ^ 2) ((Real.log 2 / 5) * ε)) =
                (Real.exp (-(n : ℝ) *
                  min (((Real.log 2) ^ 2 / 48) * ε ^ 2) ((Real.log 2 / 10) * ε))) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1
              have hmin2 : 2 * min (((Real.log 2) ^ 2 / 48) * ε ^ 2) ((Real.log 2 / 10) * ε) =
                  min (((Real.log 2) ^ 2 / 24) * ε ^ 2) ((Real.log 2 / 5) * ε) := by
                rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
              push_cast; nlinarith
            rw [h2exp, Real.sqrt_sq (Real.exp_pos _).le]
  set B_rhs : ℝ := (n : ℝ) * wfDistortionParam lam t + (Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε)) +
    √3 * Real.exp (-(n : ℝ) *
      min (((Real.log 2) ^ 2 / 48) * ε ^ 2) ((Real.log 2 / 10) * ε))) * SigmaX.trace
  have hwf_nn : 0 ≤ (n : ℝ) * wfDistortionParam lam t := by
    rw [wfDistortionParam_apply]
    exact mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ le_min (hlam i) ht.le))
  have hF_meas : Measurable (fun c : Fin K → (Fin n → ℝ) ↦
      ∫⁻ w, ENNReal.ofReal (codeMinDist hK_pos lam w c) ∂stdPi n) :=
    (by fun_prop : Measurable fun cw : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦
      ENNReal.ofReal (codeMinDist hK_pos lam cw.2 cw.1)).lintegral_prod_right'
  have havg_bound : ∫⁻ c, (∫⁻ w, ENNReal.ofReal (codeMinDist hK_pos lam w c) ∂stdPi n)
      ∂(Measure.pi fun _ : Fin K ↦ codePi D) ≤ ENNReal.ofReal B_rhs := by
    refine havg_c.trans ((add_le_add (add_le_add hterm1.le hterm2) hterm3).trans_eq ?_)
    rw [← ENNReal.ofReal_add hwf_nn (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [B_rhs]; ring
  obtain ⟨c₀, hc₀⟩ := exists_le_of_lintegral_le hF_meas ENNReal.ofReal_ne_top havg_bound
  let dec : Fin M → EuclideanSpace ℝ (Fin n) := fun m ↦
    if m.val = 0 then 0
    else if hmk : m.val - 1 < K then Matrix.toEuclideanLin U (WithLp.toLp 2 (c₀ ⟨m.val - 1, hmk⟩))
    else 0
  let Q := nearestNeighborQuantizer SigmaX hM_pos dec; refine ⟨Q, ?_⟩
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  have hpt_Q : ∀ w : EuclideanSpace ℝ (Fin n),
      quadDistortion SigmaX w (Q.reconstruct w) ≤ codeMinDist hK_pos lam (Uᵀ *ᵥ w.ofLp) c₀ := by
    intro w; rw [codeMinDist]; refine le_min ?_ (Finset.le_inf' _ _ fun k _ ↦ ?_)
    · calc quadDistortion SigmaX w (Q.reconstruct w)
          ≤ quadDistortion SigmaX w (dec ⟨0, hM_pos⟩) :=
            nearestNeighborQuantizer_reconstruct_le SigmaX hM_pos dec w ⟨0, hM_pos⟩
        _ = distDiag lam (Uᵀ *ᵥ w.ofLp) 0 := by
            rw [show dec ⟨0, hM_pos⟩ = 0 by simp [dec], hSigma_eq,
              quadDistortion_orthogonal_diagonal]; simp [distDiag]
    · have hk_M : k.val + 1 < M := by have := k.isLt; omega
      have hrot_k : Uᵀ *ᵥ (Matrix.toEuclideanLin U (WithLp.toLp 2 (c₀ k))).ofLp = c₀ k := by
        change Uᵀ *ᵥ (U *ᵥ c₀ k) = c₀ k; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      calc quadDistortion SigmaX w (Q.reconstruct w)
          ≤ quadDistortion SigmaX w (dec ⟨k.val + 1, hk_M⟩) :=
            nearestNeighborQuantizer_reconstruct_le SigmaX hM_pos dec w ⟨k.val + 1, hk_M⟩
        _ = distDiag lam (Uᵀ *ᵥ w.ofLp) (c₀ k) := by
            rw [show dec ⟨k.val + 1, hk_M⟩ = Matrix.toEuclideanLin U (WithLp.toLp 2 (c₀ k)) by
              simp [dec, k.isLt], hSigma_eq, quadDistortion_orthogonal_diagonal, hrot_k]; rfl
  have hlint_Q : ∫⁻ w, ENNReal.ofReal (quadDistortion SigmaX w (Q.reconstruct w))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ ENNReal.ofReal B_rhs := by
    calc ∫⁻ w, ENNReal.ofReal (quadDistortion SigmaX w (Q.reconstruct w))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        ≤ ∫⁻ w, ENNReal.ofReal (codeMinDist hK_pos lam (Uᵀ *ᵥ w.ofLp) c₀)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
          lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hpt_Q w)
      _ = ∫⁻ w', ENNReal.ofReal (codeMinDist hK_pos lam w' c₀) ∂stdPi n := by
          rw [← lintegral_map (f := fun w' ↦ ENNReal.ofReal (codeMinDist hK_pos lam w' c₀))
            (by fun_prop) (measurable_orthTranspose hU), map_orthTranspose_stdGaussian' hU]
      _ ≤ ENNReal.ofReal B_rhs := hc₀
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w ↦ quadDistortion_nonneg hSigma w (Q.reconstruct w))
    (measurable_quadDistortion_reconstruct SigmaX Q).aestronglyMeasurable]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_Q
  rwa [ENNReal.toReal_ofReal (add_nonneg hwf_nn (by positivity))] at htr

/-- **Single-Shot Oracle Waterfilling Bound (`\label{eq:uwf_1}`, Appendix F)**:
for $0 < \varepsilon \le \frac{24}{5 \ln 2}$, $t > 0$, $n \ge 1$, $\Sigma_X \succeq 0$, and
$M \ge 1 + \lceil 2^{n (R_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), t) + 2\varepsilon)} \rceil$,
there exists an $(n, M)$ oracle quantizer $Q$ satisfying
$\mathbb{E}[d_{\Sigma_X}(W, Q.\mathrm{reconstruct}(W))] \le
n D_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), t) +
(e^{-2^{n\varepsilon}} + \sqrt{3}\, e^{-((\ln 2)^2 / 48) n \varepsilon^2}) \mathrm{tr}\,\Sigma_X$.
-/
theorem oracleQuantizer_exists_distortion_le_wfDistortion_param {n M : ℕ} (hn : 0 < n)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hε_le : ε ≤ 24 / (5 * Real.log 2))
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (hM : 1 + Nat.ceil
        ((2 : ℝ) ^ ((n : ℝ) * (wfRateParam (symmSpectrum SigmaX) t + 2 * ε))) ≤ M) :
    ∃ Q : OracleQuantizer n M,
      ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        (n : ℝ) * wfDistortionParam (symmSpectrum SigmaX) t +
          (Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε)) +
            √3 * Real.exp (-((Real.log 2) ^ 2 / 48) * (n : ℝ) * ε ^ 2)) * SigmaX.trace := by
  obtain ⟨Q, hQ⟩ :=
    oracleQuantizer_exists_distortion_le_wfDistortion_param_general hn ht hε hSigma hM
  refine ⟨Q, hQ.trans_eq ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle_min : ((Real.log 2) ^ 2 / 48) * ε ^ 2 ≤ (Real.log 2 / 10) * ε := by
    have hmul : Real.log 2 * ε ≤ 24 / 5 := by
      have := mul_le_mul_of_nonneg_left hε_le hlog2.le; field_simp [hlog2.ne'] at this; linarith
    nlinarith [mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ Real.log 2 * ε)]
  rw [min_eq_left hle_min]; ring

/-! ### Proposition 2.1 Upper Bound -/

private lemma zero_quantizer_distortion_le_trace {n M : ℕ} (hM : 0 < M)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef) :
    ∃ Q : OracleQuantizer n M,
      ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ SigmaX.trace := by
  let Q : OracleQuantizer n M :=
    { enc := fun _ ↦ ⟨0, hM⟩, dec := fun _ ↦ 0, measurable_enc := measurable_const }
  refine ⟨Q, le_of_eq ?_⟩
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX
  have hpt : ∀ w, quadDistortion SigmaX w (Q.reconstruct w) = distDiag lam (Uᵀ *ᵥ w.ofLp) 0 :=
    fun w ↦ by
      rw [OracleQuantizer.reconstruct_apply]
      simp [Q, hSigma_eq, quadDistortion_orthogonal_diagonal, distDiag]
  have hlint : ∫⁻ w, ENNReal.ofReal (quadDistortion SigmaX w (Q.reconstruct w))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = ENNReal.ofReal SigmaX.trace := by
    simp_rw [hpt]
    rw [← lintegral_map (f := fun w' ↦ ENNReal.ofReal (distDiag lam w' 0)) (by fun_prop)
      (measurable_orthTranspose hU), map_orthTranspose_stdGaussian' hU,
      lintegral_distDiag_zero_pi (symmSpectrum_nonneg hSigma),
      sum_symmSpectrum_eq_trace hSigma.isHermitian]
  have htr_nn : 0 ≤ SigmaX.trace := by
    rw [← sum_symmSpectrum_eq_trace hSigma.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ symmSpectrum_nonneg hSigma i
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w ↦ quadDistortion_nonneg hSigma w (Q.reconstruct w))
    (measurable_quadDistortion_reconstruct SigmaX Q).aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal htr_nn]

private lemma wfDistortion_nonneg {n : ℕ} (hn : 0 < n) (R : ℝ)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef) :
    0 ≤ wfDistortion R SigmaX := by
  by_cases hR : R ≤ 0
  · rw [wfDistortion_of_rate_nonpos hSigma hR]
    have htr_nn : 0 ≤ SigmaX.trace := by
      rw [← sum_symmSpectrum_eq_trace hSigma.isHermitian]
      exact Finset.sum_nonneg fun i _ ↦ symmSpectrum_nonneg hSigma i
    positivity
  push Not at hR
  set lam := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hlam i) with hsum0 | hsum_pos
  · rw [wfDistortion_def, wfDistortionVec_of_sum_eq_zero hlam hsum0.symm]
  · rw [wfDistortion_def, wfDistortionVec_def, wfDistortionParam_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ le_min (hlam i) (wfLevelOfRate_pos hn hlam hsum_pos hR).le)

/-- **Proposition 2.1 (Upper Bound)**:
for every $B > 0$, there exists $c = c(B) > 0$ such that for any $n \ge 1$, any codebook size $M$
and rate $R$ with $2^{n R} \le M$, and any positive semidefinite $\Sigma_X \in \mathbb{S}_+^n$,
there exists an $(n, M)$ oracle quantizer $Q$ satisfying
$\mathbb{E}_{W \sim \mathcal{N}(0, I_n)}[d_{\Sigma_X}(W, Q.\mathrm{reconstruct}(W))] \le
n \mathbf{D}_{\mathrm{wf}}(R - c\sqrt{(\log n)/n}, \Sigma_X) + c n^{-B} \mathrm{tr}\,\Sigma_X$. -/
theorem oracleQuantizer_exists_distortion_le_wfDistortion {B : ℝ} (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n M : ℕ}, 0 < n → ∀ {R : ℝ}, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ) →
        ∀ {SigmaX : Matrix (Fin n) (Fin n) ℝ}, SigmaX.PosSemidef →
        ∃ Q : OracleQuantizer n M,
          ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            (n : ℝ) * wfDistortion (R - c * √(Real.log n / n)) SigmaX +
              c * (n : ℝ) ^ (-B) * SigmaX.trace := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε₀ : ℝ := 24 / (5 * Real.log 2); have hε₀_pos : 0 < ε₀ := by positivity
  set c₂ : ℝ := (Real.log 2) ^ 2 / 48
  set a : ℝ := max 3 (max (B / Real.log 2) √((B + 1) / c₂))
  have ha_ge3 : 3 ≤ a := le_max_left _ _; have ha_pos : 0 < a := by linarith
  have ha_log2 : B ≤ a * Real.log 2 :=
    (div_le_iff₀ hlog2).mp ((le_max_left _ _).trans (le_max_right _ _))
  have ha_c₂ : B ≤ c₂ * a ^ 2 := by
    have hle : √((B + 1) / c₂) ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    have hsq : (B + 1) / c₂ ≤ a ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    linarith [(div_le_iff₀ (by positivity : 0 < c₂)).mp hsq]
  set N₀ : ℕ := max 5 (Nat.ceil ((2 * a / ε₀) ^ 4) + 1); have hN₀_ge5 : 5 ≤ N₀ := le_max_left _ _
  set c : ℝ := max (3 * a) (max (1 + √3) ((N₀ : ℝ) ^ B))
  have hc_ge3a : 3 * a ≤ c := le_max_left _ _; have hc_pos : 0 < c := by linarith
  have hc_ge_tail : 1 + √3 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc_ge_N₀ : (N₀ : ℝ) ^ B ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, hc_pos, fun {n M} hn {R} hMR {SigmaX} hSigma ↦ ?_⟩
  have hM_pos : 0 < M :=
    Nat.cast_pos.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hMR)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htr_nn : 0 ≤ SigmaX.trace := by
    rw [← sum_symmSpectrum_eq_trace hSigma.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ symmSpectrum_nonneg hSigma i
  set R_sh : ℝ := R - c * √(Real.log n / n)
  have hwf_nn : 0 ≤ (n : ℝ) * wfDistortion R_sh SigmaX :=
    mul_nonneg hn_pos.le (wfDistortion_nonneg hn R_sh hSigma)
  by_cases hn_small : n < N₀
  · obtain ⟨Q, hQ⟩ := zero_quantizer_distortion_le_trace hM_pos hSigma; refine ⟨Q, hQ.trans ?_⟩
    have hpow_le : (n : ℝ) ^ B ≤ c :=
      (Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr hn_small.le) hB.le).trans hc_ge_N₀
    have h1_le : 1 ≤ c * (n : ℝ) ^ (-B) := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn_pos B)]
      exact hpow_le
    nlinarith [mul_le_mul_of_nonneg_right h1_le htr_nn]
  push Not at hn_small
  by_cases hR_sh : R_sh ≤ 0
  · obtain ⟨Q, hQ⟩ := zero_quantizer_distortion_le_trace hM_pos hSigma; refine ⟨Q, hQ.trans ?_⟩
    rw [wfDistortion_of_rate_nonpos hSigma hR_sh, ← mul_assoc, mul_one_div_cancel hn_pos.ne',
      one_mul]
    linarith [mul_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hn_pos.le (-B))) htr_nn]
  push Not at hR_sh
  rcases eq_or_lt_of_le htr_nn with htr0 | htr_pos
  · obtain ⟨Q, hQ⟩ := zero_quantizer_distortion_le_trace hM_pos hSigma
    refine ⟨Q, (hQ.trans_eq htr0.symm).trans ?_⟩
    rw [← htr0, mul_zero, add_zero]; exact hwf_nn
  have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀_ge5.trans hn_small
  have hlog2_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hlogn_gt1 : 1 < Real.log n := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    exact hlog4.trans_lt (Real.log_lt_log (by norm_num) (by linarith))
  have hlogn_le_2sqrt : Real.log n ≤ 2 * √(n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    have h2 : Real.log n = 2 * Real.log (√(n : ℝ)) := by rw [Real.log_sqrt hn_pos.le]; ring
    linarith
  have hN₀_pow : (2 * a / ε₀) ^ 4 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _))).trans
      (Nat.cast_le.mpr hn_small))
  have hsqrtn_ge : (2 * a / ε₀) ^ 2 ≤ √(n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * a / ε₀) ^ 2),
      show ((2 * a / ε₀) ^ 2) ^ 2 = (2 * a / ε₀) ^ 4 by ring]
    exact Real.sqrt_le_sqrt hN₀_pow
  have hratio_le : Real.log n / (n : ℝ) ≤ (ε₀ / a) ^ 2 := by
    have hdiv1 : Real.log n / (n : ℝ) ≤ 2 / √(n : ℝ) := by
      refine (div_le_div_of_nonneg_right hlogn_le_2sqrt hn_pos.le).trans_eq ?_
      nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    calc Real.log n / (n : ℝ) ≤ 2 / √(n : ℝ) := hdiv1
      _ ≤ 2 / ((2 * a / ε₀) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtn_ge
      _ = (ε₀ / a) ^ 2 / 2 := by field_simp [ha_pos.ne', hε₀_pos.ne']
      _ ≤ (ε₀ / a) ^ 2 := by nlinarith [sq_nonneg (ε₀ / a)]
  set ε_n : ℝ := a * √(Real.log n / n)
  have hratio_pos : 0 < Real.log n / (n : ℝ) := div_pos (by linarith) hn_pos
  have hε_n_pos : 0 < ε_n := mul_pos ha_pos (Real.sqrt_pos.mpr hratio_pos)
  have hε_n_le : ε_n ≤ ε₀ := by
    have hsq_le : √(Real.log n / (n : ℝ)) ≤ ε₀ / a := by
      rw [← Real.sqrt_sq (div_pos hε₀_pos ha_pos).le]; exact Real.sqrt_le_sqrt hratio_le
    exact (mul_le_mul_of_nonneg_left hsq_le ha_pos.le).trans_eq (mul_div_cancel₀ ε₀ ha_pos.ne')
  have hn_ε_ge : a * Real.log n ≤ (n : ℝ) * ε_n := by
    have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hsq_log : Real.log n ≤ √((n : ℝ) * Real.log n) := by
      nth_rw 1 [← Real.sqrt_sq (by linarith : 0 ≤ Real.log n)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1_sq : ((n : ℝ) * √(Real.log n / (n : ℝ))) ^ 2 = (n : ℝ) * Real.log n := by
      rw [mul_pow, Real.sq_sqrt hratio_pos.le]; field_simp [hn_pos.ne']
    have h1 : (n : ℝ) * √(Real.log n / (n : ℝ)) = √((n : ℝ) * Real.log n) := by
      rw [← h1_sq, Real.sqrt_sq (mul_nonneg hn_pos.le (Real.sqrt_nonneg _))]
    rw [show (n : ℝ) * ε_n = a * ((n : ℝ) * √(Real.log n / (n : ℝ))) by simp only [ε_n]; ring, h1]
    exact mul_le_mul_of_nonneg_left hsq_log ha_pos.le
  set lam := symmSpectrum SigmaX; have hlam := symmSpectrum_nonneg hSigma
  have hsum_pos : 0 < ∑ i : Fin n, lam i := by rwa [sum_symmSpectrum_eq_trace hSigma.isHermitian]
  set t := wfLevelOfRate lam R_sh; have ht_pos : 0 < t := wfLevelOfRate_pos hn hlam hsum_pos hR_sh
  have hR_eq : wfRateParam lam t = R_sh := wfRateParam_wfLevelOfRate hn hlam hsum_pos hR_sh
  have hM_card : 1 + Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (wfRateParam lam t + 2 * ε_n))) ≤ M := by
    have hR_ge : wfRateParam lam t + 3 * ε_n ≤ R := by
      rw [hR_eq]; dsimp only [R_sh, ε_n]
      linarith [mul_le_mul_of_nonneg_right hc_ge3a (Real.sqrt_nonneg (Real.log n / n))]
    set X : ℝ := (2 : ℝ) ^ ((n : ℝ) * (wfRateParam lam t + 2 * ε_n))
    have h2nε_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ε_n) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hM_ge_8X : 8 * X ≤ (M : ℝ) := by
      calc 8 * X ≤ (2 : ℝ) ^ ((n : ℝ) * ε_n) * X :=
            mul_le_mul_of_nonneg_right h2nε_ge8 (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (wfRateParam lam t + 3 * ε_n)) := by
            simp only [X, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hR_ge hn_pos.le)
        _ ≤ (M : ℝ) := hMR
    have hX_ge1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by rw [hR_eq]; positivity)
    have hceil_lt : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    exact (Nat.cast_lt.mp (by push_cast; linarith : ((1 + Nat.ceil X : ℕ) : ℝ) < (M : ℝ))).le
  obtain ⟨Q, hQ⟩ := oracleQuantizer_exists_distortion_le_wfDistortion_param hn ht_pos hε_n_pos
    hε_n_le hSigma hM_card
  refine ⟨Q, hQ.trans ?_⟩; rw [wfDistortion_def, wfDistortionVec_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ htr_nn)
  have herr1 : Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε_n)) ≤ (n : ℝ) ^ (-B) := by
    rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
    rw [show (2 : ℝ) ^ ((n : ℝ) * ε_n) = Real.exp (Real.log 2 * ((n : ℝ) * ε_n)) from
      Real.rpow_def_of_pos (by norm_num) _]
    linarith [Real.add_one_le_exp (Real.log 2 * ((n : ℝ) * ε_n)),
      mul_le_mul_of_nonneg_left hn_ε_ge hlog2.le,
      mul_le_mul_of_nonneg_right ha_log2 (by linarith : 0 ≤ Real.log n)]
  have herr2 : Real.exp (-c₂ * (n : ℝ) * ε_n ^ 2) ≤ (n : ℝ) ^ (-B) := by
    rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
    have hsq_eq : (n : ℝ) * ε_n ^ 2 = a ^ 2 * Real.log n := by
      simp only [ε_n, mul_pow, Real.sq_sqrt hratio_pos.le]; field_simp [hn_pos.ne']
    linarith [mul_le_mul_of_nonneg_right ha_c₂ (by linarith : 0 ≤ Real.log n),
      show c₂ * ((n : ℝ) * ε_n ^ 2) = c₂ * a ^ 2 * Real.log n by rw [hsq_eq]; ring]
  have hsum_err : Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε_n)) +
      √3 * Real.exp (-c₂ * (n : ℝ) * ε_n ^ 2) ≤ (1 + √3) * (n : ℝ) ^ (-B) := by
    linarith [mul_le_mul_of_nonneg_left herr2 (Real.sqrt_nonneg 3)]
  exact hsum_err.trans (mul_le_mul_of_nonneg_right hc_ge_tail (Real.rpow_nonneg hn_pos.le _))

end Papers.arxiv_2602_05790
