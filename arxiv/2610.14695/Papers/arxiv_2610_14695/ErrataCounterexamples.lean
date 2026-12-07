module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2610_14695.OptimizingSelectorCoord
public import Papers.arxiv_2610_14695.RepresenterInfluence
public import Papers.arxiv_2610_14695.RidgeResolvent
public import Papers.arxiv_2610_14695.ZEstimatorAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Source-Discrepancy Counterexamples and Joint Non-Vacuity Witnesses

Genuine-carrier counterexamples for all four source-statement discrepancies in Michael Bücker's
`arXiv:2610.14695v3`, plus joint intended-domain non-vacuity witnesses for `representerIF` and
`tendstoInDistribution_zEstimator`:

1. Proposition 2.1 (`erratum_prpCurve_counterexample`): escape to infinity at $s = \pi/2$.
2. Lemma 5.2 (`erratum_lemResolvent_negCos_unbounded`,
   `erratum_lemResolvent_diff_not_unif_s2`): unbounded `‖E_λ‖ (s₂ - λ)` for $\cos\theta < 0$,
   and unbounded `‖E_λ - E_0‖ / (λ / s₂)` as $s \to 0^+$.
3. Proposition 5.2 (`erratum_prpSdlambda_orth_r`, `erratum_prpSdlambda_cross_term_rho`):
   `(1 + λ)⁻¹` scaling when $u_1^{\mathrm{T}} r = 0$, and `‖q_{ρ/2} - q_0‖ = 1/3` and small-`ρ`
   influence-function SD ratio `< 9/10` at `λ = ρ/2` for $ρ ∈ (0, 1)$.
4. Proposition 9.1, Proposition 9.2
   (`erratum_prpSelection_threshold_not_pointwise_strictMono`,
   `erratum_prpConverse_deterministic_outcome`): threshold discontinuity vs. strict expected
   monotonicity, and necessity of `NonDeterministicOutcome`.
5. Joint non-vacuity witnesses (`representerIF_joint_witness`,
   `zEstimator_regularity_joint_witness`).

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory ENNReal

section Helpers

private lemma condIndepFun_comp_of_indepFun
    {Ω 𝓦 𝓐 𝓑 𝓤 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓦] [MeasurableSpace 𝓐] [MeasurableSpace 𝓑] [MeasurableSpace 𝓤]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → 𝓦} {A : Ω → 𝓐} {U : Ω → 𝓤} {φ : 𝓦 × 𝓤 → 𝓑}
    (hK : Measurable K) (hA : Measurable A) (hU : Measurable U) (hφ : Measurable φ)
    (hU_indep : U ⟂ᵢ[P] (fun ω ↦ (K ω, A ω))) :
    A ⟂ᵢ[K, hK; P] (fun ω ↦ φ (K ω, U ω)) := by
  classical
  let B : Ω → 𝓑 := fun ω ↦ φ (K ω, U ω)
  have hB : Measurable B := hφ.comp (hK.prodMk hU)
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hA hB]
  intro s t hs ht
  let gA : Ω → ℝ := (A ⁻¹' s).indicator (fun _ ↦ 1)
  let gB : Ω → ℝ := (B ⁻¹' t).indicator (fun _ ↦ 1)
  let χ : 𝓦 × 𝓤 → ℝ := fun p ↦ if φ p ∈ t then 1 else 0
  have hχ : Measurable χ := Measurable.ite (hφ ht) measurable_const measurable_const
  have hgB_eq : gB = fun ω ↦ χ (K ω, U ω) :=
    funext fun ω ↦ by simp [gB, B, χ, Set.indicator_apply]
  have hgA_int : Integrable gA P := (integrable_const _).indicator (hA hs)
  have hgB_int : Integrable gB P := (integrable_const _).indicator (hB ht)
  have hgAB_eq : (A ⁻¹' s ∩ B ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) = gA * gB := by
    ext ω; by_cases h1 : ω ∈ A ⁻¹' s <;> by_cases h2 : ω ∈ B ⁻¹' t <;> simp [gA, gB, h1, h2]
  have hgAB_int : Integrable (gA * gB) P :=
    hgAB_eq ▸ (integrable_const _).indicator ((hA hs).inter (hB ht))
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let hB_fn : 𝓦 → ℝ := fun w ↦ ∫ u, χ (w, u) ∂(P.map U)
  have hB_smK : StronglyMeasurable[MeasurableSpace.comap K inferInstance] (fun ω ↦ hB_fn (K ω)) :=
    hχ.stronglyMeasurable.integral_prod_right'.comp_measurable (Measurable.of_comap_le le_rfl)
  have hB_ce : P[gB | MeasurableSpace.comap K inferInstance] =ᵐ[P] fun ω ↦ hB_fn (K ω) :=
    hgB_eq ▸ condExp_comp_prod_of_indepFun hK hU (hU_indep.comp measurable_id measurable_fst) hχ
      (hgB_eq ▸ hgB_int)
  have hB_bdd : ∀ ω, ‖hB_fn (K ω)‖ ≤ 1 := fun ω ↦ (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (1 : ℝ))
      (ae_of_all _ fun u ↦ by
        dsimp only [χ]; split_ifs <;> norm_num)).trans (by simp)
  have hgA_hB_int : Integrable (fun ω ↦ gA ω * hB_fn (K ω)) P := by
    simpa only [mul_comm] using
      hgA_int.bdd_mul (hB_smK.mono hK.comap_le).aestronglyMeasurable (ae_of_all _ hB_bdd)
  let W' : Ω → 𝓦 × 𝓐 := fun ω ↦ (K ω, A ω)
  have hW' : Measurable W' := hK.prodMk hA
  let F' : (𝓦 × 𝓐) × 𝓤 → ℝ := fun q ↦ (if q.1.2 ∈ s then 1 else 0) * χ (q.1.1, q.2)
  have hF' : Measurable F' :=
    (Measurable.ite (measurable_snd.comp measurable_fst hs) measurable_const
      measurable_const).mul (hχ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hF'_eq : (fun ω ↦ F' (W' ω, U ω)) = gA * gB :=
    funext fun ω ↦ by by_cases h : A ω ∈ s <;> simp [F', W', gA, hgB_eq, h]
  have h_ce_W' : P[gA * gB | MeasurableSpace.comap W' inferInstance] =ᵐ[P]
      fun ω ↦ gA ω * hB_fn (K ω) := by
    refine (hF'_eq ▸ condExp_comp_prod_of_indepFun hW' hU hU_indep hF'
      (hF'_eq.symm ▸ hgAB_int)).trans (ae_of_all P fun ω ↦ ?_)
    dsimp only [F', W', hB_fn]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by by_cases h : A ω ∈ s <;> simp [gA, h])
  have hm_le : MeasurableSpace.comap K inferInstance ≤ MeasurableSpace.comap W' inferInstance :=
    (measurable_fst.comp (Measurable.of_comap_le (f := W') le_rfl)).comap_le
  rw [hgAB_eq]
  exact ((condExp_condExp_of_le (μ := P) hm_le hW'.comap_le (f := gA * gB)).symm.trans
    (condExp_congr_ae h_ce_W')).trans
      ((condExp_mul_of_stronglyMeasurable_right hB_smK hgA_hB_int hgA_int).trans
        (EventuallyEq.mul EventuallyEq.rfl hB_ce.symm))

private noncomputable def pUnif (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure α :=
  (PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))).toMeasure

private instance (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure (pUnif α) := by dsimp only [pUnif]; infer_instance

private lemma integral_pUnif {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂pUnif α = (∑ a : α, f a) / Fintype.card α := by
  rw [integral_fintype Integrable.of_finite]
  have hr (a : α) : (pUnif α).real {a} = (Fintype.card α : ℝ)⁻¹ := by
    simp only [Measure.real, pUnif, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hr, smul_eq_mul, ← Finset.mul_sum]; ring

private noncomputable abbrev pBool : Measure Bool := pUnif Bool
private noncomputable abbrev pFin8 : Measure (Fin 8) := pUnif (Fin 8)

private lemma integral_orth (f : Bool × Bool × Bool → ℝ) :
    ∫ ω, f ω ∂(pBool.prod (pBool.prod pBool)) =
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f (b₁, b₂, b₃)) / 8 := by
  simp_rw [integral_prod _ Integrable.of_finite, integral_pUnif, Fintype.card_bool,
    Fintype.sum_bool]
  norm_num; ring

private lemma integral_rel (f : (Fin 8 × Bool) × Bool → ℝ) :
    ∫ ω, f ω ∂((pFin8.prod pBool).prod pBool) =
      (∑ i : Fin 8, ∑ b₁ : Bool, ∑ b₂ : Bool, f ((i, b₁), b₂)) / 32 := by
  simp only [integral_prod _ Integrable.of_finite, integral_pUnif, Fintype.card_bool,
    Fintype.card_fin, Fintype.sum_bool]
  simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul]; norm_num; ring

end Helpers

/-- **Erratum 1 (Proposition 2.1)**: on `S = (-2, 2)`, `V = univ`, `U = S ×ˢ V`, and
`Φ (s, x) = arctan x - s`, all local implicit-function hypotheses hold (`Φ (0, 0) = 0`, `C¹` on
`U`, invertible partial derivative `D₂Φ = (1 + x²)⁻¹` everywhere), yet there is no global solution
`η : ℝ → ℝ` on `S`, demonstrating the necessity of precompactness in
`existsUnique_global_identifiedCurve`. -/
theorem erratum_prpCurve_counterexample :
    let S : Set ℝ := Set.Ioo (-2) 2
    let V : Set ℝ := Set.univ
    let U : Set (ℝ × ℝ) := S ×ˢ V
    let Φ : ℝ × ℝ → ℝ := fun p ↦ Real.arctan p.2 - p.1
    IsOpen U ∧ Convex ℝ S ∧ IsOpen V ∧ S ×ˢ V ⊆ U ∧
      (0 : ℝ) ∈ S ∧ (0 : ℝ) ∈ V ∧ Φ (0, 0) = 0 ∧ ContDiffOn ℝ 1 Φ U ∧
      (∀ s ∈ S, ∀ x ∈ V, Φ (s, x) = 0 →
        (fderiv ℝ Φ (s, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) ∧
      ¬ ∃ η : ℝ → ℝ, ∀ s ∈ S, Φ (s, η s) = 0 := by
  intro S V U Φ
  refine ⟨isOpen_Ioo.prod isOpen_univ, convex_Ioo (-2) 2, isOpen_univ, Subset.rfl, by norm_num [S],
    Set.mem_univ 0, by simp [Φ], ((Real.contDiff_arctan.comp contDiff_snd).sub
      contDiff_fst).contDiffOn, ?_, ?_⟩
  · intro s _ x _ _
    let d : ℝ := (1 + x ^ 2)⁻¹
    have ha := (Real.hasDerivAt_arctan x).comp_hasFDerivAt (s, x)
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, x))
    rw [one_div] at ha
    have hfd : HasFDerivAt Φ ((1 + x ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        ContinuousLinearMap.fst ℝ ℝ ℝ) (s, x) := ha.sub hasFDerivAt_fst
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t ↦ d * t, invFun := fun t ↦ (1 + x ^ 2) * t
        map_add' := fun _ _ ↦ by ring, map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring
        left_inv := fun _ ↦ by dsimp [d]; field_simp [hpos]
        right_inv := fun _ ↦ by dsimp [d]; field_simp [hpos]
        continuous_toFun := continuous_const_mul d, continuous_invFun := continuous_const_mul _ }
    refine ⟨e, ?_⟩; rw [hfd.fderiv]; ext; simp [d, e, smul_eq_mul]
  · rintro ⟨η, hη⟩
    have h0 := hη (Real.pi / 2) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four]⟩
    linarith [Real.arctan_lt_pi_div_two (η (Real.pi / 2)), sub_eq_zero.mp h0]

private lemma abs_matrix_entry_le_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : |A i j| ≤ Matrix.spectralNorm A := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have h1 : |A i j| = ‖(A.toEuclideanLin ej).ofLp i‖ := by
    have heq : (A.toEuclideanLin ej).ofLp i = A i j := by
      change (A *ᵥ ej.ofLp) i = A i j; simp [ej, Matrix.mulVec, dotProduct]
    rw [heq, Real.norm_eq_abs]
  exact h1.trans_le ((PiLp.norm_apply_le _ i).trans
    ((Matrix.norm_toEuclideanLin_le_spectralNorm A ej).trans_eq (by rw [hej, mul_one])))

/-- **Erratum 2a (Lemma 5.2, `cosθ < 0`)**: when `svdCosTheta D k₁ < 0`, the
remainder `‖E_λ‖` cannot be bounded uniformly in `(M, λ)` by `C / (s₂ - λ)`. -/
theorem erratum_lemResolvent_negCos_unbounded :
    ∀ C : ℝ, 0 < C →
      ∃ (D : Matrix.CompactSVD 2 2 2) (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
        D.IsCompactSVD M ∧ Antitone D.s ∧
        0 < D.s ⟨1, by omega⟩ ∧ D.s ⟨1, by omega⟩ < D.s ⟨0, by omega⟩ ∧
        svdCosTheta D ⟨1, by omega⟩ < 0 ∧ 0 ≤ lam ∧ lam < D.s ⟨1, by omega⟩ ∧
        IsUnit (M + lam • 1) ∧ D.s ⟨1, by omega⟩ + lam * svdCosTheta D ⟨1, by omega⟩ ≠ 0 ∧
        C / (D.s ⟨0, by omega⟩ - lam) <
          Matrix.spectralNorm ((M + lam • 1)⁻¹ -
            (D.s ⟨1, by omega⟩ + lam * svdCosTheta D ⟨1, by omega⟩)⁻¹ •
              svdRankOne D ⟨1, by omega⟩) := by
  intro C hC
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (3 : ℝ) (12 * C))
  set mr : ℝ := (m : ℝ)
  have hm3 : (3 : ℝ) ≤ mr := ((le_max_left _ _).trans_lt hm_gt).le
  have hm12 : 12 * C < mr := (le_max_right _ _).trans_lt hm_gt
  have hmr_pos : 0 < mr := by positivity
  have hmr_sq : 9 ≤ mr ^ 2 := by nlinarith only [hm3]
  have hm1_pos : 0 < mr ^ 2 + 1 := by positivity
  set c : ℝ := (mr ^ 2 - 1) / (mr ^ 2 + 1)
  set w : ℝ := 2 * mr / (mr ^ 2 + 1)
  set s : ℝ := 1 / 4
  set U : Matrix (Fin 2) (Fin 2) ℝ := !![-c, -w; w, -c]
  set D : Matrix.CompactSVD 2 2 2 := ⟨U, ![1, s], 1⟩
  set M : Matrix (Fin 2) (Fin 2) ℝ := D.eval
  set lam : ℝ := (1 - 1 / mr ^ 2) * s
  have hc_pos : 0 < c := div_pos (by linarith only [hmr_sq]) hm1_pos
  have hc_lt_one : c < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  have hcw : c ^ 2 + w ^ 2 = 1 := by dsimp only [c, w]; field_simp [hm1_pos.ne']; ring
  have hUTU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith only [hcw]
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hD : D.IsCompactSVD M := (D.isCompactSVD_iff M).mpr
    ⟨hUTU, by simp [D], fun i ↦ by fin_cases i <;> simp [D, s], rfl⟩
  have hanti : Antitone D.s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D, s]; norm_num
  have hcos : svdCosTheta D ⟨1, by omega⟩ = -c := by
    simp [svdCosTheta_apply, D, U, dotProduct, Fin.sum_univ_two, Fin.mk_one]
  have hlam_pos : 0 < lam := mul_pos (sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by linarith only [hmr_sq]))) (by norm_num [s])
  have hlam_lt : lam < s := by
    dsimp only [lam, s]; linarith only [sub_lt_self (1 : ℝ) (by positivity : 0 < 1 / mr ^ 2)]
  have hs_cl : s - c * lam = (3 * mr ^ 2 - 1) / (4 * mr ^ 2 * (mr ^ 2 + 1)) := by
    dsimp only [s, c, lam]; field_simp [hmr_pos.ne', hm1_pos.ne']; ring
  have hs_cl_pos : 0 < s - c * lam := by
    rw [hs_cl]; exact div_pos (by linarith only [hmr_sq]) (by positivity)
  have h1_cl_pos : 0 < 1 - c * lam := by
    dsimp only [s] at hlam_lt; nlinarith only [hc_pos, hc_lt_one, hlam_pos, hlam_lt]
  set W : Matrix (Fin 2) (Fin 2) ℝ := !![1 - c * lam, w * lam; -(w * lam), s - c * lam]
  set detW : ℝ := (1 - c * lam) * (s - c * lam) + (w * lam) ^ 2
  have hdetW_pos : 0 < detW := by positivity
  set Winv : Matrix (Fin 2) (Fin 2) ℝ :=
    detW⁻¹ • !![s - c * lam, -(w * lam); w * lam, 1 - c * lam]
  have hWW : W * Winv = 1 := by
    have hM0 : W * !![s - c * lam, -(w * lam); w * lam, 1 - c * lam] =
        detW • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, detW, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    dsimp only [Winv]; rw [Matrix.mul_smul, hM0, smul_smul, inv_mul_cancel₀ hdetW_pos.ne', one_smul]
  have hW_mul : U * W = M + lam • 1 := by
    have hM_eq : M = U * Matrix.diagonal ![1, s] := by
      dsimp only [M]; rw [Matrix.CompactSVD.eval_def]; simp [D]
    have hW_eq : W = Matrix.diagonal ![1, s] + lam • Uᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, U, Matrix.diagonal, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
    rw [hW_eq, Matrix.mul_add, ← hM_eq, Matrix.mul_smul, hUUT]
  have hMinv_right : (M + lam • 1) * (Winv * Uᵀ) = 1 := by
    rw [← hW_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW, Matrix.one_mul, hUUT]
  have hMinv_eq : (M + lam • 1)⁻¹ = Winv * Uᵀ := Matrix.inv_eq_right_inv hMinv_right
  set E : Matrix (Fin 2) (Fin 2) ℝ := (M + lam • 1)⁻¹ -
    (D.s ⟨1, by omega⟩ + lam * svdCosTheta D ⟨1, by omega⟩)⁻¹ • svdRankOne D ⟨1, by omega⟩
  set u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ U i 1)
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [u₁, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, U]; nlinarith only [hcw]
    nlinarith only [norm_nonneg u₁, hsq]
  have hEu₁ : (E.toEuclideanLin u₁).ofLp 1 = -((w * lam) ^ 2 / ((s - c * lam) * detW)) := by
    have hU_e1 : Uᵀ *ᵥ u₁.ofLp = ![0, 1] := by
      ext i; fin_cases i
      · simp [u₁, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [u₁, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hcw
    have h1 : ((M + lam • 1)⁻¹ *ᵥ u₁.ofLp) 1 = (1 - c * lam) / detW := by
      rw [hMinv_eq, ← Matrix.mulVec_mulVec, hU_e1]
      simp [Winv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h2 : ((svdRankOne D ⟨1, by omega⟩) *ᵥ u₁.ofLp) 1 = 1 := by
      simp [svdRankOne_apply, D, U, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hcw
    have hs1 : D.s ⟨1, by omega⟩ + lam * svdCosTheta D ⟨1, by omega⟩ = s - c * lam := by
      rw [hcos]; simp [D]; ring
    change (E *ᵥ u₁.ofLp) 1 = _
    dsimp only [E]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs1, h1,
      h2, mul_one]
    field_simp [hs_cl_pos.ne', hdetW_pos.ne']; dsimp only [detW]; ring
  have hE_abs : (w * lam) ^ 2 / ((s - c * lam) * detW) ≤ Matrix.spectralNorm E := by
    have h1 : |(E.toEuclideanLin u₁).ofLp 1| ≤ ‖E.toEuclideanLin u₁‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (E.toEuclideanLin u₁) 1
    have h2 := h1.trans (Matrix.norm_toEuclideanLin_le_spectralNorm E u₁)
    rwa [hu₁_norm, mul_one, hEu₁, abs_neg, abs_of_nonneg (by positivity)] at h2
  have hs_cl_up : s - c * lam ≤ 3 / (4 * mr ^ 2) := by
    rw [hs_cl, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmr_sq]
  have hwl_eq : w * lam = (mr ^ 2 - 1) / (2 * mr * (mr ^ 2 + 1)) := by
    dsimp only [w, lam, s]; field_simp [hmr_pos.ne', hm1_pos.ne']; ring
  have hwl_low : 2 / (5 * mr) ≤ w * lam := by
    rw [hwl_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmr_pos, hmr_sq]
  have hwl_up : w * lam ≤ 1 / (2 * mr) := by
    rw [hwl_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmr_pos]
  have hwl_sq_low : 4 / (25 * mr ^ 2) ≤ (w * lam) ^ 2 :=
    (show (2 / (5 * mr)) ^ 2 = 4 / (25 * mr ^ 2) by ring) ▸
      pow_le_pow_left₀ (by positivity) hwl_low 2
  have hdetW_up : detW ≤ 1 / mr ^ 2 := by
    have hwl_sq_up : (w * lam) ^ 2 ≤ 1 / (4 * mr ^ 2) :=
      (show (1 / (2 * mr)) ^ 2 = 1 / (4 * mr ^ 2) by ring) ▸
        pow_le_pow_left₀ (by positivity) hwl_up 2
    have hmul := mul_le_mul (by linarith only [mul_nonneg hc_pos.le hlam_pos.le] : 1 - c * lam ≤ 1)
      hs_cl_up hs_cl_pos.le zero_le_one
    dsimp only [detW]
    linarith only [hmul, hwl_sq_up,
      show 1 * (3 / (4 * mr ^ 2)) + 1 / (4 * mr ^ 2) = 1 / mr ^ 2 by ring]
  have hlow_bound : 16 / 75 * mr ^ 2 ≤ (w * lam) ^ 2 / ((s - c * lam) * detW) := by
    have hden_up : (s - c * lam) * detW ≤ 3 / (4 * mr ^ 4) := by
      linarith only [mul_le_mul hs_cl_up hdetW_up hdetW_pos.le (by positivity),
        show (3 / (4 * mr ^ 2)) * (1 / mr ^ 2) = 3 / (4 * mr ^ 4) by ring]
    exact (show 16 / 75 * mr ^ 2 = (4 / (25 * mr ^ 2)) / (3 / (4 * mr ^ 4)) by
      field_simp [hmr_pos.ne']; ring).trans_le
      (div_le_div₀ (by positivity) hwl_sq_low (by positivity) hden_up)
  have hC_bound : C / (1 - lam) < 16 / 75 * mr ^ 2 := by
    have h1lam : (3 / 4 : ℝ) < 1 - lam := by dsimp only [s] at hlam_lt; linarith only [hlam_lt]
    have hdiv : C / (1 - lam) < 4 / 3 * C := by
      rw [div_lt_iff₀ (by linarith only [h1lam])]; nlinarith only [h1lam, hC]
    nlinarith only [hdiv, hm12, hm3, hC]
  refine ⟨D, M, lam, hD, hanti, by simp [D, s], by simp [D, s]; norm_num,
    by rw [hcos]; linarith, hlam_pos.le, hlam_lt,
    ⟨⟨M + lam • 1, Winv * Uᵀ, hMinv_right, mul_eq_one_comm.mp hMinv_right⟩, rfl⟩, ?_,
    hC_bound.trans_le (hlow_bound.trans hE_abs)⟩
  change s + lam * svdCosTheta D ⟨1, by omega⟩ ≠ 0
  rw [hcos, mul_neg, ← sub_eq_add_neg, mul_comm]; exact hs_cl_pos.ne'

/-- **Erratum 2b (Lemma 5.2, `s → 0⁺`)**: even with `cosθ = 0 ≥ 0` and
`2 λ² ≤ s (s₂ - λ)`, `‖E_λ - E_0‖` cannot be bounded uniformly by `C * (λ / s₂)` as `s → 0⁺`
without the `s⁻¹` factor in `O(λ / (s (s₂ - λ)))`. -/
theorem erratum_lemResolvent_diff_not_unif_s2 :
    ∀ C : ℝ, 0 < C →
      ∃ (D : Matrix.CompactSVD 2 2 2) (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
        D.IsCompactSVD M ∧ Antitone D.s ∧ 0 ≤ svdCosTheta D ⟨1, by omega⟩ ∧
        0 < D.s ⟨1, by omega⟩ ∧ D.s ⟨1, by omega⟩ < D.s ⟨0, by omega⟩ ∧
        0 < lam ∧ lam < D.s ⟨1, by omega⟩ ∧
        2 * lam ^ 2 ≤ D.s ⟨1, by omega⟩ * (D.s ⟨0, by omega⟩ - lam) ∧
        C * (lam / D.s ⟨0, by omega⟩) <
          Matrix.spectralNorm
            (((M + lam • 1)⁻¹ -
                (D.s ⟨1, by omega⟩ + lam * svdCosTheta D ⟨1, by omega⟩)⁻¹ •
                  svdRankOne D ⟨1, by omega⟩) -
              (M⁻¹ - (D.s ⟨1, by omega⟩)⁻¹ • svdRankOne D ⟨1, by omega⟩)) := by
  intro C hC
  set s : ℝ := min (1 / 4) (1 / (5 * C))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le4 : s ≤ 1 / 4 := min_le_left _ _
  have hs_leC : s ≤ 1 / (5 * C) := min_le_right _ _
  set lam : ℝ := s / 2
  set U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  set D : Matrix.CompactSVD 2 2 2 := ⟨U, ![1, s], 1⟩
  set M : Matrix (Fin 2) (Fin 2) ℝ := D.eval
  have hUTU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  have hD : D.IsCompactSVD M := (D.isCompactSVD_iff M).mpr
    ⟨hUTU, by simp [D], fun i ↦ by fin_cases i <;> simp [D]; linarith, rfl⟩
  have hanti : Antitone D.s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D]; linarith
  have hcos : svdCosTheta D ⟨1, by omega⟩ = 0 := by
    simp [svdCosTheta_apply, D, U, dotProduct, Fin.sum_univ_two, Fin.mk_one]
  have hM_eq : M = !![0, s; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, D, U, Matrix.CompactSVD.eval_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue]
  have hM_inv : M⁻¹ = !![0, -1; s⁻¹, 0] := Matrix.inv_eq_right_inv <| by
    rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, hs_pos.ne']
  have hden_pos : 0 < s + lam ^ 2 := by positivity
  have hMlam_inv : (M + lam • 1)⁻¹ = (s + lam ^ 2)⁻¹ • !![lam, -s; 1, lam] :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        field_simp [hden_pos.ne'] <;> ring
  set Ediff : Matrix (Fin 2) (Fin 2) ℝ :=
    ((M + lam • 1)⁻¹ - (D.s ⟨1, by omega⟩ + lam * svdCosTheta D ⟨1, by omega⟩)⁻¹ •
      svdRankOne D ⟨1, by omega⟩) -
      (M⁻¹ - (D.s ⟨1, by omega⟩)⁻¹ • svdRankOne D ⟨1, by omega⟩)
  have hE00 : Ediff 0 0 = lam / (s + lam ^ 2) := by
    dsimp only [Ediff]; rw [hcos, mul_zero, add_zero, sub_sub_sub_cancel_right]
    simp [hMlam_inv, hM_inv, div_eq_inv_mul]
  have h25 : 2 / 5 < lam / (s + lam ^ 2) := by
    rw [show lam / (s + lam ^ 2) = 2 / (4 + s) by
      dsimp only [lam]; field_simp [hs_pos.ne', show (4 + s) ≠ 0 by linarith]; ring,
      lt_div_iff₀ (by linarith)]; linarith
  have hC10 : C * (lam / D.s ⟨0, by omega⟩) ≤ 1 / 10 := by
    simp only [D, Fin.zero_eta, Matrix.cons_val_zero, div_one, lam]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs_leC zero_le_two) hC.le).trans_eq
      (by field_simp [hC.ne']; ring)
  refine ⟨D, M, lam, hD, hanti, hcos.ge, hs_pos, by simp [D]; linarith,
    half_pos hs_pos, half_lt_self hs_pos, ?_, ?_⟩
  · simp only [D, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, lam]
    rw [← sub_nonneg, show s * (1 - s / 2) - 2 * (s / 2) ^ 2 = s * (1 - s) by ring]
    exact mul_nonneg hs_pos.le (by linarith)
  · have h0 := abs_matrix_entry_le_spectralNorm Ediff 0 0
    rw [hE00, abs_of_pos (div_pos (half_pos hs_pos) hden_pos)] at h0
    exact (hC10.trans_lt (by norm_num : (1 / 10 : ℝ) < 2 / 5)).trans_le (h25.le.trans h0)

/-! ### 3. Erratum 3 (Proposition 5.2): Orthogonality, Cross-Term, and Joint Witness -/

/-- **Erratum 3a (Proposition 5.2, `u₁ᵀ r = 0`)**: in a valid population model with
`M = diag(1, s)` (`0 < s < 1 / 2`) and `r = !![1; 0]` orthogonal to `u₁ = ![0, 1]`, the ridge
representer scales as `(1 + λ)⁻¹` (and likewise `(1 - R) IF_λ`), while the full `L²`-norm ratio at
`λ = s / 2` exceeds `9 / 10 > 2 / 3 = s / (s + λ)`. -/
theorem erratum_prpSdlambda_orth_r :
    ∀ s : ℝ, 0 < s → s < 1 / 2 →
      let PBool : Measure Bool :=
        (PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
              exact ENNReal.mul_inv_cancel (by simp) (by simp))).toMeasure
      let P : Measure (Bool × Bool × Bool) := PBool.prod (PBool.prod PBool)
      let R : (Bool × Bool × Bool) → ℝ := fun ω ↦ cond ω.1 1 0
      let Y : (Bool × Bool × Bool) → ℝ := fun ω ↦ cond ω.2.1 1 (-1)
      let X : (Bool × Bool × Bool) → ℝ := fun ω ↦ cond ω.2.2 1 (-1)
      let Z : (Bool × Bool × Bool) → ℝ := Y
      let a : (Bool × Bool × Bool) → Fin 2 → ℝ := fun ω ↦ ![2 * Y ω, X ω]
      let b : (Bool × Bool × Bool) → Fin 2 → ℝ := fun ω ↦ ![Y ω, 2 * s * X ω]
      let ψ : (Bool × Bool × Bool) → Unit → Fin 1 → ℝ := fun ω _ ↦ ![Y ω]
      have hYX : Measurable (fun ω ↦ (Y ω, X ω)) := Measurable.of_discrete
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) ∧
        ShadowExclusion P Y X Z R hYX ∧
        (∀ᵐ ω ∂P, P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω = 1 / 2) ∧
        RepresenterInSieve P R Y X b (fun ω ↦ ψ ω ()) ∧
        FourthMomentsFinite P a b (fun ω ↦ ψ ω ()) (fun ω ↦ ψ ω ()) ∧
        ∫ ω, ψ ω () ∂P = 0 ∧
        designMatrix P R a b = Matrix.diagonal ![1, s] ∧
        NonSingularDesign (designMatrix P R a b) ∧
        rhsMatrix P R a ψ () = !![1; 0] ∧
        missingSieveMean P R b = 0 ∧
        popEstimatingFn P R a b ψ 0 () = 0 ∧
        ∫ ω, representerIF P R a b ψ () ω ∂P = 0 ∧
        (∀ lam : ℝ, 0 ≤ lam →
          ridgeRepresenterCoeff P R a b ψ lam () =
            (1 + lam)⁻¹ • representerCoeff P R a b ψ ()) ∧
        (∀ lam : ℝ, 0 ≤ lam → ∀ ω,
          (1 - R ω) * ridgeRepresenterIF P R a b ψ lam () ω 0 =
            (1 + lam)⁻¹ * ((1 - R ω) * representerIF P R a b ψ () ω 0)) ∧
        (s / (s + s / 2) < 9 / 10 ∧
          9 / 10 <
            Real.sqrt (∫ ω, ‖WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ (s / 2) () ω)‖ ^ 2 ∂P) /
              Real.sqrt (∫ ω, ‖WithLp.toLp 2 (representerIF P R a b ψ () ω)‖ ^ 2 ∂P)) := by
  intro s hs0 hs1 PBool P R Y X Z a b ψ hYX
  have hP_eq : P = pBool.prod (pBool.prod pBool) := rfl
  have : IsProbabilityMeasure P := by rw [hP_eq]; infer_instance
  have hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1 := ae_of_all P fun ω ↦ by cases ω.1 <;> simp [R]
  have hR_indep : R ⟂ᵢ[P] (fun ω ↦ (Y ω, X ω)) := by
    simpa [hP_eq, R, Y, X] using indepFun_prod (μ := pBool) (ν := pBool.prod pBool)
      (X := fun b : Bool ↦ cond b (1 : ℝ) 0)
      (Y := fun q : Bool × Bool ↦ (cond q.1 (1 : ℝ) (-1), cond q.2 (1 : ℝ) (-1)))
      Measurable.of_discrete Measurable.of_discrete
  have hExcl : ShadowExclusion P Y X Z R hYX := by
    rw [shadowExclusion_iff]
    exact condIndepFun_comp_of_indepFun hYX Measurable.of_discrete Measurable.of_discrete
      measurable_snd (hR_indep.comp measurable_id (measurable_id.prodMk measurable_fst))
  have hR_mean : ∫ ω, R ω ∂P = 1 / 2 := by rw [hP_eq, integral_orth]; simp [R]; norm_num
  have hπ_eq : P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] =ᵐ[P]
      fun _ ↦ (1 / 2 : ℝ) :=
    (condExp_indep_eq Measurable.of_discrete.comap_le hYX.comap_le
      (Measurable.of_comap_le le_rfl).stronglyMeasurable
      ((ProbabilityTheory.IndepFun_iff_Indep R _ P).mp hR_indep)).trans
      (ae_of_all P fun _ ↦ hR_mean)
  have hRep : RepresenterInSieve P R Y X b (fun ω ↦ ψ ω ()) := by
    refine ⟨!![1; 0], fun _ ↦ Integrable.of_finite, fun j ↦ ?_⟩; rw [Fin.eq_zero j]
    have hY_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (R ω, Y ω, X ω))
        inferInstance] Y :=
      ((measurable_fst.comp measurable_snd).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce := condExp_of_stronglyMeasurable
      (Measurable.of_discrete : Measurable (fun ω ↦ (R ω, Y ω, X ω))).comap_le
      hY_sm (Integrable.of_finite (μ := P))
    have hpt : (fun ω' ↦ ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ b ω') 0) = Y := by
      ext ω; simp [Matrix.mulVec, dotProduct, b]
    filter_upwards with ω _; rw [hpt]; simpa [ψ] using congrFun hce ω
  have hMom : FourthMomentsFinite P a b (fun ω ↦ ψ ω ()) (fun ω ↦ ψ ω ()) :=
    ⟨MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete⟩
  have hψ_mean : ∫ ω, ψ ω () ∂P = 0 := by
    ext j; fin_cases j; rw [eval_integral (fun _ ↦ Integrable.of_finite), hP_eq, integral_orth]
    simp [ψ, Y]
  have hM_eq : designMatrix P R a b = Matrix.diagonal ![1, s] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [designMatrix_apply, hP_eq, integral_orth, R, a, b, Y, X] <;> ring
  have hM_ns : NonSingularDesign (designMatrix P R a b) := by
    rw [hM_eq, nonSingularDesign_iff_det_ne_zero]; simp [hs0.ne']
  have hr_eq : rhsMatrix P R a ψ () = !![1; 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhsMatrix_apply, hP_eq, integral_orth, R, a, ψ, Y] <;> ring
  have hv_eq : missingSieveMean P R b = 0 := by
    ext j; fin_cases j <;> simp [missingSieveMean_apply, hP_eq, integral_orth, R, b, Y, X]
  have hG0 : popEstimatingFn P R a b ψ 0 () = 0 := by
    ext j; fin_cases j
    simp only [popEstimatingFn_apply, hv_eq, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    rw [hP_eq, integral_orth]; simp [R, ψ, Y]
  have hΘ_lam : ∀ lam : ℝ, 0 ≤ lam →
      ridgeRepresenterCoeff P R a b ψ lam () = !![(1 + lam)⁻¹; 0] := fun lam hlam ↦ by
    have hinv : (designMatrix P R a b + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal ![(1 + lam)⁻¹, (s + lam)⁻¹] := Matrix.inv_eq_right_inv <| by
      rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.zero_eta,
          Fin.mk_one, show 1 + lam ≠ 0 by linarith, show s + lam ≠ 0 by linarith]
    rw [ridgeRepresenterCoeff_def, hinv, hr_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
  have hΘ_0 : representerCoeff P R a b ψ () = !![1; 0] := by simpa using hΘ_lam 0 le_rfl
  have hq_lam : ∀ lam : ℝ, ridgeRepresenterWeight P R a b lam = 0 := fun lam ↦ by
    simp [ridgeRepresenterWeight_def, hv_eq]
  have hIF_lam : ∀ lam : ℝ, 0 ≤ lam → ∀ ω,
      ridgeRepresenterIF P R a b ψ lam () ω 0 = (R ω + (1 - R ω) * (1 + lam)⁻¹) * Y ω :=
    fun lam hlam ω ↦ by
      simp [ridgeRepresenterIF_apply, representerIFVec_apply, hq_lam, hΘ_lam lam hlam,
        Matrix.mulVec, dotProduct, b, ψ]; ring
  have hIF_0 : ∀ ω, representerIF P R a b ψ () ω 0 = Y ω := fun ω ↦ by
    simpa using (hIF_lam 0 le_rfl ω).trans (by ring)
  have hIF_mean : ∫ ω, representerIF P R a b ψ () ω ∂P = 0 := by
    ext j; rw [Fin.eq_zero j, eval_integral (fun _ ↦ Integrable.of_finite)]
    simp_rw [hIF_0]; rw [hP_eq, integral_orth]; simp [Y]
  have h_scale_Θ : ∀ lam : ℝ, 0 ≤ lam →
      ridgeRepresenterCoeff P R a b ψ lam () = (1 + lam)⁻¹ • representerCoeff P R a b ψ () :=
    fun lam hlam ↦ by rw [hΘ_lam lam hlam, hΘ_0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h_scale_IF : ∀ lam : ℝ, 0 ≤ lam → ∀ ω,
      (1 - R ω) * ridgeRepresenterIF P R a b ψ lam () ω 0 =
        (1 + lam)⁻¹ * ((1 - R ω) * representerIF P R a b ψ () ω 0) := fun lam hlam ω ↦ by
    rw [hIF_lam lam hlam ω, hIF_0 ω]; rcases ω with ⟨⟨⟩, _, _⟩ <;> simp [R]
  have h_norm_0 : ∫ ω, ‖WithLp.toLp 2 (representerIF P R a b ψ () ω)‖ ^ 2 ∂P = 1 := by
    have hpt (ω) : ‖WithLp.toLp 2 (representerIF P R a b ψ () ω)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      change (representerIF P R a b ψ () ω 0) ^ 2 = 1; rw [hIF_0]; cases ω.2.1 <;> simp [Y]
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have h_norm_lam :
      ∫ ω, ‖WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ (s / 2) () ω)‖ ^ 2 ∂P =
        (1 + (1 + s / 2)⁻¹ ^ 2) / 2 := by
    have hpt (ω) : ‖WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ (s / 2) () ω)‖ ^ 2 =
        (R ω + (1 - R ω) * (1 + s / 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      change (ridgeRepresenterIF P R a b ψ (s / 2) () ω 0) ^ 2 = _
      rw [hIF_lam (s / 2) (by linarith) ω, mul_pow,
        show Y ω ^ 2 = 1 by cases ω.2.1 <;> simp [Y], mul_one]
    simp_rw [hpt, hP_eq, integral_orth]; simp [R]; ring
  refine ⟨this, hR_bin, hExcl, hπ_eq, hRep, hMom, hψ_mean, hM_eq, hM_ns, hr_eq, hv_eq, hG0,
    hIF_mean, h_scale_Θ, h_scale_IF,
    by rw [show s / (s + s / 2) = 2 / 3 by field_simp [hs0.ne']; ring]; norm_num, ?_⟩
  rw [h_norm_0, Real.sqrt_one, div_one, h_norm_lam,
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  have : (4 / 5 : ℝ) < (1 + s / 2)⁻¹ := (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)

private noncomputable def relP : Measure ((Fin 8 × Bool) × Bool) := (pFin8.prod pBool).prod pBool
private def relS (ω : (Fin 8 × Bool) × Bool) : ℝ := if ω.1.1.1 < 4 then 1 else -1
private def relR (ω : (Fin 8 × Bool) × Bool) : ℝ :=
  if ω.1.1.1 = 0 ∨ (4 ≤ ω.1.1.1 ∧ ω.1.1.1 < 7) then 1 else 0
private def relX (ω : (Fin 8 × Bool) × Bool) : ℝ := cond ω.1.2 1 (-1)
private def relν (ω : (Fin 8 × Bool) × Bool) : ℝ := cond ω.2 1 (-1)
private def relA (ω : (Fin 8 × Bool) × Bool) : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![relX ω] ![-1]
private def relB0 (ω : (Fin 8 × Bool) × Bool) : Fin 1 → ℝ := ![2 * relX ω]
private def relK (_ : (Fin 8 × Bool) × Bool) : Fin 1 → ℝ := ![4]
private def relψ (ω : (Fin 8 × Bool) × Bool) (_ : Unit) : Fin 1 → ℝ := ![4 * relS ω]

private instance : IsProbabilityMeasure relP := by dsimp only [relP]; infer_instance

private lemma integral_relP (f : (Fin 8 × Bool) × Bool → ℝ) :
    ∫ ω, f ω ∂relP = (∑ i : Fin 8, ∑ b₁ : Bool, ∑ b₂ : Bool, f ((i, b₁), b₂)) / 32 :=
  integral_rel f

private lemma relevanceModel_props (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let Z : ((Fin 8 × Bool) × Bool) → ℝ := relevanceParam ρ relS relν
    let b : ((Fin 8 × Bool) × Bool) → Fin 1 ⊕ Fin 1 → ℝ := relevanceSieve ρ relS relν relB0 relK
    have hYX : Measurable (fun ω ↦ (relS ω, relX ω)) := Measurable.of_discrete
    IsProbabilityMeasure relP ∧ (∀ᵐ ω ∂relP, relR ω = 0 ∨ relR ω = 1) ∧
      ShadowExclusion relP relS relX Z relR hYX ∧
      (∀ᵐ ω ∂relP, 0 < relP[relR | MeasurableSpace.comap (fun ω ↦ (relS ω, relX ω))
        inferInstance] ω ∧
        relP[relR | MeasurableSpace.comap (fun ω ↦ (relS ω, relX ω)) inferInstance] ω < 1) ∧
      relν ⟂ᵢ[relP] (fun ω ↦ (relR ω, relS ω, relX ω)) ∧
      ∫ ω, relν ω ∂relP = 0 ∧ Var[relν; relP] = 1 ∧ Var[relS; relP] = 1 ∧
      cov[relS, relν; relP] = 0 ∧
      tildeDesignMatrix relP relR relA relB0 relK relS = 1 ∧
      designMatrix relP relR relA b = relevanceScaleMatrix 1 1 ρ ∧
      NonSingularDesign (designMatrix relP relR relA b) ∧
      missingSieveMean relP relR b = Sum.elim ![0] ![ρ] ∧
      rhsMatrix relP relR relA relψ () = Matrix.of (fun i _ ↦ Sum.elim ![0] ![1] i) ∧
      RepresenterInSieve relP relR relS relX b (fun ω ↦ relψ ω ()) ∧
      FourthMomentsFinite relP relA b (fun ω ↦ relψ ω ())
        (representerFn relP relR relA b relψ ()) ∧
      ∫ ω, relψ ω () ∂relP = 0 ∧ popEstimatingFn relP relR relA b relψ 0 () = 0 ∧
      representerWeight relP relR relA b = Sum.elim ![0] ![1] ∧
      ridgeRepresenterWeight relP relR relA b (ρ / 2) = Sum.elim ![0] ![2 / 3] ∧
      ‖WithLp.toLp 2
        (ridgeRepresenterWeight relP relR relA b (ρ / 2) - representerWeight relP relR relA b)‖ =
        1 / 3 ∧
      MemLp (fun ω ↦ WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)) 2 relP ∧
      ∫ ω, representerIF relP relR relA b relψ () ω ∂relP = 0 ∧
      0 < ∫ ω, ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 ∂relP ∧
      (ρ ≤ 1 / 4 →
        Real.sqrt (∫ ω, ‖WithLp.toLp 2 (ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω)‖ ^ 2
          ∂relP) /
          ((ρ / (ρ + ρ / 2)) *
            Real.sqrt (∫ ω, ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 ∂relP)) <
          9 / 10) := by
  intro Z b hYX
  have hR_bin : ∀ᵐ ω ∂relP, relR ω = 0 ∨ relR ω = 1 :=
    ae_of_all relP fun ω ↦ by dsimp only [relR]; split_ifs <;> simp
  have hν_fst : relν ⟂ᵢ[relP] Prod.fst :=
    (indepFun_prod (μ := pFin8.prod pBool) (ν := pBool) Measurable.of_discrete
      Measurable.of_discrete (X := id) (Y := fun b : Bool ↦ cond b (1 : ℝ) (-1))).symm
  have hν_indep : relν ⟂ᵢ[relP] (fun ω ↦ (relR ω, relS ω, relX ω)) :=
    hν_fst.comp measurable_id (Measurable.of_discrete (f := fun p : Fin 8 × Bool ↦
      (relR (p, true), relS (p, true), relX (p, true))))
  have hν_mean : ∫ ω, relν ω ∂relP = 0 := by rw [integral_relP]; simp [relν]
  have hS_mean : ∫ ω, relS ω ∂relP = 0 := by
    rw [integral_relP]; simp [relS, Fin.sum_univ_eight]; norm_num
  have hν_var : Var[relν; relP] = 1 := by
    rw [variance_eq_sub MemLp.of_discrete, hν_mean, integral_relP]; simp [relν]; norm_num
  have hS_var : Var[relS; relP] = 1 := by
    rw [variance_eq_sub MemLp.of_discrete, hS_mean, integral_relP]; simp [relS]; norm_num
  have hcov : cov[relS, relν; relP] = 0 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hS_mean, hν_mean, integral_relP]
    simp [relS, relν]
  have hExcl : ShadowExclusion relP relS relX Z relR hYX := by
    rw [shadowExclusion_iff]
    let φ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ ρ * q.1.1 + Real.sqrt (1 - ρ ^ 2) * q.2
    have hφ : Measurable φ := by dsimp only [φ]; fun_prop
    simpa [φ, Z, relevanceParam_def] using (condIndepFun_comp_of_indepFun hYX
      Measurable.of_discrete Measurable.of_discrete hφ (hν_indep.comp measurable_id
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd) |>.prodMk measurable_fst))).symm
  have hπ_bounds : ∀ᵐ ω ∂relP,
      0 < relP[relR | MeasurableSpace.comap (fun ω ↦ (relS ω, relX ω)) inferInstance] ω ∧
        relP[relR | MeasurableSpace.comap (fun ω ↦ (relS ω, relX ω)) inferInstance] ω < 1 := by
    let π_fn : ((Fin 8 × Bool) × Bool) → ℝ := fun ω ↦ if relS ω = 1 then 1 / 4 else 3 / 4
    have hπ_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (relS ω, relX ω))
        inferInstance] π_fn :=
      ((Measurable.ite (measurable_fst (measurableSet_singleton 1)) measurable_const
        measurable_const : Measurable fun q : ℝ × ℝ ↦ if q.1 = 1 then (1 / 4 : ℝ) else 3 / 4).comp
          (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hπ_ae :
        relP[relR | MeasurableSpace.comap (fun ω ↦ (relS ω, relX ω)) inferInstance] =ᵐ[relP]
          π_fn := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hYX.comap_le Integrable.of_finite
        (fun _ _ _ ↦ Integrable.integrableOn Integrable.of_finite) ?_
        hπ_sm.aestronglyMeasurable).symm
      classical
      rintro s ⟨T, hT, rfl⟩ _
      have hind (f : (Fin 8 × Bool) × Bool → ℝ) (ω) :
          ((fun ω ↦ (relS ω, relX ω)) ⁻¹' T).indicator f ω =
            (if (relS ω, relX ω) ∈ T then 1 else 0) * f ω := by
        by_cases h : (relS ω, relX ω) ∈ T <;> simp [h]
      change ∫ ω in (fun ω ↦ (relS ω, relX ω)) ⁻¹' T, π_fn ω ∂relP =
        ∫ ω in (fun ω ↦ (relS ω, relX ω)) ⁻¹' T, relR ω ∂relP
      rw [← integral_indicator (hYX hT), ← integral_indicator (hYX hT)]
      simp_rw [hind, integral_relP]
      simp only [Fin.sum_univ_eight, Fintype.sum_bool, relX, relS, relR, π_fn, Bool.cond_true,
        Bool.cond_false, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
        Nat.reduceMod, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, Nat.mod_succ,
        Nat.reduceLeDiff, Std.le_refl, Fin.val_eq_zero_iff, Fin.reduceEq, and_true, and_false,
        or_true, or_false, ite_true, ite_false, mul_one, mul_zero,
        ite_eq_right (show (-1 : ℝ) ≠ 1 by norm_num)]
      ring
    filter_upwards [hπ_ae] with ω hω; rw [hω]; dsimp only [π_fn]; split_ifs <;> norm_num
  have hMt_eq : tildeDesignMatrix relP relR relA relB0 relK relS = 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [tildeDesignMatrix_def, integral_relP, relR, relA, relB0, relK, relS, relX,
        Fin.sum_univ_eight] <;> norm_num
  have hM_fac : designMatrix relP relR relA b =
      tildeDesignMatrix relP relR relA relB0 relK relS * relevanceScaleMatrix 1 1 ρ :=
    designMatrix_eq_tildeDesignMatrix_mul ρ (hν_fst.comp measurable_id
      (Measurable.of_discrete (f := fun p : Fin 8 × Bool ↦
        (relR (p, true), relA (p, true), relK (p, true))))) Integrable.of_finite hν_mean
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  have hM_eq : designMatrix relP relR relA b = relevanceScaleMatrix 1 1 ρ := by
    rw [hM_fac, hMt_eq, Matrix.one_mul]
  have hM_ns : NonSingularDesign (designMatrix relP relR relA b) := by
    rw [nonSingularDesign_def, hM_eq]; exact isUnit_relevanceScaleMatrix 1 1 hρ0.ne'
  have hv_tilde_eq : tildeMissingSieveMean relP relR relB0 relK relS = Sum.elim ![0] ![1] := by
    ext j; rcases j with j | j <;> fin_cases j <;>
      simp [tildeMissingSieveMean_def, integral_relP, relR, relB0, relK, relS, relX,
        Fin.sum_univ_eight]; norm_num
  have hv_fac : missingSieveMean relP relR b =
      relevanceScaleMatrix 1 1 ρ *ᵥ tildeMissingSieveMean relP relR relB0 relK relS :=
    missingSieveMean_eq_relevanceScaleMatrix_mulVec ρ (hν_fst.comp measurable_id
      (Measurable.of_discrete (f := fun p : Fin 8 × Bool ↦ (relR (p, true), relK (p, true)))))
      Integrable.of_finite hν_mean (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  have hv_eq : missingSieveMean relP relR b = Sum.elim ![0] ![ρ] := by
    rw [hv_fac, hv_tilde_eq]; ext j; rcases j with j | j <;> fin_cases j <;> simp
  have hr_eq : rhsMatrix relP relR relA relψ () = Matrix.of (fun i _ ↦ Sum.elim ![0] ![1] i) := by
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [rhsMatrix_apply, integral_relP, relR, relA, relψ, relX, relS, Fin.sum_univ_eight]
    norm_num
  have hRep : RepresenterInSieve relP relR relS relX b (fun ω ↦ relψ ω ()) := by
    let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.of (fun i _ ↦ Sum.elim ![0] ![ρ⁻¹] i)
    refine ⟨C, fun _ ↦ Integrable.of_finite, fun j ↦ ?_⟩; rw [Fin.eq_zero j]
    have hRYX : Measurable (fun ω ↦ (relR ω, relS ω, relX ω)) := Measurable.of_discrete
    let cν : ℝ := 4 * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2)
    have hpt : (fun ω ↦ (Cᵀ *ᵥ b ω) 0) = (fun ω ↦ 4 * relS ω) + (fun ω ↦ cν * relν ω) := by
      ext ω
      simp only [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        b, relevanceSieve_inl, relevanceSieve_inr, relevanceParam_apply, relK, relS, cν,
        Pi.add_apply]
      field_simp [hρ0.ne']; ring
    have h4Y_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (relR ω, relS ω, relX ω))
        inferInstance] (fun ω ↦ 4 * relS ω) :=
      ((measurable_const.mul (measurable_fst.comp measurable_snd)).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce1 := condExp_of_stronglyMeasurable hRYX.comap_le h4Y_sm
      (Integrable.of_finite (μ := relP))
    have hce2 : relP[fun ω ↦ cν * relν ω |
        MeasurableSpace.comap (fun ω ↦ (relR ω, relS ω, relX ω)) inferInstance] =ᵐ[relP]
        fun _ ↦ (0 : ℝ) :=
      (condExp_indep_eq Measurable.of_discrete.comap_le hRYX.comap_le
        ((measurable_const.mul (Measurable.of_comap_le le_rfl)).stronglyMeasurable)
        ((ProbabilityTheory.IndepFun_iff_Indep _ _ relP).mp hν_indep)).trans
        (ae_of_all relP fun _ ↦ by
          dsimp only [Pi.mul_apply]; rw [integral_const_mul, hν_mean, mul_zero])
    have hce := (condExp_add (m := MeasurableSpace.comap (fun ω ↦ (relR ω, relS ω, relX ω))
      inferInstance) Integrable.of_finite Integrable.of_finite).trans
      (EventuallyEq.add (EventuallyEq.of_eq hce1) hce2)
    rw [hpt]; filter_upwards [hce] with ω hω _; simpa [relψ] using hω
  have hMom : FourthMomentsFinite relP relA b (fun ω ↦ relψ ω ())
      (representerFn relP relR relA b relψ ()) :=
    ⟨MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete⟩
  have hψ_mean : ∫ ω, relψ ω () ∂relP = 0 := by
    ext j; fin_cases j; rw [eval_integral (fun _ ↦ Integrable.of_finite), integral_relP]
    simp [relψ, relS, Fin.sum_univ_eight]
  have hΘ_0 : representerCoeff relP relR relA b relψ () =
      Matrix.of (fun i _ ↦ Sum.elim ![0] ![ρ⁻¹] i) := by
    rw [representerCoeff_def, hM_eq, inv_relevanceScaleMatrix 1 1 hρ0.ne', hr_eq]
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;> simp
  have hG0 : popEstimatingFn relP relR relA b relψ 0 () = 0 := by
    ext j; rw [Fin.eq_zero j, Pi.zero_apply, popEstimatingFn_zero_apply, hΘ_0, hv_eq]
    have h1 : ∫ ω, relR ω * relψ ω () 0 ∂relP = -1 := by
      rw [integral_relP]; simp [relR, relψ, relS, Fin.sum_univ_eight]; norm_num
    have h2 : ((Matrix.of (fun i (_ : Fin 1) ↦ Sum.elim ![0] ![ρ⁻¹] i))ᵀ *ᵥ
        Sum.elim ![0] ![ρ]) 0 = 1 := by simp [Matrix.mulVec, dotProduct, hρ0.ne']
    rw [h1, h2]; ring
  have hq₀ : representerWeight relP relR relA b = Sum.elim ![0] ![1] := by
    rw [representerWeight_eq_free_of_rho hρ0.ne' hM_fac hv_fac, hMt_eq, hv_tilde_eq]; simp
  have hinv_lam : (designMatrix relP relR relA b +
      (ρ / 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))⁻¹ =
      Matrix.diagonal (Sum.elim ![(1 + ρ / 2)⁻¹] ![(3 * ρ / 2)⁻¹]) :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_eq]; ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;>
        fin_cases j <;> simp [Matrix.mul_apply, relevanceScaleMatrix_def, Fintype.sum_sum_type]
      · field_simp [show 1 + ρ / 2 ≠ 0 by positivity]
      · field_simp [show 3 * ρ / 2 ≠ 0 by positivity]; ring
  have hq_lam : ridgeRepresenterWeight relP relR relA b (ρ / 2) = Sum.elim ![0] ![2 / 3] := by
    rw [ridgeRepresenterWeight_def, hinv_lam, hv_eq]
    ext j; rcases j with j | j <;> rw [Fin.eq_zero j] <;>
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    field_simp [hρ0.ne']
  have hΘ_lam : ridgeRepresenterCoeff relP relR relA b relψ (ρ / 2) () =
      Matrix.of (fun i _ ↦ Sum.elim ![0] ![(3 * ρ / 2)⁻¹] i) := by
    rw [ridgeRepresenterCoeff_def, hinv_lam, hr_eq]
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;> simp
  have hq_diff_norm : ‖WithLp.toLp 2 (ridgeRepresenterWeight relP relR relA b (ρ / 2) -
      representerWeight relP relR relA b)‖ = 1 / 3 := by
    rw [hq_lam, hq₀, EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs, show (2 / 3 - 1 : ℝ) ^ 2 = (1 / 3) ^ 2 by ring]
  have hIF_mem : MemLp (fun ω ↦ WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)) 2 relP :=
    MemLp.of_discrete
  have hIF_pt : ∀ ω, representerIF relP relR relA b relψ () ω 0 = 4 * ρ⁻¹ * Z ω := fun ω ↦ by
    simp only [representerIF_apply, representerIFVec_apply, hΘ_0, hq₀]
    have haq : relA ω ⬝ᵥ Sum.elim ![0] ![1] = -1 := by simp [relA, dotProduct]
    have hΘb : ((Matrix.of fun i (_ : Fin 1) ↦ Sum.elim ![0] ![ρ⁻¹] i)ᵀ *ᵥ b ω) 0 =
        4 * ρ⁻¹ * Z ω := by simp [Matrix.mulVec, dotProduct, b, relK, Z]; ring
    rw [haq, hΘb]; ring
  have hIF_mean : ∫ ω, representerIF relP relR relA b relψ () ω ∂relP = 0 := by
    ext j; rw [Fin.eq_zero j, Pi.zero_apply, eval_integral (fun _ ↦ Integrable.of_finite)]
    simp_rw [hIF_pt, integral_const_mul]; dsimp only [Z]
    rw [integral_relevanceParam ρ Integrable.of_finite Integrable.of_finite hS_mean hν_mean,
      mul_zero]
  have hIF_norm_pos :
      0 < ∫ ω, ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 ∂relP := by
    have hpt (ω) : ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 =
        (4 * ρ⁻¹ * Z ω) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      exact congrArg (· ^ 2) (hIF_pt ω)
    simp_rw [hpt, integral_relP]
    have hpos0 : 0 < (4 * ρ⁻¹ * Z ((0, true), true)) ^ 2 := by
      have : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith only [hρ0, hρ1])
      have : 0 < Z ((0, true), true) := by simp [Z, relevanceParam_apply, relS, relν]; linarith
      positivity
    refine div_pos (Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_univ _,
      Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨true, Finset.mem_univ _,
        Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨true, Finset.mem_univ _, hpos0⟩⟩⟩) (by norm_num)
  have hIF_lam_pt : ∀ ω, ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω 0 =
      relR ω * (4 / 3 * relS ω) + (1 - relR ω / 3) * (8 * ρ⁻¹ / 3 * Z ω) := fun ω ↦ by
    simp only [ridgeRepresenterIF_apply, representerIFVec_apply, hΘ_lam, hq_lam]
    have haq : relA ω ⬝ᵥ Sum.elim ![0] ![2 / 3] = -(2 / 3) := by simp [relA, dotProduct]
    have hΘb : ((Matrix.of fun i (_ : Fin 1) ↦ Sum.elim ![0] ![(3 * ρ / 2)⁻¹] i)ᵀ *ᵥ b ω) 0 =
        8 * ρ⁻¹ / 3 * Z ω := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        b, relevanceSieve_inl, relevanceSieve_inr, relevanceParam_apply, relK, relS, Z]
      field_simp [hρ0.ne']; ring
    rw [haq, hΘb]; dsimp only [relψ, Matrix.cons_val_zero]; ring
  have hsq_c : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith only [hρ0, hρ1])
  have hIF0_sq :
      ∫ ω, ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 ∂relP = 16 * ρ⁻¹ ^ 2 := by
    have hpt (ω) : ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 =
        16 * (relS ω) ^ 2 + 32 * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2) * (relS ω * relν ω) +
          16 * ρ⁻¹ ^ 2 * (1 - ρ ^ 2) * (relν ω) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        show (WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)).ofLp 0 =
          representerIF relP relR relA b relψ () ω 0 from rfl, hIF_pt]
      dsimp only [Z, relevanceParam_apply]
      calc (4 * ρ⁻¹ * (ρ * relS ω + Real.sqrt (1 - ρ ^ 2) * relν ω)) ^ 2
          = 16 * (ρ⁻¹ * ρ) ^ 2 * (relS ω) ^ 2 +
              32 * (ρ⁻¹ * ρ) * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2) * (relS ω * relν ω) +
              16 * ρ⁻¹ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 * (relν ω) ^ 2 := by ring
        _ = _ := by rw [hsq_c, inv_mul_cancel₀ hρ0.ne']; ring
    simp_rw [hpt, integral_relP]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, relS, relν, Fin.sum_univ_eight,
      Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    norm_num; field_simp [hρ0.ne']; ring
  have hIFlam_sq :
      ∫ ω, ‖WithLp.toLp 2 (ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω)‖ ^ 2 ∂relP =
        88 / 27 + (416 / 81) * ρ⁻¹ ^ 2 := by
    have hpt (ω) :
        ‖WithLp.toLp 2 (ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω)‖ ^ 2 =
          (16 / 9) * (relR ω * relS ω) ^ 2 + (64 / 9) * (relR ω * (1 - relR ω / 3) * (relS ω) ^ 2) +
            (64 / 9) * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2) *
              (relR ω * (1 - relR ω / 3) * (relS ω * relν ω)) +
            (64 / 9) * ((1 - relR ω / 3) ^ 2 * (relS ω) ^ 2) +
            (128 / 9) * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2) *
              ((1 - relR ω / 3) ^ 2 * (relS ω * relν ω)) +
            (64 / 9) * ρ⁻¹ ^ 2 * (1 - ρ ^ 2) * ((1 - relR ω / 3) ^ 2 * (relν ω) ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        show (WithLp.toLp 2 (ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω)).ofLp 0 =
          ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω 0 from rfl, hIF_lam_pt]
      dsimp only [Z, relevanceParam_apply]
      calc (relR ω * (4 / 3 * relS ω) +
              (1 - relR ω / 3) * (8 * ρ⁻¹ / 3 * (ρ * relS ω + Real.sqrt (1 - ρ ^ 2) * relν ω))) ^ 2
          = (16 / 9) * (relR ω * relS ω) ^ 2 +
              (64 / 9) * (ρ⁻¹ * ρ) * (relR ω * (1 - relR ω / 3) * (relS ω) ^ 2) +
              (64 / 9) * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2) *
                (relR ω * (1 - relR ω / 3) * (relS ω * relν ω)) +
              (64 / 9) * (ρ⁻¹ * ρ) ^ 2 * ((1 - relR ω / 3) ^ 2 * (relS ω) ^ 2) +
              (128 / 9) * (ρ⁻¹ * ρ) * ρ⁻¹ * Real.sqrt (1 - ρ ^ 2) *
                ((1 - relR ω / 3) ^ 2 * (relS ω * relν ω)) +
              (64 / 9) * ρ⁻¹ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 *
                ((1 - relR ω / 3) ^ 2 * (relν ω) ^ 2) := by ring
        _ = _ := by rw [hsq_c, inv_mul_cancel₀ hρ0.ne']; ring
    simp_rw [hpt, integral_relP]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, relR, relS, relν, Fin.sum_univ_eight,
      Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    norm_num; field_simp [hρ0.ne']; ring
  have h_ratio : ρ ≤ 1 / 4 →
      Real.sqrt (∫ ω, ‖WithLp.toLp 2 (ridgeRepresenterIF relP relR relA b relψ (ρ / 2) () ω)‖ ^ 2
        ∂relP) / ((ρ / (ρ + ρ / 2)) *
          Real.sqrt (∫ ω, ‖WithLp.toLp 2 (representerIF relP relR relA b relψ () ω)‖ ^ 2 ∂relP)) <
        9 / 10 := by
    intro hρ_le; rw [hIF0_sq, hIFlam_sq]
    have h4_le : (4 : ℝ) ≤ ρ⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hρ0).mpr (by linarith)
    have h16_le : 16 ≤ ρ⁻¹ ^ 2 := by nlinarith
    have hsq0 : Real.sqrt (16 * ρ⁻¹ ^ 2) = 4 * ρ⁻¹ := by
      rw [show 16 * ρ⁻¹ ^ 2 = (4 * ρ⁻¹) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hden : (ρ / (ρ + ρ / 2)) * Real.sqrt (16 * ρ⁻¹ ^ 2) = 8 * ρ⁻¹ / 3 := by
      rw [hsq0]; field_simp [hρ0.ne']; ring
    rw [hden, div_lt_iff₀ (by positivity),
      show (9 / 10 : ℝ) * (8 * ρ⁻¹ / 3) = 12 * ρ⁻¹ / 5 by ring,
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 * ρ⁻¹ / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact ⟨inferInstance, hR_bin, hExcl, hπ_bounds, hν_indep, hν_mean, hν_var, hS_var, hcov, hMt_eq,
    hM_eq, hM_ns, hv_eq, hr_eq, hRep, hMom, hψ_mean, hG0, hq₀, hq_lam, hq_diff_norm, hIF_mem,
    hIF_mean, hIF_norm_pos, h_ratio⟩

/-- **Erratum 3b (Proposition 5.2, `O(λ / ρ)` cross-term)**: in a valid
relevance-parametrized population model with `M(ρ) = relevanceScaleMatrix 1 1 ρ`, `u₁ᵀ r = 1 ≠ 0`,
and `v(ρ) = (0, ρ)`, evaluating at `λ = ρ / 2` yields `q_{ρ/2} = (0, 2 / 3)` and
`‖q_{ρ/2} - q₀‖ = 1 / 3` uniformly across all `ρ ∈ (0, 1)`, and for `0 < ρ ≤ 1 / 4` the
regularized-to-unregularized influence-function SD ratio is `< 9 / 10`. -/
theorem erratum_prpSdlambda_cross_term_rho :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      let PFin8 : Measure (Fin 8) :=
        (PMF.ofFintype (fun _ : Fin 8 ↦ (8 : ℝ≥0∞)⁻¹)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact ENNReal.mul_inv_cancel (by simp) (by simp))).toMeasure
      let PBool : Measure Bool :=
        (PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
              exact ENNReal.mul_inv_cancel (by simp) (by simp))).toMeasure
      let P : Measure ((Fin 8 × Bool) × Bool) := (PFin8.prod PBool).prod PBool
      let S : ((Fin 8 × Bool) × Bool) → ℝ := fun ω ↦ if ω.1.1.1 < 4 then 1 else -1
      let R : ((Fin 8 × Bool) × Bool) → ℝ :=
        fun ω ↦ if ω.1.1.1 = 0 ∨ (4 ≤ ω.1.1.1 ∧ ω.1.1.1 < 7) then 1 else 0
      let X : ((Fin 8 × Bool) × Bool) → ℝ := fun ω ↦ cond ω.1.2 1 (-1)
      let ν : ((Fin 8 × Bool) × Bool) → ℝ := fun ω ↦ cond ω.2 1 (-1)
      let Y : ((Fin 8 × Bool) × Bool) → ℝ := S
      let Z : ((Fin 8 × Bool) × Bool) → ℝ := relevanceParam ρ S ν
      let a : ((Fin 8 × Bool) × Bool) → Fin 1 ⊕ Fin 1 → ℝ := fun ω ↦ Sum.elim ![X ω] ![-1]
      let b₀ : ((Fin 8 × Bool) × Bool) → Fin 1 → ℝ := fun ω ↦ ![2 * X ω]
      let k : ((Fin 8 × Bool) × Bool) → Fin 1 → ℝ := fun _ ↦ ![4]
      let b : ((Fin 8 × Bool) × Bool) → Fin 1 ⊕ Fin 1 → ℝ := relevanceSieve ρ S ν b₀ k
      let ψ : ((Fin 8 × Bool) × Bool) → Unit → Fin 1 → ℝ := fun ω _ ↦ ![4 * Y ω]
      have hYX : Measurable (fun ω ↦ (Y ω, X ω)) := Measurable.of_discrete
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) ∧
        ShadowExclusion P Y X Z R hYX ∧
        (∀ᵐ ω ∂P, 0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω ∧
          P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω < 1) ∧
        ν ⟂ᵢ[P] (fun ω ↦ (R ω, Y ω, X ω)) ∧
        ∫ ω, ν ω ∂P = 0 ∧
        tildeDesignMatrix P R a b₀ k S = 1 ∧
        designMatrix P R a b = relevanceScaleMatrix 1 1 ρ ∧
        NonSingularDesign (designMatrix P R a b) ∧
        missingSieveMean P R b = Sum.elim ![0] ![ρ] ∧
        rhsMatrix P R a ψ () = Matrix.of (fun i _ ↦ Sum.elim ![0] ![1] i) ∧
        RepresenterInSieve P R Y X b (fun ω ↦ ψ ω ()) ∧
        FourthMomentsFinite P a b (fun ω ↦ ψ ω ()) (representerFn P R a b ψ ()) ∧
        ∫ ω, ψ ω () ∂P = 0 ∧
        popEstimatingFn P R a b ψ 0 () = 0 ∧
        representerWeight P R a b = Sum.elim ![0] ![1] ∧
        ridgeRepresenterWeight P R a b (ρ / 2) = Sum.elim ![0] ![2 / 3] ∧
        ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b (ρ / 2) - representerWeight P R a b)‖ =
          1 / 3 ∧
        (ρ ≤ 1 / 4 →
          Real.sqrt (∫ ω, ‖WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ (ρ / 2) () ω)‖ ^ 2 ∂P) /
            ((ρ / (ρ + ρ / 2)) *
              Real.sqrt (∫ ω, ‖WithLp.toLp 2 (representerIF P R a b ψ () ω)‖ ^ 2 ∂P)) <
            9 / 10) := by
  intro ρ hρ0 hρ1 PFin8 PBool P S R X ν Y Z a b₀ k b ψ hYX
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    _, _, _, h19⟩ := relevanceModel_props ρ hρ0 hρ1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- **Joint non-vacuity witness for `RepresenterInfluence`**: concrete probability model
satisfying `0 < π₀ < 1`, `ShadowExclusion`, `0 < ρ < 1`, `relevanceParam`, `NonSingularDesign`,
`RepresenterInSieve`, `FourthMomentsFinite`, `E[ψ(β₀)] = 0`, `G₀(β₀) = 0`, `E[IF] = 0`, and
strictly positive second moment `E[‖IF‖²] > 0`. -/
theorem representerIF_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (R Y X S ν Z : Ω → ℝ) (a b : Ω → Fin 1 ⊕ Fin 1 → ℝ)
      (ψ : Ω → (Fin 1 → ℝ) → Fin 1 → ℝ) (β₀ : Fin 1 → ℝ)
      (ρ : ℝ) (hYX : Measurable (fun ω ↦ (Y ω, X ω))),
      IsProbabilityMeasure P ∧
      0 < ρ ∧ ρ < 1 ∧
      Z = relevanceParam ρ S ν ∧
      ν ⟂ᵢ[P] (fun ω ↦ (R ω, Y ω, X ω)) ∧
      ∫ ω, ν ω ∂P = 0 ∧
      Var[ν; P] = 1 ∧
      Var[S; P] = 1 ∧
      cov[S, ν; P] = 0 ∧
      (∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) ∧
      ShadowExclusion P Y X Z R hYX ∧
      (∀ᵐ ω ∂P, 0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω ∧
        P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω < 1) ∧
      NonSingularDesign (designMatrix P R a b) ∧
      RepresenterInSieve P R Y X b (fun ω ↦ ψ ω β₀) ∧
      FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) (representerFn P R a b ψ β₀) ∧
      ∫ ω, ψ ω β₀ ∂P = 0 ∧
      popEstimatingFn P R a b ψ 0 β₀ = 0 ∧
      MemLp (fun ω ↦ WithLp.toLp 2 (representerIF P R a b ψ β₀ ω)) 2 P ∧
      ∫ ω, representerIF P R a b ψ β₀ ω ∂P = 0 ∧
      0 < ∫ ω, ‖WithLp.toLp 2 (representerIF P R a b ψ β₀ ω)‖ ^ 2 ∂P := by
  obtain ⟨hP, hR_bin, hExcl, hπ, hν_ind, hν_mean, hν_var, hS_var, hcov, _, _, hM_ns, _, _, hRep,
    hMom, hψ_mean, hG0, _, _, _, hIF_mem, hIF_mean, hIF_pos, _⟩ :=
    relevanceModel_props (1 / 2) (by norm_num) (by norm_num)
  have hIF_eq :
      representerIF relP relR relA (relevanceSieve (1 / 2) relS relν relB0 relK)
        (fun ω (_ : Fin 1 → ℝ) ↦ ![4 * relS ω]) 0 =
      representerIF relP relR relA (relevanceSieve (1 / 2) relS relν relB0 relK) relψ () := by
    simp only [representerIF_def]
    rfl
  exact ⟨(Fin 8 × Bool) × Bool, inferInstance, inferInstance, relP, hP, relR, relS, relX, relS,
    relν, relevanceParam (1 / 2) relS relν, relA,
    relevanceSieve (1 / 2) relS relν relB0 relK, (fun ω _ ↦ ![4 * relS ω]), 0, 1 / 2,
    Measurable.of_discrete, hP, by norm_num, by norm_num, rfl, hν_ind, hν_mean, hν_var, hS_var,
    hcov, hR_bin, hExcl, hπ, hM_ns, hRep, hMom, hψ_mean, hG0, hIF_eq ▸ hIF_mem, hIF_eq ▸ hIF_mean,
    hIF_eq ▸ hIF_pos⟩

/-- **Joint non-vacuity witness for `tendstoInDistribution_zEstimator`**: concrete probability
model satisfying all standing regularity conditions of Theorem 5.2
(Appendix C.9), including `ShadowExclusion`, `0 < π₀ < 1`, `NonSingularDesign`,
`RepresenterInSieve`, `DerivativeRepresenterInSieve`, `FourthMomentsFinite`,
`EstimatingFnDifferentiable`, `E[ψ(β₀)] = 0`, `G₀(β₀) = 0`, invertible `completeDataJacobian`,
strictly positive `E[‖IF‖²]`, and `EstimatorConsistent`. -/
theorem zEstimator_regularity_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (R Y X S ν Z : Ω → ℝ) (a b : Ω → Fin 1 ⊕ Fin 1 → ℝ)
      (ψ : Ω → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (β₀ : Fin 1 → ℝ)
      (βHat : ℕ → Ω → Fin 1 → ℝ)
      (ρ : ℝ) (hYX : Measurable (fun ω ↦ (Y ω, X ω))),
      IsProbabilityMeasure P ∧
      0 < ρ ∧ ρ < 1 ∧
      Z = relevanceParam ρ S ν ∧
      (∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) ∧
      ShadowExclusion P Y X Z R hYX ∧
      (∀ᵐ ω ∂P, 0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω ∧
        P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω < 1) ∧
      NonSingularDesign (designMatrix P R a b) ∧
      RepresenterInSieve P R Y X b (fun ω ↦ ψ ω β₀) ∧
      DerivativeRepresenterInSieve P R Y X b ψ β₀ ∧
      FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) (representerFn P R a b ψ β₀) ∧
      EstimatingFnDifferentiable P ψ β₀ ∧
      ∫ ω, ψ ω β₀ ∂P = 0 ∧
      popEstimatingFn P R a b ψ 0 β₀ = 0 ∧
      IsUnit (completeDataJacobian P ψ β₀) ∧
      0 < ∫ ω, ‖WithLp.toLp 2 (representerIF P R a b ψ β₀ ω)‖ ^ 2 ∂P ∧
      EstimatorConsistent P βHat β₀ := by
  obtain ⟨hP, hR_bin, hExcl, hπ, hν_ind, hν_mean, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _⟩ := relevanceModel_props (1 / 2) (by norm_num) (by norm_num)
  let a : (Fin 8 × Bool) × Bool → Fin 1 ⊕ Fin 1 → ℝ := fun ω ↦ Sum.elim ![1] ![relS ω]
  let b₀ : (Fin 8 × Bool) × Bool → Fin 1 → ℝ := fun _ ↦ ![2]
  let k : (Fin 8 × Bool) × Bool → Fin 1 → ℝ := fun _ ↦ ![4]
  let b : (Fin 8 × Bool) × Bool → Fin 1 ⊕ Fin 1 → ℝ := relevanceSieve (1 / 2) relS relν b₀ k
  let β₀ : Fin 1 → ℝ := 0
  let ψ : (Fin 8 × Bool) × Bool → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ω β ↦ (fun _ ↦ 4 * relS ω) - β
  let βHat : ℕ → (Fin 8 × Bool) × Bool → Fin 1 → ℝ := fun n _ _ ↦ ((n + 1 : ℝ)⁻¹)
  have hν_fst : relν ⟂ᵢ[relP] Prod.fst :=
    (indepFun_prod (μ := pFin8.prod pBool) (ν := pBool) Measurable.of_discrete
      Measurable.of_discrete (X := id) (Y := fun b : Bool ↦ cond b (1 : ℝ) (-1))).symm
  have hMt : tildeDesignMatrix relP relR a b₀ k relS =
      Matrix.of fun i j ↦
        Sum.elim ![Sum.elim ![1] ![-1] j] ![Sum.elim ![-(1 / 2)] ![2] j] i := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [tildeDesignMatrix_def, integral_relP, relR, a, b₀, k, relS, Fin.sum_univ_eight] <;>
      norm_num
  have hM_fac : designMatrix relP relR a b =
      tildeDesignMatrix relP relR a b₀ k relS * relevanceScaleMatrix 1 1 (1 / 2) :=
    designMatrix_eq_tildeDesignMatrix_mul (1 / 2)
      (hν_fst.comp measurable_id (Measurable.of_discrete (f := fun p : Fin 8 × Bool ↦
        (relR (p, true), a (p, true), k (p, true)))))
      Integrable.of_finite hν_mean (fun _ _ ↦ Integrable.of_finite)
        (fun _ _ ↦ Integrable.of_finite)
  have hM_eq : designMatrix relP relR a b =
      Matrix.of fun i j ↦
        Sum.elim ![Sum.elim ![1] ![-(1 / 2)] j] ![Sum.elim ![-(1 / 2)] ![1] j] i := by
    rw [hM_fac, hMt]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, relevanceScaleMatrix_def, Fintype.sum_sum_type]
  let Minv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun i j ↦ Sum.elim ![Sum.elim ![4 / 3] ![2 / 3] j] ![Sum.elim ![2 / 3] ![4 / 3] j] i
  have hM_mul_Minv : designMatrix relP relR a b * Minv = 1 := by
    rw [hM_eq]; ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;>
      fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Minv] <;> ring
  have hMinv_mul_M : Minv * designMatrix relP relR a b = 1 := by
    rw [hM_eq]; ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;>
      fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Minv] <;> ring
  have hM_ns : NonSingularDesign (designMatrix relP relR a b) :=
    ⟨⟨designMatrix relP relR a b, Minv, hM_mul_Minv, hMinv_mul_M⟩, rfl⟩
  have hM_inv : (designMatrix relP relR a b)⁻¹ = Minv := Matrix.inv_eq_right_inv hM_mul_Minv
  have hRYX : Measurable (fun ω ↦ (relR ω, relS ω, relX ω)) := Measurable.of_discrete
  have hRep : RepresenterInSieve relP relR relS relX b (fun ω ↦ ψ ω β₀) := by
    let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.of (fun i _ ↦ Sum.elim ![0] ![2] i)
    refine ⟨C, fun _ ↦ Integrable.of_finite, fun j ↦ ?_⟩; rw [Fin.eq_zero j]
    let cν : ℝ := 8 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)
    have hpt : (fun ω ↦ (Cᵀ *ᵥ b ω) 0) = (fun ω ↦ 4 * relS ω) + (fun ω ↦ cν * relν ω) := by
      ext ω; simp [C, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, b, k, cν]; ring
    have h4Y_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (relR ω, relS ω, relX ω))
        inferInstance] (fun ω ↦ 4 * relS ω) :=
      ((measurable_const.mul (measurable_fst.comp measurable_snd)).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce1 := condExp_of_stronglyMeasurable hRYX.comap_le h4Y_sm
      (Integrable.of_finite (μ := relP))
    have hce2 : relP[fun ω ↦ cν * relν ω |
        MeasurableSpace.comap (fun ω ↦ (relR ω, relS ω, relX ω)) inferInstance] =ᵐ[relP]
        fun _ ↦ (0 : ℝ) :=
      (condExp_indep_eq Measurable.of_discrete.comap_le hRYX.comap_le
        ((measurable_const.mul (Measurable.of_comap_le le_rfl)).stronglyMeasurable)
        ((ProbabilityTheory.IndepFun_iff_Indep _ _ relP).mp hν_ind)).trans
        (ae_of_all relP fun _ ↦ by
          dsimp only [Pi.mul_apply]; rw [integral_const_mul, hν_mean, mul_zero])
    have hce := (condExp_add (m := MeasurableSpace.comap (fun ω ↦ (relR ω, relS ω, relX ω))
      inferInstance) Integrable.of_finite Integrable.of_finite).trans
      (EventuallyEq.add (EventuallyEq.of_eq hce1) hce2)
    rw [hpt]; filter_upwards [hce] with ω hω _; simp [ψ, β₀, hω]
  have hfderiv_coord :
      ∀ ω (β : Fin 1 → ℝ) (j r : Fin 1), fderiv ℝ (fun β' ↦ ψ ω β' j) β (Pi.single r 1) = -1 := by
    intro ω β j r; let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    rw [show (fun β' ↦ ψ ω β' j) = fun β' ↦ 4 * relS ω - L β' from rfl,
      (L.hasFDerivAt.const_sub (4 * relS ω)).fderiv, neg_apply, ContinuousLinearMap.proj_apply,
      Fin.eq_zero j, Fin.eq_zero r, Pi.single_eq_same]
  have hDRep : DerivativeRepresenterInSieve relP relR relS relX b ψ β₀ := by
    refine ⟨Set.univ, Filter.univ_mem, fun β _ r ↦ ?_⟩
    let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
      Matrix.of (fun i _ ↦ Sum.elim ![-(1 / 2)] ![0] i)
    refine ⟨C, fun _ ↦ Integrable.of_finite, fun j ↦ ?_⟩; rw [Fin.eq_zero j]
    have hpt : (fun ω ↦ (Cᵀ *ᵥ b ω) 0) = fun _ ↦ (-1 : ℝ) := by
      ext ω; simp [C, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, b, b₀]
    have hce := condExp_of_stronglyMeasurable hRYX.comap_le
      (stronglyMeasurable_const : StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (relR ω, relS ω, relX ω)) inferInstance] fun _ ↦ (-1 : ℝ))
      (Integrable.of_finite (μ := relP))
    rw [hpt, hce]; exact ae_of_all relP fun ω _ ↦ (hfderiv_coord ω β 0 r).symm
  have hMom : FourthMomentsFinite relP a b (fun ω ↦ ψ ω β₀) (representerFn relP relR a b ψ β₀) :=
    ⟨MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete⟩
  have hJ_eq : completeDataJacobian relP ψ β₀ = -1 := by
    rw [completeDataJacobian_def]; ext j r; fin_cases j; fin_cases r
    simp_rw [hfderiv_coord]; rw [integral_const, probReal_univ, one_smul]; simp
  have hDiff : EstimatingFnDifferentiable relP ψ β₀ := by
    refine ⟨Set.univ, fun _ ↦ 1, Filter.univ_mem,
      fun ω ↦ (contDiff_const.sub contDiff_id).contDiffOn, memLp_const 1, fun ω β _ ↦ ?_, ?_⟩
    · have hfd : HasFDerivAt (fun β' ↦ ψ ω β') (-ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) β :=
        (hasFDerivAt_id β).const_sub _
      rw [hfd.fderiv, norm_neg]; exact ContinuousLinearMap.norm_id_le
    · rw [← completeDataJacobian_def, hJ_eq]; exact isUnit_one.neg
  have hψ_mean : ∫ ω, ψ ω β₀ ∂relP = 0 := by
    ext j; fin_cases j; rw [eval_integral (fun _ ↦ Integrable.of_finite), integral_relP]
    simp [ψ, β₀, relS, Fin.sum_univ_eight]; norm_num
  have hr_eq : rhsMatrix relP relR a ψ β₀ = Matrix.of (fun i _ ↦ Sum.elim ![-1] ![2] i) := by
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp only [rhsMatrix_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, a, ψ, β₀,
        Pi.sub_apply, Pi.zero_apply, sub_zero] <;>
      rw [integral_relP] <;> simp [relR, relS, Fin.sum_univ_eight] <;> norm_num
  have hΘ₀ : representerCoeff relP relR a b ψ β₀ =
      Matrix.of (fun i _ ↦ Sum.elim ![0] ![2] i) := by
    rw [representerCoeff_def, hM_inv, hr_eq]; ext i j; rcases i with i | i <;> fin_cases i <;>
      fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Minv] <;> ring
  have hvt : tildeMissingSieveMean relP relR b₀ k relS = Sum.elim ![1] ![1] := by
    ext j; rcases j with j | j <;> fin_cases j <;>
      simp only [tildeMissingSieveMean_def, Sum.elim_inl, Sum.elim_inr] <;>
      rw [integral_relP] <;> simp [relR, b₀, k, relS, Fin.sum_univ_eight] <;> norm_num
  have hv_fac : missingSieveMean relP relR b =
      relevanceScaleMatrix 1 1 (1 / 2) *ᵥ tildeMissingSieveMean relP relR b₀ k relS :=
    missingSieveMean_eq_relevanceScaleMatrix_mulVec (1 / 2)
      (hν_fst.comp measurable_id (Measurable.of_discrete (f := fun p : Fin 8 × Bool ↦
        (relR (p, true), k (p, true)))))
      Integrable.of_finite hν_mean (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  have hv_eq : missingSieveMean relP relR b = Sum.elim ![1] ![1 / 2] := by
    rw [hv_fac, hvt]
    ext j; rcases j with j | j <;> fin_cases j <;> simp
  have hG0 : popEstimatingFn relP relR a b ψ 0 β₀ = 0 := by
    ext j; rw [Fin.eq_zero j, Pi.zero_apply, popEstimatingFn_zero_apply, hΘ₀, hv_eq]
    rw [show ∫ ω, relR ω * ψ ω β₀ 0 ∂relP = -1 by
      rw [integral_relP]; simp [relR, ψ, β₀, relS, Fin.sum_univ_eight]; norm_num]
    simp [Matrix.mulVec, dotProduct]
  have hq₀ : representerWeight relP relR a b = Sum.elim ![5 / 3] ![4 / 3] := by
    rw [representerWeight_def, hM_inv, hv_eq]; ext j; rcases j with j | j <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Minv] <;> ring
  have hIF_pos : 0 < ∫ ω, ‖WithLp.toLp 2 (representerIF relP relR a b ψ β₀ ω)‖ ^ 2 ∂relP := by
    have hpt (ω) : ‖WithLp.toLp 2 (representerIF relP relR a b ψ β₀ ω)‖ ^ 2 =
        (representerIF relP relR a b ψ β₀ ω 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt, integral_relP]
    have h0 : representerIF relP relR a b ψ β₀ ((0, true), false) 0 =
        4 + 24 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by
      simp only [representerIF_apply, representerIFVec_apply, hΘ₀, hq₀]
      rw [show a ((0, true), false) ⬝ᵥ Sum.elim ![5 / 3] ![4 / 3] = 3 by
            simp [a, relS, dotProduct]; ring,
          show ((Matrix.of fun i (_ : Fin 1) ↦ Sum.elim ![0] ![2] i)ᵀ *ᵥ
            b ((0, true), false)) 0 = 4 - 8 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) by
              simp [Matrix.mulVec, dotProduct, b, k, relS, relν]; ring]
      simp [ψ, β₀, relS, relR]; ring
    have hpos0 : 0 < (representerIF relP relR a b ψ β₀ ((0, true), false) 0) ^ 2 := by
      rw [h0]; positivity
    refine div_pos (Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_univ _,
      Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨true, Finset.mem_univ _,
        Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨false, Finset.mem_univ _, hpos0⟩⟩⟩) (by norm_num)
  have hCons : EstimatorConsistent relP βHat β₀ := by
    rw [estimatorConsistent_def]; intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · have hemp (n : ℕ) : {ω | (⊤ : ℝ≥0∞) ≤ edist (βHat n ω) β₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt (edist_lt_top _ _) hω
      simp only [hemp, measure_empty, tendsto_const_nhds]
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
      obtain ⟨N, hN⟩ := exists_nat_gt ε.toReal⁻¹
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hemp : {ω | ε ≤ edist (βHat n ω) β₀} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        have hlt_real : (n + 1 : ℝ)⁻¹ < ε.toReal := by
          rw [inv_lt_comm₀ hn_pos hε_pos]; have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
        have hed : edist (βHat n ω) β₀ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
          rw [edist_pi_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton,
            edist_dist, Real.dist_eq]
          simp [βHat, β₀, abs_of_pos (inv_pos.mpr hn_pos)]
        have hlt_enn : edist (βHat n ω) β₀ < ε := by
          rw [hed, ← ENNReal.ofReal_toReal hε_top.ne]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr hlt_real
        exact not_le_of_gt hlt_enn hω
      simp only [hemp, measure_empty]
  exact ⟨(Fin 8 × Bool) × Bool, inferInstance, inferInstance, relP, hP, relR, relS, relX, relS,
    relν, relevanceParam (1 / 2) relS relν, a, b, ψ, β₀, βHat, 1 / 2, Measurable.of_discrete,
    hP, by norm_num, by norm_num, rfl, hR_bin, hExcl, hπ, hM_ns, hRep, hDRep, hMom, hDiff,
    hψ_mean, hG0, hJ_eq ▸ isUnit_one.neg, hIF_pos, hCons⟩

/-! ### 4. Erratum 4 (Proposition 9.1, Proposition 9.2): Threshold & Determinism -/

/-- **Erratum 4a (Proposition 9.1)**: a binary threshold selector
`η t u := if u ≤ t then 1 else 0` is not pointwise strictly monotone in `t`, yet its expected
response function `selectorResponseProb (gaussianReal 0 1) η id` is strictly monotone. -/
theorem erratum_prpSelection_threshold_not_pointwise_strictMono :
    let η : ℝ → ℝ → ℝ := fun t u ↦ if u ≤ t then 1 else 0
    (¬ StrictMono (fun t ↦ η t 0)) ∧
      StrictMono (selectorResponseProb (gaussianReal 0 1) η id) := by
  intro η
  refine ⟨fun h ↦ ?_, strictMono_selectorResponseProb_threshold measurable_id fun a b hab ↦ ?_⟩
  · have h01 : η 0 0 < η 1 0 := h zero_lt_one; norm_num [η] at h01
  · rw [Measure.map_id]; exact pos_Ioc_of_volume_le_ac (volume_ac_gaussianReal one_ne_zero) hab

/-- **Erratum 4b (Proposition 9.2)**: when `Y = Vj` deterministically (so
`NonDeterministicOutcome` fails), an optimizing threshold selector `R = η (fStar (Vj, Vrest)) U`
with `fStar(v₁, v₂) = v₁` satisfies `ShadowExclusion` even though `fStar` depends essentially on
`Vj`. -/
theorem erratum_prpConverse_deterministic_outcome :
    let γ : Measure ℝ := gaussianReal 0 1
    let P : Measure ((ℝ × ℝ) × ℝ) := (γ.prod γ).prod γ
    let Vj : ((ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ ω.1.1
    let Vrest : ((ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ ω.1.2
    let U : ((ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ ω.2
    let Y : ((ℝ × ℝ) × ℝ) → ℝ := Vj
    let L : ℝ → ℝ → ℝ := fun y t ↦ (y - t) ^ 2
    let ℱ : Set ((ℝ × ℝ) → ℝ) :=
      {f | Measurable f ∧ MemLp (fun ω ↦ f (Vj ω, Vrest ω)) 2 P}
    let η : ℝ → ℝ → ℝ := fun t u ↦ if u ≤ t then 1 else 0
    let fStar : ℝ × ℝ → ℝ := fun p ↦ p.1
    let R : ((ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ η (fStar (Vj ω, Vrest ω)) (U ω)
    have hYV : Measurable (fun ω ↦ (Y ω, Vrest ω)) :=
      measurable_fst.fst.prodMk measurable_fst.snd
    Integrable R P ∧
      U ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω, Y ω)) ∧
      StrictMono (selectorResponseProb P η U) ∧
      FunctionClassClosedAE P Vj Vrest ℱ ∧
      IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ fStar ∧
      ShadowExclusion P Y Vrest Vj R hYV ∧
      ¬ NonDeterministicOutcome P Y Vj Vrest ∧
      ¬ ∃ g₀ : ℝ → ℝ, Measurable g₀ ∧ ∀ᵐ ω ∂P, fStar (Vj ω, Vrest ω) = g₀ (Vrest ω) := by
  intro γ P Vj Vrest U Y L ℱ η fStar R hYV
  have hVj : Measurable Vj := measurable_fst.fst
  have hU : Measurable U := measurable_snd
  have hη : Measurable (Function.uncurry η) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  have hR_int : Integrable R P :=
    (integrable_const (1 : ℝ)).mono' (hη.comp (hVj.prodMk hU)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by dsimp [R, η]; split_ifs <;> norm_num)
  have hU_fst : U ⟂ᵢ[P] Prod.fst :=
    (indepFun_prod (μ := γ.prod γ) (ν := γ) measurable_id measurable_id).symm
  have hU_indep : U ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω, Y ω)) :=
    hU_fst.comp measurable_id (measurable_fst.prodMk (measurable_snd.prodMk measurable_fst))
  have hg_mono : StrictMono (selectorResponseProb P η U) :=
    strictMono_selectorResponseProb_threshold hU fun a b hab ↦ by
      rw [show U = Prod.snd from rfl, measurePreserving_snd.map_eq]
      exact pos_Ioc_of_volume_le_ac (volume_ac_gaussianReal one_ne_zero) hab
  have hClosed : FunctionClassClosedAE P Vj Vrest ℱ := fun f hf g hg h_ae ↦
    ⟨hg.comp measurable_snd, hf.2.ae_eq h_ae⟩
  have hVj_mem : MemLp Vj 2 P := by
    have h_map : P.map Vj = γ := by
      rw [show Vj = Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst,
        measurePreserving_fst.map_eq, measurePreserving_fst.map_eq]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hVj.aemeasurable).mp
      (h_map.symm ▸ memLp_id_gaussianReal 2)
  have hmin : IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ fStar :=
    ⟨⟨measurable_fst, hVj_mem⟩, fun f _ ↦ by
      rw [show expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L fStar = 0 by
        simp [expectedRisk_apply, L, Y, fStar], expectedRisk_apply]
      exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hExcl : ShadowExclusion P Y Vrest Vj R hYV := by
    rw [shadowExclusion_iff]
    exact condIndepFun_comp_of_indepFun hYV hVj hU
      (hη.comp (measurable_fst.fst.prodMk measurable_snd))
      (hU_fst.comp measurable_id ((measurable_fst.prodMk measurable_snd).prodMk measurable_fst))
  have h_no_drop : ¬ ∃ g₀ : ℝ → ℝ, Measurable g₀ ∧ ∀ᵐ ω ∂P, Vj ω = g₀ (Vrest ω) := by
    rintro ⟨g₀, hg₀, h_ae⟩
    have h_prod : ∀ᵐ q ∂(γ.prod γ), q.1 = g₀ q.2 := by
      rw [← (measurePreserving_fst (μ := γ.prod γ) (ν := γ)).map_eq]
      exact (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_eq_fun measurable_fst (hg₀.comp measurable_snd))).mpr h_ae
    have h_swap : ∀ᵐ q ∂(γ.prod γ), q.2 = g₀ q.1 := by
      rw [← Measure.prod_swap]
      exact (ae_map_iff measurable_swap.aemeasurable
        (measurableSet_eq_fun measurable_snd (hg₀.comp measurable_fst))).mpr h_prod
    obtain ⟨v₂, hv₂⟩ := (Measure.ae_ae_of_ae_prod h_swap).exists
    exact (pos_Ioc_of_volume_le_ac (volume_ac_gaussianReal one_ne_zero)
      (by linarith : g₀ v₂ + 1 < g₀ v₂ + 2)).ne' (measure_mono_null (t := {x | ¬ x = g₀ v₂})
        (fun x hx heq ↦ by linarith [hx.1]) (ae_iff.mp hv₂))
  exact ⟨hR_int, hU_indep, hg_mono, hClosed, hmin, hExcl,
    fun hND ↦ h_no_drop (hND Prod.fst Prod.fst measurable_fst measurable_fst
      (ae_of_all P fun _ ↦ rfl)), h_no_drop⟩

end Papers.arxiv_2610_14695
