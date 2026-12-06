module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.BanachOsborn
public import Papers.arxiv_2602_16191.GalerkinBounds
public import Papers.arxiv_2602_16191.GalerkinRegularity
public import Papers.arxiv_2602_16191.GreensRegularity
public import Papers.arxiv_2602_16191.PiecewisePolyProjections

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Galerkin and Modified Galerkin Eigenvalue Convergence Rates for Green's Kernels

Formalizes Section 4.1 (Proposition 4.1, Lemma 4.2, Lemma 4.3,
Theorem 4.4, Theorem 4.5) and the finite-rank dimension reduction
$\dim \mathcal{R}(\mathcal{K}_n^M) \le 2n(2r + 1)$ (line 955) of
`SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v3`):

* Riesz-subspace product-norm bounds for standard Galerkin (`galerkin_opNorm_bounds`) and
  Kulkarni's modified Galerkin (`modifiedGalerkin_opNorm_bounds`) operators.
* Convergence rates for simple eigenvalues, eigenvectors, and iterated eigenvectors in Galerkin
  (`galerkin_simple_eigenvalue_rates`) and modified Galerkin
  (`modifiedGalerkin_simple_eigenvalue_rates`) methods.
* Finite-rank range dimension bound `finrank_range_modifiedGalerkin_le`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Interval Polynomial Real

namespace Papers.arxiv_2602_16191

/-! ### 1. Complexification Bridges and Product-Norm Bounds
(Lemma 4.2, Lemma 4.3) -/

private noncomputable abbrev orthoProjUnit (n r : ℕ) (hn : 1 ≤ n) : UnitLInf →L[ℝ] UnitLInf :=
  orthoProjLInf n r hn

private lemma norm_complexification_le (z : TauCeti.Complexification UnitLInf) :
    ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := by
  conv_lhs => rw [← TauCeti.Complexification.re_add_I_smul_im z]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, Complex.norm_I, one_mul, TauCeti.Complexification.norm_ofReal,
      TauCeti.Complexification.norm_ofReal])

private lemma complexify_mul_eq (S T : UnitLInf →L[ℝ] UnitLInf) :
    S.complexify * T.complexify = (S * T).complexify :=
  (ContinuousLinearMap.complexify_comp S T).symm

private lemma complexify_one_eq :
    (1 : TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf) =
      (1 : UnitLInf →L[ℝ] UnitLInf).complexify :=
  ContinuousLinearMap.complexify_id.symm

private lemma norm_sub_orthoProj_mul_fredholmLInfOp_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C > 0, ∀ (n : ℕ) (hn : 1 ≤ n),
      ‖((1 : UnitLInf →L[ℝ] UnitLInf) - orthoProjUnit n r hn) * fredholmLInfOp hκ‖ ≤
        C * meshStep n := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_orthoProjLInf_error_const r 1 le_rfl (by omega)
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hbd10 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) (by omega)
  refine ⟨C₃ * C₁ + 1, by positivity, fun n hn ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (meshStep_nonneg n)) fun u ↦ ?_
  let f : C(unitIcc, ℝ) := fredholmLInfToCont hκ u
  let f_ext : ℝ → ℝ := fun s ↦ f (Set.projIcc 0 1 zero_le_one s)
  obtain ⟨hf_cd, hf_deriv⟩ := contDiffOn_and_iteratedDerivWithin_fredholmLInfToCont hκ u
  have hderiv_bd : ∀ s ∈ unitIcc, |iteratedDerivWithin 1 f_ext unitIcc s| ≤ C₁ * ‖u‖ := by
    intro s hs; rw [hf_deriv s hs, kernelDerivTerm_def]
    have h1 := norm_integral_mul_unitLInf_le hs.1 le_rfl hs.2 hC₁ u fun t ht ↦
      hbd10.1 (s, t) ⟨ht.1.le, ht.2, hs.2⟩
    have h2 := norm_integral_mul_unitLInf_le hs.2 hs.1 le_rfl hC₁ u fun t ht ↦
      hbd10.2 (s, t) ⟨hs.1, ht.1.le, ht.2⟩
    rw [sub_zero] at h1
    exact (abs_add_le _ _).trans (by linarith)
  have hsup : sSup ((fun s ↦ |iteratedDerivWithin 1 f_ext unitIcc s|) '' unitIcc) ≤ C₁ * ‖u‖ :=
    csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ hderiv_bd s hs
  have hmem : MemLp f_ext ⊤ (volume.restrict unitIcc) :=
    memLp_top_of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ ↦ ContinuousMap.norm_coe_le_norm f _)
  have hproj := hC₃ n hn f_ext hf_cd hmem
  rw [pow_one] at hproj
  have htoLp : (hmem.toLp f_ext : UnitLInf) = unitContToLInf f :=
    Lp.ext (hmem.coeFn_toLp.trans (unitContToLInf_ae_eq f).symm)
  have hproj' : ‖fredholmLInfOp hκ u - orthoProjUnit n r hn (fredholmLInfOp hκ u)‖ ≤
      C₃ * sSup ((fun s ↦ |iteratedDerivWithin 1 f_ext unitIcc s|) '' unitIcc) *
        meshStep n := by
    change ‖unitContToLInf f - orthoProjUnit n r hn (unitContToLInf f)‖ ≤ _
    rw [← htoLp]
    exact hproj
  refine hproj'.trans ?_
  calc C₃ * sSup ((fun s ↦ |iteratedDerivWithin 1 f_ext unitIcc s|) '' unitIcc) * meshStep n
      ≤ C₃ * (C₁ * ‖u‖) * meshStep n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hC₃_pos.le) (meshStep_nonneg n)
    _ ≤ (C₃ * C₁ + 1) * meshStep n * ‖u‖ := by
        have hnn : 0 ≤ meshStep n * ‖u‖ := mul_nonneg (meshStep_nonneg n) (norm_nonneg u)
        nlinarith

private noncomputable def projComplexOp (n r : ℕ) :
    TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
  if hn : 1 ≤ n then (orthoProjUnit n r hn).complexify else 0

private lemma projComplexOp_of_one_le {n : ℕ} (r : ℕ) (hn : 1 ≤ n) :
    projComplexOp n r = (orthoProjUnit n r hn).complexify := by
  simp only [projComplexOp, hn, ↓reduceDIte]

private lemma norm_projComplexOp_le (n r : ℕ) :
    ‖projComplexOp n r‖ ≤ 2 * (2 * (r : ℝ) + 1) ^ 2 := by
  dsimp only [projComplexOp]; split_ifs with hn
  · rw [ContinuousLinearMap.norm_complexify]; exact norm_orthoProjLInf_le n r hn
  · rw [norm_zero]; positivity

private lemma isIdempotentElem_projComplexOp (n r : ℕ) : IsIdempotentElem (projComplexOp n r) := by
  dsimp only [projComplexOp]; split_ifs with hn
  · change (orthoProjUnit n r hn).complexify * (orthoProjUnit n r hn).complexify = _
    rw [complexify_mul_eq]; congr 1; exact orthoProjLInf_idem n r hn
  · simp [IsIdempotentElem]

private lemma tendsto_sub_orthoProj_complexify_mul {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    let K := (fredholmLInfOp hκ).complexify
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0) := by
  intro K P_n
  obtain ⟨C, hC_pos, hC⟩ := norm_sub_orthoProj_mul_fredholmLInfOp_le hκ
  have hlim : Tendsto (fun n : ℕ ↦ C * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hPn : P_n n = (orthoProjUnit n r hn).complexify := projComplexOp_of_one_le r hn
  have heq : (1 - P_n n) * K =
      (((1 : UnitLInf →L[ℝ] UnitLInf) - orthoProjUnit n r hn) * fredholmLInfOp hκ).complexify := by
    rw [hPn, complexify_one_eq, ← ContinuousLinearMap.complexify_sub, complexify_mul_eq]
  rw [heq, ContinuousLinearMap.norm_complexify]
  exact hC n hn

private lemma apply_mem_range_rieszProjection_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {K : E →L[ℂ] E} {W : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    {y : E} (hy : y ∈ LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    K y ∈ LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := by
  obtain ⟨u, hu⟩ := hy
  refine ⟨K u, ?_⟩
  have hcomm := LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet
    (⟨u, Submodule.mem_top⟩ : (K.toLinearMap.toPMap ⊤).domain)
  change ((K.toLinearMap.toPMap ⊤).rieszProjection C) (K u) =
    K (((K.toLinearMap.toPMap ⊤).rieszProjection C) u) at hcomm
  change ((K.toLinearMap.toPMap ⊤).rieszProjection C) u = y at hu
  change ((K.toLinearMap.toPMap ⊤).rieszProjection C) (K u) = K y
  rw [hcomm, hu]

private lemma exists_rieszRange_single_step_bounds {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    ∃ C_step > 0, ∀ (n : ℕ) (_ : 1 ≤ n) (w : TauCeti.Complexification UnitLInf),
      w ∈ LinearMap.range E₀.toLinearMap →
        ‖(1 - P_n n) w‖ ≤ C_step * (meshStep n) ^ (if r = 0 then 1 else 2 * r + 1) * ‖w‖ ∧
        ‖K ((1 - P_n n) w)‖ ≤ C_step * (meshStep n) ^ (if r = 0 then 2 else 2 * r + 3) * ‖w‖ ∧
        (r = 0 → ‖(1 - P_n n) (K ((1 - P_n n) w))‖ ≤ C_step * (meshStep n) ^ 3 * ‖w‖) ∧
        (r = 0 → ‖K ((1 - P_n n) (K ((1 - P_n n) w)))‖ ≤ C_step * (meshStep n) ^ 4 * ‖w‖) := by
  intro K E₀ P_n
  obtain ⟨M_E, hME_pos, hreg⟩ := exists_contDiffOn_of_mem_range_rieszProjection hκ hμ₀ hC
  let β : ℕ := if r = 0 then 1 else 2 * r + 1
  have hβ1 : 1 ≤ β := by dsimp [β]; split_ifs <;> omega
  have hβ2 : β ≤ 2 * r + 1 := by dsimp [β]; split_ifs <;> omega
  obtain ⟨C₃_β, hC₃β_pos, hC₃β⟩ := exists_orthoProjLInf_error_const r β hβ1 hβ2
  obtain ⟨C₃_1, hC₃1_pos, hC₃1⟩ := exists_orthoProjLInf_error_const r 1 le_rfl (by omega)
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne hκ
  obtain ⟨C_d, hCd_pos, hCd⟩ := iteratedDerivWithin_one_fredholmLInfToCont_sub_orthoProj_le hκ
  have hC₅_ex : ∃ C₅ > 0, 1 ≤ r → ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ (2 * r + 1) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmContOp hκ x - fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x))‖ ≤
        C₅ * sSup ((fun s ↦ |iteratedDerivWithin (2 * r + 1)
          (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) *
          (meshStep n) ^ (2 * r + 3) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨1, zero_lt_one, fun hr ↦ by omega⟩
    · obtain ⟨C₅, hC₅_pos, hC₅⟩ := exists_fredholmContOp_sub_orthoProj_bound_of_one_le (by omega) hκ
      exact ⟨C₅, hC₅_pos, fun _ ↦ hC₅⟩
  obtain ⟨C₅, hC₅_pos, hC₅⟩ := hC₅_ex
  let C_base : ℝ := max C₃_β (max C₅ (max C₆ (max (C₃_1 * C_d) (C₆ * C_d))))
  have hC_base_pos : 0 < C_base := lt_of_lt_of_le hC₃β_pos (le_max_left _ _)
  refine ⟨2 * C_base * M_E + 1, by positivity, fun n hn w hw ↦ ?_⟩
  obtain ⟨φ_re, φ_im, hw_re, hw_im, hcd_re, hcd_im, hbd_re, hbd_im⟩ := hreg w hw
  let Q_n : UnitLInf →L[ℝ] UnitLInf := (1 : UnitLInf →L[ℝ] UnitLInf) - orthoProjUnit n r hn
  have h1Pn : 1 - P_n n = Q_n.complexify := by
    have hPn : P_n n = (orthoProjUnit n r hn).complexify := projComplexOp_of_one_le r hn
    dsimp only [Q_n]; rw [hPn, complexify_one_eq, ← ContinuousLinearMap.complexify_sub]
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have hz_eq (φ : C(unitIcc, ℝ)) :
      ‖fredholmLInfToCont hκ (Q_n (unitContToLInf φ))‖ =
        ‖fredholmContOp hκ φ -
          fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf φ))‖ := by
    dsimp only [Q_n]
    rw [sub_apply, one_apply_eq_self, map_sub, fredholmLInfToCont_unitContToLInf]; rfl
  have hcomp (φ : C(unitIcc, ℝ))
      (hcd : ContDiffOn ℝ (2 * r + 2) (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) unitIcc)
      (hbd : ∀ j ≤ 2 * r + 2, ∀ t ∈ unitIcc,
        |iteratedDerivWithin j (fun u ↦ φ (Set.projIcc 0 1 zero_le_one u)) unitIcc t| ≤
          M_E * ‖w‖) :
      ‖Q_n (unitContToLInf φ)‖ ≤ C_base * M_E * ‖w‖ * (meshStep n) ^ β ∧
      ‖unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ)))‖ ≤
        C_base * M_E * ‖w‖ * (meshStep n) ^ (if r = 0 then 2 else 2 * r + 3) ∧
      (r = 0 → ‖Q_n (unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ))))‖ ≤
        C_base * M_E * ‖w‖ * (meshStep n) ^ 3) ∧
      (r = 0 → ‖fredholmLInfOp hκ
          (Q_n (unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ)))))‖ ≤
        C_base * M_E * ‖w‖ * (meshStep n) ^ 4) := by
    have hsup (k : ℕ) (hk : k ≤ 2 * r + 2) :
        sSup ((fun s ↦ |iteratedDerivWithin k
          (fun u ↦ φ (Set.projIcc 0 1 zero_le_one u)) unitIcc s|) '' unitIcc) ≤ M_E * ‖w‖ :=
      csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun _ ⟨t, ht, hEq⟩ ↦
        hEq ▸ hbd k hk t ht
    have hmem : MemLp (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) ⊤ (volume.restrict unitIcc) :=
      memLp_top_of_bound (φ.continuous.comp continuous_projIcc).aestronglyMeasurable ‖φ‖
        (ae_of_all _ fun _ ↦ ContinuousMap.norm_coe_le_norm φ _)
    have htoLp : hmem.toLp (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) = unitContToLInf φ :=
      Lp.ext (hmem.coeFn_toLp.trans (unitContToLInf_ae_eq φ).symm)
    have hcd1 : ContDiffOn ℝ 1 (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) unitIcc :=
      hcd.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * r + 2))
    let z : C(unitIcc, ℝ) := fredholmLInfToCont hκ (Q_n (unitContToLInf φ))
    obtain ⟨hz_cd, hz_bd⟩ := hCd n hn φ hcd1
    have hz_sup : sSup ((fun s ↦ |iteratedDerivWithin 1
        (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) ≤
        C_d * (M_E * ‖w‖) * (meshStep n) ^ 2 :=
      csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun _ ⟨s, hs, hEq⟩ ↦
        hEq ▸ (hz_bd s hs).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsup 1 (by omega)) hCd_pos.le) (pow_nonneg hh 2))
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have hp := hC₃β n hn _ (hcd.of_le (by exact_mod_cast (by omega : β ≤ 2 * r + 2))) hmem
      rw [htoLp] at hp; rw [mul_assoc C_base M_E ‖w‖]
      exact hp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (hsup β (by omega))
          (sSup_iteratedDerivWithin_nonneg
            (hcd.of_le (by exact_mod_cast (by omega : β ≤ 2 * r + 2)))) hC_base_pos.le)
        (pow_nonneg hh β))
    · rw [norm_unitContToLInf, hz_eq]
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, mul_assoc C_base M_E ‖w‖]
        have hC6_le : C₆ ≤ C_base :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact (hC₆ n hn φ hcd1).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul hC6_le (hsup 1 (by omega))
            (sSup_iteratedDerivWithin_nonneg hcd1) hC_base_pos.le) (pow_nonneg hh 2))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0, mul_assoc C_base M_E ‖w‖]
        have hcd2r : ContDiffOn ℝ (2 * r + 1)
            (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) unitIcc :=
          hcd.of_le (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 2))
        have hC5_le : C₅ ≤ C_base := (le_max_left _ _).trans (le_max_right _ _)
        exact (hC₅ (by omega) n hn φ hcd2r).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul hC5_le (hsup (2 * r + 1) (by omega))
            (sSup_iteratedDerivWithin_nonneg hcd2r) hC_base_pos.le) (pow_nonneg hh (2 * r + 3)))
    · have hmemz : MemLp (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)) ⊤ (volume.restrict unitIcc) :=
        memLp_top_of_bound (z.continuous.comp continuous_projIcc).aestronglyMeasurable ‖z‖
          (ae_of_all _ fun _ ↦ ContinuousMap.norm_coe_le_norm z _)
      have hp := hC₃1 n hn _ hz_cd hmemz
      change ‖hmemz.toLp (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)) -
        orthoProjLInf n r hn (hmemz.toLp (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)))‖ ≤ _ at hp
      let htoLpz : hmemz.toLp (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)) =
          (unitContToLInf z : Lp ℝ ⊤ (volume.restrict unitIcc)) :=
        Lp.ext (hmemz.coeFn_toLp.trans (unitContToLInf_ae_eq z).symm)
      rw [htoLpz, pow_one] at hp
      have hC31Cd : C₃_1 * C_d ≤ C_base :=
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      refine hp.trans (by
        have h0 : 0 ≤ (meshStep n) ^ 2 := by positivity
        calc C₃_1 * sSup ((fun s ↦ |iteratedDerivWithin 1
                (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) * meshStep n
            ≤ C₃_1 * (C_d * (M_E * ‖w‖) * (meshStep n) ^ 2) * meshStep n := by gcongr
          _ = (C₃_1 * C_d) * M_E * ‖w‖ * (meshStep n) ^ 3 := by rw [pow_succ]; ring
          _ ≤ C_base * M_E * ‖w‖ * (meshStep n) ^ 3 := by gcongr)
    · have hp : ‖fredholmLInfOp hκ (Q_n (unitContToLInf z))‖ =
          ‖fredholmContOp hκ z -
            fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf z))‖ := by
        rw [fredholmLInfOp_apply, norm_unitContToLInf, hz_eq z]
      have hC6Cd : C₆ * C_d ≤ C_base :=
        (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      rw [hp]
      exact (hC₆ n hn z hz_cd).trans (by
        calc C₆ * sSup ((fun s ↦ |iteratedDerivWithin 1
                (fun t ↦ z (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) *
                (meshStep n) ^ 2
            ≤ C₆ * (C_d * (M_E * ‖w‖) * (meshStep n) ^ 2) * (meshStep n) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sup hC₆_pos.le)
                (pow_nonneg hh 2)
          _ = (C₆ * C_d) * M_E * ‖w‖ * (meshStep n) ^ 4 := by
              rw [show (meshStep n) ^ 4 = (meshStep n) ^ 2 * (meshStep n) ^ 2 by ring]; ring
          _ ≤ C_base * M_E * ‖w‖ * (meshStep n) ^ 4 := by gcongr)
  obtain ⟨hre1, hre2, hre3, hre4⟩ := hcomp φ_re hcd_re hbd_re
  obtain ⟨him1, him2, him3, him4⟩ := hcomp φ_im hcd_im hbd_im
  have hQn_re : ((1 - P_n n) w).re = Q_n (unitContToLInf φ_re) := by
    rw [h1Pn, ContinuousLinearMap.complexify_apply_re, hw_re]
  have hQn_im : ((1 - P_n n) w).im = Q_n (unitContToLInf φ_im) := by
    rw [h1Pn, ContinuousLinearMap.complexify_apply_im, hw_im]
  have hKQn_re : (K ((1 - P_n n) w)).re =
      unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ_re))) := by
    dsimp only [K]; rw [ContinuousLinearMap.complexify_apply_re, hQn_re]; rfl
  have hKQn_im : (K ((1 - P_n n) w)).im =
      unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ_im))) := by
    dsimp only [K]; rw [ContinuousLinearMap.complexify_apply_im, hQn_im]; rfl
  refine ⟨?_, ?_, fun hr0 ↦ ?_, fun hr0 ↦ ?_⟩
  · refine (norm_complexification_le _).trans ?_
    rw [hQn_re, hQn_im]; exact (add_le_add hre1 him1).trans (by
      have hnn : 0 ≤ (meshStep n) ^ β * ‖w‖ := by positivity
      nlinarith)
  · refine (norm_complexification_le _).trans ?_
    rw [hKQn_re, hKQn_im]; exact (add_le_add hre2 him2).trans (by
      have hnn : 0 ≤ (meshStep n) ^ (if r = 0 then 2 else 2 * r + 3) * ‖w‖ := by positivity
      nlinarith)
  · refine (norm_complexification_le _).trans ?_
    rw [h1Pn, ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
      ← h1Pn, hKQn_re, hKQn_im]
    exact (add_le_add (hre3 hr0) (him3 hr0)).trans (by
      have hnn : 0 ≤ (meshStep n) ^ 3 * ‖w‖ := by positivity
      nlinarith)
  · refine (norm_complexification_le _).trans ?_
    have h4_re : (K ((1 - P_n n) (K ((1 - P_n n) w)))).re = fredholmLInfOp hκ
        (Q_n (unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ_re))))) := by
      have h1 : ((1 - P_n n) (K ((1 - P_n n) w))).re =
          Q_n (unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ_re)))) := by
        rw [h1Pn, ContinuousLinearMap.complexify_apply_re, ← h1Pn, hKQn_re]
      dsimp only [K]; rw [ContinuousLinearMap.complexify_apply_re, h1]
    have h4_im : (K ((1 - P_n n) (K ((1 - P_n n) w)))).im = fredholmLInfOp hκ
        (Q_n (unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ_im))))) := by
      have h1 : ((1 - P_n n) (K ((1 - P_n n) w))).im =
          Q_n (unitContToLInf (fredholmLInfToCont hκ (Q_n (unitContToLInf φ_im)))) := by
        rw [h1Pn, ContinuousLinearMap.complexify_apply_im, ← h1Pn, hKQn_im]
      dsimp only [K]; rw [ContinuousLinearMap.complexify_apply_im, h1]
    rw [h4_re, h4_im]; exact (add_le_add (hre4 hr0) (him4 hr0)).trans (by
      have hnn : 0 ≤ (meshStep n) ^ 4 * ‖w‖ := by positivity
      nlinarith)

/-- **Lemma 4.2 (Standard Galerkin product-norm bounds):** On the Riesz spectral
subspace $\mathcal{R}(E_0)$ associated with a nonzero isolated eigenvalue $\mu_0$ of
$\mathcal{K}_{\mathbb{C}}$,
$\|(\mathcal{K} - P_n \mathcal{K})\mathcal{K}|_{\mathcal{R}(E_0)}\| = O(h^{2r+1})$ (or $O(h)$ for
$r = 0$) and $\|\mathcal{K}(\mathcal{K} - P_n \mathcal{K})\mathcal{K}|_{\mathcal{R}(E_0)}\| =
O(h^{2r+3})$ (or $O(h^2)$ for $r = 0$). -/
theorem galerkin_opNorm_bounds {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂)
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    (∃ C₁ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ (if r = 0 then 1 else 2 * r + 1)) ∧
    (∃ C₂ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ (if r = 0 then 2 else 2 * r + 3)) := by
  intro K E₀ P_n
  obtain ⟨C_step, hC_step_pos, hstep⟩ := exists_rieszRange_single_step_bounds hκ hμ₀ hC
  have hw₂ (y : LinearMap.range E₀.toLinearMap) :
      K (K (y : TauCeti.Complexification UnitLInf)) ∈ LinearMap.range E₀.toLinearMap :=
    apply_mem_range_rieszProjection_of_mem hC (apply_mem_range_rieszProjection_of_mem hC y.2)
  have hw₂_norm (y : LinearMap.range E₀.toLinearMap) :
      ‖K (K (y : TauCeti.Complexification UnitLInf))‖ ≤ ‖K‖ ^ 2 * ‖y‖ :=
    ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg K))).trans_eq
      (by rw [sq, mul_assoc]; rfl)
  refine ⟨⟨C_step * ‖K‖ ^ 2 + 1, by positivity, fun n hn ↦ ?_⟩,
    ⟨C_step * ‖K‖ ^ 2 + 1, by positivity, fun n hn ↦ ?_⟩⟩
  · have hh := meshStep_nonneg n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [show (((K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y =
        (1 - P_n n) (K (K (y : TauCeti.Complexification UnitLInf))) by
      simp [mul_apply_eq_comp, sub_apply] ]
    refine ((hstep n hn _ (hw₂ y)).1.trans ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (norm_nonneg y))
    exact (mul_le_mul_of_nonneg_left (hw₂_norm y) (by positivity)).trans_eq (by ring)
  · have hh := meshStep_nonneg n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [show ((K * (K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y =
        K ((1 - P_n n) (K (K (y : TauCeti.Complexification UnitLInf)))) by
      simp [mul_apply_eq_comp, sub_apply] ]
    refine ((hstep n hn _ (hw₂ y)).2.1.trans ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (norm_nonneg y))
    exact (mul_le_mul_of_nonneg_left (hw₂_norm y) (by positivity)).trans_eq (by ring)

/-- **Lemma 4.3 (Modified Galerkin product-norm bounds):** For Kulkarni's modified
Galerkin operator $\mathcal{K}_n^M = P_n \mathcal{K} + \mathcal{K} P_n - P_n \mathcal{K} P_n$,
$\|(\mathcal{K} - \mathcal{K}_n^M)\mathcal{K}|_{\mathcal{R}(E_0)}\| = O(h^{2r+3})$ (or $O(h^3)$
for $r = 0$) and $\|\mathcal{K}(\mathcal{K} - \mathcal{K}_n^M)\mathcal{K}|_{\mathcal{R}(E_0)}\|
= O(h^{2r+5})$ (or $O(h^4)$ for $r = 0$). -/
theorem modifiedGalerkin_opNorm_bounds {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂)
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    let K_nM : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ modifiedOp (P_n n) K
    (∃ C₁ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ (if r = 0 then 3 else 2 * r + 3)) ∧
    (∃ C₂ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ (if r = 0 then 4 else 2 * r + 5)) := by
  intro K E₀ P_n K_nM
  obtain ⟨C_step, hC_step_pos, hstep⟩ := exists_rieszRange_single_step_bounds hκ hμ₀ hC
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_fredholmLInfOp_sub_orthoProj_bound hκ
  let C_P : ℝ := 2 * (2 * (r : ℝ) + 1) ^ 2
  have hC_P : 0 ≤ C_P := by positivity
  let C₁ : ℝ := (1 + C_P) * C_step * ‖K‖ + 1
  let C₂ : ℝ := (C₆ + 1) * C_step * ‖K‖ + 1
  have hw₁ (y : LinearMap.range E₀.toLinearMap) :
      K (y : TauCeti.Complexification UnitLInf) ∈ LinearMap.range E₀.toLinearMap :=
    apply_mem_range_rieszProjection_of_mem hC y.2
  have hw₁_norm (y : LinearMap.range E₀.toLinearMap) :
      ‖K (y : TauCeti.Complexification UnitLInf)‖ ≤ ‖K‖ * ‖y‖ := K.le_opNorm _
  refine ⟨⟨C₁, by positivity, fun n hn ↦ ?_⟩, ⟨C₂, by positivity, fun n hn ↦ ?_⟩⟩
  · have hh := meshStep_nonneg n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [show (((K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y =
        (1 - P_n n) (K ((1 - P_n n) (K (y : TauCeti.Complexification UnitLInf)))) by
      dsimp only [K_nM]; rw [sub_modifiedOp_eq]; simp [mul_apply_eq_comp] ]
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp only [hr0, ↓reduceIte]
      refine ((hstep n hn _ (hw₁ y)).2.2.1 hr0).trans ?_
      have hnn : 0 ≤ (meshStep n) ^ 3 * ‖y‖ := by positivity
      have hle : C_step * ‖K‖ ≤ C₁ := by
        dsimp only [C₁]; nlinarith [mul_nonneg hC_P (mul_nonneg hC_step_pos.le (norm_nonneg K))]
      calc C_step * (meshStep n) ^ 3 * ‖K (y : TauCeti.Complexification UnitLInf)‖
          ≤ (C_step * ‖K‖) * ((meshStep n) ^ 3 * ‖y‖) :=
            (mul_le_mul_of_nonneg_left (hw₁_norm y) (by positivity)).trans_eq (by ring)
        _ ≤ C₁ * (meshStep n) ^ 3 * ‖y‖ :=
            (mul_le_mul_of_nonneg_right hle hnn).trans_eq (by ring)
    · simp only [hr0, ↓reduceIte]
      have h1Pn_norm : ‖1 - P_n n‖ ≤ 1 + C_P :=
        (norm_sub_le _ _).trans (add_le_add norm_id_le (norm_projComplexOp_le n r))
      have hmid := (hstep n hn _ (hw₁ y)).2.1; simp only [hr0, ↓reduceIte] at hmid
      refine ((1 - P_n n).le_opNorm _).trans ?_
      have hnn : 0 ≤ (meshStep n) ^ (2 * r + 3) * ‖y‖ := by positivity
      calc ‖1 - P_n n‖ * ‖K ((1 - P_n n) (K (y : TauCeti.Complexification UnitLInf)))‖
          ≤ (1 + C_P) * (C_step * (meshStep n) ^ (2 * r + 3) * (‖K‖ * ‖y‖)) :=
            mul_le_mul h1Pn_norm
              (hmid.trans (mul_le_mul_of_nonneg_left (hw₁_norm y) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = ((1 + C_P) * C_step * ‖K‖) * ((meshStep n) ^ (2 * r + 3) * ‖y‖) := by ring
        _ ≤ C₁ * (meshStep n) ^ (2 * r + 3) * ‖y‖ :=
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnn).trans_eq (by ring)
  · have hh := meshStep_nonneg n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [show ((K * (K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y =
        (K * (1 - P_n n)) (K ((1 - P_n n) (K (y : TauCeti.Complexification UnitLInf)))) by
      dsimp only [K_nM]; rw [sub_modifiedOp_eq]; simp [mul_apply_eq_comp] ]
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp only [hr0, ↓reduceIte]
      refine ((hstep n hn _ (hw₁ y)).2.2.2 hr0).trans ?_
      have hnn : 0 ≤ (meshStep n) ^ 4 * ‖y‖ := by positivity
      have hle : C_step * ‖K‖ ≤ C₂ := by
        dsimp only [C₂]
        nlinarith [mul_nonneg hC₆_pos.le (mul_nonneg hC_step_pos.le (norm_nonneg K))]
      calc C_step * (meshStep n) ^ 4 * ‖K (y : TauCeti.Complexification UnitLInf)‖
          ≤ (C_step * ‖K‖) * ((meshStep n) ^ 4 * ‖y‖) :=
            (mul_le_mul_of_nonneg_left (hw₁_norm y) (by positivity)).trans_eq (by ring)
        _ ≤ C₂ * (meshStep n) ^ 4 * ‖y‖ :=
            (mul_le_mul_of_nonneg_right hle hnn).trans_eq (by ring)
    · simp only [hr0, ↓reduceIte]
      have hK1Pn_norm : ‖K * (1 - P_n n)‖ ≤ C₆ * (meshStep n) ^ 2 := by
        have hPn : P_n n = (orthoProjUnit n r hn).complexify := projComplexOp_of_one_le r hn
        have heq : K * (1 - P_n n) =
            (fredholmLInfOp hκ *
              ((1 : UnitLInf →L[ℝ] UnitLInf) - orthoProjUnit n r hn)).complexify := by
          rw [hPn, complexify_one_eq, ← ContinuousLinearMap.complexify_sub, complexify_mul_eq]
        rw [heq, ContinuousLinearMap.norm_complexify]
        have hb := hC₆ n hn; simp only [hr0, ↓reduceIte] at hb; exact hb
      have hmid := (hstep n hn _ (hw₁ y)).2.1; simp only [hr0, ↓reduceIte] at hmid
      refine ((K * (1 - P_n n)).le_opNorm _).trans ?_
      have hnn : 0 ≤ (meshStep n) ^ (2 * r + 5) * ‖y‖ := by positivity
      have hle : C₆ * C_step * ‖K‖ ≤ C₂ := by
        dsimp only [C₂]; nlinarith [mul_nonneg hC_step_pos.le (norm_nonneg K)]
      have hpow5 : (meshStep n) ^ 2 * (meshStep n) ^ (2 * r + 3) = (meshStep n) ^ (2 * r + 5) := by
        rw [← pow_add, show 2 + (2 * r + 3) = 2 * r + 5 by omega]
      calc ‖K * (1 - P_n n)‖ * ‖K ((1 - P_n n) (K (y : TauCeti.Complexification UnitLInf)))‖
          ≤ (C₆ * (meshStep n) ^ 2) * (C_step * (meshStep n) ^ (2 * r + 3) * (‖K‖ * ‖y‖)) :=
            mul_le_mul hK1Pn_norm
              (hmid.trans (mul_le_mul_of_nonneg_left (hw₁_norm y) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = (C₆ * C_step * ‖K‖) * (((meshStep n) ^ 2 * (meshStep n) ^ (2 * r + 3)) * ‖y‖) := by ring
        _ ≤ C₂ * (meshStep n) ^ (2 * r + 5) * ‖y‖ := by
            rw [hpow5]
            exact (mul_le_mul_of_nonneg_right hle hnn).trans_eq (by ring)

/-! ### 3. Simple Eigenvalue and Eigenvector Convergence Rates
(Theorem 4.4, Theorem 4.5) -/

private lemma eigenMean_eq_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {W : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (hm : Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1)
    {μ : ℂ} (hμA : μ ∈ spectrum ℂ A) (hμw : TauCeti.Contour.Cycle.windingNumber μ C = 1) :
    eigenMean hCA = μ := by
  let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have : FiniteDimensional ℂ M := Module.finite_of_finrank_pos (hm ▸ zero_lt_one)
  let B : M →L[ℂ] M := LinearPMap.spectralPartOnRange hCA
  have hcard : B.toLinearMap.charpoly.roots.card = 1 := by
    rw [← (IsAlgClosed.splits B.toLinearMap.charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, hm]
  obtain ⟨lam, hlam⟩ := Multiset.card_eq_one.mp hcard
  have hμW : μ ∈ W := by_contra fun hnot ↦ one_ne_zero (hμw.symm.trans
    (hCA.windingNumber_eq_zero μ (by rw [spectrum_toPMap_top]; exact ⟨hμA, hnot⟩)))
  have hμ_root : μ ∈ B.toLinearMap.charpoly.roots := by
    rw [Polynomial.mem_roots B.toLinearMap.charpoly_monic.ne_zero,
      ← Module.End.mem_spectrum_iff_isRoot_charpoly, ← spectrum_eq,
      LinearPMap.spectrum_spectralPartOnRange hCA]; exact hμW
  have hμ_eq : μ = lam := by rwa [hlam, Multiset.mem_singleton] at hμ_root
  rw [eigenMean_eq_sum_roots_charpoly hCA, hlam, Multiset.sum_singleton, hm, hμ_eq]; simp

private lemma simple_eigenvalue_rates_of_gap_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {K : E →L[ℂ] E} {T_n : ℕ → E →L[ℂ] E} {μ₀ : ℂ} {C : TauCeti.Contour.Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (h0w : TauCeti.Contour.Cycle.windingNumber 0 C = 0)
    (hsimple : Module.finrank ℂ (LinearMap.range
      ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1)
    (hK_comp : IsCompactOperator K)
    (hC0 : ∃ C₀, ∀ n, ‖T_n n‖ ≤ C₀)
    (hTn_comp : ∀ n, IsCompactOperator (T_n n))
    (hmov : Tendsto (fun n ↦ ‖(T_n n - K) * T_n n‖) atTop (𝓝 0))
    (hfix : Tendsto (fun n ↦ ‖(T_n n - K) * K‖) atTop (𝓝 0))
    {p_ev p_it : ℕ}
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hlem1 : ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - T_n n) * K).comp
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ p_ev)
    (hlem2 : ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - T_n n) * K).comp
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ p_it)
    (hgap : ∃ C_18 > 0, ∀ᶠ n in atTop,
      (∀ φ_n ∈ LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖φ_n - ((K.toLinearMap.toPMap ⊤).rieszProjection C) φ_n‖ ≤
          ‖(1 : E →L[ℂ] E) - (K.toLinearMap.toPMap ⊤).rieszProjection C‖ *
            subspaceGap
              (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
              (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) *
            ‖φ_n‖) ∧
      subspaceGap
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
        (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_18 * ‖((K - T_n n) * K).comp
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖)
    (hit : ∃ C_19 > 0, ∀ᶠ n in atTop,
      (∀ φ_n ∈ LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖K φ_n - ((K.toLinearMap.toPMap ⊤).rieszProjection C) (K φ_n)‖ ≤
          ‖(1 : E →L[ℂ] E) - (K.toLinearMap.toPMap ⊤).rieszProjection C‖ *
            directedGap
              (Submodule.map K.toLinearMap
                (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap))
              (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) *
            ‖K φ_n‖) ∧
      directedGap
        (Submodule.map K.toLinearMap
          (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap))
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_19 * ‖(K * (K - T_n n) * K).comp
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖)
    (heig : ∃ C_20 > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hn_cyc : ((T_n n).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hn_cyc‖ ≤
          C_20 * ‖(K * (K - T_n n) * K).comp
            (LinearMap.range
              ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((T_n n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ (C_ev C_it C_eig : ℝ), 0 < C_ev ∧ 0 < C_it ∧ 0 < C_eig ∧
      ∀ᶠ n in atTop,
        (∃! lam_n : ℂ, lam_n ∈ spectrum ℂ (T_n n) ∧
          lam_n ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber lam_n C = 1 ∧
          ‖μ₀ - lam_n‖ ≤ C_eig * (meshStep n) ^ p_it) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖φ_n - E₀ φ_n‖ ≤ C_ev * ‖φ_n‖ * (meshStep n) ^ p_ev) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖K φ_n - E₀ (K φ_n)‖ ≤ C_it * ‖K φ_n‖ * (meshStep n) ^ p_it) := by
  intro E₀ E_n
  obtain ⟨C_18, hC18_pos, hgap_ev⟩ := hgap; obtain ⟨C_19, hC19_pos, hit_ev⟩ := hit
  obtain ⟨C_20, hC20_pos, heig_ev⟩ := heig
  let C_ev : ℝ := (‖(1 : E →L[ℂ] E) - E₀‖ + 1) * C_18 * C₁
  let C_it : ℝ := (‖(1 : E →L[ℂ] E) - E₀‖ + 1) * C_19 * C₂; let C_eig : ℝ := C_20 * C₂
  refine ⟨C_ev, C_it, C_eig, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_isSpectralCycle_of_prod_tendsto hC0 hmov hfix hC h0tr h0w,
    eventually_finrank_range_rieszProjection_eq_of_prod_tendsto hK_comp hC0
      hTn_comp hmov hfix hC h0tr h0w,
    hgap_ev, hit_ev, heig_ev] with n hn hn_cyc hn_rank ⟨hgap_pt, hgap_bd⟩ ⟨hit_pt, hit_bd⟩ heig_bd
  obtain ⟨lam₀, ⟨hlam₀_spec, hlam₀_tr, hlam₀_w, hlam₀_mean⟩, hlam₀_uniq⟩ :=
    existsUnique_eigenvalue_of_finrank_eq_one hn_cyc (hn_rank.trans hsimple)
  refine ⟨⟨lam₀, ⟨hlam₀_spec, hlam₀_tr, hlam₀_w, ?_⟩,
      fun μ ⟨hμ_spec, hμ_tr, hμ_w, _⟩ ↦ hlam₀_uniq μ ⟨hμ_spec, hμ_tr, hμ_w,
        eigenMean_eq_of_finrank_eq_one hn_cyc (hn_rank.trans hsimple) hμ_spec hμ_w⟩⟩,
    fun φ_n hφ_n ↦ ?_, fun φ_n hφ_n ↦ ?_⟩
  · rw [← hlam₀_mean]
    exact (heig_bd hn_cyc).trans ((mul_le_mul_of_nonneg_left (hlem2 n hn) hC20_pos.le).trans_eq
      (by dsimp only [C_eig]; ring))
  · have h2 :
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
          C_18 * C₁ * (meshStep n) ^ p_ev :=
      hgap_bd.trans ((mul_le_mul_of_nonneg_left (hlem1 n hn) hC18_pos.le).trans_eq (by ring))
    have h3 : ‖(1 : E →L[ℂ] E) - E₀‖ *
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
        C_ev * (meshStep n) ^ p_ev :=
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 (subspaceGap_nonneg _ _)
        (by positivity)).trans_eq (by dsimp only [C_ev]; ring)
    exact (hgap_pt φ_n hφ_n).trans
      ((mul_le_mul_of_nonneg_right h3 (norm_nonneg φ_n)).trans_eq (by ring))
  · have h2 :
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
          (LinearMap.range E₀.toLinearMap) ≤ C_19 * C₂ * (meshStep n) ^ p_it :=
      hit_bd.trans ((mul_le_mul_of_nonneg_left (hlem2 n hn) hC19_pos.le).trans_eq (by ring))
    have h3 : ‖(1 : E →L[ℂ] E) - E₀‖ *
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
          (LinearMap.range E₀.toLinearMap) ≤ C_it * (meshStep n) ^ p_it :=
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 (directedGap_nonneg _ _)
        (by positivity)).trans_eq (by dsimp only [C_it]; ring)
    exact (hit_pt φ_n hφ_n).trans
      ((mul_le_mul_of_nonneg_right h3 (norm_nonneg (K φ_n))).trans_eq (by ring))

private lemma projComplex_common_hypotheses {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    let K := (fredholmLInfOp hκ).complexify
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    let C_P : ℝ := 2 * (2 * (r : ℝ) + 1) ^ 2
    (∀ n, ‖P_n n‖ ≤ C_P) ∧ (∀ n, IsIdempotentElem (P_n n)) ∧
      Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0) :=
  ⟨fun n ↦ norm_projComplexOp_le n r, fun n ↦ isIdempotentElem_projComplexOp n r,
    tendsto_sub_orthoProj_complexify_mul hκ⟩

/-- **Theorem 4.4 (Standard Galerkin simple eigenvalue and eigenvector rates):** For a
simple nonzero eigenvalue $\mu_0$ of $\mathcal{K}_{\mathbb{C}}$ isolated by a spectral cycle $C$
excluding $0$, for all sufficiently large $n$:
1. $P_n \mathcal{K}$ has a unique simple eigenvalue $\lambda_n^G$ inside $C$ with
   $|\mu_0 - \lambda_n^G| = O(h^{2r+3})$ (or $O(h^2)$ for $r = 0$);
2. Galerkin eigenvectors $\varphi_n \in \mathcal{R}(E_n)$ satisfy
   $\|\varphi_n - E_0 \varphi_n\| \le C_{\mathrm{ev}} \|\varphi_n\| h^{2r+1}$ (or $O(h)$ for
   $r = 0$);
3. Iterated Galerkin vectors $\mathcal{K}\varphi_n$ satisfy
   $\|\mathcal{K}\varphi_n - E_0(\mathcal{K}\varphi_n)\| \le C_{\mathrm{it}}
   \|\mathcal{K}\varphi_n\| h^{2r+3}$ (or $O(h^2)$ for $r = 0$). -/
theorem galerkin_simple_eigenvalue_rates {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (h0w : TauCeti.Contour.Cycle.windingNumber 0 C = 0)
    (hsimple : Module.finrank ℂ (LinearMap.range
      (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    let E_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ ((P_n n * K).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ (C_ev C_it C_eig : ℝ), 0 < C_ev ∧ 0 < C_it ∧ 0 < C_eig ∧
      ∀ᶠ n in atTop,
        (∃! lam_n : ℂ, lam_n ∈ spectrum ℂ (P_n n * K) ∧
          lam_n ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber lam_n C = 1 ∧
          ‖μ₀ - lam_n‖ ≤ C_eig * (meshStep n) ^ (if r = 0 then 2 else 2 * r + 3)) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖φ_n - E₀ φ_n‖ ≤
            C_ev * ‖φ_n‖ * (meshStep n) ^ (if r = 0 then 1 else 2 * r + 1)) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖K φ_n - E₀ (K φ_n)‖ ≤
            C_it * ‖K φ_n‖ * (meshStep n) ^ (if r = 0 then 2 else 2 * r + 3)) := by
  intro K E₀ P_n E_n
  have hK_comp : IsCompactOperator K := (isCompactOperator_fredholmLInfOp hκ).complexify
  obtain ⟨hP_le, -, h_approx⟩ := projComplex_common_hypotheses hκ
  let C_P : ℝ := 2 * (2 * (r : ℝ) + 1) ^ 2
  have hC0 : ∃ C₀, ∀ n, ‖P_n n * K‖ ≤ C₀ := ⟨C_P * ‖K‖, fun n ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hP_le n) (norm_nonneg K))⟩
  have hmov : Tendsto (fun n ↦ ‖(P_n n * K - K) * (P_n n * K)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const (C_P * ‖K‖))
    rw [show (P_n n * K - K) * (P_n n * K) = -(((1 - P_n n) * K) * (P_n n * K)) by noncomm_ring,
      norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hP_le n) (norm_nonneg K)))
      (norm_nonneg _))
  have hfix : Tendsto (fun n ↦ ‖(P_n n * K - K) * K‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h_approx.mul_const ‖K‖)
    rw [show (P_n n * K - K) * K = -(((1 - P_n n) * K) * K) by noncomm_ring, norm_neg]
    exact norm_mul_le _ _
  obtain ⟨⟨C₁, hC₁_pos, hlem1⟩, ⟨C₂, hC₂_pos, hlem2⟩⟩ := galerkin_opNorm_bounds hκ hμ₀ hC
  exact simple_eigenvalue_rates_of_gap_bounds hC h0tr h0w hsimple hK_comp hC0
    (fun n ↦ hK_comp.mul_left (P_n n)) hmov hfix hC₁_pos hC₂_pos hlem1 hlem2
    (proj_eigenvector_sub_rieszProjection_le hK_comp ⟨C_P, hP_le⟩ h_approx hμ₀ hC h0tr h0w)
    (iterated_proj_eigenvector_sub_rieszProjection_le hK_comp ⟨C_P, hP_le⟩ h_approx hμ₀ hC h0tr h0w)
    (proj_eigenMean_sub_le hK_comp ⟨C_P, hP_le⟩ h_approx hμ₀ hC h0tr h0w)

private lemma modifiedProj_common_hypotheses {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    let K := (fredholmLInfOp hκ).complexify
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    let K_nM : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ modifiedOp (P_n n) K
    (∀ n, IsIdempotentElem (P_n n)) ∧
    (∃ C_P', ∀ n, ‖P_n n‖ ≤ C_P') ∧
    Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0) ∧
    (∃ C₀, ∀ n, ‖K_nM n‖ ≤ C₀) ∧
    (∀ n, IsCompactOperator (K_nM n)) ∧
    Tendsto (fun n ↦ ‖(K_nM n - K) * K_nM n‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖(K_nM n - K) * K‖) atTop (𝓝 0) := by
  intro K P_n K_nM
  have hK_comp : IsCompactOperator K := (isCompactOperator_fredholmLInfOp hκ).complexify
  let C_P : ℝ := 2 * (2 * (r : ℝ) + 1) ^ 2; have hC_P : 0 ≤ C_P := by positivity
  have hP_le : ∀ n, ‖P_n n‖ ≤ C_P := fun n ↦ norm_projComplexOp_le n r
  have h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0) :=
    tendsto_sub_orthoProj_complexify_mul hκ
  have h1P : ∀ n, ‖(1 : TauCeti.Complexification UnitLInf →L[ℂ] _) - P_n n‖ ≤ 1 + C_P := fun n ↦
    (norm_sub_le _ _).trans (add_le_add norm_id_le (hP_le n))
  let C₀ : ℝ := (2 * C_P + C_P ^ 2) * ‖K‖
  have hC0 : ∀ n, ‖K_nM n‖ ≤ C₀ := fun n ↦ by
    have h1 := (norm_mul_le (P_n n) K).trans (mul_le_mul_of_nonneg_right (hP_le n) (norm_nonneg K))
    have h2 := (norm_mul_le K (P_n n)).trans (mul_le_mul_of_nonneg_left (hP_le n) (norm_nonneg K))
    have h3 := (norm_mul_le (P_n n * K) (P_n n)).trans
      (mul_le_mul h1 (hP_le n) (norm_nonneg _) (mul_nonneg hC_P (norm_nonneg K)))
    dsimp only [K_nM]; rw [modifiedOp_def]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) h3)).trans_eq (by dsimp only [C₀]; ring)
  refine ⟨fun n ↦ isIdempotentElem_projComplexOp n r, ⟨C_P, hP_le⟩, h_approx, ⟨C₀, hC0⟩,
    fun n ↦ by dsimp only [K_nM]; rw [modifiedOp_def]
               exact ((hK_comp.mul_left _).add (hK_comp.mul_right _)).sub
                 ((hK_comp.mul_left _).mul_right _),
    ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const ((1 + C_P) * C₀))
    rw [← norm_neg ((K_nM n - K) * K_nM n), ← neg_mul, neg_sub]
    dsimp only [K_nM]; rw [sub_modifiedOp_eq, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (h1P n) (hC0 n) (norm_nonneg _) (by positivity)))
      (norm_nonneg _))
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h_approx.mul h_approx)
    rw [← norm_neg ((K_nM n - K) * K), ← neg_mul, neg_sub]
    dsimp only [K_nM]; rw [sub_modifiedOp_eq, mul_assoc]; exact norm_mul_le _ _

/-- **Theorem 4.5 (Modified Galerkin simple eigenvalue and eigenvector rates):** For a
simple nonzero eigenvalue $\mu_0$ of $\mathcal{K}_{\mathbb{C}}$ isolated by a spectral cycle $C$
excluding $0$, for all sufficiently large $n$:
1. $\mathcal{K}_n^M$ has a unique simple eigenvalue $\lambda_n^M$ inside $C$ with
   $|\mu_0 - \lambda_n^M| = O(h^{2r+5})$ (or $O(h^4)$ for $r = 0$);
2. Modified Galerkin eigenvectors $\varphi_n^M \in \mathcal{R}(E_n^M)$ satisfy
   $\|\varphi_n^M - E_0 \varphi_n^M\| \le C_{\mathrm{ev}} \|\varphi_n^M\| h^{2r+3}$ (or $O(h^3)$
   for $r = 0$);
3. Iterated modified Galerkin vectors $\mathcal{K}\varphi_n^M$ satisfy
   $\|\mathcal{K}\varphi_n^M - E_0(\mathcal{K}\varphi_n^M)\| \le C_{\mathrm{it}}
   \|\mathcal{K}\varphi_n^M\| h^{2r+5}$ (or $O(h^4)$ for $r = 0$). -/
theorem modifiedGalerkin_simple_eigenvalue_rates {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (h0w : TauCeti.Contour.Cycle.windingNumber 0 C = 0)
    (hsimple : Module.finrank ℂ (LinearMap.range
      (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let P_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (orthoProjLInf n r hn).complexify else 0
    let K_nM : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ modifiedOp (P_n n) K
    let E_nM : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ ((K_nM n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ (C_ev C_it C_eig : ℝ), 0 < C_ev ∧ 0 < C_it ∧ 0 < C_eig ∧
      ∀ᶠ n in atTop,
        (∃! lam_n : ℂ, lam_n ∈ spectrum ℂ (K_nM n) ∧
          lam_n ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber lam_n C = 1 ∧
          ‖μ₀ - lam_n‖ ≤ C_eig * (meshStep n) ^ (if r = 0 then 4 else 2 * r + 5)) ∧
        (∀ φ_n ∈ LinearMap.range (E_nM n).toLinearMap,
          ‖φ_n - E₀ φ_n‖ ≤
            C_ev * ‖φ_n‖ * (meshStep n) ^ (if r = 0 then 3 else 2 * r + 3)) ∧
        (∀ φ_n ∈ LinearMap.range (E_nM n).toLinearMap,
          ‖K φ_n - E₀ (K φ_n)‖ ≤
            C_it * ‖K φ_n‖ * (meshStep n) ^ (if r = 0 then 4 else 2 * r + 5)) := by
  intro K E₀ P_n K_nM E_nM
  have hK_comp : IsCompactOperator K := (isCompactOperator_fredholmLInfOp hκ).complexify
  obtain ⟨hP_idem, hP_bdd, h_approx, hC0, hKnM_comp, hmov, hfix⟩ :=
    modifiedProj_common_hypotheses hκ
  obtain ⟨⟨C₁, hC₁_pos, hlem1⟩, ⟨C₂, hC₂_pos, hlem2⟩⟩ := modifiedGalerkin_opNorm_bounds hκ hμ₀ hC
  exact simple_eigenvalue_rates_of_gap_bounds hC h0tr h0w hsimple hK_comp hC0
    hKnM_comp hmov hfix hC₁_pos hC₂_pos hlem1 hlem2
    (modifiedProj_eigenvector_sub_rieszProjection_le hK_comp hP_bdd h_approx hμ₀ hC h0tr h0w)
    (iterated_modifiedProj_eigenvector_sub_rieszProjection_le
      hK_comp hP_idem hP_bdd h_approx hμ₀ hC h0tr h0w)
    (modifiedProj_eigenMean_sub_le hK_comp hP_idem hP_bdd h_approx hμ₀ hC h0tr h0w)

/-! ### 4. Finite-Rank Range Dimension Bound (Line 955) -/

/-- **Finite-rank range dimension reduction (line 955):** For Kulkarni's modified Galerkin
operator $\mathcal{K}_n^M = P_n \mathcal{K} + \mathcal{K} P_n - P_n \mathcal{K} P_n$ on
$L^\infty[0, 1]$, $\dim \mathcal{R}(\mathcal{K}_n^M) \le 2n(2r + 1)$. -/
theorem finrank_range_modifiedGalerkin_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ
      (LinearMap.range (modifiedOp (orthoProjLInf n r hn) (fredholmLInfOp hκ)).toLinearMap) ≤
      2 * n * (2 * r + 1) := by
  have hdim : Module.finrank ℝ (LinearMap.range (orthoProjLInf n r hn).toLinearMap) =
      n * (2 * r + 1) := by
    rw [range_orthoProjLInf, finrank_piecewisePolySubspace]
  have : FiniteDimensional ℝ (LinearMap.range (orthoProjLInf n r hn).toLinearMap) :=
    Module.finite_of_finrank_pos (hdim ▸ by positivity)
  exact (finrank_range_modifiedOp_le (orthoProjLInf n r hn) (fredholmLInfOp hκ)).trans_eq
    (by rw [hdim]; ring)

end Papers.arxiv_2602_16191
end
end
