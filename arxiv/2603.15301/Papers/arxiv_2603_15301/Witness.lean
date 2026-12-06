/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz Siedentop, "On Csanyi's and Arias'
   Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics",
   arXiv:2603.15301 (v1), https://arxiv.org/abs/2603.15301. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_15301.Sandwich

import PaperLib.Analysis.LiebThirring.Gaussian

/-!
# Non-Vacuity and Strict Separation Witness for the Csányi–Arias Functional

This module constructs an explicit, non-degenerate fermionic one-particle reduced density matrix
$\gamma \in \mathfrak{Q}_1$ (formed from the half-occupied normalized 3D Gaussian state embedded in
a single spin channel) witnessing joint non-vacuity of `LiebThirring.IsParticleBoundedDensityMatrix`
and `LiebThirring.IsAdmissibleDensityMatrix`, positive kinetic and exchange energies, positive
Csányi–Arias correlation term $X[\sqrt{\gamma(1 - \gamma)}]$, and strict separation
$$\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le \mathcal{E}_Z^{\mathrm{CA}}(\gamma)
  < \mathcal{E}_Z^{\mathrm{HF}}(\gamma)$$
for every spin multiplicity $q \ge 1$ and nuclear charge $Z \in \mathbb{R}$.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2603_15301.exists_admissible_csanyiAriasEnergy_lt_hartreeFockEnergy`:
  concrete joint non-vacuity and strict separation witness in $\mathfrak{Q}_1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15301

open ContinuousLinearMap Filter InnerProductSpace LiebThirring MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### Non-Vacuity and Strict Separation Witness -/

section NonVacuity

private lemma exchangeEnergyENorm_pos_of_norm_one {q : ℕ}
    (Ψ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) (hΨ : ‖Ψ‖ = 1) :
    0 < exchangeEnergyENorm (rankOne ℂ Ψ Ψ) := by
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let ν := μq.prod μq
  have hmeas_num : AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2)) ν := by
    have h1 := ((Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq))).norm.pow 2
    have h2 := ((Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq))).norm.pow 2
    exact (h1.aemeasurable.mul h2.aemeasurable).ennreal_ofReal
  have hmeas_div : AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) ν :=
    hmeas_num.div
      (((continuous_fst.fst.sub continuous_snd.fst).norm).measurable.ennreal_ofReal.aemeasurable)
  have hprod_int : (∫⁻ p, ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2) ∂ν) = 1 := by
    have hcongr : (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2)) =
        fun p ↦ ‖Ψ p.1‖ₑ ^ 2 * ‖Ψ p.2‖ₑ ^ 2 := by
      ext p
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hnorm_sq : (∫⁻ x, ‖Ψ x‖ₑ ^ 2 ∂μq) = 1 := by
      have h1 : RCLike.re ⟪Ψ, Ψ⟫_ℂ = ‖Ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Ψ
      rw [L2.inner_def, ← integral_re (L2.integrable_inner Ψ Ψ)] at h1
      have h2 : ∫ x, ‖Ψ x‖ ^ 2 ∂μq =
          ∫ x, RCLike.re ⟪Ψ x, Ψ x⟫_ℂ ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q :=
        integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ x)).symm)
      have hint_eq : ∫ x, ‖Ψ x‖ ^ 2 ∂μq = 1 := by rw [h2, h1, hΨ, one_pow]
      rw [← ENNReal.ofReal_one, ← hint_eq,
        ofReal_integral_eq_lintegral_ofReal (Lp.memLp Ψ).norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hae_m : AEMeasurable (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ‖Ψ x‖ₑ ^ 2) μq :=
      (Lp.aestronglyMeasurable Ψ).eNorm.pow_const 2
    rw [hcongr, lintegral_prod_mul hae_m hae_m, hnorm_sq, one_mul]
  have h_pos_lint : 0 < ∫⁻ p, ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2) /
      ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν := by
    rw [pos_iff_ne_zero]
    intro hzero
    rw [lintegral_eq_zero_iff' hmeas_div] at hzero
    have hae0 : (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2)) =ᵐ[ν] 0 := by
      filter_upwards [hzero] with p hp
      rcases ENNReal.div_eq_zero_iff.mp hp with h1 | h2
      · exact h1
      · exact False.elim (ENNReal.ofReal_ne_top h2)
    have h1 := lintegral_congr_ae hae0
    simp only [hprod_int, Pi.zero_apply, lintegral_zero] at h1
    exact one_ne_zero h1
  rw [exchangeEnergyENorm_rankOne_self]
  exact ENNReal.mul_pos (by simp) h_pos_lint.ne'

private lemma kineticEnergyENorm_zero_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    kineticEnergyENorm (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) = 0 := by
  have hquad0 (ψ : Lp ℂ 2 (volume : Measure E)) :
      HasSum (fun _ : ℕ ↦ (0 : ℝ) * ‖⟪(0 : Lp ℂ 2 (volume : Measure E)), ψ⟫_ℂ‖ ^ 2)
        (⟪ψ, (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ψ⟫_ℂ).re := by
    simp [hasSum_zero]
  rw [kineticEnergyENorm_eq_tsum_fourier (γ := 0) le_rfl (by simp) (fun _ ↦ le_rfl)
    (fun _ h ↦ absurd rfl h) (fun _ _ _ ↦ by simp) hquad0]
  simp

private lemma exchangeEnergyENorm_smul_of_nonneg {q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    exchangeEnergyENorm ((c : ℂ) • A) = ENNReal.ofReal (c ^ 2) * exchangeEnergyENorm A := by
  let ν := (spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
    (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)
  rw [exchangeEnergyENorm_def, exchangeEnergyENorm_def, hilbertSchmidtKernel_smul]
  have hae : (fun p ↦ ENNReal.ofReal (‖((c : ℂ) • hilbertSchmidtKernel A) p‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖) =ᵐ[ν]
      fun p ↦ ENNReal.ofReal (c ^ 2) *
        (ENNReal.ofReal (‖hilbertSchmidtKernel A p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) := by
    filter_upwards [Lp.coeFn_smul (c : ℂ) (hilbertSchmidtKernel A)] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
      mul_pow, ENNReal.ofReal_mul (sq_nonneg c), div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

private lemma kineticEnergyENorm_smul_rankOne_eq
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hψ_norm : ‖ψ‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    kineticEnergyENorm ((c : ℂ) • rankOne ℂ ψ ψ) =
      ENNReal.ofReal c * kineticEnergyENorm (rankOne ℂ ψ ψ) := by
  let γ₁ := rankOne ℂ ψ ψ
  change kineticEnergyENorm ((c : ℂ) • γ₁) = ENNReal.ofReal c * kineticEnergyENorm γ₁
  let ξ_seq : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    fun n ↦ if n = 0 then ψ else 0
  let lam_seq : ℕ → ℝ := fun n ↦ if n = 0 then c else 0
  let lam₁ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hξ_orth (i j : ℕ) (hij : i ≠ j) : ⟪ξ_seq i, ξ_seq j⟫_ℂ = 0 := by
    dsimp [ξ_seq]; split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    · simp
    · simp
    · simp
  have hnorm_of (s : ℕ → ℝ) (n : ℕ) (hn : s n ≠ 0) (hs : s n ≠ 0 → n = 0) : ‖ξ_seq n‖ = 1 := by
    rw [hs hn]; simp [ξ_seq, hψ_norm]
  have hγ₁_pos : 0 ≤ γ₁ := nonneg_iff_isPositive.mpr (isPositive_rankOne_self ψ)
  have hγ₁_nuc : γ₁.nuclearENorm = 1 := by
    rw [nuclearENorm_rankOne, ← ofReal_norm, hψ_norm, ENNReal.ofReal_one, one_mul]
  have hc_pos : 0 ≤ (c : ℂ) • γ₁ := by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hγ₁_pos).smul_of_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).mpr hc)
  have hc_tr : ((c : ℂ) • γ₁).nuclearENorm ≠ ∞ := by
    rw [nuclearENorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top (by rw [hγ₁_nuc]; exact ENNReal.one_ne_top)
  have hquad_c (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
      HasSum (fun n ↦ lam_seq n * ‖⟪ξ_seq n, f⟫_ℂ‖ ^ 2) (⟪f, ((c : ℂ) • γ₁) f⟫_ℂ).re := by
    have hre : (⟪f, ((c : ℂ) • γ₁) f⟫_ℂ).re = c * ‖⟪ψ, f⟫_ℂ‖ ^ 2 := by
      rw [smul_apply, inner_smul_right, rankOne_apply, inner_smul_right,
        ← inner_conj_symm ψ f, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]
    convert hasSum_ite_eq 0 (c * ‖⟪ψ, f⟫_ℂ‖ ^ 2) with n
    dsimp [lam_seq, ξ_seq]; split_ifs <;> simp
  have hquad_1 (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
      HasSum (fun n ↦ lam₁ n * ‖⟪ξ_seq n, f⟫_ℂ‖ ^ 2) (⟪f, γ₁ f⟫_ℂ).re := by
    have hre : (⟪f, γ₁ f⟫_ℂ).re = ‖⟪ψ, f⟫_ℂ‖ ^ 2 := by
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm ψ f, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]
    convert hasSum_ite_eq 0 (‖⟪ψ, f⟫_ℂ‖ ^ 2) with n
    dsimp [lam₁, ξ_seq]; split_ifs <;> simp
  have hkin1 := kineticEnergyENorm_eq_tsum_fourier hγ₁_pos
    (by rw [hγ₁_nuc]; exact ENNReal.one_ne_top)
    (fun n ↦ by dsimp [lam₁]; split_ifs <;> norm_num)
    (fun n hn ↦ hnorm_of lam₁ n hn fun h ↦ by
      dsimp [lam₁] at h; split_ifs at h with hz; exacts [hz, absurd rfl h])
    hξ_orth hquad_1
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [lam₁, hn])] at hkin1
  dsimp [lam₁, ξ_seq] at hkin1
  simp only [ENNReal.ofReal_one, one_mul] at hkin1
  rw [kineticEnergyENorm_eq_tsum_fourier hc_pos hc_tr
    (fun n ↦ by dsimp [lam_seq]; split_ifs <;> [exact hc; exact le_rfl])
    (fun n hn ↦ hnorm_of lam_seq n hn fun h ↦ by
      dsimp [lam_seq] at h; split_ifs at h with hz; exacts [hz, absurd rfl h])
    hξ_orth hquad_c, tsum_eq_single 0 (fun n hn ↦ by simp [lam_seq, hn])]
  dsimp [lam_seq, ξ_seq]
  rw [← hkin1]

private lemma rankOne_idem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ψ : H} (hΨ : ‖Ψ‖ = 1) : rankOne ℂ Ψ Ψ ∘L rankOne ℂ Ψ Ψ = rankOne ℂ Ψ Ψ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [comp_apply, rankOne_apply, rankOne_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΨ]
  simp

private lemma spinEmbed_rankOne_witness {q : ℕ} (hq : 1 ≤ q)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hψ_norm : ‖ψ‖ = 1) (hψ_kin_lt : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞) :
    ∃ (σ₀ : Fin q) (P : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)),
      IsAdmissibleDensityMatrix P ∧ P.nuclearENorm = 1 ∧ P ∘L P = P ∧
        spinDiagonalBlock σ₀ P = rankOne ℂ ψ ψ ∧
        (∀ σ : Fin q, σ ≠ σ₀ → spinDiagonalBlock σ P = 0) ∧
        0 < exchangeEnergy P := by
  let σ₀ : Fin q := ⟨0, hq⟩
  let Ψ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := spinEmbedCLM σ₀ ψ
  have hΨ_norm : ‖Ψ‖ = 1 := by rw [norm_spinEmbedCLM_apply, hψ_norm]
  let P : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := rankOne ℂ Ψ Ψ
  have hP_pos : 0 ≤ P := nonneg_iff_isPositive.mpr (isPositive_rankOne_self Ψ)
  have hP_le : P ≤ 1 := by
    rw [ContinuousLinearMap.le_def, isPositive_iff_complex]; intro g
    have hinner : ⟪(1 - P) g, g⟫_ℂ = ((‖g‖ ^ 2 - ‖⟪Ψ, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        rankOne_apply, inner_smul_left, Complex.conj_mul']; push_cast; rfl
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) Ψ g; rw [hΨ_norm, one_mul] at hcs
    exact ⟨rfl, by nlinarith [norm_nonneg ⟪Ψ, g⟫_ℂ, norm_nonneg g]⟩
  have hP_nuc : P.nuclearENorm = 1 := by
    rw [nuclearENorm_rankOne, ← ofReal_norm, hΨ_norm, ENNReal.ofReal_one, one_mul]
  have hP_tr : P.nuclearENorm ≠ ∞ := by rw [hP_nuc]; exact ENNReal.one_ne_top
  have hblock_self : spinDiagonalBlock σ₀ P = rankOne ℂ ψ ψ := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [spinDiagonalBlock_def, P, comp_apply, rankOne_apply, map_smul, Ψ,
      spinSliceCLM_spinEmbedCLM_self]
    rw [← adjoint_inner_left, adjoint_spinEmbedCLM, spinSliceCLM_spinEmbedCLM_self]
  have hblock_ne {σ : Fin q} (hσ : σ ≠ σ₀) : spinDiagonalBlock σ P = 0 := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [spinDiagonalBlock_def, P, comp_apply, rankOne_apply, map_smul, Ψ,
      spinSliceCLM_spinEmbedCLM_of_ne hσ, smul_zero, zero_apply]
  have hP_kin_ne : spinKineticEnergyENorm P ≠ ∞ := by
    rw [spinKineticEnergyENorm_def]
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) ?_
    rw [Finset.sum_eq_single σ₀
      (fun σ _ hσ ↦ (congrArg kineticEnergyENorm (hblock_ne hσ)).trans kineticEnergyENorm_zero_op)
      (fun h ↦ absurd (Finset.mem_univ σ₀) h)]
    exact ((congrArg kineticEnergyENorm hblock_self).trans_lt hψ_kin_lt).ne
  have hP_adm : IsAdmissibleDensityMatrix P :=
    (isAdmissibleDensityMatrix_iff P).mpr ⟨hP_pos, hP_le, hP_tr, hP_kin_ne⟩
  have hP_ex_ne : exchangeEnergyENorm P ≠ ∞ := exchangeEnergyENorm_self_ne_top hP_adm
  have hP_ex_pos : 0 < exchangeEnergy P := by
    rw [exchangeEnergy_def]
    exact ENNReal.toReal_pos (exchangeEnergyENorm_pos_of_norm_one Ψ hΨ_norm).ne' hP_ex_ne
  exact ⟨σ₀, P, hP_adm, hP_nuc, rankOne_idem hΨ_norm, hblock_self, fun _ ↦ hblock_ne, hP_ex_pos⟩

private lemma half_proj_nonneg_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P γ : H →L[ℂ] H} (hP_pos : 0 ≤ P) (hP_le : P ≤ 1)
    (hγ_eq : γ = ((1 / 2 : ℝ) : ℂ) • P) :
    0 ≤ γ ∧ γ ≤ 1 := by
  have hγ_pos : 0 ≤ γ := by
    rw [hγ_eq, nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hP_pos).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hγ_le : γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, isPositive_iff_complex]; intro g
    have hP_sym : ((⟪P g, g⟫_ℂ).re : ℂ) = ⟪P g, g⟫_ℂ :=
      ((isPositive_iff_complex P).mp (nonneg_iff_isPositive.mp hP_pos) g).1
    have hPg_re : 0 ≤ (⟪P g, g⟫_ℂ).re :=
      ((isPositive_iff_complex P).mp (nonneg_iff_isPositive.mp hP_pos) g).2
    have hPg_le : (⟪P g, g⟫_ℂ).re ≤ (⟪g, g⟫_ℂ).re := by
      have h1 := ((isPositive_iff_complex (1 - P)).mp
        (ContinuousLinearMap.le_def.mp hP_le) g).2
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, RCLike.re_to_complex] at h1
      linarith
    have hg_sym : ((⟪g, g⟫_ℂ).re : ℂ) = ⟪g, g⟫_ℂ := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) g
      rw [RCLike.re_to_complex] at h
      rw [h, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    have hinner : ⟪(1 - γ) g, g⟫_ℂ =
        (((⟪g, g⟫_ℂ).re - (1 / 2 : ℝ) * (⟪P g, g⟫_ℂ).re : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, hγ_eq, smul_apply,
        inner_smul_left, Complex.conj_ofReal]
      conv_lhs => rw [← hg_sym, ← hP_sym]
      push_cast; ring
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨rfl, by linarith⟩
  exact ⟨hγ_pos, hγ_le⟩

private lemma half_proj_posSqrt_one_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P γ : H →L[ℂ] H}
    (hP_pos : 0 ≤ P) (hP_idem : P ∘L P = P) (hγ_eq : γ = ((1 / 2 : ℝ) : ℂ) • P) :
    (γ ∘L (1 - γ)).posSqrt = ((1 / 2 : ℝ) : ℂ) • P := by
  have hγ_comp : γ ∘L (1 - γ) = ((1 / 4 : ℝ) : ℂ) • P := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have h2 : P (P f) = P f := congrArg (fun T ↦ T f) hP_idem
    have hγf : ∀ g, γ g = ((1 / 2 : ℝ) : ℂ) • P g := fun g ↦
      congrArg (fun T ↦ T g) hγ_eq
    rw [comp_apply, sub_apply, one_apply_eq_self, hγf f, γ.map_sub, hγf f, γ.map_smul, hγf (P f),
      h2, smul_apply, smul_smul, ← sub_smul]
    congr 1; norm_num
  rw [hγ_comp]
  refine ((eq_posSqrt_iff (by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hP_pos).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (by norm_num : (0 : ℝ) ≤ 1 / 4)))).mpr ⟨?_, ?_⟩).symm
  · rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hP_pos).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · refine ContinuousLinearMap.ext fun f ↦ ?_
    have h2 : P (P f) = P f := congrArg (fun T ↦ T f) hP_idem
    calc ((((1 / 2 : ℝ) : ℂ) • P) ∘L (((1 / 2 : ℝ) : ℂ) • P)) f
        = ((1 / 2 : ℝ) : ℂ) • P (((1 / 2 : ℝ) : ℂ) • P f) := rfl
      _ = ((1 / 2 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • P (P f)) := by rw [P.map_smul]
      _ = ((1 / 4 : ℝ) : ℂ) • P f := by rw [h2, smul_smul]; congr 1; norm_num

private lemma half_proj_separation_aux {q : ℕ} (Z : ℝ) (σ₀ : Fin q)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hψ_norm : ‖ψ‖ = 1) (hψ_kin_lt : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞)
    (hψ_kin_pos : 0 < kineticEnergy (rankOne ℂ ψ ψ))
    (P γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q))
    (hγ_eq : γ = ((1 / 2 : ℝ) : ℂ) • P)
    (hP_adm : IsAdmissibleDensityMatrix P) (hP_nuc : P.nuclearENorm = 1)
    (hP_idem : P ∘L P = P) (hblock_self : spinDiagonalBlock σ₀ P = rankOne ℂ ψ ψ)
    (hblock_ne : ∀ σ : Fin q, σ ≠ σ₀ → spinDiagonalBlock σ P = 0)
    (hP_ex_pos : 0 < exchangeEnergy P) :
    IsParticleBoundedDensityMatrix 1 γ ∧ 0 < spinKineticEnergy γ ∧ 0 < exchangeEnergy γ ∧
      0 < exchangeEnergy (γ ∘L (1 - γ)).posSqrt ∧
      mullerEnergy Z γ ≤ csanyiAriasEnergy Z γ ∧
      csanyiAriasEnergy Z γ < hartreeFockEnergy Z γ := by
  obtain ⟨hP_pos, hP_le, _, _⟩ := (isAdmissibleDensityMatrix_iff P).mp hP_adm
  obtain ⟨hγ_pos, hγ_le⟩ := half_proj_nonneg_le_one hP_pos hP_le hγ_eq
  have hγ_nuc : γ.nuclearENorm = ENNReal.ofReal (1 / 2) := by
    rw [hγ_eq, nuclearENorm_smul, hP_nuc, mul_one, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hγ_tr : γ.nuclearENorm ≠ ∞ := by rw [hγ_nuc]; exact ENNReal.ofReal_ne_top
  have hblock_γ_self : spinDiagonalBlock σ₀ γ = ((1 / 2 : ℝ) : ℂ) • rankOne ℂ ψ ψ := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simpa only [hγ_eq, spinDiagonalBlock_def, comp_apply, smul_apply, map_smul] using
      congrArg (fun T ↦ ((1 / 2 : ℝ) : ℂ) • T f) hblock_self
  have hblock_γ_ne {σ : Fin q} (hσ : σ ≠ σ₀) : spinDiagonalBlock σ γ = 0 := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have h0 := congrArg (fun T ↦ ((1 / 2 : ℝ) : ℂ) • T f) (hblock_ne σ hσ)
    simpa only [hγ_eq, spinDiagonalBlock_def, comp_apply, smul_apply, map_smul, zero_apply,
      smul_zero] using h0
  have hγ_kin_eq : kineticEnergyENorm (((1 / 2 : ℝ) : ℂ) • rankOne ℂ ψ ψ) =
      ENNReal.ofReal (1 / 2) * kineticEnergyENorm (rankOne ℂ ψ ψ) :=
    kineticEnergyENorm_smul_rankOne_eq hψ_norm (by norm_num)
  have hγ_kin_enorm : spinKineticEnergyENorm γ =
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / 2) * kineticEnergyENorm (rankOne ℂ ψ ψ)) :=
    (spinKineticEnergyENorm_def γ).trans <| congrArg ((1 / 2 : ℝ≥0∞) * ·) <|
      (Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ σ₀) fun σ _ hσ ↦
        (congrArg kineticEnergyENorm (hblock_γ_ne hσ)).trans kineticEnergyENorm_zero_op).trans
        ((congrArg kineticEnergyENorm hblock_γ_self).trans hγ_kin_eq)
  have hγ_kin_ne : spinKineticEnergyENorm γ ≠ ∞ := by
    rw [hγ_kin_enorm]
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ_kin_lt.ne)
  have hγ_adm : IsAdmissibleDensityMatrix γ :=
    (isAdmissibleDensityMatrix_iff γ).mpr ⟨hγ_pos, hγ_le, hγ_tr, hγ_kin_ne⟩
  have hγ_bdd : IsParticleBoundedDensityMatrix 1 γ :=
    (isParticleBoundedDensityMatrix_iff 1 γ).mpr ⟨hγ_adm, by
      rw [hγ_nuc, ENNReal.toReal_ofReal (by norm_num)]; norm_num⟩
  have hγ_kin_pos : 0 < spinKineticEnergy γ := by
    have hkin0 : kineticEnergyENorm (rankOne ℂ ψ ψ) ≠ 0 := fun h ↦ by
      simp [kineticEnergy_def, h] at hψ_kin_pos
    have hne0 : spinKineticEnergyENorm γ ≠ 0 := by
      rw [hγ_kin_enorm]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hkin0)
    exact (spinKineticEnergy_def γ).symm ▸ ENNReal.toReal_pos hne0 hγ_kin_ne
  have hγ_sqrt_1sub : (γ ∘L (1 - γ)).posSqrt = ((1 / 2 : ℝ) : ℂ) • P :=
    half_proj_posSqrt_one_sub hP_pos hP_idem hγ_eq
  have hγ_ex_eq : exchangeEnergy γ = (1 / 4 : ℝ) * exchangeEnergy P := by
    rw [exchangeEnergy_def, exchangeEnergy_def, hγ_eq,
      exchangeEnergyENorm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hcorr_ex_eq : exchangeEnergy (γ ∘L (1 - γ)).posSqrt = (1 / 4 : ℝ) * exchangeEnergy P := by
    rw [exchangeEnergy_def, exchangeEnergy_def, hγ_sqrt_1sub,
      exchangeEnergyENorm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  refine ⟨hγ_bdd, hγ_kin_pos, by rw [hγ_ex_eq]; positivity,
    by rw [hcorr_ex_eq]; positivity, mullerEnergy_le_csanyiAriasEnergy Z hγ_adm, ?_⟩
  rw [csanyiAriasEnergy_def]
  linarith [show 0 < exchangeEnergy (γ ∘L (1 - γ)).posSqrt by rw [hcorr_ex_eq]; positivity]

private lemma half_rankOne_separation_witness {q : ℕ} (hq : 1 ≤ q) (Z : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hψ_norm : ‖ψ‖ = 1) (hψ_kin_lt : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞)
    (hψ_kin_pos : 0 < kineticEnergy (rankOne ℂ ψ ψ)) :
    ∃ γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q),
      IsParticleBoundedDensityMatrix 1 γ ∧ 0 < spinKineticEnergy γ ∧ 0 < exchangeEnergy γ ∧
        0 < exchangeEnergy (γ ∘L (1 - γ)).posSqrt ∧
        mullerEnergy Z γ ≤ csanyiAriasEnergy Z γ ∧
        csanyiAriasEnergy Z γ < hartreeFockEnergy Z γ := by
  obtain ⟨σ₀, P, hP_adm, hP_nuc, hP_idem, hblock_self, hblock_ne, hP_ex_pos⟩ :=
    spinEmbed_rankOne_witness hq ψ hψ_norm hψ_kin_lt
  exact ⟨((1 / 2 : ℝ) : ℂ) • P, half_proj_separation_aux Z σ₀ ψ hψ_norm hψ_kin_lt hψ_kin_pos
    P (((1 / 2 : ℝ) : ℂ) • P) rfl hP_adm hP_nuc hP_idem hblock_self hblock_ne hP_ex_pos⟩

/-- **Joint non-vacuity and strict separation witness**: for every spin multiplicity $q \ge 1$
and nuclear charge $Z \in \mathbb{R}$, there exists an admissible particle-bounded density matrix
$\gamma \in \mathfrak{Q}_1$ with positive kinetic energy, positive exchange energy, positive
Csányi–Arias correlation term $X[\sqrt{\gamma(1 - \gamma)}]$, and strict separation
$$\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le \mathcal{E}_Z^{\mathrm{CA}}(\gamma)
  < \mathcal{E}_Z^{\mathrm{HF}}(\gamma).$$ -/
theorem exists_admissible_csanyiAriasEnergy_lt_hartreeFockEnergy {q : ℕ} (hq : 1 ≤ q) (Z : ℝ) :
    ∃ γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q),
      IsParticleBoundedDensityMatrix 1 γ ∧ 0 < spinKineticEnergy γ ∧ 0 < exchangeEnergy γ ∧
        0 < exchangeEnergy (γ ∘L (1 - γ)).posSqrt ∧
        mullerEnergy Z γ ≤ csanyiAriasEnergy Z γ ∧
        csanyiAriasEnergy Z γ < hartreeFockEnergy Z γ := by
  let ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    w12ToL2 (TauCeti.W12Complex.mk (gaussianW1p (EuclideanSpace ℝ (Fin 3))) 0)
  have hγ₁_spec := gaussian_densityMatrix_spec (E := EuclideanSpace ℝ (Fin 3))
  have hγ₁_def : gaussianDensityMatrix (EuclideanSpace ℝ (Fin 3)) = rankOne ℂ ψ ψ :=
    gaussianDensityMatrix_def (E := EuclideanSpace ℝ (Fin 3))
  have hψ_norm : ‖ψ‖ = 1 := by
    have hnuc : (rankOne ℂ ψ ψ).nuclearENorm = 1 := by rw [← hγ₁_def]; exact hγ₁_spec.2.2.1
    rw [nuclearENorm_rankOne, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← sq,
      ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) zero_le_one] at hnuc
    have hfact : (‖ψ‖ - 1) * (‖ψ‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h0 | h0
    · linarith
    · linarith [norm_nonneg ψ]
  have hψ_kin_lt : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞ := by
    rw [← hγ₁_def]; exact hγ₁_spec.2.2.2.1.lt_top
  have hψ_kin_pos : 0 < kineticEnergy (rankOne ℂ ψ ψ) := by
    rw [← hγ₁_def]; exact hγ₁_spec.2.2.2.2.2.1
  exact half_rankOne_separation_witness hq Z ψ hψ_norm hψ_kin_lt hψ_kin_pos

end NonVacuity

end Papers.arxiv_2603_15301

end
