module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.RankOneDecomp

/-!
# Spectral Asymptotics at the Analytic Threshold

This module formalizes Theorem `\ref{thm:spectral-asymptotics}` (`sections/regime-i.tex`) for
Oleg Alekseev, *Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* Ordered nonnegative eigenvalues `gramEigVal` (`\mu_{n+1}^{(q)}(\zeta)`) and `hessianEigVal`
  via `ContinuousLinearMap.courantMinimax (-·) n`, Weyl's perturbation inequality
  `courantMinimax_abs_sub_le`, and `essentialInf (-K) = 0` for compact self-adjoint `K`.
* Uniform boundedness of all soft eigenvalues `gramEigVal s q β ζ n ≤ K_q` for `n ≥ 1` (`k ≥ 2`)
  and logarithmic divergence `\mu_1^{(q)}(\zeta) = \Gamma^{(q)} L(\zeta) + O(1)`
  (`\eqref{eq:mu-sing}`).
* Simplicity of `\mu_1^{(q)}(\zeta)` near `\zeta_c`, phase-normalized unit eigenvector alignment
  `\psi_1(\zeta) \to \widehat{\bm d}^{(q)}` (`\eqref{eq:psi-align}`), and refined asymptotics
  `\mu_1^{(q)}(\zeta) = \Gamma^{(q)} L(\zeta) + \Lambda_{\mathrm{fin}}^{(q)} + o(1)`
  (`\eqref{eq:mu1-asymp}`).
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Ordered eigenvalues, Weyl inequality, and essential infimum -/

/-- `(n + 1)`-st largest eigenvalue `\mu_{n+1}^{(q)}(\zeta)` of `\widetilde G^{(q)}(\zeta)`
(0-indexed: `n = 0` is `\mu_1^{(q)}(\zeta)`). -/
def gramEigVal (s q : ℕ) (β ζ : ℝ) (n : ℕ) : ℝ :=
  -ContinuousLinearMap.courantMinimax (-weightedGramOp s q β ζ) n

theorem gramEigVal_def (s q : ℕ) (β ζ : ℝ) (n : ℕ) :
    gramEigVal s q β ζ n = -ContinuousLinearMap.courantMinimax (-weightedGramOp s q β ζ) n :=
  rfl

/-- `(n + 1)`-st largest eigenvalue `\mu_{n+1}^{(q)}(\zeta)` of `\widetilde H^{(q)}(\zeta)`. -/
def hessianEigVal (s q : ℕ) (β ζ : ℝ) (n : ℕ) : ℝ :=
  -ContinuousLinearMap.courantMinimax (-weightedHessianOp s q β ζ) n

theorem hessianEigVal_def (s q : ℕ) (β ζ : ℝ) (n : ℕ) :
    hessianEigVal s q β ζ n =
      -ContinuousLinearMap.courantMinimax (-weightedHessianOp s q β ζ) n :=
  rfl

theorem gramEigVal_eq_hessianEigVal {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (n : ℕ) :
    gramEigVal s q β ζ n = hessianEigVal s q β ζ n := by
  rw [gramEigVal_def, hessianEigVal_def,
    (weightedGramOp_isospectral_weightedHessianOp hs hq hβ hζ0 hζ).2.2 n]

/-- **Weyl perturbation inequality** for Courant--Fischer--Weyl minimax values on an
infinite-dimensional complex Hilbert space. -/
theorem courantMinimax_abs_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hH : ¬ FiniteDimensional ℂ H)
    (A B : H →L[ℂ] H) (n : ℕ) :
    |ContinuousLinearMap.courantMinimax A n - ContinuousLinearMap.courantMinimax B n| ≤
      ‖A - B‖ := by
  have hle : ∀ X Y : H →L[ℂ] H,
      ContinuousLinearMap.courantMinimax X n ≤
        ContinuousLinearMap.courantMinimax Y n + ‖X - Y‖ := by
    intro X Y
    rw [← ContinuousLinearMap.courantMinimax_add_smul hH Y ‖X - Y‖ n]
    refine ContinuousLinearMap.courantMinimax_mono hH (fun x ↦ ?_) n
    have hdiff : (⟪(X - Y) x, x⟫_ℂ).re ≤ ‖X - Y‖ * ‖x‖ ^ 2 :=
      calc
        (⟪(X - Y) x, x⟫_ℂ).re ≤ ‖⟪(X - Y) x, x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖(X - Y) x‖ * ‖x‖ := norm_inner_le_norm ((X - Y) x) x
        _ ≤ (‖X - Y‖ * ‖x‖) * ‖x‖ := by gcongr; exact (X - Y).le_opNorm x
        _ = ‖X - Y‖ * ‖x‖ ^ 2 := by ring
    have hadd : (⟪(Y + (‖X - Y‖ : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re =
        (⟪Y x, x⟫_ℂ).re + ‖X - Y‖ * ‖x‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    have hsub : (⟪X x, x⟫_ℂ).re - (⟪Y x, x⟫_ℂ).re = (⟪(X - Y) x, x⟫_ℂ).re := by
      simp
    linarith
  have h1 := hle A B
  have h2 := hle B A
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem essentialInf_neg_of_isCompactOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    ContinuousLinearMap.essentialInf (-K) = 0 := by
  have h0 : -K = 0 + (-K) := (zero_add (-K)).symm
  rw [h0, ContinuousLinearMap.essentialInf_add_of_isCompactOperator 0 hK.neg,
    ContinuousLinearMap.essentialInf_def]
  have hzero : ContinuousLinearMap.realEssentialSpectrum (0 : H →L[ℂ] H) = {0} := by
    ext x
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_zero_of_not_finiteDimensional hH]
    simp
  rw [hzero, csInf_singleton]

theorem orthogonal_ne_bot_of_finiteDimensional_L2Nat (L : Submodule ℂ L2Nat)
    (hL : FiniteDimensional ℂ L) : Lᗮ ≠ ⊥ := by
  have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
  intro hbot
  have hc := Submodule.isCompl_orthogonal (K := L)
  have htop : L = ⊤ := by rw [hbot] at hc; simpa using hc.codisjoint.eq_top
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ L2Nat) := htop ▸ hL
  exact not_finiteDimensional_L2Nat
    (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := L2Nat)))

theorem gramEigVal_antitone (s q : ℕ) (β ζ : ℝ) :
    Antitone (gramEigVal s q β ζ) :=
  fun _ _ hmn ↦ neg_le_neg (ContinuousLinearMap.courantMinimax_mono_index _ hmn)

theorem gramEigVal_nonneg {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (n : ℕ) :
    0 ≤ gramEigVal s q β ζ n := by
  have hG_sa : IsSelfAdjoint (-weightedGramOp s q β ζ) :=
    (isSelfAdjoint_weightedGramOp s q β ζ).neg
  have hEss : ContinuousLinearMap.essentialInf (-weightedGramOp s q β ζ) = 0 :=
    essentialInf_neg_of_isCompactOperator not_finiteDimensional_L2Nat
      (isCompactOperator_weightedGramOp hs hq hβ hζ0 hζ)
  have hle : ContinuousLinearMap.courantMinimax (-weightedGramOp s q β ζ) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      not_finiteDimensional_L2Nat hG_sa n).trans_eq hEss
  rw [gramEigVal_def]
  linarith

/-! ### Orthogonal projection algebra on `L2Nat` -/

theorem inner_rankOneProj_orth_eq_zero {u x : L2Nat} (hu : ‖u‖ = 1) :
    ⟪u, (1 - ContinuousLinearMap.rankOneProj u) x⟫_ℂ = 0 := by
  rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.rankOneProj_apply, inner_sub_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp

theorem norm_sq_add_norm_sq_rankOneProj {u : L2Nat} (hu : ‖u‖ = 1) (x : L2Nat) :
    ‖ContinuousLinearMap.rankOneProj u x‖ ^ 2 +
      ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪ContinuousLinearMap.rankOneProj u x,
      (1 - ContinuousLinearMap.rankOneProj u) x⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.rankOneProj_apply, inner_smul_left,
      inner_rankOneProj_orth_eq_zero hu, mul_zero]
  have hsum : ContinuousLinearMap.rankOneProj u x +
      (1 - ContinuousLinearMap.rankOneProj u) x = x := by
    rw [sub_apply, one_apply_eq_self]
    abel
  calc
    ‖ContinuousLinearMap.rankOneProj u x‖ ^ 2 + ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2
      = ‖ContinuousLinearMap.rankOneProj u x +
          (1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2 := by
        simp only [sq]
        exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm
    _ = ‖x‖ ^ 2 := by rw [hsum]

theorem norm_sub_rankOneProj_le {u : L2Nat} (hu : ‖u‖ = 1) (x : L2Nat) :
    ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ≤ ‖x‖ := by
  have hsq : ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_add_norm_sq_rankOneProj hu x,
      sq_nonneg ‖ContinuousLinearMap.rankOneProj u x‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

theorem norm_sub_unit_sq_eq_of_inner_nonneg {u x : L2Nat} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1)
    (hre : 0 ≤ (⟪x, u⟫_ℂ).re) (him : (⟪x, u⟫_ℂ).im = 0) :
    ‖x - u‖ ^ 2 = 2 * (1 - (⟪x, u⟫_ℂ).re) ∧
      (⟪x, u⟫_ℂ).re ^ 2 + ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2 = 1 ∧
      ‖x - u‖ ^ 2 ≤ 2 * ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2 := by
  have hinner : ⟪u, x⟫_ℂ = ((⟪x, u⟫_ℂ).re : ℂ) := by
    have hconj : ⟪u, x⟫_ℂ = starRingEnd ℂ ⟪x, u⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj]
    exact Complex.ext (Complex.conj_re _)
      (by rw [Complex.conj_im, him, neg_zero, Complex.ofReal_im])
  have hP_norm : ‖ContinuousLinearMap.rankOneProj u x‖ ^ 2 = (⟪x, u⟫_ℂ).re ^ 2 := by
    rw [ContinuousLinearMap.rankOneProj_apply, hinner, norm_smul, hu, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpyth : (⟪x, u⟫_ℂ).re ^ 2 + ‖(1 - ContinuousLinearMap.rankOneProj u) x‖ ^ 2 = 1 := by
    have h0 := norm_sq_add_norm_sq_rankOneProj hu x
    rw [hP_norm, hx, one_pow] at h0
    exact h0
  have hdiff : ‖x - u‖ ^ 2 = 2 * (1 - (⟪x, u⟫_ℂ).re) := by
    rw [norm_sub_sq (𝕜 := ℂ) x u, RCLike.re_to_complex, hx, hu]
    ring
  have ha_le1 : (⟪x, u⟫_ℂ).re ≤ 1 := by
    nlinarith [sq_nonneg ‖(1 - ContinuousLinearMap.rankOneProj u) x‖]
  have hineq : 1 - (⟪x, u⟫_ℂ).re ≤ 1 - (⟪x, u⟫_ℂ).re ^ 2 := by
    nlinarith [hre]
  refine ⟨hdiff, hpyth, ?_⟩
  linarith

/-! ### Eigenvalue bounds, simplicity, alignment, and asymptotics (`\ref{thm:spectral-asymptotics}`)
-/

/-- **Soft-eigenvalue uniform bound (`\eqref{eq:mu-sing}`):**
all eigenvalues `\mu_k^{(q)}(\zeta)` with `k ≥ 2` (`n ≥ 1` in 0-indexed `gramEigVal`) remain
uniformly bounded by `‖\widetilde C^{(q)}(\zeta)‖ ≤ K_q` on `0 ≤ ζ < ζ_c`. -/
theorem gramEigVal_succ_le_norm_rem {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (n : ℕ) (hn : 1 ≤ n) :
    gramEigVal s q β ζ n ≤ ‖rankOneRemainderOp s q β ζ‖ := by
  let dhat := unitSpikeVec s q β
  let L : Submodule ℂ L2Nat := Submodule.span ℂ {dhat}
  have hL_fin : FiniteDimensional ℂ L :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton dhat)
  have hL_dim : Module.finrank ℂ L ≤ 1 := by
    have hd1 : dhat ≠ 0 := fun h0 ↦ by
      have hnu : ‖dhat‖ = 1 := norm_unitSpikeVec hs hq hβ
      linarith [hnu, show ‖dhat‖ = 0 by simp [h0]]
    exact (finrank_span_singleton hd1).le
  have hL_orth_ne : Lᗮ ≠ ⊥ := orthogonal_ne_bot_of_finiteDimensional_L2Nat L hL_fin
  have hsub : -‖rankOneRemainderOp s q β ζ‖ ≤
      ContinuousLinearMap.subspaceRayleighInf (-weightedGramOp s q β ζ) Lᗮ := by
    refine ContinuousLinearMap.le_subspaceRayleighInf hL_orth_ne fun x hxL hx1 ↦ ?_
    have hd_orth : ⟪dhat, x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal L x).mp hxL dhat (Submodule.subset_span (Set.mem_singleton dhat))
    have hPx : ContinuousLinearMap.rankOneProj dhat x = 0 := by
      rw [ContinuousLinearMap.rankOneProj_apply, hd_orth, zero_smul]
    have hGx : weightedGramOp s q β ζ x = rankOneRemainderOp s q β ζ x := by
      rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ, add_apply, smul_apply,
        hPx, smul_zero, zero_add]
    have hre : |(⟪rankOneRemainderOp s q β ζ x, x⟫_ℂ).re| ≤
        ‖rankOneRemainderOp s q β ζ‖ := by
      calc
        |(⟪rankOneRemainderOp s q β ζ x, x⟫_ℂ).re|
          ≤ ‖⟪rankOneRemainderOp s q β ζ x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖rankOneRemainderOp s q β ζ x‖ * ‖x‖ := norm_inner_le_norm _ x
        _ ≤ (‖rankOneRemainderOp s q β ζ‖ * ‖x‖) * ‖x‖ := by
            gcongr; exact (rankOneRemainderOp s q β ζ).le_opNorm x
        _ = ‖rankOneRemainderOp s q β ζ‖ := by rw [hx1]; ring
    rw [neg_apply, inner_neg_left, Complex.neg_re, hGx]
    linarith [(abs_le.mp hre).2]
  have hc1 := ContinuousLinearMap.le_courantMinimax_of_subspace
    (-weightedGramOp s q β ζ) hL_fin hL_dim
  have hcm := ContinuousLinearMap.courantMinimax_mono_index (-weightedGramOp s q β ζ) hn
  rw [gramEigVal_def]
  linarith

theorem gramEigVal_succ_le {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ K_q > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s →
      ‖rankOneRemainderOp s q β ζ‖ ≤ K_q ∧ ∀ n : ℕ, 1 ≤ n → gramEigVal s q β ζ n ≤ K_q := by
  obtain ⟨K_q, hKq, hbd⟩ := norm_rankOneRemainderOp_le hs hq hβ
  refine ⟨K_q, hKq, fun ζ hζ0 hζ ↦ ⟨hbd ζ hζ0 hζ, fun n hn ↦ ?_⟩⟩
  exact (gramEigVal_succ_le_norm_rem hs hq hβ n hn).trans (hbd ζ hζ0 hζ)

/-- **Stiff eigenvalue approximation (`\eqref{eq:mu-sing}`):**
`|\mu_1^{(q)}(\zeta) - \Gamma^{(q)} L(\zeta)| \le \|\widetilde C^{(q)}(\zeta)\|`. -/
theorem gramEigVal_zero_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    |gramEigVal s q β ζ 0 - spikeNormSq s q β * logSpike s ζ| ≤
      ‖rankOneRemainderOp s q β ζ‖ := by
  let dhat := unitSpikeVec s q β
  have hd1 : ‖dhat‖ = 1 := norm_unitSpikeVec hs hq hβ
  have hPd : ContinuousLinearMap.rankOneProj dhat dhat = dhat := by
    rw [ContinuousLinearMap.rankOneProj_apply, inner_self_eq_norm_sq_to_K, hd1]
    simp
  have hray_le : ContinuousLinearMap.rayleighInf (-weightedGramOp s q β ζ) ≤
      -(spikeNormSq s q β * logSpike s ζ) + ‖rankOneRemainderOp s q β ζ‖ := by
    have hr := ContinuousLinearMap.rayleighInf_le_re_inner (-weightedGramOp s q β ζ) hd1
    have hGd : (⟪weightedGramOp s q β ζ dhat, dhat⟫_ℂ).re =
        spikeNormSq s q β * logSpike s ζ + (⟪rankOneRemainderOp s q β ζ dhat, dhat⟫_ℂ).re := by
      rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ, add_apply, smul_apply,
        hPd, inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hd1]
      simp [Complex.conj_ofReal]
    have hre : |(⟪rankOneRemainderOp s q β ζ dhat, dhat⟫_ℂ).re| ≤
        ‖rankOneRemainderOp s q β ζ‖ := by
      calc
        |(⟪rankOneRemainderOp s q β ζ dhat, dhat⟫_ℂ).re|
          ≤ ‖⟪rankOneRemainderOp s q β ζ dhat, dhat⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖rankOneRemainderOp s q β ζ dhat‖ * ‖dhat‖ := norm_inner_le_norm _ dhat
        _ ≤ (‖rankOneRemainderOp s q β ζ‖ * ‖dhat‖) * ‖dhat‖ := by
            gcongr; exact (rankOneRemainderOp s q β ζ).le_opNorm dhat
        _ = ‖rankOneRemainderOp s q β ζ‖ := by rw [hd1]; ring
    rw [neg_apply, inner_neg_left, Complex.neg_re, hGd] at hr
    linarith [(abs_le.mp hre).1]
  have hle_ray : -(spikeNormSq s q β * logSpike s ζ) - ‖rankOneRemainderOp s q β ζ‖ ≤
      ContinuousLinearMap.rayleighInf (-weightedGramOp s q β ζ) := by
    have : Nontrivial L2Nat := by
      refine ⟨⟨dhat, 0, fun h0 ↦ ?_⟩⟩
      rw [h0, norm_zero] at hd1; norm_num at hd1
    refine ContinuousLinearMap.le_rayleighInf_of_forall_re_inner_le (-weightedGramOp s q β ζ)
      fun x hx ↦ ?_
    have hPx_le : (⟪ContinuousLinearMap.rankOneProj dhat x, x⟫_ℂ).re ≤ 1 := by
      rw [ContinuousLinearMap.rankOneProj_apply, inner_smul_left]
      have hmul : (starRingEnd ℂ) (⟪dhat, x⟫_ℂ) * ⟪dhat, x⟫_ℂ =
          ((‖⟪dhat, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]
        push_cast
        rfl
      rw [hmul, Complex.ofReal_re]
      have hcs : ‖⟪dhat, x⟫_ℂ‖ ≤ 1 :=
        (norm_inner_le_norm dhat x).trans (by rw [hd1, hx, mul_one])
      nlinarith [norm_nonneg ⟪dhat, x⟫_ℂ]
    have hGL : 0 ≤ spikeNormSq s q β * logSpike s ζ :=
      mul_nonneg (spikeNormSq_pos hs hq hβ).le (logSpike_nonneg hs hζ0 hζ)
    have hre : |(⟪rankOneRemainderOp s q β ζ x, x⟫_ℂ).re| ≤
        ‖rankOneRemainderOp s q β ζ‖ := by
      calc
        |(⟪rankOneRemainderOp s q β ζ x, x⟫_ℂ).re|
          ≤ ‖⟪rankOneRemainderOp s q β ζ x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖rankOneRemainderOp s q β ζ x‖ * ‖x‖ := norm_inner_le_norm _ x
        _ ≤ (‖rankOneRemainderOp s q β ζ‖ * ‖x‖) * ‖x‖ := by
            gcongr; exact (rankOneRemainderOp s q β ζ).le_opNorm x
        _ = ‖rankOneRemainderOp s q β ζ‖ := by rw [hx]; ring
    have hGx : (⟪weightedGramOp s q β ζ x, x⟫_ℂ).re ≤
        spikeNormSq s q β * logSpike s ζ + ‖rankOneRemainderOp s q β ζ‖ := by
      rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ, add_apply, smul_apply,
        inner_add_left, Complex.add_re, inner_smul_left, starRingEnd_apply, Complex.star_def,
        Complex.conj_ofReal, Complex.re_ofReal_mul]
      have h1 : spikeNormSq s q β * logSpike s ζ *
          (⟪ContinuousLinearMap.rankOneProj dhat x, x⟫_ℂ).re ≤
          spikeNormSq s q β * logSpike s ζ :=
        mul_le_of_le_one_right hGL hPx_le
      linarith [(abs_le.mp hre).2]
    rw [neg_apply, inner_neg_left, Complex.neg_re]
    linarith
  rw [gramEigVal_def, ContinuousLinearMap.courantMinimax_zero]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem tendsto_gramEigVal_zero_atTop {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ 0) (𝓝[<] zetaC s) atTop := by
  obtain ⟨K_q, _hKq, hbd⟩ := gramEigVal_succ_le hs hq hβ
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hΓ : 0 < spikeNormSq s q β := spikeNormSq_pos hs hq hβ
  have hlim : Tendsto (fun ζ : ℝ ↦ spikeNormSq s q β * logSpike s ζ - K_q)
      (𝓝[<] zetaC s) atTop :=
    ((tendsto_logSpike_atTop hs).const_mul_atTop hΓ).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
  have h0 := gramEigVal_zero_bound hs hq hβ hζ0.le hζ
  have hrem := (hbd ζ hζ0.le hζ).1
  linarith [(abs_le.mp h0).1]

theorem gramEigVal_zero_simple_eventually {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    ∀ᶠ ζ in 𝓝[<] zetaC s,
      gramEigVal s q β ζ 1 < gramEigVal s q β ζ 0 ∧
      0 < gramEigVal s q β ζ 0 ∧
      -gramEigVal s q β ζ 0 ∈
        ContinuousLinearMap.discreteEigenvaluesBelow (-weightedGramOp s q β ζ) ∧
      Module.finrank ℂ (weightedGramOp s q β ζ -
        (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker = 1 ∧
      ∃ ψ : L2Nat, ‖ψ‖ = 1 ∧
        weightedGramOp s q β ζ ψ = (gramEigVal s q β ζ 0 : ℂ) • ψ ∧
        0 ≤ (⟪ψ, unitSpikeVec s q β⟫_ℂ).re ∧
        (⟪ψ, unitSpikeVec s q β⟫_ℂ).im = 0 := by
  obtain ⟨K_q, hKq, hbd⟩ := gramEigVal_succ_le hs hq hβ
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hbig : ∀ᶠ ζ in 𝓝[<] zetaC s, K_q + 1 < gramEigVal s q β ζ 0 :=
    (tendsto_gramEigVal_zero_atTop hs hq hβ).eventually (Filter.eventually_gt_atTop (K_q + 1))
  filter_upwards [hmem, hbig] with ζ ⟨hζ0, hζ⟩ hμ_big
  have hμ1_le : gramEigVal s q β ζ 1 ≤ K_q := (hbd ζ hζ0.le hζ).2 1 le_rfl
  have hgap : gramEigVal s q β ζ 1 < gramEigVal s q β ζ 0 := by linarith
  have hμ_pos : 0 < gramEigVal s q β ζ 0 := by linarith
  have hG_sa : IsSelfAdjoint (-weightedGramOp s q β ζ) :=
    (isSelfAdjoint_weightedGramOp s q β ζ).neg
  have hEss : ContinuousLinearMap.essentialInf (-weightedGramOp s q β ζ) = 0 :=
    essentialInf_neg_of_isCompactOperator not_finiteDimensional_L2Nat
      (isCompactOperator_weightedGramOp hs hq hβ hζ0.le hζ)
  have hlt_ess : ContinuousLinearMap.courantMinimax (-weightedGramOp s q β ζ) 0 <
      ContinuousLinearMap.essentialInf (-weightedGramOp s q β ζ) := by
    rw [hEss, ← neg_lt_neg_iff, neg_zero, ← gramEigVal_def]
    exact hμ_pos
  have hdisc0 := ContinuousLinearMap.courantMinimax_mem_discreteEigenvaluesBelow
    not_finiteDimensional_L2Nat hG_sa hlt_ess
  have hdisc : -gramEigVal s q β ζ 0 ∈
      ContinuousLinearMap.discreteEigenvaluesBelow (-weightedGramOp s q β ζ) := by
    rwa [gramEigVal_def, neg_neg]
  obtain ⟨e, he_orth, he_eig⟩ := ContinuousLinearMap.exists_orthonormal_eigenvectors_courantMinimax
    not_finiteDimensional_L2Nat hG_sa hlt_ess
  have he0_norm : ‖e 0‖ = 1 := he_orth.1 0
  have he0_eig : weightedGramOp s q β ζ (e 0) = (gramEigVal s q β ζ 0 : ℂ) • (e 0) := by
    have h0 := he_eig 0
    rw [neg_apply, Fin.val_zero, show (-weightedGramOp s q β ζ).courantMinimax 0 =
      -gramEigVal s q β ζ 0 by rw [gramEigVal_def, neg_neg],
      Complex.ofReal_neg, neg_smul] at h0
    exact neg_inj.mp h0
  have hker_eq : (weightedGramOp s q β ζ -
      (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker =
      (-weightedGramOp s q β ζ -
        ((-gramEigVal s q β ζ 0 : ℝ) : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change weightedGramOp s q β ζ x - (gramEigVal s q β ζ 0 : ℂ) • x = 0 ↔
      -(weightedGramOp s q β ζ x) - ((-gramEigVal s q β ζ 0 : ℝ) : ℂ) • x = 0
    simp only [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    constructor <;> intro hx
    · exact neg_eq_zero.mp (by rw [← hx]; abel)
    · exact neg_eq_zero.mp (by rw [← hx]; abel)
  have hfin_ge : 1 ≤ Module.finrank ℂ (weightedGramOp s q β ζ -
      (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
    have he0_mem : e 0 ∈ (weightedGramOp s q β ζ -
        (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
      rw [LinearMap.mem_ker]
      change weightedGramOp s q β ζ (e 0) - (gramEigVal s q β ζ 0 : ℂ) • (e 0) = 0
      rw [he0_eig, sub_self]
    have hsp : Submodule.span ℂ {e 0} ≤ (weightedGramOp s q β ζ -
        (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0_mem)
    have hne : e 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he0_norm; norm_num at he0_norm
    have hdisc_mem : (-gramEigVal s q β ζ 0) ∈ ContinuousLinearMap.realDiscreteSpectrum
        (-weightedGramOp s q β ζ) :=
      (ContinuousLinearMap.mem_discreteEigenvaluesBelow_iff.mp hdisc).1
    have hfin_ker : FiniteDimensional ℂ (weightedGramOp s q β ζ -
        (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
      rw [hker_eq]
      exact ContinuousLinearMap.finiteDimensional_ker_of_mem_realDiscreteSpectrum hG_sa hdisc_mem
    have hle := Submodule.finrank_mono hsp
    rwa [finrank_span_singleton hne] at hle
  have hfin_le : Module.finrank ℂ (weightedGramOp s q β ζ -
      (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker ≤ 1 := by
    have hdisc_mem : (-gramEigVal s q β ζ 0) ∈ ContinuousLinearMap.realDiscreteSpectrum
        (-weightedGramOp s q β ζ) :=
      (ContinuousLinearMap.mem_discreteEigenvaluesBelow_iff.mp hdisc).1
    have hfin_ker : FiniteDimensional ℂ (weightedGramOp s q β ζ -
        (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
      rw [hker_eq]
      exact ContinuousLinearMap.finiteDimensional_ker_of_mem_realDiscreteSpectrum hG_sa hdisc_mem
    by_contra hgt
    push Not at hgt
    have hlt := ContinuousLinearMap.courantMinimax_lt_of_finrank_le
      (-weightedGramOp s q β ζ) hfin_ker (n := 1) hgt (c := -gramEigVal s q β ζ 1)
      fun x hx hx0 ↦ by
        rw [LinearMap.mem_ker] at hx
        have hGx : weightedGramOp s q β ζ x = (gramEigVal s q β ζ 0 : ℂ) • x :=
          sub_eq_zero.mp hx
        rw [neg_apply, inner_neg_left, hGx, inner_smul_left,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
        simp only [Complex.neg_re, Complex.re_ofReal_mul]
        norm_cast
        simp only [Complex.coe_algebraMap, Complex.ofReal_re]
        have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
        nlinarith [hgap]
    rw [← neg_neg ((-weightedGramOp s q β ζ).courantMinimax 1), ← gramEigVal_def] at hlt
    exact lt_irrefl _ hlt
  have hfin_eq : Module.finrank ℂ (weightedGramOp s q β ζ -
      (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker = 1 :=
    le_antisymm hfin_le hfin_ge
  let z : ℂ := ⟪e 0, unitSpikeVec s q β⟫_ℂ
  let ψ : L2Nat := if z = 0 then e 0 else (z / (‖z‖ : ℂ)) • e 0
  have hψ_norm : ‖ψ‖ = 1 := by
    dsimp only [ψ]
    split_ifs with hz
    · exact he0_norm
    · rw [norm_smul, he0_norm, mul_one, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hψ_eig : weightedGramOp s q β ζ ψ = (gramEigVal s q β ζ 0 : ℂ) • ψ := by
    dsimp only [ψ]
    split_ifs with hz
    · exact he0_eig
    · rw [map_smul, he0_eig, smul_comm]
  have hψ_inner : 0 ≤ (⟪ψ, unitSpikeVec s q β⟫_ℂ).re ∧ (⟪ψ, unitSpikeVec s q β⟫_ℂ).im = 0 := by
    by_cases hz : z = 0
    · have hz' : ⟪e 0, unitSpikeVec s q β⟫_ℂ = 0 := hz
      dsimp only [ψ]
      split_ifs
      rw [hz']; simp
    · have hinner_eq : ⟪ψ, unitSpikeVec s q β⟫_ℂ = (‖z‖ : ℂ) := by
        dsimp only [ψ]
        split_ifs
        rw [inner_smul_left, map_div₀, Complex.conj_ofReal]
        change ((starRingEnd ℂ) z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
        rw [div_mul_eq_mul_div, RCLike.conj_mul]
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        field_simp [hnz]
        rfl
      rw [hinner_eq]
      exact ⟨norm_nonneg z, Complex.ofReal_im _⟩
  exact ⟨hgap, hμ_pos, hdisc, hfin_eq, ⟨ψ, hψ_norm, hψ_eig, hψ_inner.1, hψ_inner.2⟩⟩

/-- **Top-eigenvector alignment (`\eqref{eq:psi-align}`):**
for any family of unit `\mu_1^{(q)}(\zeta)`-eigenvectors `\psi_1(\zeta)` phase-normalized so
`\langle \psi_1(\zeta), \widehat{\bm d}^{(q)} \rangle \ge 0`, one has
`\|(I - P)\psi_1(\zeta)\| \le \|\widetilde C^{(q)}(\zeta)\| / \mu_1^{(q)}(\zeta)`,
`L(\zeta)\|(I - P)\psi_1(\zeta)\|^2 \to 0`, and
`\psi_1(\zeta) \to \widehat{\bm d}^{(q)}` in `\ell^2` as `\zeta \uparrow \zeta_c`. -/
theorem eigvec_align_unitSpikeVec {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) (ψ : ℝ → L2Nat)
    (hψ_unit : ∀ᶠ ζ in 𝓝[<] zetaC s, ‖ψ ζ‖ = 1)
    (hψ_eig : ∀ᶠ ζ in 𝓝[<] zetaC s,
      weightedGramOp s q β ζ (ψ ζ) = (gramEigVal s q β ζ 0 : ℂ) • (ψ ζ))
    (hψ_re : ∀ᶠ ζ in 𝓝[<] zetaC s, 0 ≤ (⟪ψ ζ, unitSpikeVec s q β⟫_ℂ).re)
    (hψ_im : ∀ᶠ ζ in 𝓝[<] zetaC s, (⟪ψ ζ, unitSpikeVec s q β⟫_ℂ).im = 0) :
    (∀ᶠ ζ in 𝓝[<] zetaC s,
      ‖(1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)) (ψ ζ)‖ ≤
        ‖rankOneRemainderOp s q β ζ‖ / gramEigVal s q β ζ 0) ∧
    Tendsto (fun ζ : ℝ ↦
      logSpike s ζ * ‖(1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)) (ψ ζ)‖ ^ 2)
      (𝓝[<] zetaC s) (𝓝 0) ∧
    Tendsto (fun ζ : ℝ ↦ ‖ψ ζ - unitSpikeVec s q β‖) (𝓝[<] zetaC s) (𝓝 0) := by
  let dhat := unitSpikeVec s q β
  let P := ContinuousLinearMap.rankOneProj dhat
  let Q : L2Nat →L[ℂ] L2Nat := 1 - P
  have hd1 : ‖dhat‖ = 1 := norm_unitSpikeVec hs hq hβ
  have hQP : Q.comp P = 0 := by
    ext x
    rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, zero_apply,
      ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.rankOneProj_comp_self hd1, sub_self]
  obtain ⟨K_q, hKq, hbd⟩ := gramEigVal_succ_le hs hq hβ
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hμ_pos_ev : ∀ᶠ ζ in 𝓝[<] zetaC s, 0 < gramEigVal s q β ζ 0 :=
    (tendsto_gramEigVal_zero_atTop hs hq hβ).eventually (Filter.eventually_gt_atTop 0)
  have hpt_bd : ∀ᶠ ζ in 𝓝[<] zetaC s,
      ‖Q (ψ ζ)‖ ≤ ‖rankOneRemainderOp s q β ζ‖ / gramEigVal s q β ζ 0 := by
    filter_upwards [hψ_unit, hψ_eig, hμ_pos_ev] with ζ h1 heig hμ_pos
    have hId : (gramEigVal s q β ζ 0 : ℂ) • Q (ψ ζ) = Q (rankOneRemainderOp s q β ζ (ψ ζ)) := by
      have hQ_eig : Q (weightedGramOp s q β ζ (ψ ζ)) = (gramEigVal s q β ζ 0 : ℂ) • Q (ψ ζ) := by
        rw [heig, map_smul]
      have hQ_G : Q (weightedGramOp s q β ζ (ψ ζ)) = Q (rankOneRemainderOp s q β ζ (ψ ζ)) := by
        rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ, add_apply, smul_apply,
          map_add, map_smul, ← ContinuousLinearMap.comp_apply, hQP, zero_apply, smul_zero,
          zero_add]
      exact hQ_eig.symm.trans hQ_G
    have hnorm_eq : gramEigVal s q β ζ 0 * ‖Q (ψ ζ)‖ =
        ‖Q (rankOneRemainderOp s q β ζ (ψ ζ))‖ := by
      have h := congrArg norm hId
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos] using h
    have hle_rem : ‖Q (rankOneRemainderOp s q β ζ (ψ ζ))‖ ≤ ‖rankOneRemainderOp s q β ζ‖ := by
      calc
        ‖Q (rankOneRemainderOp s q β ζ (ψ ζ))‖ ≤ ‖rankOneRemainderOp s q β ζ (ψ ζ)‖ :=
          norm_sub_rankOneProj_le hd1 _
        _ ≤ ‖rankOneRemainderOp s q β ζ‖ * ‖ψ ζ‖ :=
          (rankOneRemainderOp s q β ζ).le_opNorm _
        _ = ‖rankOneRemainderOp s q β ζ‖ := by rw [h1, mul_one]
    rw [le_div_iff₀ hμ_pos, mul_comm, hnorm_eq]
    exact hle_rem
  have hlog_sq_lim : Tendsto (fun ζ : ℝ ↦ logSpike s ζ * ‖Q (ψ ζ)‖ ^ 2)
      (𝓝[<] zetaC s) (𝓝 0) := by
    have hΓ := spikeNormSq_pos hs hq hβ
    have hpos_ev : ∀ᶠ ζ in 𝓝[<] zetaC s,
        0 < logSpike s ζ ∧ (spikeNormSq s q β / 2) * logSpike s ζ ≤ gramEigVal s q β ζ 0 := by
      have hlog_big : ∀ᶠ ζ in 𝓝[<] zetaC s,
          max 1 (2 * K_q / spikeNormSq s q β) < logSpike s ζ :=
        (tendsto_logSpike_atTop hs).eventually
          (Filter.eventually_gt_atTop (max 1 (2 * K_q / spikeNormSq s q β)))
      filter_upwards [hmem, hlog_big] with ζ ⟨hζ0, hζ⟩ hlog_gt
      have hlog_pos : 0 < logSpike s ζ :=
        lt_of_le_of_lt (zero_le_one.trans (le_max_left _ _)) hlog_gt
      have hbd0 := gramEigVal_zero_bound hs hq hβ hζ0.le hζ
      have hrem := (hbd ζ hζ0.le hζ).1
      have hKq_le : K_q ≤ (spikeNormSq s q β / 2) * logSpike s ζ := by
        have h1 : 2 * K_q / spikeNormSq s q β < logSpike s ζ :=
          lt_of_le_of_lt (le_max_right _ _) hlog_gt
        have h2 := (div_lt_iff₀ hΓ).mp h1
        linarith
      refine ⟨hlog_pos, ?_⟩
      linarith [(abs_le.mp hbd0).1]
    have hupper : Tendsto (fun ζ : ℝ ↦ (4 * K_q ^ 2 / spikeNormSq s q β ^ 2) / logSpike s ζ)
        (𝓝[<] zetaC s) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_logSpike_atTop hs)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
      exact mul_nonneg (logSpike_nonneg hs hζ0.le hζ) (sq_nonneg _)
    · filter_upwards [hmem, hpt_bd, hpos_ev] with ζ ⟨hζ0, hζ⟩ hQ_bd ⟨hlog_pos, hμ_lo⟩
      have hμ_pos : 0 < gramEigVal s q β ζ 0 :=
        lt_of_lt_of_le (mul_pos (half_pos hΓ) hlog_pos) hμ_lo
      have hQ_Kq : ‖Q (ψ ζ)‖ ≤ K_q / ((spikeNormSq s q β / 2) * logSpike s ζ) := by
        calc
          ‖Q (ψ ζ)‖ ≤ ‖rankOneRemainderOp s q β ζ‖ / gramEigVal s q β ζ 0 := hQ_bd
          _ ≤ K_q / ((spikeNormSq s q β / 2) * logSpike s ζ) := by
              have hrem := (hbd ζ hζ0.le hζ).1
              have hlo_pos : 0 < (spikeNormSq s q β / 2) * logSpike s ζ :=
                mul_pos (half_pos hΓ) hlog_pos
              exact div_le_div₀ hKq.le hrem hlo_pos hμ_lo
      have hQ_sq : ‖Q (ψ ζ)‖ ^ 2 ≤
          (4 * K_q ^ 2 / spikeNormSq s q β ^ 2) / logSpike s ζ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hQ_Kq 2
        refine h1.trans_eq ?_
        field_simp [hΓ.ne', hlog_pos.ne']
        ring
      calc
        logSpike s ζ * ‖Q (ψ ζ)‖ ^ 2
          ≤ logSpike s ζ * ((4 * K_q ^ 2 / spikeNormSq s q β ^ 2) / logSpike s ζ ^ 2) := by
              gcongr
        _ = (4 * K_q ^ 2 / spikeNormSq s q β ^ 2) / logSpike s ζ := by
              field_simp [hlog_pos.ne']
  have hQ_lim : Tendsto (fun ζ : ℝ ↦ ‖Q (ψ ζ)‖) (𝓝[<] zetaC s) (𝓝 0) := by
    have hupper : Tendsto (fun ζ : ℝ ↦ K_q / gramEigVal s q β ζ 0) (𝓝[<] zetaC s) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_gramEigVal_zero_atTop hs hq hβ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [hmem, hpt_bd, hμ_pos_ev] with ζ ⟨hζ0, hζ⟩ hQ_bd hμ_pos
    exact hQ_bd.trans (div_le_div_of_nonneg_right (hbd ζ hζ0.le hζ).1 hμ_pos.le)
  have hψ_lim : Tendsto (fun ζ : ℝ ↦ ‖ψ ζ - dhat‖) (𝓝[<] zetaC s) (𝓝 0) := by
    have hupper : Tendsto (fun ζ : ℝ ↦ Real.sqrt 2 * ‖Q (ψ ζ)‖) (𝓝[<] zetaC s) (𝓝 0) := by
      simpa only [mul_zero] using hQ_lim.const_mul (Real.sqrt 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [hψ_unit, hψ_re, hψ_im] with ζ h1 hre him
    have hsq := (norm_sub_unit_sq_eq_of_inner_nonneg hd1 h1 hre him).2.2
    have hsq' : ‖ψ ζ - dhat‖ ^ 2 ≤ (Real.sqrt 2 * ‖Q (ψ ζ)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hsq
    exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
  exact ⟨hpt_bd, hlog_sq_lim, hψ_lim⟩

/-- **Refined stiff-eigenvalue asymptotic (`\eqref{eq:mu1-asymp}`):**
`\mu_1^{(q)}(\zeta) - \Gamma^{(q)} L(\zeta) \to
\langle \widetilde{\bm d}^{(q)}, R_*^{(q)} \widetilde{\bm d}^{(q)} \rangle_{\mathrm{re}} /
\|\widetilde{\bm d}^{(q)}\|_{\ell^2}^2` as `\zeta \uparrow \zeta_c`. -/
theorem gramEigVal_zero_asymp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ 0 - spikeNormSq s q β * logSpike s ζ)
      (𝓝[<] zetaC s)
      (𝓝 ((⟪weightedSpikeVec s q β,
        remLimitOp s q β (weightedSpikeVec s q β)⟫_ℂ).re / spikeNormSq s q β)) := by
  classical
  let dhat := unitSpikeVec s q β
  let P := ContinuousLinearMap.rankOneProj dhat
  let Q : L2Nat →L[ℂ] L2Nat := 1 - P
  have hd1 : ‖dhat‖ = 1 := norm_unitSpikeVec hs hq hβ
  have hΓ : 0 < spikeNormSq s q β := spikeNormSq_pos hs hq hβ
  have hlam_eq : (⟪weightedSpikeVec s q β,
        remLimitOp s q β (weightedSpikeVec s q β)⟫_ℂ).re / spikeNormSq s q β =
      (⟪dhat, remLimitOp s q β dhat⟫_ℂ).re := by
    dsimp only [dhat]
    rw [unitSpikeVec_def, inner_smul_left, map_smul, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul,
      inv_pow, ← spikeNormSq_def, div_eq_inv_mul]
  rw [hlam_eq]
  have hev_ex := gramEigVal_zero_simple_eventually hs hq hβ
  let ψ : ℝ → L2Nat := fun ζ ↦
    if h : ∃ v : L2Nat, ‖v‖ = 1 ∧
        weightedGramOp s q β ζ v = (gramEigVal s q β ζ 0 : ℂ) • v ∧
        0 ≤ (⟪v, dhat⟫_ℂ).re ∧ (⟪v, dhat⟫_ℂ).im = 0
    then h.choose else dhat
  have hψ_spec : ∀ᶠ ζ in 𝓝[<] zetaC s,
      ‖ψ ζ‖ = 1 ∧
      weightedGramOp s q β ζ (ψ ζ) = (gramEigVal s q β ζ 0 : ℂ) • (ψ ζ) ∧
      0 ≤ (⟪ψ ζ, dhat⟫_ℂ).re ∧
      (⟪ψ ζ, dhat⟫_ℂ).im = 0 := by
    filter_upwards [hev_ex] with ζ h
    have hex : ∃ v : L2Nat, ‖v‖ = 1 ∧
        weightedGramOp s q β ζ v = (gramEigVal s q β ζ 0 : ℂ) • v ∧
        0 ≤ (⟪v, dhat⟫_ℂ).re ∧ (⟪v, dhat⟫_ℂ).im = 0 := h.2.2.2.2
    dsimp only [ψ]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  have hψ_unit : ∀ᶠ ζ in 𝓝[<] zetaC s, ‖ψ ζ‖ = 1 :=
    hψ_spec.mono fun _ h ↦ h.1
  have hψ_eig : ∀ᶠ ζ in 𝓝[<] zetaC s,
      weightedGramOp s q β ζ (ψ ζ) = (gramEigVal s q β ζ 0 : ℂ) • (ψ ζ) :=
    hψ_spec.mono fun _ h ↦ h.2.1
  have hψ_re : ∀ᶠ ζ in 𝓝[<] zetaC s, 0 ≤ (⟪ψ ζ, dhat⟫_ℂ).re :=
    hψ_spec.mono fun _ h ↦ h.2.2.1
  have hψ_im : ∀ᶠ ζ in 𝓝[<] zetaC s, (⟪ψ ζ, dhat⟫_ℂ).im = 0 :=
    hψ_spec.mono fun _ h ↦ h.2.2.2
  obtain ⟨_, hlog_sq_lim, hψ_lim⟩ :=
    eigvec_align_unitSpikeVec hs hq hβ ψ hψ_unit hψ_eig hψ_re hψ_im
  have hterm1 : Tendsto (fun ζ : ℝ ↦
      -(spikeNormSq s q β * (logSpike s ζ * ‖Q (ψ ζ)‖ ^ 2)))
      (𝓝[<] zetaC s) (𝓝 0) := by
    simpa only [mul_zero, neg_zero] using (hlog_sq_lim.const_mul (spikeNormSq s q β)).neg
  have hterm2 : Tendsto (fun ζ : ℝ ↦
      (⟪ψ ζ, rankOneRemainderOp s q β ζ (ψ ζ)⟫_ℂ).re)
      (𝓝[<] zetaC s) (𝓝 (⟪dhat, remLimitOp s q β dhat⟫_ℂ).re) := by
    have hψ_tendsto : Tendsto ψ (𝓝[<] zetaC s) (𝓝 dhat) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hψ_lim
    have hC_tendsto : Tendsto (rankOneRemainderOp s q β) (𝓝[<] zetaC s) (𝓝 (remLimitOp s q β)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_rankOneRemainderOp_norm hs hq hβ)
    have hact : Tendsto (fun ζ : ℝ ↦ rankOneRemainderOp s q β ζ (ψ ζ)) (𝓝[<] zetaC s)
        (𝓝 (remLimitOp s q β dhat)) := by
      have hpair : Tendsto (fun ζ : ℝ ↦ (rankOneRemainderOp s q β ζ, ψ ζ))
          (𝓝[<] zetaC s) (𝓝 (remLimitOp s q β, dhat)) := hC_tendsto.prodMk_nhds hψ_tendsto
      have hcont : Continuous (fun p : (L2Nat →L[ℂ] L2Nat) × L2Nat ↦ p.1 p.2) :=
        isBoundedBilinearMap_apply.continuous
      exact hcont.continuousAt.tendsto.comp hpair
    exact Complex.continuous_re.continuousAt.tendsto.comp (hψ_tendsto.inner hact)
  have htot : Tendsto (fun ζ : ℝ ↦
      -(spikeNormSq s q β * (logSpike s ζ * ‖Q (ψ ζ)‖ ^ 2)) +
        (⟪ψ ζ, rankOneRemainderOp s q β ζ (ψ ζ)⟫_ℂ).re)
      (𝓝[<] zetaC s) (𝓝 (⟪dhat, remLimitOp s q β dhat⟫_ℂ).re) := by
    simpa only [zero_add] using hterm1.add hterm2
  refine htot.congr' ?_
  filter_upwards [hψ_unit, hψ_eig, hψ_re, hψ_im] with ζ h1 heig hre him
  have hpyth := (norm_sub_unit_sq_eq_of_inner_nonneg hd1 h1 hre him).2.1
  have hinner_dψ : ⟪dhat, ψ ζ⟫_ℂ = ((⟪ψ ζ, dhat⟫_ℂ).re : ℂ) := by
    have hconj : ⟪dhat, ψ ζ⟫_ℂ = starRingEnd ℂ ⟪ψ ζ, dhat⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj]
    exact Complex.ext (Complex.conj_re _)
      (by rw [Complex.conj_im, him, neg_zero, Complex.ofReal_im])
  have hμ_eq : gramEigVal s q β ζ 0 =
      (⟪ψ ζ, weightedGramOp s q β ζ (ψ ζ)⟫_ℂ).re := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    simp
  have hP_re : (⟪ψ ζ, ContinuousLinearMap.rankOneProj dhat (ψ ζ)⟫_ℂ).re =
      (⟪ψ ζ, dhat⟫_ℂ).re ^ 2 := by
    rw [ContinuousLinearMap.rankOneProj_apply, inner_smul_right, hinner_dψ]
    simp [Complex.mul_re, sq]
  have hG_eq : (⟪ψ ζ, weightedGramOp s q β ζ (ψ ζ)⟫_ℂ).re =
      spikeNormSq s q β * logSpike s ζ * (⟪ψ ζ, dhat⟫_ℂ).re ^ 2 +
        (⟪ψ ζ, rankOneRemainderOp s q β ζ (ψ ζ)⟫_ℂ).re := by
    rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ, add_apply, smul_apply,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hP_re]
  rw [hμ_eq, hG_eq]
  have ha_sq : (⟪ψ ζ, dhat⟫_ℂ).re ^ 2 = 1 - ‖Q (ψ ζ)‖ ^ 2 := by linarith
  rw [ha_sq]
  ring

end

end Papers.arxiv_2603_23424
