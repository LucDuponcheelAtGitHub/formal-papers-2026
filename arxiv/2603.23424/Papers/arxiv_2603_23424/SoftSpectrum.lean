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

public import Papers.arxiv_2603_23424.SpectralAsymptotics
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Soft-Spectrum Convergence and Theorem A

This module formalizes Proposition `\ref{prop:soft-spectrum-convergence}`
(`sections/regime-i.tex`) and Theorem `\ref{thm:A}` (together with Remark
`\ref{rem:grunsky-contrast}` context in `sections/intro.tex`) for Oleg Alekseev,
*Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* The closed orthogonal complement `SpikeOrth` (`(\widetilde{\bm d}^{(q)})^\perp`),
  infinite-dimensionality `not_finiteDimensional_spikeOrth`, and the compressed limiting
  operator `compressedLimitSubOp` (`\widetilde C^{(q)}_{*,\perp}`) on `SpikeOrth` as well as its
  full-space compression `compressedLimitOp` (`Q \widetilde C^{(q)}_* Q`).
* Positive semidefiniteness, self-adjointness, compactness, and ordered nonnegative eigenvalues
  `softLimitEigVal` (`\mu_{n+2,*}^{(q)}`) of `compressedLimitSubOp`.
* Eigenvalue-deflation identity relating `courantMinimax (-Q_\zeta \widetilde G^{(q)}(\zeta)
  Q_\zeta) n` to `courantMinimax (-\widetilde G^{(q)}(\zeta)) (n + 1)` and compression convergence
  `Q_\zeta \widetilde G^{(q)}(\zeta) Q_\zeta \to Q \widetilde C^{(q)}_* Q`.
* Proposition `\ref{prop:soft-spectrum-convergence}` (`prop_soft_spectrum_convergence`):
  `\mu_{n+2}^{(q)}(\zeta) \to \mu_{n+2,*}^{(q)}` as `\zeta \uparrow \zeta_c`.
* Main Theorem A (`thm_A`): full rank-one logarithmic instability package for both
  `\widetilde G^{(q)}(\zeta)` and `\widetilde H^{(q)}(\zeta)`.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Compressed limit operator on the spike orthogonal complement -/

/-- Orthogonal complement `(\widetilde{\bm d}^{(q)})^\perp =
(\mathbb C \widehat{\bm d}^{(q)})^\perp` inside `L2Nat`. -/
abbrev SpikeOrth (s q : ℕ) (β : ℝ) : Submodule ℂ L2Nat :=
  (Submodule.span ℂ {unitSpikeVec s q β})ᗮ

theorem SpikeOrth_def (s q : ℕ) (β : ℝ) :
    SpikeOrth s q β = (Submodule.span ℂ {unitSpikeVec s q β})ᗮ :=
  rfl

private lemma mem_span_singleton_orth_iff {u x : L2Nat} :
    x ∈ (Submodule.span ℂ {u})ᗮ ↔ ⟪u, x⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    exact h u (Submodule.subset_span (Set.mem_singleton u))
  · intro h y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, h, mul_zero]

private lemma isSelfAdjoint_one_sub_rankOneProj {u : L2Nat} :
    IsSelfAdjoint ((1 : L2Nat →L[ℂ] L2Nat) - ContinuousLinearMap.rankOneProj u) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪(1 - ContinuousLinearMap.rankOneProj u) x, y⟫_ℂ =
    ⟪x, (1 - ContinuousLinearMap.rankOneProj u) y⟫_ℂ
  simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.rankOneProj_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  rw [inner_conj_symm x u, mul_comm ⟪x, u⟫_ℂ ⟪u, y⟫_ℂ]

private lemma inner_one_sub_rankOneProj_left {u a b : L2Nat} :
    ⟪(1 - ContinuousLinearMap.rankOneProj u) a, b⟫_ℂ =
      ⟪a, (1 - ContinuousLinearMap.rankOneProj u) b⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_one_sub_rankOneProj (u := u)) a b

private lemma norm_one_sub_rankOneProj_le {u : L2Nat} (hu : ‖u‖ = 1) :
    ‖(1 : L2Nat →L[ℂ] L2Nat) - ContinuousLinearMap.rankOneProj u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_sub_rankOneProj_le hu x

private lemma rankOneProj_comp_one_sub {u : L2Nat} (hu : ‖u‖ = 1) :
    (ContinuousLinearMap.rankOneProj u).comp
        ((1 : L2Nat →L[ℂ] L2Nat) - ContinuousLinearMap.rankOneProj u) = 0 := by
  ext x
  rw [ContinuousLinearMap.comp_apply, zero_apply, sub_apply, one_apply_eq_self, map_sub,
    ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.rankOneProj_comp_self hu, sub_self]

private lemma one_sub_rankOneProj_apply_eq_self {u x : L2Nat}
    (hx : x ∈ (Submodule.span ℂ {u})ᗮ) :
    ((1 : L2Nat →L[ℂ] L2Nat) - ContinuousLinearMap.rankOneProj u) x = x := by
  rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.rankOneProj_apply,
    mem_span_singleton_orth_iff.mp hx, zero_smul, sub_zero]

private lemma isSelfAdjoint_neg_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (-T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro x y
  change ⟪-(T x), y⟫_ℂ = ⟪x, -(T y)⟫_ℂ
  rw [inner_neg_left, inner_neg_right]
  exact congrArg Neg.neg (hT x y)

/-- `SpikeOrth s q β` is infinite-dimensional. -/
theorem not_finiteDimensional_spikeOrth (s q : ℕ) (β : ℝ) :
    ¬ FiniteDimensional ℂ (SpikeOrth s q β) := by
  intro hfin
  let L : Submodule ℂ L2Nat := Submodule.span ℂ {unitSpikeVec s q β}
  have hL_fin : FiniteDimensional ℂ L :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
  have hc := Submodule.isCompl_orthogonal (K := L)
  have htop : L ⊔ SpikeOrth s q β = ⊤ := hc.codisjoint.eq_top
  have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ L2Nat) := by
    rw [← htop]
    exact Submodule.finiteDimensional_sup L (SpikeOrth s q β)
  exact not_finiteDimensional_L2Nat
    (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := L2Nat)))

/-- Projection `Q := I - \widehat{\bm d}^{(q)} \otimes (\widehat{\bm d}^{(q)})^*` onto
`SpikeOrth s q β`. -/
def spikeOrthProj (s q : ℕ) (β : ℝ) : L2Nat →L[ℂ] L2Nat :=
  1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)

theorem spikeOrthProj_def (s q : ℕ) (β : ℝ) :
    spikeOrthProj s q β = 1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β) :=
  rfl

theorem spikeOrthProj_mem_spikeOrth {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) (x : L2Nat) : spikeOrthProj s q β x ∈ SpikeOrth s q β := by
  rw [SpikeOrth_def, Submodule.mem_orthogonal]
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [inner_smul_left, spikeOrthProj_def,
    inner_rankOneProj_orth_eq_zero (norm_unitSpikeVec hs hq hβ), mul_zero]

/-- Full-space compressed limiting remainder `Q \widetilde C_*^{(q)} Q` on `L2Nat`. -/
def compressedLimitOp (s q : ℕ) (β : ℝ) : L2Nat →L[ℂ] L2Nat :=
  (spikeOrthProj s q β).comp ((remLimitOp s q β).comp (spikeOrthProj s q β))

theorem compressedLimitOp_def (s q : ℕ) (β : ℝ) :
    compressedLimitOp s q β =
      (spikeOrthProj s q β).comp ((remLimitOp s q β).comp (spikeOrthProj s q β)) :=
  rfl

/-- Restricted compressed limit operator `\widetilde C^{(q)}_{*,\perp} :=
Q \widetilde C_*^{(q)} Q|_{(\widetilde{\bm d}^{(q)})^\perp}` acting on `SpikeOrth s q β`
(`\label{prop:soft-spectrum-convergence}`). -/
def compressedLimitSubOp (s q : ℕ) (β : ℝ) : SpikeOrth s q β →L[ℂ] SpikeOrth s q β :=
  if h : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β then
    ((spikeOrthProj s q β).codRestrict (SpikeOrth s q β)
      (spikeOrthProj_mem_spikeOrth h.1 h.2.1 h.2.2)).comp
      ((remLimitOp s q β).comp (SpikeOrth s q β).subtypeL)
  else 0

theorem compressedLimitSubOp_coe_apply {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    (v : SpikeOrth s q β) :
    (compressedLimitSubOp s q β v : L2Nat) = spikeOrthProj s q β (remLimitOp s q β v.1) := by
  have hcond : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β := ⟨hs, hq, hβ⟩
  rw [compressedLimitSubOp]
  split_ifs
  rfl

theorem compressedLimitSubOp_coe_eq_compressedLimitOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) (v : SpikeOrth s q β) :
    (compressedLimitSubOp s q β v : L2Nat) = compressedLimitOp s q β v.1 := by
  rw [compressedLimitSubOp_coe_apply hs hq hβ v, compressedLimitOp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, spikeOrthProj_def,
    one_sub_rankOneProj_apply_eq_self v.2]

theorem isSelfAdjoint_compressedLimitOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    IsSelfAdjoint (compressedLimitOp s q β) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hR : ∀ a b : L2Nat, ⟪remLimitOp s q β a, b⟫_ℂ = ⟪a, remLimitOp s q β b⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_remLimitOp hs hq hβ)
  change ⟪compressedLimitOp s q β x, y⟫_ℂ = ⟪x, compressedLimitOp s q β y⟫_ℂ
  rw [compressedLimitOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, spikeOrthProj_def]
  rw [inner_one_sub_rankOneProj_left, hR, ← inner_one_sub_rankOneProj_left]

theorem isCompactOperator_compressedLimitOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    IsCompactOperator (compressedLimitOp s q β) := by
  rw [compressedLimitOp_def]
  exact ((isCompactOperator_remLimitOp hs hq hβ).comp_clm (spikeOrthProj s q β)).clm_comp
    (spikeOrthProj s q β)

theorem isSelfAdjoint_compressedLimitSubOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    IsSelfAdjoint (compressedLimitSubOp s q β) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  have hR : ∀ a b : L2Nat, ⟪remLimitOp s q β a, b⟫_ℂ = ⟪a, remLimitOp s q β b⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_remLimitOp hs hq hβ)
  change ⟪(compressedLimitSubOp s q β u : L2Nat), v.1⟫_ℂ =
    ⟪u.1, (compressedLimitSubOp s q β v : L2Nat)⟫_ℂ
  rw [compressedLimitSubOp_coe_apply hs hq hβ u, compressedLimitSubOp_coe_apply hs hq hβ v,
    spikeOrthProj_def]
  calc
    ⟪(1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)) (remLimitOp s q β u.1), v.1⟫_ℂ
      = ⟪remLimitOp s q β u.1,
          (1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)) v.1⟫_ℂ :=
          inner_one_sub_rankOneProj_left
    _ = ⟪remLimitOp s q β u.1, v.1⟫_ℂ := by rw [one_sub_rankOneProj_apply_eq_self v.2]
    _ = ⟪u.1, remLimitOp s q β v.1⟫_ℂ := hR _ _
    _ = ⟪(1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)) u.1,
          remLimitOp s q β v.1⟫_ℂ := by rw [one_sub_rankOneProj_apply_eq_self u.2]
    _ = ⟪u.1, (1 - ContinuousLinearMap.rankOneProj (unitSpikeVec s q β))
          (remLimitOp s q β v.1)⟫_ℂ := inner_one_sub_rankOneProj_left

theorem isCompactOperator_compressedLimitSubOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    IsCompactOperator (compressedLimitSubOp s q β) := by
  have hcond : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β := ⟨hs, hq, hβ⟩
  rw [compressedLimitSubOp]
  split_ifs
  have h1 : IsCompactOperator
      ((remLimitOp s q β).comp (SpikeOrth s q β).subtypeL) :=
    (isCompactOperator_remLimitOp hs hq hβ).comp_clm (SpikeOrth s q β).subtypeL
  exact h1.clm_comp ((spikeOrthProj s q β).codRestrict (SpikeOrth s q β)
    (spikeOrthProj_mem_spikeOrth hs hq hβ))

theorem re_inner_compressedLimitSubOp_nonneg {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) (v : SpikeOrth s q β) :
    0 ≤ (⟪compressedLimitSubOp s q β v, v⟫_ℂ).re := by
  have hv_inner : ⟪compressedLimitSubOp s q β v, v⟫_ℂ = ⟪remLimitOp s q β v.1, v.1⟫_ℂ := by
    change ⟪(compressedLimitSubOp s q β v : L2Nat), v.1⟫_ℂ = ⟪remLimitOp s q β v.1, v.1⟫_ℂ
    rw [compressedLimitSubOp_coe_apply hs hq hβ v, spikeOrthProj_def,
      inner_one_sub_rankOneProj_left, one_sub_rankOneProj_apply_eq_self v.2]
  rw [hv_inner]
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hlim_op : Tendsto (rankOneRemainderOp s q β) (𝓝[<] zetaC s) (𝓝 (remLimitOp s q β)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_rankOneRemainderOp_norm hs hq hβ)
  have hlim_re : Tendsto (fun ζ : ℝ ↦ (⟪rankOneRemainderOp s q β ζ v.1, v.1⟫_ℂ).re)
      (𝓝[<] zetaC s) (𝓝 (⟪remLimitOp s q β v.1, v.1⟫_ℂ).re) := by
    have heval : Tendsto (fun ζ : ℝ ↦ rankOneRemainderOp s q β ζ v.1)
        (𝓝[<] zetaC s) (𝓝 (remLimitOp s q β v.1)) :=
      (ContinuousLinearMap.apply ℂ L2Nat v.1).continuous.continuousAt.tendsto.comp hlim_op
    exact Complex.continuous_re.continuousAt.tendsto.comp (heval.inner tendsto_const_nhds)
  refine ge_of_tendsto hlim_re ?_
  filter_upwards [hmem] with ζ _
  have hP0 : ContinuousLinearMap.rankOneProj (unitSpikeVec s q β) v.1 = 0 := by
    rw [ContinuousLinearMap.rankOneProj_apply, mem_span_singleton_orth_iff.mp v.2, zero_smul]
  have hC_eq : rankOneRemainderOp s q β ζ v.1 = weightedGramOp s q β ζ v.1 := by
    rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ, add_apply, smul_apply,
      hP0, smul_zero, zero_add]
  rw [hC_eq]
  exact re_inner_weightedGramOp_nonneg s q β ζ v.1

/-- `(n + 2)`-nd limiting soft eigenvalue `\mu_{n+2,*}^{(q)} \ge 0` of
`\widetilde C^{(q)}_{*,\perp}` (0-indexed: `n = 0` is `\mu_{2,*}^{(q)}`,
`\label{prop:soft-spectrum-convergence}`). -/
def softLimitEigVal (s q : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  -ContinuousLinearMap.courantMinimax (-compressedLimitSubOp s q β) n

theorem softLimitEigVal_def (s q : ℕ) (β : ℝ) (n : ℕ) :
    softLimitEigVal s q β n =
      -ContinuousLinearMap.courantMinimax (-compressedLimitSubOp s q β) n :=
  rfl

theorem softLimitEigVal_antitone (s q : ℕ) (β : ℝ) :
    Antitone (softLimitEigVal s q β) :=
  fun _ _ hmn ↦ neg_le_neg (ContinuousLinearMap.courantMinimax_mono_index _ hmn)

theorem softLimitEigVal_nonneg {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) :
    0 ≤ softLimitEigVal s q β n := by
  have : CompleteSpace (SpikeOrth s q β) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hsa : IsSelfAdjoint (-compressedLimitSubOp s q β) :=
    isSelfAdjoint_neg_clm (isSelfAdjoint_compressedLimitSubOp hs hq hβ)
  have hEss : ContinuousLinearMap.essentialInf (-compressedLimitSubOp s q β) = 0 :=
    essentialInf_neg_of_isCompactOperator (not_finiteDimensional_spikeOrth s q β)
      (isCompactOperator_compressedLimitSubOp hs hq hβ)
  have hle : ContinuousLinearMap.courantMinimax (-compressedLimitSubOp s q β) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      (not_finiteDimensional_spikeOrth s q β) hsa n).trans_eq hEss
  rw [softLimitEigVal_def]
  linarith

/-! ### Comparison of minimax spectra on `SpikeOrth` and on `L2Nat` -/

private lemma spec_neg_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (ν : ℝ) :
    ν ∈ ContinuousLinearMap.realSpectrum (-T) ↔ -(ν : ℂ) ∈ spectrum ℂ T := by
  rw [ContinuousLinearMap.mem_realSpectrum_iff, spectrum.mem_iff, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  have heq : (-(ν : ℂ) • (1 : H →L[ℂ] H) - T) = -((ν : ℂ) • (1 : H →L[ℂ] H) - (-T)) := by
    simp [neg_smul, sub_eq_add_neg]; abel
  rw [heq, IsUnit.neg_iff]

private lemma ker_neg_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (ν : ℝ) :
    ((-T) - (ν : ℂ) • (1 : H →L[ℂ] H)).ker = (T - (-(ν : ℂ)) • (1 : H →L[ℂ] H)).ker := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change -(T x) - (ν : ℂ) • x = 0 ↔ T x - (-(ν : ℂ)) • x = 0
  rw [neg_smul, sub_neg_eq_add]
  constructor <;> intro hx
  · exact neg_eq_zero.mp (by rw [← hx]; abel)
  · exact neg_eq_zero.mp (by rw [← hx]; abel)

private lemma mem_realSpectrum_iff_ker_ne_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hEss : ContinuousLinearMap.essentialInf A = 0)
    {ν : ℝ} (hν : ν < 0) :
    ν ∈ ContinuousLinearMap.realSpectrum A ↔
      (A - (ν : ℂ) • (1 : H →L[ℂ] H)).ker ≠ ⊥ := by
  constructor
  · intro hspec
    have hlt : ν < ContinuousLinearMap.essentialInf A := hEss ▸ hν
    have hnot_ess : ν ∉ ContinuousLinearMap.realEssentialSpectrum A := fun h ↦ by
      have hle := (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hH hA).2 h
      linarith
    have hdisc : ν ∈ ContinuousLinearMap.realDiscreteSpectrum A := by
      rw [ContinuousLinearMap.realDiscreteSpectrum_eq_sdiff]
      exact ⟨hspec, hnot_ess⟩
    exact Submodule.nontrivial_iff_ne_bot.mp
      (ContinuousLinearMap.nontrivial_ker_of_mem_realDiscreteSpectrum hA hdisc)
  · intro hne
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [ContinuousLinearMap.mem_realSpectrum_iff, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one]
    rintro ⟨u, hu⟩
    have h0 : ((ν : ℂ) • (1 : H →L[ℂ] H) - A) v = 0 := by
      have hv' : A v - (ν : ℂ) • v = 0 := by simpa [LinearMap.mem_ker] using hv_ker
      change (ν : ℂ) • v - A v = 0
      rw [← neg_sub, hv', neg_zero]
    have hinv : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) v) = v :=
      congrArg (fun f : H →L[ℂ] H ↦ f v) u.inv_val
    rw [hu, h0, map_zero] at hinv
    exact hv0 hinv.symm

private lemma courantMinimax_neg_compressedLimitOp_eq {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ContinuousLinearMap.courantMinimax (-compressedLimitOp s q β) n =
      ContinuousLinearMap.courantMinimax (-compressedLimitSubOp s q β) n := by
  have : CompleteSpace (SpikeOrth s q β) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let T := compressedLimitOp s q β
  let Tsub := compressedLimitSubOp s q β
  have hT_sa : IsSelfAdjoint (-T) :=
    isSelfAdjoint_neg_clm (isSelfAdjoint_compressedLimitOp hs hq hβ)
  have hTsub_sa : IsSelfAdjoint (-Tsub) :=
    isSelfAdjoint_neg_clm (isSelfAdjoint_compressedLimitSubOp hs hq hβ)
  have hEssT : ContinuousLinearMap.essentialInf (-T) = 0 :=
    essentialInf_neg_of_isCompactOperator not_finiteDimensional_L2Nat
      (isCompactOperator_compressedLimitOp hs hq hβ)
  have hEssTsub : ContinuousLinearMap.essentialInf (-Tsub) = 0 :=
    essentialInf_neg_of_isCompactOperator (not_finiteDimensional_spikeOrth s q β)
      (isCompactOperator_compressedLimitSubOp hs hq hβ)
  have hker_iso : ∀ lam : ℂ, lam ≠ 0 →
      (Tsub - lam • (1 : SpikeOrth s q β →L[ℂ] SpikeOrth s q β)).ker ≃ₗ[ℂ]
        (T - lam • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
    intro lam hlam
    refine
      { toFun := fun w ↦ ⟨w.1.1, by
          have hw : Tsub w.1 = lam • w.1 := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using w.2)
          rw [LinearMap.mem_ker]
          change T w.1.1 - lam • w.1.1 = 0
          rw [← compressedLimitSubOp_coe_eq_compressedLimitOp hs hq hβ w.1, hw]
          simp⟩
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl
        invFun := fun v ↦ by
          have hv : T v.1 = lam • v.1 := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using v.2)
          have hv_mem : v.1 ∈ SpikeOrth s q β := by
            have hP0 : ContinuousLinearMap.rankOneProj (unitSpikeVec s q β) v.1 = 0 := by
              have hPT : (ContinuousLinearMap.rankOneProj (unitSpikeVec s q β)).comp T = 0 := by
                ext x
                dsimp only [T]
                rw [ContinuousLinearMap.comp_apply, zero_apply,
                  compressedLimitOp_def, ContinuousLinearMap.comp_apply,
                  ContinuousLinearMap.comp_apply, spikeOrthProj_def,
                  ← ContinuousLinearMap.comp_apply,
                  rankOneProj_comp_one_sub (norm_unitSpikeVec hs hq hβ), zero_apply]
              have h1 : lam • ContinuousLinearMap.rankOneProj (unitSpikeVec s q β) v.1 = 0 := by
                rw [← map_smul, ← hv, ← ContinuousLinearMap.comp_apply, hPT, zero_apply]
              exact (smul_eq_zero.mp h1).resolve_left hlam
            rw [SpikeOrth_def, mem_span_singleton_orth_iff]
            have hnorm := congrArg norm hP0
            rw [ContinuousLinearMap.rankOneProj_apply, norm_smul,
              norm_unitSpikeVec hs hq hβ, mul_one, norm_zero, norm_eq_zero] at hnorm
            exact hnorm
          exact ⟨⟨v.1, hv_mem⟩, by
            rw [LinearMap.mem_ker]
            refine Subtype.ext ?_
            change ((Tsub ⟨v.1, hv_mem⟩ : SpikeOrth s q β) : L2Nat) - lam • v.1 = 0
            rw [compressedLimitSubOp_coe_eq_compressedLimitOp hs hq hβ, hv, sub_self]⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  have hfinrank_eq : ∀ a : ℝ, a < 0 →
      Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-T) hT_sa a) =
        Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-Tsub) hTsub_sa a) := by
    intro a ha
    have haT : a < ContinuousLinearMap.essentialInf (-T) := hEssT ▸ ha
    have haSub : a < ContinuousLinearMap.essentialInf (-Tsub) := hEssTsub ▸ ha
    have hgapT : ∀ μ ∈ ContinuousLinearMap.realEssentialSpectrum (-T), a < μ := fun _ hμ ↦
      haT.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
        not_finiteDimensional_L2Nat hT_sa).2 hμ)
    have hgapSub : ∀ μ ∈ ContinuousLinearMap.realEssentialSpectrum (-Tsub), a < μ := fun _ hμ ↦
      haSub.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
        (not_finiteDimensional_spikeOrth s q β) hTsub_sa).2 hμ)
    have hker_eq : ∀ ν : ℝ, ν < a →
        Module.finrank ℂ ((-T) - (ν : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker =
          Module.finrank ℂ ((-Tsub) - (ν : ℂ) •
            (1 : SpikeOrth s q β →L[ℂ] SpikeOrth s q β)).ker := by
      intro ν hνa
      have hne : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hνa.trans ha).ne)
      rw [ker_neg_eq T ν, ker_neg_eq Tsub ν]
      exact (hker_iso (-(ν : ℂ)) hne).finrank_eq.symm
    have hset_eq : ContinuousLinearMap.realSpectrum (-T) ∩ Set.Iio a =
        ContinuousLinearMap.realSpectrum (-Tsub) ∩ Set.Iio a := by
      ext ν
      simp only [Set.mem_inter_iff, Set.mem_Iio, and_congr_left_iff]
      intro hνa
      have hν0 : ν < 0 := hνa.trans ha
      have hne : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν0.ne)
      rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hT_sa hEssT hν0,
        mem_realSpectrum_iff_ker_ne_bot (not_finiteDimensional_spikeOrth s q β)
          hTsub_sa hEssTsub hν0,
        ker_neg_eq T ν, ker_neg_eq Tsub ν]
      have heqv := hker_iso (-(ν : ℂ)) hne
      constructor <;> intro hker hbot
      · apply hker
        rw [eq_bot_iff]
        intro v hv
        have hw_mem : (heqv.symm ⟨v, hv⟩).1 ∈ (⊥ : Submodule ℂ (SpikeOrth s q β)) :=
          hbot ▸ (heqv.symm ⟨v, hv⟩).2
        have h0 : heqv.symm ⟨v, hv⟩ = 0 :=
          Subtype.ext ((Submodule.mem_bot ℂ).mp hw_mem)
        have he := congrArg (fun x ↦ (heqv x).1) h0
        rw [heqv.apply_symm_apply, LinearEquiv.map_zero, ZeroMemClass.coe_zero] at he
        exact (Submodule.mem_bot ℂ).mpr he
      · apply hker
        rw [eq_bot_iff]
        intro w hw
        have hv_mem : (heqv ⟨w, hw⟩).1 ∈ (⊥ : Submodule ℂ L2Nat) :=
          hbot ▸ (heqv ⟨w, hw⟩).2
        have h0 : heqv ⟨w, hw⟩ = 0 :=
          Subtype.ext ((Submodule.mem_bot ℂ).mp hv_mem)
        have he := congrArg (fun x ↦ (heqv.symm x).1) h0
        rw [heqv.symm_apply_apply, LinearEquiv.map_zero, ZeroMemClass.coe_zero] at he
        exact (Submodule.mem_bot ℂ).mpr he
    have hfinT : (ContinuousLinearMap.realSpectrum (-T) ∩ Set.Iio a).Finite :=
      (ContinuousLinearMap.finite_realSpectrum_inter_Iic_of_forall_lt hT_sa hgapT).subset
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    have hfinSub : (ContinuousLinearMap.realSpectrum (-Tsub) ∩ Set.Iio a).Finite :=
      hset_eq ▸ hfinT
    rw [ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hT_sa hgapT hfinT,
      ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hTsub_sa hgapSub hfinSub]
    have htoFin : hfinT.toFinset = hfinSub.toFinset := by
      ext ν; simp [Set.Finite.mem_toFinset, hset_eq]
    rw [htoFin]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    exact hker_eq ν (hfinSub.mem_toFinset.mp hν).2
  have hlt_iff : ∀ a : ℝ, a < 0 →
      (ContinuousLinearMap.courantMinimax (-T) n < a ↔
        ContinuousLinearMap.courantMinimax (-Tsub) n < a) := fun a ha ↦ by
    rw [ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
        not_finiteDimensional_L2Nat hT_sa (hEssT ▸ ha) n,
      ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
        (not_finiteDimensional_spikeOrth s q β) hTsub_sa (hEssTsub ▸ ha) n,
      hfinrank_eq a ha]
  have hleT : ContinuousLinearMap.courantMinimax (-T) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      not_finiteDimensional_L2Nat hT_sa n).trans_eq hEssT
  have hleSub : ContinuousLinearMap.courantMinimax (-Tsub) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      (not_finiteDimensional_spikeOrth s q β) hTsub_sa n).trans_eq hEssTsub
  refine le_antisymm (by_contra fun hgt ↦ ?_) (by_contra fun hgt ↦ ?_)
  · push Not at hgt
    let mid := (ContinuousLinearMap.courantMinimax (-Tsub) n +
      ContinuousLinearMap.courantMinimax (-T) n) / 2
    have hmid0 : mid < 0 := by dsimp [mid]; linarith
    have h1 := (hlt_iff mid hmid0).mpr (by dsimp [mid]; linarith)
    dsimp [mid] at h1; linarith
  · push Not at hgt
    let mid := (ContinuousLinearMap.courantMinimax (-T) n +
      ContinuousLinearMap.courantMinimax (-Tsub) n) / 2
    have hmid0 : mid < 0 := by dsimp [mid]; linarith
    have h1 := (hlt_iff mid hmid0).mp (by dsimp [mid]; linarith)
    dsimp [mid] at h1; linarith

private lemma courantMinimax_deflated_eq_succ {G : L2Nat →L[ℂ] L2Nat} (hG_sa : IsSelfAdjoint G)
    (hG_comp : IsCompactOperator G) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_top : ContinuousLinearMap.courantMinimax (-G) 0 = -μ)
    (hfin_ker : Module.finrank ℂ (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker = 1)
    {ψ : L2Nat} (hψ_norm : ‖ψ‖ = 1) (hψ_eig : G ψ = (μ : ℂ) • ψ) (n : ℕ) :
    ContinuousLinearMap.courantMinimax
        (-(((1 : L2Nat →L[ℂ] L2Nat) - ContinuousLinearMap.rankOneProj ψ).comp
          (G.comp ((1 : L2Nat →L[ℂ] L2Nat) - ContinuousLinearMap.rankOneProj ψ)))) n =
      ContinuousLinearMap.courantMinimax (-G) (n + 1) := by
  let P := ContinuousLinearMap.rankOneProj ψ
  let Q : L2Nat →L[ℂ] L2Nat := 1 - P
  let T : L2Nat →L[ℂ] L2Nat := Q.comp (G.comp Q)
  have hG_sym : ∀ x y : L2Nat, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG_sa
  have hQ_sym : ∀ x y : L2Nat, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_one_sub_rankOneProj (u := ψ))
  have hT_eq : T = G - (μ : ℂ) • P := by
    have hGP : G.comp P = (μ : ℂ) • P := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.rankOneProj_apply,
        map_smul, hψ_eig, smul_comm]
    have hPG : P.comp G = (μ : ℂ) • P := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.rankOneProj_apply,
        ContinuousLinearMap.rankOneProj_apply, ← hG_sym ψ x, hψ_eig, inner_smul_left,
        Complex.conj_ofReal, smul_smul]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change Q (G (Q x)) = G x - (μ : ℂ) • P x
    dsimp only [Q]
    simp only [sub_apply, one_apply_eq_self, map_sub]
    have hGPx : G (P x) = (μ : ℂ) • P x := by
      rw [← ContinuousLinearMap.comp_apply, hGP, smul_apply]
    have hPGx : P (G x) = (μ : ℂ) • P x := by
      rw [← ContinuousLinearMap.comp_apply, hPG, smul_apply]
    have hPPx : P (P x) = P x := by
      rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.rankOneProj_comp_self hψ_norm]
    rw [hGPx, map_smul, hPGx, hPPx]
    abel
  have hT_sa : IsSelfAdjoint (-T) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪-(Q (G (Q x))), y⟫_ℂ = ⟪x, -(Q (G (Q y)))⟫_ℂ
    rw [inner_neg_left, inner_neg_right, hQ_sym, hG_sym, ← hQ_sym]
  have hT_comp : IsCompactOperator T := (hG_comp.comp_clm Q).clm_comp Q
  have hnegG_sa : IsSelfAdjoint (-G) := isSelfAdjoint_neg_clm hG_sa
  have hEssT : ContinuousLinearMap.essentialInf (-T) = 0 :=
    essentialInf_neg_of_isCompactOperator not_finiteDimensional_L2Nat hT_comp
  have hEssG : ContinuousLinearMap.essentialInf (-G) = 0 :=
    essentialInf_neg_of_isCompactOperator not_finiteDimensional_L2Nat hG_comp
  have hloewner : ContinuousLinearMap.courantMinimax (-G) 0 ≤
      ContinuousLinearMap.courantMinimax (-T) n := by
    have h0 : ContinuousLinearMap.courantMinimax (-G) 0 ≤
        ContinuousLinearMap.courantMinimax (-G) n :=
      ContinuousLinearMap.courantMinimax_mono_index (-G) (Nat.zero_le n)
    refine h0.trans (ContinuousLinearMap.courantMinimax_mono not_finiteDimensional_L2Nat
      (fun x ↦ ?_) n)
    rw [hT_eq, neg_apply, neg_apply, sub_apply, smul_apply, inner_neg_left, inner_neg_left,
      inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.neg_re, Complex.neg_re,
      Complex.sub_re, Complex.re_ofReal_mul]
    have hPx_nonneg : 0 ≤ (⟪P x, x⟫_ℂ).re := by
      rw [ContinuousLinearMap.rankOneProj_apply, inner_smul_left, RCLike.conj_mul]
      norm_cast
      exact sq_nonneg _
    nlinarith [hμ_pos]
  have hker_mu_T : (T - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change T v - (μ : ℂ) • v = 0 at hv
    have hv_eq : T v = (μ : ℂ) • v := sub_eq_zero.mp hv
    have hPv : P v = 0 := by
      have h1 : (μ : ℂ) • P v = 0 := by
        rw [← map_smul, ← hv_eq]
        change P (Q (G (Q v))) = 0
        rw [← ContinuousLinearMap.comp_apply, rankOneProj_comp_one_sub hψ_norm, zero_apply]
      exact (smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hμ_pos.ne')
    have hvG : v ∈ (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
      rw [LinearMap.mem_ker]
      change G v - (μ : ℂ) • v = 0
      have hTv : T v = G v - (μ : ℂ) • P v := by rw [hT_eq, sub_apply, smul_apply]
      rw [hPv, smul_zero, sub_zero] at hTv
      rw [← hTv, hv_eq, sub_self]
    have hsp : Submodule.span ℂ {ψ} = (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
      have hψ_mem : ψ ∈ (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
        rw [LinearMap.mem_ker]
        change G ψ - (μ : ℂ) • ψ = 0
        rw [hψ_eig, sub_self]
      have hle : Submodule.span ℂ {ψ} ≤ (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hψ_mem)
      have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ_norm; norm_num at hψ_norm
      have hfin_G : FiniteDimensional ℂ (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker :=
        Module.finite_of_finrank_eq_succ hfin_ker
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_ker, finrank_span_singleton hψ_ne])
    rw [← hsp] at hvG
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvG
    have hc : c • ψ = 0 := by
      have hPc : P (c • ψ) = c • ψ := by
        rw [map_smul, ContinuousLinearMap.rankOneProj_apply, inner_self_eq_norm_sq_to_K, hψ_norm]
        simp
      rwa [hPc] at hPv
    exact hc
  have hker_other : ∀ {lam : ℝ}, 0 < lam → lam ≠ μ →
      (T - (lam : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker =
        (G - (lam : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
    intro lam hlam hne
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change T v - (lam : ℂ) • v = 0 ↔ G v - (lam : ℂ) • v = 0
    constructor
    · intro hv
      have hv_eq : T v = (lam : ℂ) • v := sub_eq_zero.mp hv
      have hPv : P v = 0 := by
        have h1 : (lam : ℂ) • P v = 0 := by
          rw [← map_smul, ← hv_eq]
          change P (Q (G (Q v))) = 0
          rw [← ContinuousLinearMap.comp_apply, rankOneProj_comp_one_sub hψ_norm, zero_apply]
        exact (smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hlam.ne')
      have hTv : T v = G v - (μ : ℂ) • P v := by rw [hT_eq, sub_apply, smul_apply]
      rw [hPv, smul_zero, sub_zero] at hTv
      rw [← hTv, hv_eq, sub_self]
    · intro hv
      have hv_eq : G v = (lam : ℂ) • v := sub_eq_zero.mp hv
      have hinner : ⟪ψ, v⟫_ℂ = 0 := by
        have hsym : (μ : ℂ) * ⟪ψ, v⟫_ℂ = (lam : ℂ) * ⟪ψ, v⟫_ℂ := by
          calc
            (μ : ℂ) * ⟪ψ, v⟫_ℂ = ⟪(μ : ℂ) • ψ, v⟫_ℂ := by
                rw [inner_smul_left, Complex.conj_ofReal]
            _ = ⟪G ψ, v⟫_ℂ := by rw [hψ_eig]
            _ = ⟪ψ, G v⟫_ℂ := hG_sym ψ v
            _ = ⟪ψ, (lam : ℂ) • v⟫_ℂ := by rw [hv_eq]
            _ = (lam : ℂ) * ⟪ψ, v⟫_ℂ := inner_smul_right _ _ _
        have hdiff : ((μ : ℂ) - (lam : ℂ)) * ⟪ψ, v⟫_ℂ = 0 := by linear_combination hsym
        exact (mul_eq_zero.mp hdiff).resolve_left
          (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne.symm))
      have hPv : P v = 0 := by
        rw [ContinuousLinearMap.rankOneProj_apply, hinner, zero_smul]
      have hTv : T v = G v - (μ : ℂ) • P v := by rw [hT_eq, sub_apply, smul_apply]
      rw [hPv, smul_zero, sub_zero] at hTv
      rw [hTv, hv_eq, sub_self]
  have hlt_iff : ∀ a : ℝ, a < 0 →
      (ContinuousLinearMap.courantMinimax (-T) n < a ↔
        ContinuousLinearMap.courantMinimax (-G) (n + 1) < a) := by
    intro a ha
    by_cases ha_le : a ≤ -μ
    · have h1 : ¬ ContinuousLinearMap.courantMinimax (-T) n < a :=
        not_lt.mpr (ha_le.trans (hμ_top ▸ hloewner))
      have h2 : ¬ ContinuousLinearMap.courantMinimax (-G) (n + 1) < a :=
        not_lt.mpr (ha_le.trans (hμ_top ▸
          ContinuousLinearMap.courantMinimax_mono_index (-G) (Nat.zero_le (n + 1))))
      exact iff_of_false h1 h2
    · push Not at ha_le
      have haT : a < ContinuousLinearMap.essentialInf (-T) := hEssT ▸ ha
      have haG : a < ContinuousLinearMap.essentialInf (-G) := hEssG ▸ ha
      have hgapT : ∀ ν ∈ ContinuousLinearMap.realEssentialSpectrum (-T), a < ν := fun _ hν ↦
        haT.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
          not_finiteDimensional_L2Nat hT_sa).2 hν)
      have hgapG : ∀ ν ∈ ContinuousLinearMap.realEssentialSpectrum (-G), a < ν := fun _ hν ↦
        haG.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
          not_finiteDimensional_L2Nat hnegG_sa).2 hν)
      have hfinT : (ContinuousLinearMap.realSpectrum (-T) ∩ Set.Iio a).Finite :=
        (ContinuousLinearMap.finite_realSpectrum_inter_Iic_of_forall_lt hT_sa hgapT).subset
          (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
      have hfinG : (ContinuousLinearMap.realSpectrum (-G) ∩ Set.Iio a).Finite :=
        (ContinuousLinearMap.finite_realSpectrum_inter_Iic_of_forall_lt hnegG_sa hgapG).subset
          (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
      have hμ_mem_G : -μ ∈ ContinuousLinearMap.realSpectrum (-G) ∩ Set.Iio a := by
        refine ⟨?_, ha_le⟩
        rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hnegG_sa hEssG
          (neg_lt_zero.mpr hμ_pos), ker_neg_eq G (-μ), Complex.ofReal_neg, neg_neg]
        intro hbot
        have hzero : Module.finrank ℂ (G - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker = 0 := by
          rw [hbot, finrank_bot]
        omega
      have hμ_nmem_T : -μ ∉ ContinuousLinearMap.realSpectrum (-T) ∩ Set.Iio a := by
        intro ⟨hmem, _⟩
        rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hT_sa hEssT
          (neg_lt_zero.mpr hμ_pos), ker_neg_eq T (-μ), Complex.ofReal_neg, neg_neg] at hmem
        exact hmem hker_mu_T
      have hset_eq : hfinG.toFinset = insert (-μ) hfinT.toFinset := by
        ext ν
        simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Set.mem_inter_iff, Set.mem_Iio]
        by_cases hνμ : ν = -μ
        · subst hνμ
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hμ_mem_G⟩
        · constructor
          · rintro ⟨hspecG, hνa⟩
            right
            refine ⟨?_, hνa⟩
            have hν0 : ν < 0 := hνa.trans ha
            have hne_mu : -ν ≠ μ := fun h ↦ hνμ (by linarith)
            rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hT_sa hEssT hν0,
              ker_neg_eq T ν, show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; rfl,
              hker_other (neg_pos.mpr hν0) hne_mu]
            rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hnegG_sa hEssG hν0,
              ker_neg_eq G ν, show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; rfl] at hspecG
            exact hspecG
          · rintro (h0 | ⟨hspecT, hνa⟩)
            · exact (hνμ h0).elim
            · refine ⟨?_, hνa⟩
              have hν0 : ν < 0 := hνa.trans ha
              have hne_mu : -ν ≠ μ := fun h ↦ hνμ (by linarith)
              rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hnegG_sa hEssG hν0,
                ker_neg_eq G ν, show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; rfl,
                ← hker_other (neg_pos.mpr hν0) hne_mu]
              rw [mem_realSpectrum_iff_ker_ne_bot not_finiteDimensional_L2Nat hT_sa hEssT hν0,
                ker_neg_eq T ν, show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; rfl] at hspecT
              exact hspecT
      have hfin_eq : Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-G) hnegG_sa a) =
          1 + Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-T) hT_sa a) := by
        rw [ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hnegG_sa hgapG
            hfinG,
          ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hT_sa hgapT hfinT,
          hset_eq, Finset.sum_insert (by simpa [Set.Finite.mem_toFinset] using hμ_nmem_T)]
        have hfirst : Module.finrank ℂ ((-G) - ((-μ : ℝ) : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker =
            1 := by
          rw [ker_neg_eq G (-μ), Complex.ofReal_neg, neg_neg]
          exact hfin_ker
        have hsum_rest : ∑ ν ∈ hfinT.toFinset,
            Module.finrank ℂ ((-G) - (ν : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker =
            ∑ ν ∈ hfinT.toFinset,
              Module.finrank ℂ ((-T) - (ν : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
          refine Finset.sum_congr rfl fun ν hν ↦ ?_
          have hν_mem := hfinT.mem_toFinset.mp hν
          have hν0 : ν < 0 := hν_mem.2.trans ha
          have hne_mu : -ν ≠ μ := fun h ↦ hμ_nmem_T (by rwa [show -μ = ν by linarith])
          rw [ker_neg_eq G ν, ker_neg_eq T ν,
            show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; rfl,
            hker_other (neg_pos.mpr hν0) hne_mu]
        rw [hfirst, hsum_rest]
      rw [ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
          not_finiteDimensional_L2Nat hT_sa haT n,
        ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
          not_finiteDimensional_L2Nat hnegG_sa haG (n + 1),
        hfin_eq]
      omega
  have hleT : ContinuousLinearMap.courantMinimax (-T) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      not_finiteDimensional_L2Nat hT_sa n).trans_eq hEssT
  have hleG : ContinuousLinearMap.courantMinimax (-G) (n + 1) ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      not_finiteDimensional_L2Nat hnegG_sa (n + 1)).trans_eq hEssG
  refine le_antisymm (by_contra fun hgt ↦ ?_) (by_contra fun hgt ↦ ?_)
  · push Not at hgt
    let mid := (ContinuousLinearMap.courantMinimax (-G) (n + 1) +
      ContinuousLinearMap.courantMinimax (-T) n) / 2
    have hmid0 : mid < 0 := by dsimp [mid]; linarith
    have h1 := (hlt_iff mid hmid0).mpr (by dsimp [mid]; linarith)
    dsimp [mid] at h1; linarith
  · push Not at hgt
    let mid := (ContinuousLinearMap.courantMinimax (-T) n +
      ContinuousLinearMap.courantMinimax (-G) (n + 1)) / 2
    have hmid0 : mid < 0 := by dsimp [mid]; linarith
    have h1 := (hlt_iff mid hmid0).mp (by dsimp [mid]; linarith)
    dsimp [mid] at h1; linarith

/-! ### Convergence of the soft spectrum (`\label{prop:soft-spectrum-convergence}`) and Theorem A -/

/-- **Proposition `\ref{prop:soft-spectrum-convergence}` (Convergence of the soft spectrum):**
after removing the unique diverging spike direction `\widehat{\bm d}^{(q)}`, each fixed soft
eigenvalue `\mu_{n+2}^{(q)}(\zeta)` (`gramEigVal s q β ζ (n + 1)`) converges as
`\zeta \uparrow \zeta_c` to the corresponding eigenvalue `\mu_{n+2,*}^{(q)}`
(`softLimitEigVal s q β n`) of `\widetilde C^{(q)}_{*,\perp}` on `SpikeOrth s q β`. -/
theorem prop_soft_spectrum_convergence {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) (n : ℕ) :
    Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ (n + 1))
      (𝓝[<] zetaC s) (𝓝 (softLimitEigVal s q β n)) := by
  classical
  let dhat := unitSpikeVec s q β
  let P := ContinuousLinearMap.rankOneProj dhat
  let Q : L2Nat →L[ℂ] L2Nat := spikeOrthProj s q β
  have hd1 : ‖dhat‖ = 1 := norm_unitSpikeVec hs hq hβ
  have hQ_norm : ‖Q‖ ≤ 1 := norm_one_sub_rankOneProj_le hd1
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
  have hψ_unit : ∀ᶠ ζ in 𝓝[<] zetaC s, ‖ψ ζ‖ = 1 := hψ_spec.mono fun _ h ↦ h.1
  have hψ_eig : ∀ᶠ ζ in 𝓝[<] zetaC s,
      weightedGramOp s q β ζ (ψ ζ) = (gramEigVal s q β ζ 0 : ℂ) • (ψ ζ) :=
    hψ_spec.mono fun _ h ↦ h.2.1
  have hψ_re : ∀ᶠ ζ in 𝓝[<] zetaC s, 0 ≤ (⟪ψ ζ, dhat⟫_ℂ).re := hψ_spec.mono fun _ h ↦ h.2.2.1
  have hψ_im : ∀ᶠ ζ in 𝓝[<] zetaC s, (⟪ψ ζ, dhat⟫_ℂ).im = 0 := hψ_spec.mono fun _ h ↦ h.2.2.2
  obtain ⟨_, hlog_sq_lim, hψ_lim⟩ :=
    eigvec_align_unitSpikeVec hs hq hβ ψ hψ_unit hψ_eig hψ_re hψ_im
  let Qζ : ℝ → L2Nat →L[ℂ] L2Nat := fun ζ ↦ 1 - ContinuousLinearMap.rankOneProj (ψ ζ)
  let compOp : ℝ → L2Nat →L[ℂ] L2Nat := fun ζ ↦
    (Qζ ζ).comp ((weightedGramOp s q β ζ).comp (Qζ ζ))
  have hQ_lim : Tendsto (fun ζ : ℝ ↦ ‖Qζ ζ - Q‖) (𝓝[<] zetaC s) (𝓝 0) := by
    have h2ψ : Tendsto (fun ζ : ℝ ↦ 2 * ‖ψ ζ - dhat‖) (𝓝[<] zetaC s) (𝓝 0) := by
      simpa only [mul_zero] using hψ_lim.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2ψ
    filter_upwards [hψ_unit] with ζ h1
    have hdiff_eq : Qζ ζ - Q =
        ContinuousLinearMap.rankOneProj dhat - ContinuousLinearMap.rankOneProj (ψ ζ) := by
      dsimp only [Qζ, Q, spikeOrthProj]
      abel
    rw [hdiff_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [sub_apply, ContinuousLinearMap.rankOneProj_apply, ContinuousLinearMap.rankOneProj_apply]
    have hsplit : ⟪dhat, x⟫_ℂ • dhat - ⟪ψ ζ, x⟫_ℂ • ψ ζ =
        ⟪dhat - ψ ζ, x⟫_ℂ • dhat + ⟪ψ ζ, x⟫_ℂ • (dhat - ψ ζ) := by
      rw [inner_sub_left, sub_smul, smul_sub]
      abel
    rw [hsplit]
    calc
      ‖⟪dhat - ψ ζ, x⟫_ℂ • dhat + ⟪ψ ζ, x⟫_ℂ • (dhat - ψ ζ)‖
        ≤ ‖⟪dhat - ψ ζ, x⟫_ℂ • dhat‖ + ‖⟪ψ ζ, x⟫_ℂ • (dhat - ψ ζ)‖ := norm_add_le _ _
      _ = ‖⟪dhat - ψ ζ, x⟫_ℂ‖ * ‖dhat‖ + ‖⟪ψ ζ, x⟫_ℂ‖ * ‖dhat - ψ ζ‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ (‖dhat - ψ ζ‖ * ‖x‖) * 1 + (‖ψ ζ‖ * ‖x‖) * ‖dhat - ψ ζ‖ := by
          gcongr
          · exact norm_inner_le_norm _ _
          · exact hd1.le
          · exact norm_inner_le_norm _ _
      _ = 2 * ‖ψ ζ - dhat‖ * ‖x‖ := by
          rw [h1, norm_sub_rev dhat (ψ ζ)]
          ring
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  obtain ⟨K_q, hKq, hbd⟩ := gramEigVal_succ_le hs hq hβ
  have hcomp_norm : Tendsto (fun ζ : ℝ ↦ ‖compOp ζ - compressedLimitOp s q β‖)
      (𝓝[<] zetaC s) (𝓝 0) := by
    have hspike_van : Tendsto (fun ζ : ℝ ↦
        ‖((spikeNormSq s q β * logSpike s ζ : ℝ) : ℂ) • ((Qζ ζ).comp (P.comp (Qζ ζ)))‖)
        (𝓝[<] zetaC s) (𝓝 0) := by
      have hupper : Tendsto (fun ζ : ℝ ↦ spikeNormSq s q β * (logSpike s ζ * ‖Q (ψ ζ)‖ ^ 2))
          (𝓝[<] zetaC s) (𝓝 0) := by
        simpa only [mul_zero, Q, spikeOrthProj_def, dhat] using
          hlog_sq_lim.const_mul (spikeNormSq s q β)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
      filter_upwards [hmem, hψ_unit, hψ_re, hψ_im] with ζ ⟨hζ0, hζ⟩ h1 hre him
      have hΓ := (spikeNormSq_pos hs hq hβ).le
      have hlog := logSpike_nonneg hs hζ0.le hζ
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hΓ hlog), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hΓ
      have hQζd_sq : ‖Qζ ζ dhat‖ ^ 2 = ‖Q (ψ ζ)‖ ^ 2 := by
        have hPζ : ‖ContinuousLinearMap.rankOneProj (ψ ζ) dhat‖ ^ 2 + ‖Qζ ζ dhat‖ ^ 2 =
            ‖dhat‖ ^ 2 := norm_sq_add_norm_sq_rankOneProj h1 dhat
        have hinner_abs : ‖⟪ψ ζ, dhat⟫_ℂ‖ ^ 2 = (⟪ψ ζ, dhat⟫_ℂ).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, sq]
        have hP_sq : ‖ContinuousLinearMap.rankOneProj (ψ ζ) dhat‖ ^ 2 =
            (⟪ψ ζ, dhat⟫_ℂ).re ^ 2 := by
          rw [ContinuousLinearMap.rankOneProj_apply, norm_smul, h1, mul_one, hinner_abs]
        have hpyth := (norm_sub_unit_sq_eq_of_inner_nonneg hd1 h1 hre him).2.1
        rw [← spikeOrthProj_def] at hpyth
        change (⟪ψ ζ, dhat⟫_ℂ).re ^ 2 + ‖Q (ψ ζ)‖ ^ 2 = 1 at hpyth
        rw [hd1, one_pow, hP_sq] at hPζ
        linarith
      have hop_le : ‖(Qζ ζ).comp (P.comp (Qζ ζ))‖ ≤ ‖Qζ ζ dhat‖ ^ 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun x ↦ ?_
        have hsym : ∀ a b : L2Nat,
            ⟪(1 - ContinuousLinearMap.rankOneProj (ψ ζ)) a, b⟫_ℂ =
              ⟪a, (1 - ContinuousLinearMap.rankOneProj (ψ ζ)) b⟫_ℂ :=
          ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (isSelfAdjoint_one_sub_rankOneProj (u := ψ ζ))
        have hact : (Qζ ζ).comp (P.comp (Qζ ζ)) x = ⟪Qζ ζ dhat, x⟫_ℂ • Qζ ζ dhat := by
          dsimp only [Qζ]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.rankOneProj_apply, map_smul, ← hsym dhat x]
        rw [hact, norm_smul]
        calc
          ‖⟪Qζ ζ dhat, x⟫_ℂ‖ * ‖Qζ ζ dhat‖
            ≤ (‖Qζ ζ dhat‖ * ‖x‖) * ‖Qζ ζ dhat‖ := by
              gcongr; exact norm_inner_le_norm _ _
          _ = ‖Qζ ζ dhat‖ ^ 2 * ‖x‖ := by ring
      rw [← hQζd_sq]
      exact mul_le_mul_of_nonneg_left hop_le hlog
    have hC1_van : Tendsto (fun ζ : ℝ ↦
        ‖(Qζ ζ).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ)) -
          Q.comp ((rankOneRemainderOp s q β ζ).comp Q)‖)
        (𝓝[<] zetaC s) (𝓝 0) := by
      have hupper : Tendsto (fun ζ : ℝ ↦ 2 * K_q * ‖Qζ ζ - Q‖) (𝓝[<] zetaC s) (𝓝 0) := by
        simpa only [mul_zero] using hQ_lim.const_mul (2 * K_q)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
      filter_upwards [hmem, hψ_unit] with ζ ⟨hζ0, hζ⟩ h1
      have hQζ_norm : ‖Qζ ζ‖ ≤ 1 := norm_one_sub_rankOneProj_le h1
      have hC_bd : ‖rankOneRemainderOp s q β ζ‖ ≤ K_q := (hbd ζ hζ0.le hζ).1
      have hsplit : (Qζ ζ).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ)) -
          Q.comp ((rankOneRemainderOp s q β ζ).comp Q) =
          (Qζ ζ - Q).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ)) +
            Q.comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ - Q)) := by
        ext x; simp
      rw [hsplit]
      calc
        ‖(Qζ ζ - Q).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ)) +
            Q.comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ - Q))‖
          ≤ ‖(Qζ ζ - Q).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ))‖ +
            ‖Q.comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ - Q))‖ := norm_add_le _ _
        _ ≤ ‖Qζ ζ - Q‖ * (‖rankOneRemainderOp s q β ζ‖ * ‖Qζ ζ‖) +
            ‖Q‖ * (‖rankOneRemainderOp s q β ζ‖ * ‖Qζ ζ - Q‖) := by
            refine add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _)))
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _)))
        _ ≤ ‖Qζ ζ - Q‖ * (K_q * 1) + 1 * (K_q * ‖Qζ ζ - Q‖) := by
            gcongr
        _ = 2 * K_q * ‖Qζ ζ - Q‖ := by ring
    have hC2_van : Tendsto (fun ζ : ℝ ↦
        ‖Q.comp ((rankOneRemainderOp s q β ζ).comp Q) - compressedLimitOp s q β‖)
        (𝓝[<] zetaC s) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_rankOneRemainderOp_norm hs hq hβ)
      refine Eventually.of_forall fun ζ ↦ ?_
      have hsplit : Q.comp ((rankOneRemainderOp s q β ζ).comp Q) - compressedLimitOp s q β =
          Q.comp ((rankOneRemainderOp s q β ζ - remLimitOp s q β).comp Q) := by
        rw [compressedLimitOp_def]
        dsimp only [Q]
        ext x
        simp
      rw [hsplit]
      calc
        ‖Q.comp ((rankOneRemainderOp s q β ζ - remLimitOp s q β).comp Q)‖
          ≤ ‖Q‖ * (‖rankOneRemainderOp s q β ζ - remLimitOp s q β‖ * ‖Q‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖rankOneRemainderOp s q β ζ - remLimitOp s q β‖ * 1) := by
            gcongr
        _ = ‖rankOneRemainderOp s q β ζ - remLimitOp s q β‖ := by ring
    have hsum_van : Tendsto (fun ζ : ℝ ↦
        ‖((spikeNormSq s q β * logSpike s ζ : ℝ) : ℂ) • ((Qζ ζ).comp (P.comp (Qζ ζ)))‖ +
        ‖(Qζ ζ).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ)) -
          Q.comp ((rankOneRemainderOp s q β ζ).comp Q)‖ +
        ‖Q.comp ((rankOneRemainderOp s q β ζ).comp Q) - compressedLimitOp s q β‖)
        (𝓝[<] zetaC s) (𝓝 0) := by
      simpa only [add_zero] using (hspike_van.add hC1_van).add hC2_van
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_van
    refine Eventually.of_forall fun ζ ↦ ?_
    have hcomp_split : compOp ζ - compressedLimitOp s q β =
        ((spikeNormSq s q β * logSpike s ζ : ℝ) : ℂ) • ((Qζ ζ).comp (P.comp (Qζ ζ))) +
        ((Qζ ζ).comp ((rankOneRemainderOp s q β ζ).comp (Qζ ζ)) -
          Q.comp ((rankOneRemainderOp s q β ζ).comp Q)) +
        (Q.comp ((rankOneRemainderOp s q β ζ).comp Q) - compressedLimitOp s q β) := by
      dsimp only [compOp]
      rw [weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem hs hq hβ]
      ext x
      dsimp only [P, Q, dhat]
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
        map_add, map_smul]
      abel_nf
    rw [hcomp_split]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcomp_norm
  filter_upwards [hev_ex, hmem, hψ_spec] with ζ ⟨_, hμ_pos, _, hfin_ker, _⟩ ⟨hζ0, hζ⟩
    ⟨h1, heig, _, _⟩
  have hdef_eq := courantMinimax_deflated_eq_succ (isSelfAdjoint_weightedGramOp s q β ζ)
    (isCompactOperator_weightedGramOp hs hq hβ hζ0.le hζ) hμ_pos
    (by rw [gramEigVal_def, neg_neg]) hfin_ker h1 heig n
  have hsub_eq : gramEigVal s q β ζ (n + 1) - softLimitEigVal s q β n =
      ContinuousLinearMap.courantMinimax (-compressedLimitOp s q β) n -
        ContinuousLinearMap.courantMinimax (-compOp ζ) n := by
    rw [gramEigVal_def, softLimitEigVal_def,
      ← courantMinimax_neg_compressedLimitOp_eq hs hq hβ n, hdef_eq]
    ring
  rw [Real.norm_eq_abs, hsub_eq]
  calc
    |ContinuousLinearMap.courantMinimax (-compressedLimitOp s q β) n -
        ContinuousLinearMap.courantMinimax (-compOp ζ) n|
      ≤ ‖-compressedLimitOp s q β - (-compOp ζ)‖ :=
        courantMinimax_abs_sub_le not_finiteDimensional_L2Nat _ _ n
    _ = ‖compOp ζ - compressedLimitOp s q β‖ := by
        rw [show -compressedLimitOp s q β - (-compOp ζ) = compOp ζ - compressedLimitOp s q β by
          abel]

/-- **Theorem A (`\label{thm:A}`, `sections/intro.tex`):**
rank-one logarithmic instability of the weighted block Gram operator `\widetilde G^{(q)}(\zeta)`
and isospectral weighted Hessian block `\widetilde H^{(q)}(\zeta)` for fixed `2 ≤ s`,
`1 ≤ q ≤ s`, and `β > 0`.

1. Exact rank-one decomposition `\widetilde G^{(q)}(\zeta) = L(\zeta)(\widetilde{\bm d}^{(q)}
   \otimes \widetilde{\bm d}^{(q)*}) + \widetilde C^{(q)}(\zeta)` with uniformly bounded compact
   self-adjoint remainder converging in operator norm to `R_*^{(q)}`.
2. Logarithmic divergence of `\mu_1^{(q)}(\zeta) = \Gamma^{(q)} L(\zeta) +
   \Lambda_{\mathrm{fin}}^{(q)} + o(1)` and `|\mu_1^{(q)}(\zeta) - \Gamma^{(q)} L(\zeta)| \le K_q`.
3. Uniform boundedness `\mu_k^{(q)}(\zeta) \le K_q` for all `k \ge 2` (`n \ge 1`), eventual
   simplicity of `\mu_1^{(q)}(\zeta)`, and unit eigenvector alignment `\psi_1(\zeta) \to
   \widehat{\bm d}^{(q)}`.
4. Convergence of every fixed soft eigenvalue `\mu_{m+2}^{(q)}(\zeta) \to \mu_{m+2,*}^{(q)} \ge 0`
   to the corresponding eigenvalue of the compressed positive semidefinite compact limit
   `\widetilde C^{(q)}_{*,\perp}` on `SpikeOrth s q β`.
5. Isospectral equality `\mu_k^{(q)}(\widetilde G^{(q)}(\zeta)) =
   \mu_k^{(q)}(\widetilde H^{(q)}(\zeta))` for all `k` on `0 ≤ ζ < ζ_c`. -/
theorem thm_A {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    (∃ (d_spike : L2Nat) (C_rem : ℝ → L2Nat →L[ℂ] L2Nat) (C_lim : L2Nat →L[ℂ] L2Nat),
      d_spike = weightedSpikeVec s q β ∧
      d_spike ≠ 0 ∧
      IsCompactOperator C_lim ∧
      IsSelfAdjoint C_lim ∧
      (∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s →
        IsCompactOperator (C_rem ζ) ∧
        IsSelfAdjoint (C_rem ζ) ∧
        weightedGramOp s q β ζ =
          ((logSpike s ζ : ℝ) : ℂ) • ContinuousLinearMap.rankOneProj d_spike + C_rem ζ) ∧
      (∃ M > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s → ‖C_rem ζ‖ ≤ M) ∧
      Tendsto (fun ζ : ℝ ↦ ‖C_rem ζ - C_lim‖) (𝓝[<] zetaC s) (𝓝 0)) ∧
    Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ 0 - spikeNormSq s q β * logSpike s ζ)
      (𝓝[<] zetaC s)
      (𝓝 ((⟪weightedSpikeVec s q β,
        remLimitOp s q β (weightedSpikeVec s q β)⟫_ℂ).re / spikeNormSq s q β)) ∧
    (∃ K_q > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s →
      |gramEigVal s q β ζ 0 - spikeNormSq s q β * logSpike s ζ| ≤ K_q ∧
      ∀ n : ℕ, 1 ≤ n → gramEigVal s q β ζ n ≤ K_q) ∧
    (∀ᶠ ζ in 𝓝[<] zetaC s,
      gramEigVal s q β ζ 1 < gramEigVal s q β ζ 0 ∧
      Module.finrank ℂ (weightedGramOp s q β ζ -
        (gramEigVal s q β ζ 0 : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker = 1) ∧
    (∀ ψ : ℝ → L2Nat,
      (∀ᶠ ζ in 𝓝[<] zetaC s, ‖ψ ζ‖ = 1) →
      (∀ᶠ ζ in 𝓝[<] zetaC s,
        weightedGramOp s q β ζ (ψ ζ) = (gramEigVal s q β ζ 0 : ℂ) • (ψ ζ)) →
      (∀ᶠ ζ in 𝓝[<] zetaC s, 0 ≤ (⟪ψ ζ, unitSpikeVec s q β⟫_ℂ).re) →
      (∀ᶠ ζ in 𝓝[<] zetaC s, (⟪ψ ζ, unitSpikeVec s q β⟫_ℂ).im = 0) →
      Tendsto (fun ζ : ℝ ↦ ‖ψ ζ - unitSpikeVec s q β‖) (𝓝[<] zetaC s) (𝓝 0)) ∧
    (∀ n : ℕ, 0 ≤ softLimitEigVal s q β n ∧
      Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ (n + 1))
        (𝓝[<] zetaC s) (𝓝 (softLimitEigVal s q β n))) ∧
    (∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s → ∀ n : ℕ,
      gramEigVal s q β ζ n = hessianEigVal s q β ζ n) := by
  refine ⟨weightedGramOp_rankOneDecomp hs hq hβ, gramEigVal_zero_asymp hs hq hβ, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K_q, hKq, hbd⟩ := gramEigVal_succ_le hs hq hβ
    refine ⟨K_q, hKq, fun ζ hζ0 hζ ↦ ⟨?_, (hbd ζ hζ0 hζ).2⟩⟩
    exact (gramEigVal_zero_bound hs hq hβ hζ0 hζ).trans (hbd ζ hζ0 hζ).1
  · filter_upwards [gramEigVal_zero_simple_eventually hs hq hβ] with ζ h
    exact ⟨h.1, h.2.2.2.1⟩
  · intro ψ h1 heig hre him
    exact (eigvec_align_unitSpikeVec hs hq hβ ψ h1 heig hre him).2.2
  · intro n
    exact ⟨softLimitEigVal_nonneg hs hq hβ n, prop_soft_spectrum_convergence hs hq hβ n⟩
  · intro ζ hζ0 hζ n
    exact gramEigVal_eq_hessianEigVal hs hq hβ hζ0 hζ n

end

end Papers.arxiv_2603_23424
