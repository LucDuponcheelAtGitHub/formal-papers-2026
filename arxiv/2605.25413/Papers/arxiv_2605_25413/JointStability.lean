module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaquan Zhang, Caiyan Qin, Haoyu Bian,
   Libin Cai, Yi Lu, Chaoning Zhang, Wei Dong, Yuanfang Guo, Yang Yang, Heng Tao Shen,
   "Autoregression-Free Neural Operators for Time-Dependent PDEs", arXiv:2605.25413v3,
   https://arxiv.org/abs/2605.25413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25413.ErrorPropagation
public import Papers.arxiv_2605_25413.SpectralOperators

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Joint Spectral Architecture Bridges and Concrete Non-Vacuity

Bridges Section 4 FNO operators and losses (`SpectralOperators`) with Section 3 / Appendix B
stability (`ErrorPropagation`), plus a joint non-degenerate `ZMod 4` Fourier semigroup witness.

## Main declarations

* `isDecoderLipschitz_stackedFourierLayers`,
  `isDecoderLipschitz_stackedFourierLayers_of_isModeTruncated`: Section 4 decoder bridges.
* `isLatentDynamicsLipschitz_latentVectorField`,
  `isLatentDynamicsLipschitz_latentVectorField_of_isModeTruncated`: latent vector field bridges.
* `afno_spectral_rollout_error_le`, `reconResidual_le_of_reconLoss_le`,
  `afno_rollout_exact_of_totalLoss_zero`: spectral rollout and loss bridges.
* `afno_amplification_lt_autoregressive_and_tendsto_zero`, `joint_nonvacuity_fourier_semigroup`:
  amplification comparison and joint `ZMod 4` Fourier witness.

## Source correspondence

* `arxiv.tex` (`arXiv:2605.25413v3`):
  Section 3.1–3.2, Section 4.2–4.5, and Appendix B.1–B.3.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology NNReal
open Set Filter WithLp

namespace Papers.arxiv_2605_25413

/-! ### Part A: Bridging Section 4 Architecture and Losses to Section 3 & Appendix B -/

section ArchitectureBridges

/-- Assumption 3 (`IsDecoderLipschitz`) for `stackedFourierLayers layers`. -/
theorem isDecoderLipschitz_stackedFourierLayers {G V : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Z : Set (PiLp 2 (fun _ : G ↦ V)))
    (layers : List (FourierLayer G V)) (Kσ CR : FourierLayer G V → ℝ≥0)
    (hσ : ∀ L ∈ layers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ layers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR L)
    (hpos : 0 < ((layers.map fun L ↦ Kσ L * (‖L.W‖₊ + CR L + ‖L.B‖₊)).prod : ℝ)) :
    IsDecoderLipschitz Z (stackedFourierLayers layers)
      (layers.map fun L ↦ Kσ L * (‖L.W‖₊ + CR L + ‖L.B‖₊)).prod :=
  (isDecoderLipschitz_iff _ _ _).mpr
    ⟨hpos, (lipschitzWith_stackedFourierLayers layers Kσ CR hσ hR).lipschitzOnWith⟩

/-- Mode-truncated variant of `isDecoderLipschitz_stackedFourierLayers`. -/
theorem isDecoderLipschitz_stackedFourierLayers_of_isModeTruncated {G V : Type*}
    [AddCommGroup G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Z : Set (PiLp 2 (fun _ : G ↦ V))) (layers : List (FourierLayer G V))
    (M : FourierLayer G V → Set (AddChar G ℂ)) (Kσ CR : FourierLayer G V → ℝ≥0)
    (hM : ∀ L ∈ layers, IsModeTruncated G V (M L) L.R)
    (hσ : ∀ L ∈ layers, LipschitzWith (Kσ L) L.σ) (hR : ∀ L ∈ layers, ∀ χ ∈ M L, ‖L.R χ‖ ≤ CR L)
    (hpos : 0 < ((layers.map fun L ↦ Kσ L * (‖L.W‖₊ + CR L + ‖L.B‖₊)).prod : ℝ)) :
    IsDecoderLipschitz Z (stackedFourierLayers layers)
      (layers.map fun L ↦ Kσ L * (‖L.W‖₊ + CR L + ‖L.B‖₊)).prod := by
  classical
  refine isDecoderLipschitz_stackedFourierLayers Z layers Kσ CR hσ (fun L hL χ ↦ ?_) hpos
  by_cases hχ : χ ∈ M L
  · exact hR L hL χ hχ
  · rw [(isModeTruncated_iff G V (M L) L.R).mp (hM L hL) χ hχ, norm_zero]; exact (CR L).coe_nonneg

/-- Assumption 2 (`IsLatentDynamicsLipschitz`) for `latentVectorField conv0 resLayers`. -/
theorem isLatentDynamicsLipschitz_latentVectorField {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [TopologicalSpace B] [AddCommMonoid B]
    [Module ℂ B] (Z : Set (PiLp 2 (fun _ : G ↦ V))) (conv0 : V × B →L[ℂ] V)
    (resLayers : List (FourierLayer G V)) (Kσ CR : FourierLayer G V → ℝ≥0)
    (hW : ∀ L ∈ resLayers, L.W = 0) (hσ : ∀ L ∈ resLayers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ resLayers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR L)
    (hpos : 0 < ((‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
      (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod : ℝ≥0) : ℝ)) (b : B) :
    IsLatentDynamicsLipschitz Z (latentVectorField conv0 resLayers) b
      (‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
        (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod) :=
  (isLatentDynamicsLipschitz_iff _ _ _ _).mpr
    ⟨hpos, (lipschitzWith_latentVectorField conv0 resLayers Kσ CR hW hσ hR b).lipschitzOnWith⟩

/-- Mode-truncated variant of `isLatentDynamicsLipschitz_latentVectorField`. -/
theorem isLatentDynamicsLipschitz_latentVectorField_of_isModeTruncated {G V B : Type*}
    [AddCommGroup G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace B] [AddCommMonoid B] [Module ℂ B] (Z : Set (PiLp 2 (fun _ : G ↦ V)))
    (conv0 : V × B →L[ℂ] V) (resLayers : List (FourierLayer G V))
    (M : FourierLayer G V → Set (AddChar G ℂ)) (Kσ CR : FourierLayer G V → ℝ≥0)
    (hM : ∀ L ∈ resLayers, IsModeTruncated G V (M L) L.R) (hW : ∀ L ∈ resLayers, L.W = 0)
    (hσ : ∀ L ∈ resLayers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ resLayers, ∀ χ ∈ M L, ‖L.R χ‖ ≤ CR L)
    (hpos : 0 < ((‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
      (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod : ℝ≥0) : ℝ)) (b : B) :
    IsLatentDynamicsLipschitz Z (latentVectorField conv0 resLayers) b
      (‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
        (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod) := by
  classical
  refine isLatentDynamicsLipschitz_latentVectorField Z conv0 resLayers Kσ CR hW hσ
    (fun L hL χ ↦ ?_) hpos b
  by_cases hχ : χ ∈ M L
  · exact hR L hL χ hχ
  · rw [(isModeTruncated_iff G V (M L) L.R).mp (hM L hL) χ hχ, norm_zero]; exact (CR L).coe_nonneg

/-- End-to-end AFNO physical-space rollout error bound combining the Section 4 FNO encoder,
decoder, and parameter-conditioned latent vector field with Proposition 2 and Remark 2. -/
theorem afno_spectral_rollout_error_le {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [TopologicalSpace B] [AddCommMonoid B]
    [Module ℂ B] {U Z : Set (PiLp 2 (fun _ : G ↦ V))} (Φ : SemigroupFlow U)
    (encLayers decLayers resLayers : List (FourierLayer G V)) (conv0 : V × B →L[ℂ] V)
    (KσDec CRDec KσRes CRRes : FourierLayer G V → ℝ≥0)
    (hσDec : ∀ L ∈ decLayers, LipschitzWith (KσDec L) L.σ)
    (hRDec : ∀ L ∈ decLayers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CRDec L)
    (hDec_pos :
      0 < ((decLayers.map fun L ↦ KσDec L * (‖L.W‖₊ + CRDec L + ‖L.B‖₊)).prod : ℝ))
    (hWRes : ∀ L ∈ resLayers, L.W = 0) (hσRes : ∀ L ∈ resLayers, LipschitzWith (KσRes L) L.σ)
    (hRRes : ∀ L ∈ resLayers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CRRes L)
    (hLv_pos : 0 < ((‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
      (resLayers.map fun L ↦ KσRes L * (CRRes L + ‖L.B‖₊)).prod : ℝ≥0) : ℝ))
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (b : B) (hEnc_maps : MapsTo (stackedFourierLayers encLayers) U Z)
    (hEuler_maps : MapsTo (eulerStep (latentVectorField conv0 resLayers) b Δt) Z Z)
    {zHat₀ u₀ : PiLp 2 (fun _ : G ↦ V)} (hzHat₀ : zHat₀ ∈ Z) (hu₀ : u₀ ∈ U) (t₀ n : ℕ) :
    let Dec := stackedFourierLayers decLayers
    let Enc := stackedFourierLayers encLayers
    let v := latentVectorField conv0 resLayers
    let Ldec := (decLayers.map fun L ↦ KσDec L * (‖L.W‖₊ + CRDec L + ‖L.B‖₊)).prod
    let Lv := ‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
      (resLayers.map fun L ↦ KσRes L * (CRRes L + ‖L.B‖₊)).prod
    let u : ℕ → PiLp 2 (fun _ : G ↦ V) := fun k ↦ Φ ((k : ℝ) * Δt) u₀
    ‖Dec (latentRollout v b Δt zHat₀ (t₀ + n)) - u (t₀ + n)‖ ≤
      (Ldec : ℝ) * ((1 + Δt * (Lv : ℝ)) ^ n *
          ‖rolloutError (latentRollout v b Δt zHat₀) (fun k ↦ Enc (u k)) t₀‖ +
        ∑ i ∈ Finset.range n, (1 + Δt * (Lv : ℝ)) ^ i *
          (latentConsistencyError v b Δt (inducedLatentFlow Enc (Φ Δt) Dec)
              (fun k ↦ Enc (u k)) (t₀ + (n - 1 - i)) +
            ‖inducedLatentFlow Enc (Φ Δt) Dec (Enc (u (t₀ + (n - 1 - i)))) -
              Enc (u (t₀ + (n - 1 - i) + 1))‖)) +
        reconResidual Dec (fun k ↦ Enc (u k)) u (t₀ + n) ∧
    (1 + Δt * (Lv : ℝ)) ^ n ≤ Real.exp ((Lv : ℝ) * ((n : ℝ) * Δt)) := by
  dsimp only
  have hiter : rolloutIterate (Φ Δt) u₀ = fun k : ℕ ↦ Φ ((k : ℝ) * Δt) u₀ := by
    ext k; rw [rolloutIterate_apply, Φ.iterate_eq hΔt k hu₀]
  refine ⟨?_, latent_amplification_le_exp_horizon hΔt (NNReal.coe_nonneg _) n⟩
  have hbound := afno_physical_error_le_induced
    (isDecoderLipschitz_stackedFourierLayers Z decLayers KσDec CRDec hσDec hRDec hDec_pos)
    (isLatentDynamicsLipschitz_latentVectorField Z conv0 resLayers KσRes CRRes hWRes hσRes
      hRRes hLv_pos b) hΔt hEuler_maps hEnc_maps (Φ.mapsTo hΔt) hzHat₀ hu₀ t₀ n
  rwa [hiter] at hbound

/-- Bounding `reconResidual` by `δ` from `reconLoss wH1 hGrid (u k) (Dec (z k)) ≤ δ ^ 2`. -/
theorem reconResidual_le_of_reconLoss_le {d : ℕ} {N : Fin d → ℕ} {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    (Dec : F → PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V))
    (z : ℕ → F) (u : ℕ → PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V))
    {wH1 hGrid δ : ℝ} (hw : 0 ≤ wH1) (hδ : 0 ≤ δ) (k : ℕ)
    (hloss : reconLoss wH1 hGrid (u k) (Dec (z k)) ≤ δ ^ 2) : reconResidual Dec z u k ≤ δ := by
  rw [reconResidual_apply, norm_sub_rev]
  exact (sq_le_sq₀ (norm_nonneg _) hδ).mp
    ((reconLoss_ge_norm_sq hw hGrid (u k) (Dec (z k))).trans hloss)

/-- Vanishing `totalLoss` under positive weights implies exact decoded short-horizon rollouts
and zero `latentConsistencyError` on all flow-matching indices. -/
theorem afno_rollout_exact_of_totalLoss_zero {d : ℕ} {N : Fin d → ℕ} {V F B ιS : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {wRec wFlow wRoll wH1 hGrid Δt : ℝ} (hw1 : 0 < wRec) (hw2 : 0 < wFlow)
    (hw3 : 0 < wRoll) (hwH1 : 0 ≤ wH1) (hΔt : Δt ≠ 0)
    (u0 uHat0 : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) {TIdx : Finset ℕ}
    (hT : TIdx.Nonempty) (v : F → B → F) (bFlow : B) (ΨStep : F → F) (z : ℕ → F)
    {S : Finset ιS} (hS : S.Nonempty) (Enc : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V) → F)
    (Dec : F → PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) (bRoll : ιS → B)
    (ΔtRoll : ιS → ℝ) (K : ℕ) (uTraj : ιS → ℕ → PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V))
    (hzero : totalLoss wRec wFlow wRoll (reconLoss wH1 hGrid u0 uHat0)
      (flowMatchingLoss TIdx v bFlow Δt z (fun t ↦ ΨStep (z t)))
      (rolloutLoss S Enc Dec v bRoll ΔtRoll K uTraj) = 0) :
    (∀ ω ∈ S, ∀ s ∈ Finset.Icc 1 K,
      Dec (latentRollout v (bRoll ω) (ΔtRoll ω) (Enc (uTraj ω 0)) s) = uTraj ω s) ∧
      (∀ t ∈ TIdx, latentConsistencyError v bFlow Δt ΨStep z t = 0) := by
  have hcomp := (totalLoss_components_eq_zero_iff hw1 hw2 hw3 hwH1 hΔt u0 uHat0 hT v bFlow z
    (fun t ↦ ΨStep (z t)) hS Enc Dec bRoll ΔtRoll K uTraj).mp hzero
  refine ⟨hcomp.2.2, fun t ht ↦ by
    rw [latentConsistencyError_apply, hcomp.2.1 t ht, sub_self, norm_zero]⟩

/-- Remark 1 vs Remark 2 amplification comparison: when `exp(L_v * Δt) < L_F`, `(1 + Δt * L_v)^n`
is strictly dominated by `L_F^n` for all `n ≥ 1` and their ratio tends to `0`. -/
theorem afno_amplification_lt_autoregressive_and_tendsto_zero {Δt : ℝ} {L_v L_F : ℝ≥0}
    (hΔt : 0 ≤ Δt) (hexp : Real.exp ((L_v : ℝ) * Δt) < (L_F : ℝ)) :
    (∀ n : ℕ, 1 ≤ n → (1 + Δt * (L_v : ℝ)) ^ n < (L_F : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ ↦ (1 + Δt * (L_v : ℝ)) ^ n / (L_F : ℝ) ^ n) atTop (𝓝 0) := by
  have h1 : 1 + Δt * (L_v : ℝ) < (L_F : ℝ) :=
    lt_of_le_of_lt (by linarith [Real.add_one_le_exp ((L_v : ℝ) * Δt)]) hexp
  have hnonneg : 0 ≤ 1 + Δt * (L_v : ℝ) := by positivity
  refine ⟨fun n hn ↦ pow_lt_pow_left₀ h1 hnonneg (by omega), ?_⟩
  simpa [div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hnonneg (hnonneg.trans_lt h1).le) ((div_lt_one (hnonneg.trans_lt h1)).mpr h1)

end ArchitectureBridges

/-! ### Part B: Concrete Non-Degenerate Fourier Semigroup Joint Non-Vacuity -/

section ConcreteFourierNonVacuity

/-- Orthogonal normalized constant mode on `ZMod 4` (`χ = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def fourierModeZero : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) :=
  toLp 2 fun _ : ZMod 4 ↦ (1 / 2 : ℂ)

/-- Pointwise evaluation of `fourierModeZero`. -/
@[simp]
theorem fourierModeZero_apply (x : ZMod 4) : fourierModeZero x = (1 / 2 : ℂ) := by rfl

/-- Orthogonal normalized alternating mode on `ZMod 4` (`χ ≠ 0`, zero spatial mean). -/
@[nolint defsWithUnderscore]
noncomputable def fourierModeAlt : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) :=
  toLp 2 fun x : ZMod 4 ↦ if x.val % 2 = 0 then (1 / 2 : ℂ) else -1 / 2

/-- Pointwise evaluation of `fourierModeAlt`. -/
@[simp]
theorem fourierModeAlt_apply (x : ZMod 4) :
    fourierModeAlt x = if x.val % 2 = 0 then (1 / 2 : ℂ) else -1 / 2 := by rfl

private theorem zmod4_sum {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    ∑ x : ZMod 4, f x = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem sum_fourierModeAlt : ∑ x : ZMod 4, fourierModeAlt x = 0 := by
  have hv : (1 : ZMod 4).val % 2 = 1 ∧ (2 : ZMod 4).val % 2 = 0 ∧ (3 : ZMod 4).val % 2 = 1 := by
    decide
  rw [zmod4_sum]; simp [fourierModeAlt_apply, hv.1, hv.2.1, hv.2.2]; norm_num

private theorem norm_fourierModeZero : ‖fourierModeZero‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, zmod4_sum]; simp [fourierModeZero_apply]; norm_num

private theorem norm_fourierModeAlt : ‖fourierModeAlt‖ = 1 := by
  have hv : (1 : ZMod 4).val % 2 = 1 ∧ (2 : ZMod 4).val % 2 = 0 ∧ (3 : ZMod 4).val % 2 = 1 := by
    decide
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, zmod4_sum]
  simp [fourierModeAlt_apply, hv.1, hv.2.1, hv.2.2]; norm_num

private theorem norm_coeff_le_modeCombo (c₀ c₁ : ℂ) :
    ‖c₀‖ ≤ ‖c₀ • fourierModeZero + c₁ • fourierModeAlt‖ := by
  have hinner : inner ℂ fourierModeZero fourierModeAlt = 0 := by
    rw [PiLp.inner_apply]; simp only [fourierModeZero_apply, RCLike.inner_apply, map_div₀,
      map_one, map_ofNat]; rw [← Finset.sum_mul, sum_fourierModeAlt, zero_mul]
  simpa [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hinner,
    norm_fourierModeZero] using norm_inner_le_norm (𝕜 := ℂ) fourierModeZero
      (c₀ • fourierModeZero + c₁ • fourierModeAlt)

private theorem modeCombo_sub (a₀ a₁ b₀ b₁ : ℂ) :
    (a₀ • fourierModeZero + a₁ • fourierModeAlt) -
      (b₀ • fourierModeZero + b₁ • fourierModeAlt) =
    (a₀ - b₀) • fourierModeZero + (a₁ - b₁) • fourierModeAlt := by
  ext x; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem modeCombo_ne_of_sum_ne {a₀ a₁ b₀ b₁ : ℂ} (h : a₀ + a₁ ≠ b₀ + b₁) :
    a₀ • fourierModeZero + a₁ • fourierModeAlt ≠ b₀ • fourierModeZero + b₁ • fourierModeAlt :=
  fun heq ↦ h (by
    have h0 := congr_arg (fun w : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) ↦ w 0) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, fourierModeZero_apply, fourierModeAlt_apply,
      ZMod.val_zero, Nat.zero_mod, ↓reduceIte, smul_eq_mul] at h0
    rw [show a₀ + a₁ = 2 * (a₀ * (1 / 2) + a₁ * (1 / 2)) by ring, h0]; ring)

private theorem spectralMultiplier_twoValue_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (a b : ℂ) (hdec : DecidablePred (fun χ : AddChar G ℂ ↦ χ = 0))
    (u : PiLp 2 (fun _ : G ↦ ℂ)) :
    spectralMultiplier G ℂ
        (fun χ ↦ (@ite _ (χ = 0) (hdec χ) a b) • ContinuousLinearMap.id ℂ ℂ) u =
      b • u + ((a - b) * (∑ y : G, u y) / (Fintype.card G : ℂ)) •
        toLp 2 (fun _ : G ↦ (1 : ℂ)) := by
  classical
  have hsplit : (fun χ : AddChar G ℂ ↦
      ((@ite _ (χ = 0) (hdec χ) a b) • ContinuousLinearMap.id ℂ ℂ) (AddChar.dft u.ofLp χ)) =
      b • AddChar.dft u.ofLp +
        fun χ : AddChar G ℂ ↦ if χ = 0 then (a - b) • AddChar.dft u.ofLp 0 else 0 := by
    ext χ; simp only [Pi.add_apply, Pi.smul_apply, FunLike.coe_smul, ContinuousLinearMap.id_apply,
      smul_eq_mul]; split_ifs with h1 <;> [subst h1; skip] <;> ring
  ext x; rw [spectralMultiplier_apply, hsplit, AddChar.dftInv_add, AddChar.dftInv_smul,
    AddChar.dftInv_dft]
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply]
  change b • u.ofLp x + AddChar.dftInv _ x = b • u.ofLp x + _ • (1 : ℂ)
  rw [AddChar.dftInv_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun χ _ hχ ↦ by
    simp [hχ]]
  simp only [AddChar.zero_apply, ↓reduceIte, AddChar.dft_apply, smul_eq_mul, one_mul, mul_one,
    div_eq_inv_mul]

private theorem spectralMultiplier_zmod4_combo (a b c₀ c₁ : ℂ)
    (hdec : DecidablePred (fun χ : AddChar (ZMod 4) ℂ ↦ χ = 0)) :
    spectralMultiplier (ZMod 4) ℂ
        (fun χ ↦ (@ite _ (χ = 0) (hdec χ) a b) • ContinuousLinearMap.id ℂ ℂ)
        (c₀ • fourierModeZero + c₁ • fourierModeAlt) =
      (a * c₀) • fourierModeZero + (b * c₁) • fourierModeAlt := by
  rw [spectralMultiplier_twoValue_eq (G := ZMod 4) a b hdec, ZMod.card 4,
    show ∑ y : ZMod 4, (c₀ • fourierModeZero + c₁ • fourierModeAlt) y = 2 * c₀ by
      simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        smul_eq_mul, show ∑ y : ZMod 4, fourierModeZero y = 2 by
          rw [zmod4_sum]; simp [fourierModeZero_apply]; norm_num,
        sum_fourierModeAlt, mul_zero, add_zero]; ring]
  ext x; simp only [PiLp.add_apply, PiLp.smul_apply, fourierModeZero_apply, smul_eq_mul,
    Nat.cast_ofNat]; ring

private theorem norm_spectralMultiplier_eq_of_norm_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    (f : AddChar G ℂ → ℂ) (hf : ∀ χ, ‖f χ‖ = 1) (u : PiLp 2 (fun _ : G ↦ ℂ)) :
    ‖spectralMultiplier G ℂ (fun χ ↦ f χ • ContinuousLinearMap.id ℂ ℂ) u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [spectralMultiplier_def, norm_dftInv_piLp_sq, Finset.sum_congr rfl fun χ _ ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul, hf χ,
        one_mul],
    norm_dft_piLp_sq, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem exp_complex_I_ne_one : Complex.exp Complex.I ≠ 1 := by
  intro h; have hre := congr_arg Complex.re h
  rw [Complex.exp_re, Complex.I_re, Complex.I_im, Real.exp_zero, one_mul, Complex.one_re] at hre
  have hlt : Real.cos 1 < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨zero_le_one, le_trans (by norm_num) Real.pi_gt_three.le⟩ zero_lt_one
  rw [Real.cos_zero] at hlt; linarith

/-- Non-degenerate dispersive Fourier semigroup flow on `ZMod 4` fixing `χ = 0` and rotating
all nonzero frequency modes by `exp(i t)`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierSemigroup :
    SemigroupFlow (Set.univ : Set (PiLp 2 (fun _ : ZMod 4 ↦ ℂ))) where
  toFun t u :=
    spectralMultiplier (ZMod 4) ℂ
      (fun χ ↦ (@ite _ (χ = 0) (Classical.propDecidable _) (1 : ℂ)
        (Complex.exp (Complex.I * t))) • ContinuousLinearMap.id ℂ ℂ) u
  id_zero' u _ := by
    classical
    ext x; rw [spectralMultiplier_apply]
    convert congr_fun (AddChar.dftInv_dft u.ofLp) x using 2
    ext χ; by_cases h : χ = 0 <;> simp [h]
  comp_add' s t _ _ u _ := by
    classical
    ext x; rw [spectralMultiplier_apply, spectralMultiplier_apply]
    refine congr_fun (congr_arg AddChar.dftInv (funext fun χ ↦ ?_)) x
    rw [spectralMultiplier_def, ofLp_toLp, AddChar.dft_dftInv_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    by_cases h : χ = 0 <;> simp [h, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  mapsTo' _ _ := Set.mapsTo_univ _ _

/-- Evaluation formula for `fourierSemigroup`. -/
theorem fourierSemigroup_apply (t : ℝ) (u : PiLp 2 (fun _ : ZMod 4 ↦ ℂ)) :
    fourierSemigroup t u =
      spectralMultiplier (ZMod 4) ℂ
        (fun χ ↦ (@ite _ (χ = 0) (Classical.propDecidable _) (1 : ℂ)
          (Complex.exp (Complex.I * t))) • ContinuousLinearMap.id ℂ ℂ) u := by rfl

private theorem fourierSemigroup_combo (t : ℝ) (c₀ c₁ : ℂ) :
    fourierSemigroup t (c₀ • fourierModeZero + c₁ • fourierModeAlt) =
      c₀ • fourierModeZero + (Complex.exp (Complex.I * t) * c₁) • fourierModeAlt := by
  rw [fourierSemigroup_apply, spectralMultiplier_zmod4_combo, one_mul]

private theorem fourierSemigroup_isometry (t : ℝ) (u v : PiLp 2 (fun _ : ZMod 4 ↦ ℂ)) :
    ‖fourierSemigroup t u - fourierSemigroup t v‖ = ‖u - v‖ := by
  classical
  rw [fourierSemigroup_apply, fourierSemigroup_apply, ← spectralMultiplier_sub]
  exact norm_spectralMultiplier_eq_of_norm_eq_one _ (fun χ ↦ by
    split_ifs <;> simp [mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]) (u - v)

/-- Mode-truncated FNO encoder layer on `ZMod 4`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierEncLayer : FourierLayer (ZMod 4) ℂ :=
  ⟨(1 / 2 : ℂ) • .id ℂ ℂ,
    fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _) ((1 / 2 : ℂ) • .id ℂ ℂ) 0,
    (1 / 2 : ℂ) • .id ℂ ℂ, id⟩

/-- Definitional formula for `fourierEncLayer`. -/
theorem fourierEncLayer_def :
    fourierEncLayer = ⟨(1 / 2 : ℂ) • .id ℂ ℂ,
      fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _) ((1 / 2 : ℂ) • .id ℂ ℂ) 0,
      (1 / 2 : ℂ) • .id ℂ ℂ, id⟩ := by rfl

/-- Mode-truncated FNO decoder layer on `ZMod 4`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierDecLayer : FourierLayer (ZMod 4) ℂ :=
  ⟨(1 / 2 : ℂ) • .id ℂ ℂ, fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _)
    ((-5 / 12 : ℂ) • .id ℂ ℂ) 0, (1 / 2 : ℂ) • .id ℂ ℂ, id⟩

/-- Definitional formula for `fourierDecLayer`. -/
theorem fourierDecLayer_def :
    fourierDecLayer = ⟨(1 / 2 : ℂ) • .id ℂ ℂ, fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _)
      ((-5 / 12 : ℂ) • .id ℂ ℂ) 0, (1 / 2 : ℂ) • .id ℂ ℂ, id⟩ := by rfl

/-- Initial `1×1` parameter-conditioning linear projection of the latent vector field. -/
@[nolint defsWithUnderscore]
noncomputable def fourierConv0 : ℂ × ℂ →L[ℂ] ℂ :=
  (2 * (Complex.exp Complex.I - 1)) • .fst ℂ ℂ ℂ + (1 : ℂ) • .snd ℂ ℂ ℂ

/-- Definitional formula for `fourierConv0`. -/
theorem fourierConv0_def :
    fourierConv0 = (2 * (Complex.exp Complex.I - 1)) • .fst ℂ ℂ ℂ + (1 : ℂ) • .snd ℂ ℂ ℂ := by
  rfl

/-- Mode-truncated residual spectral layer of the latent vector field on `ZMod 4`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierResLayer : FourierLayer (ZMod 4) ℂ :=
  ⟨0, fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _) ((-1 / 2 : ℂ) • .id ℂ ℂ) 0,
    (1 / 2 : ℂ) • .id ℂ ℂ, id⟩

/-- Definitional formula for `fourierResLayer`. -/
theorem fourierResLayer_def :
    fourierResLayer =
      ⟨0, fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _) ((-1 / 2 : ℂ) • .id ℂ ℂ) 0,
        (1 / 2 : ℂ) • .id ℂ ℂ, id⟩ := by rfl

/-- Autoregressive operator with expansive Lipschitz constant `L_F = 3 / 2 > 1`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierFAmp (u : PiLp 2 (fun _ : ZMod 4 ↦ ℂ)) : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) :=
  (3 / 2 : ℂ) • u

/-- Evaluation formula for `fourierFAmp`. -/
@[simp]
theorem fourierFAmp_apply (u : PiLp 2 (fun _ : ZMod 4 ↦ ℂ)) :
    fourierFAmp u = (3 / 2 : ℂ) • u := by rfl

/-- Autoregressive operator with `L_F = 1` and constant approximation bias `(1/4) • modeZero`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierFNeut (u : PiLp 2 (fun _ : ZMod 4 ↦ ℂ)) : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) :=
  fourierSemigroup 1 u + (1 / 4 : ℂ) • fourierModeZero

/-- Evaluation formula for `fourierFNeut`. -/
@[simp]
theorem fourierFNeut_apply (u : PiLp 2 (fun _ : ZMod 4 ↦ ℂ)) :
    fourierFNeut u = fourierSemigroup 1 u + (1 / 4 : ℂ) • fourierModeZero := by rfl

private noncomputable abbrev fourierU0 := fourierModeZero + fourierModeAlt
private noncomputable abbrev fourierU (k : ℕ) := fourierSemigroup ((k : ℝ) * 1) fourierU0
private noncomputable abbrev fourierEnc := stackedFourierLayers [fourierEncLayer]
private noncomputable abbrev fourierDec := stackedFourierLayers [fourierDecLayer]
private noncomputable abbrev fourierV := latentVectorField fourierConv0 [fourierResLayer]
private noncomputable abbrev fourierZ (k : ℕ) := fourierEnc (fourierU k)
private noncomputable abbrev fourierZHat (k : ℕ) : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) :=
  latentRollout fourierV 0 1 (fourierEnc fourierU0 + (1 / 16 : ℂ) • fourierModeAlt) k

private theorem fourierLayer_id_linear_apply {a : ℂ} (L : FourierLayer (ZMod 4) ℂ)
    (hW : L.W = (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hB : L.B = (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hR : L.R = fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _)
      (a • ContinuousLinearMap.id ℂ ℂ) 0) (hσ : L.σ = id) (c₀ c₁ : ℂ) :
    fourierLayerMap L (c₀ • fourierModeZero + c₁ • fourierModeAlt) =
      ((1 + a) * c₀) • fourierModeZero + c₁ • fourierModeAlt := by
  classical
  ext x; rw [fourierLayerMap_apply, hσ, id_eq, spectralConv_apply, hW, hB, show L.R =
      fun χ ↦ (@ite _ (χ = 0) (Classical.propDecidable _) a 0) • ContinuousLinearMap.id ℂ ℂ by
      ext χ; rw [hR]; by_cases h : χ = 0 <;> simp [h],
    spectralMultiplier_zmod4_combo, zero_mul, zero_smul, add_zero]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem fourierEnc_combo (c₀ c₁ : ℂ) :
    fourierEnc (c₀ • fourierModeZero + c₁ • fourierModeAlt) =
      ((3 / 2 : ℂ) * c₀) • fourierModeZero + c₁ • fourierModeAlt := by
  dsimp only [fourierEnc]; rw [stackedFourierLayers_cons, stackedFourierLayers_nil,
    fourierLayer_id_linear_apply (a := 1 / 2) fourierEncLayer rfl rfl rfl rfl c₀ c₁]; norm_num

private theorem fourierDec_combo (c₀ c₁ : ℂ) :
    fourierDec (c₀ • fourierModeZero + c₁ • fourierModeAlt) =
      ((7 / 12 : ℂ) * c₀) • fourierModeZero + c₁ • fourierModeAlt := by
  dsimp only [fourierDec]; rw [stackedFourierLayers_cons, stackedFourierLayers_nil,
    fourierLayer_id_linear_apply (a := -5 / 12) fourierDecLayer rfl rfl rfl rfl c₀ c₁]; norm_num

private theorem fourierLatentVF_combo (c₀ c₁ : ℂ) :
    fourierV (c₀ • fourierModeZero + c₁ • fourierModeAlt) 0 =
      ((Complex.exp Complex.I - 1) * c₁) • fourierModeAlt := by
  classical
  dsimp only [fourierV]
  rw [latentVectorField_def, show (toLp 2 fun x : ZMod 4 ↦ fourierConv0 (concatLatentParam
      (c₀ • fourierModeZero + c₁ • fourierModeAlt) 0 x)) =
      (2 * (Complex.exp Complex.I - 1) * c₀) • fourierModeZero +
      (2 * (Complex.exp Complex.I - 1) * c₁) • fourierModeAlt by
    ext x; simp only [concatLatentParam_apply, fourierConv0, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply]; ring,
    stackedFourierLayers_cons, stackedFourierLayers_nil]
  ext x; rw [fourierLayerMap_apply, spectralConv_apply, show fourierResLayer.R = fun χ ↦
      (@ite _ (χ = 0) (Classical.propDecidable _) (-1 / 2 : ℂ) 0) •
      ContinuousLinearMap.id ℂ ℂ by ext χ; by_cases h : χ = 0 <;> simp [fourierResLayer, h],
    spectralMultiplier_zmod4_combo, zero_mul, zero_smul, add_zero]
  simp only [fourierResLayer, zero_apply, zero_add, id_eq, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem eulerStep_fourierLatentVF_combo (c₀ c₁ : ℂ) :
    eulerStep fourierV 0 1 (c₀ • fourierModeZero + c₁ • fourierModeAlt) =
      c₀ • fourierModeZero + (Complex.exp Complex.I * c₁) • fourierModeAlt := by
  rw [eulerStep_apply, fourierLatentVF_combo, one_smul]
  ext x; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem zmod4_ite_modeTruncated (a : ℂ) (ha : a ≠ 0) :
    IsModeTruncated (ZMod 4) ℂ {0} (fun χ ↦ @ite _ (χ = 0) (Classical.propDecidable _)
        (a • ContinuousLinearMap.id ℂ ℂ) 0) ∧
      (@ite _ ((0 : AddChar (ZMod 4) ℂ) = 0) (Classical.propDecidable _)
        (a • ContinuousLinearMap.id ℂ ℂ) 0) ≠ 0 ∧
      ‖@ite _ ((0 : AddChar (ZMod 4) ℂ) = 0) (Classical.propDecidable _)
        (a • ContinuousLinearMap.id ℂ ℂ) 0‖ = ‖a‖ := by
  refine ⟨(isModeTruncated_iff _ _ _ _).mpr fun χ hχ ↦ ite_eq_right_iff.mpr fun h0 ↦
    absurd h0 (by simpa using hχ), ?_, ?_⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    intro h; have h1 := DFunLike.congr_fun h 1; simp [ha] at h1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_smul, ContinuousLinearMap.norm_id, mul_one]

private theorem fourierDec_isDecoderLipschitz :
    IsDecoderLipschitz Set.univ fourierDec (17 / 12) := by
  have hconst : ([fourierDecLayer].map fun L ↦
      (1 : ℝ≥0) * (‖L.W‖₊ + (5 / 12 : ℝ≥0) + ‖L.B‖₊)).prod = (17 / 12 : ℝ≥0) := by
    ext; simp [fourierDecLayer, norm_smul, ContinuousLinearMap.norm_id]; norm_num
  rw [← hconst]
  refine isDecoderLipschitz_stackedFourierLayers_of_isModeTruncated _ _ (fun _ ↦ {0})
    (fun _ ↦ 1) (fun _ ↦ (5 / 12 : ℝ≥0)) (fun L hL ↦ by
      rw [List.mem_singleton.mp hL]; exact (zmod4_ite_modeTruncated _ (by norm_num)).1)
    (by simp [fourierDecLayer, LipschitzWith.id]) (fun L hL χ hχ ↦ ?_) (by rw [hconst]; norm_num)
  rw [List.mem_singleton.mp hL]; obtain rfl := hχ; dsimp only [fourierDecLayer]
  rw [(zmod4_ite_modeTruncated (-5 / 12) (by norm_num)).2.2]; norm_num

private theorem fourierLatentVF_isLatentDynamicsLipschitz :
    IsLatentDynamicsLipschitz Set.univ fourierV 0 ‖2 * (Complex.exp Complex.I - 1)‖₊ := by
  have hcomp : fourierConv0.comp (ContinuousLinearMap.inl ℂ ℂ ℂ) =
      (2 * (Complex.exp Complex.I - 1)) • .id ℂ ℂ := by ext; simp [fourierConv0]
  have hconst : ‖fourierConv0.comp (ContinuousLinearMap.inl ℂ ℂ ℂ)‖₊ *
      ([fourierResLayer].map fun L ↦ (1 : ℝ≥0) * ((1 / 2 : ℝ≥0) + ‖L.B‖₊)).prod =
      ‖2 * (Complex.exp Complex.I - 1)‖₊ := by
    ext; simp [hcomp, fourierResLayer, norm_smul, ContinuousLinearMap.norm_id]; norm_num
  rw [← hconst]
  refine isLatentDynamicsLipschitz_latentVectorField_of_isModeTruncated _ _ _ (fun _ ↦ {0})
    (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ≥0)) (fun L hL ↦ by
      rw [List.mem_singleton.mp hL]; exact (zmod4_ite_modeTruncated _ (by norm_num)).1)
    (by simp [fourierResLayer]) (by simp [fourierResLayer, LipschitzWith.id]) ?_ ?_ 0
  · intro L hL χ hχ; rw [List.mem_singleton.mp hL]; obtain rfl := hχ; dsimp only [fourierResLayer]
    rw [(zmod4_ite_modeTruncated (-1 / 2) (by norm_num)).2.2]; norm_num
  · rw [hconst, coe_nnNorm, norm_mul]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr exp_complex_I_ne_one))

private theorem fourierU_eq (k : ℕ) : fourierU k =
    (1 : ℂ) • fourierModeZero + Complex.exp (Complex.I * (k : ℝ)) • fourierModeAlt := by
  dsimp only [fourierU, fourierU0]
  simpa only [one_smul, mul_one] using fourierSemigroup_combo ((k : ℝ) * 1) 1 1

private theorem fourierU_step (k : ℕ) : fourierU (k + 1) = fourierSemigroup 1 (fourierU k) := by
  dsimp only [fourierU]
  rw [fourierSemigroup.iterate_eq zero_le_one (k + 1) (Set.mem_univ _),
    fourierSemigroup.iterate_eq zero_le_one k (Set.mem_univ _), Function.iterate_succ_apply']

private theorem fourierZ_eq (k : ℕ) : fourierZ k =
    (3 / 2 : ℂ) • fourierModeZero + Complex.exp (Complex.I * (k : ℝ)) • fourierModeAlt := by
  dsimp only [fourierZ]; rw [fourierU_eq k, fourierEnc_combo]; simp

private theorem fourierZHat_eq (k : ℕ) : fourierZHat k = (3 / 2 : ℂ) • fourierModeZero +
    ((17 / 16 : ℂ) * Complex.exp (Complex.I * (k : ℝ))) • fourierModeAlt := by
  dsimp only [fourierZHat]; induction k with
  | zero =>
    rw [latentRollout_zero, show fourierU0 = (1 : ℂ) • fourierModeZero +
      (1 : ℂ) • fourierModeAlt by simp, fourierEnc_combo]
    ext x; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring
  | succ k ih =>
    rw [latentRollout_succ, ih, eulerStep_fourierLatentVF_combo]
    congr 1; push_cast; rw [mul_add, mul_one, Complex.exp_add]; ring_nf

private theorem fourierZHat_sub_z_norm (k : ℕ) :
    ‖rolloutError fourierZHat fourierZ k‖ = 1 / 16 := by
  rw [rolloutError_apply, fourierZHat_eq k, fourierZ_eq k, modeCombo_sub, sub_self, zero_smul,
    zero_add, ← sub_one_mul, norm_smul, norm_mul, norm_fourierModeAlt, mul_one,
    show Complex.I * ((k : ℝ) : ℂ) = ((k : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num

private theorem fourierDec_sub_u_norm (k : ℕ) :
    ‖fourierDec (fourierZ k) - fourierU k‖ = 1 / 8 := by
  rw [fourierZ_eq k, fourierDec_combo, fourierU_eq k, modeCombo_sub, sub_self, zero_smul,
    add_zero, norm_smul, norm_fourierModeZero, mul_one]; norm_num

private theorem fourierFNeut_rolloutError_norm (i : ℕ) :
    ‖rolloutError (rolloutIterate fourierFNeut fourierU0) fourierU i‖ = (i : ℝ) * (1 / 4) := by
  have huF_eq : ∀ k : ℕ, rolloutIterate fourierFNeut fourierU0 k =
      fourierU k + ((k : ℂ) / 4) • fourierModeZero := fun k ↦ by
    induction k with
    | zero =>
      dsimp only [fourierU]; rw [rolloutIterate_zero]
      simp [fourierSemigroup.apply_zero (Set.mem_univ _)]
    | succ k ih =>
      rw [rolloutIterate_succ, fourierFNeut_apply, ih, fourierU_step k]
      nth_rw 1 2 3 [fourierSemigroup_apply]; rw [spectralMultiplier_add, spectralMultiplier_smul,
        ← fourierSemigroup_apply, ← fourierSemigroup_apply, show fourierSemigroup 1
          fourierModeZero = fourierModeZero by simpa using fourierSemigroup_combo 1 1 0]
      ext x; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  rw [rolloutError_apply, huF_eq i, add_sub_cancel_left, norm_smul, norm_fourierModeZero,
    mul_one, Complex.norm_div, Complex.norm_natCast]; norm_num; ring

private theorem fourier_fairOneStepConsistency :
    IsFairOneStepConsistency (localApproxError fourierFNeut (fourierSemigroup 1) fourierU)
      (fun k ↦ ‖fourierDec (eulerStep fourierV 0 1 (fourierZ k)) -
        fourierSemigroup 1 (fourierU k)‖) (1 / 4) (1 / 2) := by
  refine (isFairOneStepConsistency_iff _ _ _ _).mpr ⟨by norm_num, fun k ↦ ?_, fun k ↦ ?_,
    by norm_num, by norm_num⟩
  · rw [localApproxError_apply, fourierFNeut_apply, add_sub_cancel_left, norm_smul,
      norm_fourierModeZero, mul_one]; norm_num
  · rw [show eulerStep fourierV 0 1 (fourierZ k) = fourierZ (k + 1) by
        rw [fourierZ_eq k, eulerStep_fourierLatentVF_combo, fourierZ_eq (k + 1)]
        congr 1; push_cast; rw [mul_add, mul_one, Complex.exp_add]; ring_nf,
      ← fourierU_step k, fourierDec_sub_u_norm (k + 1)]; norm_num

private theorem fourier_hasBoundedLatentGain :
    HasBoundedLatentGain (fun i ↦ ((17 / 12 : ℝ≥0) : ℝ) * ‖rolloutError fourierZHat fourierZ i‖)
        1 (1 / 2) (1 / 4) ∧
      ∀ i : ℕ, 0 < ((17 / 12 : ℝ≥0) : ℝ) * ‖rolloutError fourierZHat fourierZ i‖ := by
  have hDA : ∀ i : ℕ, ((17 / 12 : ℝ≥0) : ℝ) * ‖rolloutError fourierZHat fourierZ i‖ =
      17 / 192 := fun i ↦ by rw [fourierZHat_sub_z_norm i]; norm_num
  refine ⟨(hasBoundedLatentGain_iff _ _ _ _).mpr ⟨zero_le_one, fun k ↦ by rw [hDA]; norm_num,
    fun K ↦ ?_⟩, fun i ↦ by rw [hDA]; norm_num⟩
  simp_rw [hDA]; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) K]

/-- Joint non-vacuity realization on the `ZMod 4` Fourier semigroup system: establishes nontrivial
semigroup evolution, nontrivial mode-truncated FNO encoder/decoder/residual-field layers,
Assumptions 1–5, Propositions 1–3, Remark 1 divergence, and Proposition 2 physical rollout
bounds simultaneously. -/
theorem joint_nonvacuity_fourier_semigroup :
    let Φ := fourierSemigroup; let Enc := stackedFourierLayers [fourierEncLayer]
    let Dec := stackedFourierLayers [fourierDecLayer]
    let v := latentVectorField fourierConv0 [fourierResLayer]
    let u₀ : PiLp 2 (fun _ : ZMod 4 ↦ ℂ) := fourierModeZero + fourierModeAlt
    let u : ℕ → PiLp 2 (fun _ : ZMod 4 ↦ ℂ) := fun k ↦ Φ ((k : ℝ) * 1) u₀
    let z₀ := Enc u₀; let z := fun k ↦ Enc (u k)
    let zHat₀ := z₀ + (1 / 16 : ℂ) • fourierModeAlt; let zHat := latentRollout v 0 1 zHat₀
    let uHatAmp₀ := u₀ + (1 / 16 : ℂ) • fourierModeZero
    let L_dec : ℝ≥0 := (17 / 12 : ℝ≥0); let L_v : ℝ≥0 := ‖2 * (Complex.exp Complex.I - 1)‖₊
    let eF : ℕ → ℝ := fun i ↦ ‖rolloutError (rolloutIterate fourierFNeut u₀) u i‖
    let eA : ℕ → ℝ := fun i ↦ ‖Dec (zHat i) - u i‖
    let εF : ℕ → ℝ := localApproxError fourierFNeut (Φ 1) u
    let εA : ℕ → ℝ := fun k ↦ ‖Dec (eulerStep v 0 1 (z k)) - Φ 1 (u k)‖
    let DA : ℕ → ℝ := fun i ↦ (L_dec : ℝ) * ‖rolloutError zHat z i‖
    (Φ 1 fourierModeAlt ≠ fourierModeAlt ∧ Φ 1 u₀ ≠ u₀) ∧
    (IsModeTruncated (ZMod 4) ℂ {0} fourierEncLayer.R ∧ fourierEncLayer.R 0 ≠ 0 ∧
      IsModeTruncated (ZMod 4) ℂ {0} fourierDecLayer.R ∧ fourierDecLayer.R 0 ≠ 0 ∧
      Enc ≠ id ∧ Dec ≠ id ∧ Enc u₀ ≠ u₀ ∧ Dec z₀ ≠ z₀ ∧
      Dec (Enc fourierModeZero) = (7 / 8 : ℂ) • fourierModeZero ∧
      Dec (Enc fourierModeAlt) = fourierModeAlt) ∧
    (IsModeTruncated (ZMod 4) ℂ {0} fourierResLayer.R ∧ fourierResLayer.R 0 ≠ 0 ∧
      fourierResLayer.W = 0) ∧
    (IsAutoregressiveLipschitz Set.univ fourierFAmp (3 / 2) ∧ 1 < ((3 / 2 : ℝ≥0) : ℝ) ∧
      (∀ t₀ n : ℕ, ‖rolloutError (rolloutIterate fourierFAmp uHatAmp₀) u (t₀ + n)‖ ≤
        ((3 / 2 : ℝ≥0) : ℝ) ^ n *
          ‖rolloutError (rolloutIterate fourierFAmp uHatAmp₀) u t₀‖ +
        ∑ i ∈ Finset.range n, ((3 / 2 : ℝ≥0) : ℝ) ^ i *
          localApproxError fourierFAmp (Φ 1) u (t₀ + (n - 1 - i))) ∧
      Tendsto (fun n : ℕ ↦ ((3 / 2 : ℝ≥0) : ℝ) ^ n *
        ‖rolloutError (rolloutIterate fourierFAmp uHatAmp₀) u 0‖) atTop atTop) ∧
    (IsAutoregressiveLipschitz Set.univ fourierFNeut 1 ∧
      (∀ k : ℕ, localApproxError fourierFNeut (Φ 1) u k = 1 / 4) ∧
      (∀ i : ℕ, eF i = (i : ℝ) * (1 / 4)) ∧
      cumulativeRolloutError eF =Θ[atTop] (fun K : ℕ ↦ (K : ℝ) ^ 2 * (1 / 4))) ∧
    (IsLatentDynamicsLipschitz Set.univ v 0 L_v ∧ IsDecoderLipschitz Set.univ Dec L_dec ∧
      ∀ t₀ n : ℕ, ‖Dec (zHat (t₀ + n)) - u (t₀ + n)‖ ≤
        (L_dec : ℝ) * ((1 + 1 * (L_v : ℝ)) ^ n * ‖rolloutError zHat z t₀‖ +
          ∑ i ∈ Finset.range n, (1 + 1 * (L_v : ℝ)) ^ i *
            (latentConsistencyError v 0 1 (inducedLatentFlow Enc (Φ 1) Dec) z
                (t₀ + (n - 1 - i)) +
              ‖inducedLatentFlow Enc (Φ 1) Dec (z (t₀ + (n - 1 - i))) -
                z (t₀ + (n - 1 - i) + 1)‖)) +
          reconResidual Dec z u (t₀ + n)) ∧
    IsFairOneStepConsistency εF εA (1 / 4) (1 / 2) ∧
    (HasBoundedLatentGain DA 1 (1 / 2) (1 / 4) ∧ ∀ i : ℕ, 0 < DA i) ∧
    (∀ K : ℕ, cumulativeRolloutError eA K ≤ (K : ℝ) * ((1 - 1 / 2) + 1 * (1 / 2)) * (1 / 4)) ∧
    (cumulativeRolloutError eA =O[atTop] (fun K : ℕ ↦ (K : ℝ) * (1 / 4))) ∧
    (∀ K : ℕ, 1 ≤ K → 0 < cumulativeRolloutError eA K) ∧
    ((fun K : ℕ ↦ (K : ℝ)) =O[atTop]
      (fun K : ℕ ↦ cumulativeRolloutError eF K / cumulativeRolloutError eA K)) := by
  classical
  have hEnc0 : fourierEnc fourierU0 = (3 / 2 : ℂ) • fourierModeZero + fourierModeAlt := by
    simpa using fourierEnc_combo 1 1
  have hEnc_u0 : fourierEnc fourierU0 ≠ fourierU0 := by
    rw [hEnc0]
    simpa using modeCombo_ne_of_sum_ne (a₀ := 3 / 2) (a₁ := 1) (b₀ := 1) (b₁ := 1) (by norm_num)
  have hDec_z0 : fourierDec (fourierEnc fourierU0) ≠ fourierEnc fourierU0 := by
    rw [hEnc0, show fourierDec ((3 / 2 : ℂ) • fourierModeZero + fourierModeAlt) =
      (7 / 8 : ℂ) • fourierModeZero + fourierModeAlt by
      simpa [show (7 / 12 : ℂ) * (3 / 2) = 7 / 8 by norm_num] using fourierDec_combo (3 / 2) 1]
    simpa using modeCombo_ne_of_sum_ne (by norm_num : (7 / 8 : ℂ) + 1 ≠ 3 / 2 + 1)
  have hFAmp_lip : IsAutoregressiveLipschitz Set.univ fourierFAmp (3 / 2) :=
    (isAutoregressiveLipschitz_iff _ _ _).mpr ⟨by norm_num, LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [dist_eq_norm, fourierFAmp_apply, ← smul_sub, norm_smul]; norm_num)⟩
  have hFNeut_lip : IsAutoregressiveLipschitz Set.univ fourierFNeut 1 :=
    (isAutoregressiveLipschitz_iff _ _ _).mpr ⟨by norm_num, LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, fourierFNeut_apply, fourierFNeut_apply,
          add_sub_add_right_eq_sub, fourierSemigroup_isometry 1 x y, NNReal.coe_one, one_mul])⟩
  have heA_le_step : ∀ i : ℕ, ‖fourierDec (fourierZHat i) - fourierU i‖ ≤ (1 - 1 / 2 : ℝ) *
      (1 / 4) + ((17 / 12 : ℝ≥0) : ℝ) * ‖rolloutError fourierZHat fourierZ i‖ := fun i ↦ by
    have hstep := afno_physical_error_le fourierDec_isDecoderLipschitz (t₀ := 0) (n := i)
      (z := fourierZ) (u := fourierU) (uHat := fun k ↦ fourierDec (fourierZHat k))
      (Set.mem_univ _) (Set.mem_univ _) rfl
    rw [zero_add, reconResidual_apply, fourierDec_sub_u_norm i] at hstep; linarith
  have heA_cum_pos : ∀ K : ℕ, 1 ≤ K →
      0 < cumulativeRolloutError (fun i ↦ ‖fourierDec (fourierZHat i) - fourierU i‖) K := by
    intro K hK; rw [cumulativeRolloutError_apply]
    have hsum : ∑ _i ∈ Finset.Icc 1 K, (1 / 8 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 K,
        ‖fourierDec (fourierZHat i) - fourierU i‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [fourierZHat_eq i, fourierDec_combo, fourierU_eq i, modeCombo_sub]
      exact (by norm_num : (1 / 8 : ℝ) = ‖(7 / 12 * (3 / 2) - 1 : ℂ)‖).trans_le
        (norm_coeff_le_modeCombo _ _)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    nlinarith [show (0 : ℝ) < K from Nat.cast_pos.mpr hK]
  refine ⟨⟨by
    rw [show fourierSemigroup 1 fourierModeAlt = (0 : ℂ) • fourierModeZero +
      Complex.exp Complex.I • fourierModeAlt by simpa using fourierSemigroup_combo 1 0 1]
    simpa using modeCombo_ne_of_sum_ne (by simpa using exp_complex_I_ne_one :
      (0 : ℂ) + Complex.exp Complex.I ≠ 0 + 1), by
    rw [show fourierSemigroup 1 fourierU0 = (1 : ℂ) • fourierModeZero +
      Complex.exp Complex.I • fourierModeAlt by simpa using fourierSemigroup_combo 1 1 1]
    simpa using modeCombo_ne_of_sum_ne (by simpa using exp_complex_I_ne_one :
      (1 : ℂ) + Complex.exp Complex.I ≠ 1 + 1)⟩, ?_, ?_, ?_, ?_, ?_,
    fourier_fairOneStepConsistency, fourier_hasBoundedLatentGain,
    fun K ↦ afno_cumulative_error_le fourier_hasBoundedLatentGain.1 heA_le_step K,
    afno_cumulative_error_isBigO fourier_fairOneStepConsistency fourier_hasBoundedLatentGain.1
      (fun _ ↦ norm_nonneg _) heA_le_step, heA_cum_pos,
    rollout_error_ratio_isOmega zero_lt_one fourier_fairOneStepConsistency
      fourier_hasBoundedLatentGain.1 (fun i _ ↦ by rw [fourierFNeut_rolloutError_norm i, one_mul])
      heA_le_step (eventually_atTop.mpr ⟨1, heA_cum_pos⟩)⟩
  · have h1 := zmod4_ite_modeTruncated (1 / 2) (by norm_num)
    have h2 := zmod4_ite_modeTruncated (-5 / 12) (by norm_num)
    refine ⟨h1.1, h1.2.1, h2.1, h2.2.1,
      fun h ↦ hEnc_u0 (by dsimp only [fourierEnc]; rw [h, id_eq]),
      fun h ↦ hDec_z0 (by dsimp only [fourierDec]; rw [h, id_eq]), hEnc_u0, hDec_z0, ?_, ?_⟩
    · change fourierDec (fourierEnc fourierModeZero) = _
      rw [show fourierEnc fourierModeZero = (3 / 2 : ℂ) • fourierModeZero +
        (0 : ℂ) • fourierModeAlt by simpa using fourierEnc_combo 1 0, fourierDec_combo]; norm_num
    · change fourierDec (fourierEnc fourierModeAlt) = _
      rw [show fourierEnc fourierModeAlt = (0 : ℂ) • fourierModeZero +
        (1 : ℂ) • fourierModeAlt by simpa using fourierEnc_combo 0 1, fourierDec_combo]; simp
  · exact ⟨(zmod4_ite_modeTruncated (-1 / 2) (by norm_num)).1,
      (zmod4_ite_modeTruncated (-1 / 2) (by norm_num)).2.1, rfl⟩
  · refine ⟨hFAmp_lip, by norm_num, fun t₀ n ↦ autoregressive_rollout_error_le_semigroup
      hFAmp_lip (Set.mapsTo_univ _ _) fourierSemigroup zero_le_one (Set.mem_univ _)
      (Set.mem_univ _) t₀ n, autoregressive_homogeneous_tendsto_atTop (by norm_num) ?_⟩
    rw [rolloutError_apply, rolloutIterate_zero, Nat.cast_zero, zero_mul,
      fourierSemigroup.apply_zero (Set.mem_univ _), add_sub_cancel_left, norm_smul,
      norm_fourierModeZero, mul_one]; norm_num
  · refine ⟨hFNeut_lip, fun k ↦ by
      rw [localApproxError_apply, fourierFNeut_apply, add_sub_cancel_left, norm_smul,
        norm_fourierModeZero, mul_one]; norm_num,
      fourierFNeut_rolloutError_norm, fno_cumulative_error_isTheta zero_lt_one le_rfl
        (by norm_num) (fun i _ ↦ by rw [fourierFNeut_rolloutError_norm i, one_mul])
        (fun i _ ↦ by rw [fourierFNeut_rolloutError_norm i, one_mul])⟩
  · refine ⟨fourierLatentVF_isLatentDynamicsLipschitz, fourierDec_isDecoderLipschitz,
      fun t₀ n ↦ ?_⟩
    have hprop2 := afno_physical_error_le_induced (Enc := fourierEnc)
      (zHat₀ := fourierEnc fourierU0 + (1 / 16 : ℂ) • fourierModeAlt) (u₀ := fourierU0)
      fourierDec_isDecoderLipschitz fourierLatentVF_isLatentDynamicsLipschitz zero_le_one
      (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _) (fourierSemigroup.mapsTo zero_le_one)
      (Set.mem_univ _) (Set.mem_univ _) t₀ n
    rwa [show rolloutIterate (fourierSemigroup 1) fourierU0 = fourierU by
      ext k; rw [rolloutIterate_apply,
        ← fourierSemigroup.iterate_eq zero_le_one k (Set.mem_univ _)]] at hprop2

end ConcreteFourierNonVacuity

end Papers.arxiv_2605_25413
