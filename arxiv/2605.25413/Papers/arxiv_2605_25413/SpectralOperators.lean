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

public import Papers.arxiv_2605_25413.Defs

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Spectral Operators, Latent Vector Field, and Training Losses

Parseval--Plancherel `L²` operator and Lipschitz bounds for Fourier neural operator layers,
parameter-conditioned latent vector fields, periodic central-difference Sobolev bounds, and
vanishing characterizations of the training loss functionals for *Autoregression-Free Neural
Operators for Time-Dependent PDEs* (`arXiv:2605.25413v3`), proved under standard Lean axioms.

## Main declarations

* `norm_dft_piLp_sq`, `norm_dftInv_piLp_sq`, `norm_spectralMultiplier_le`,
  `norm_spectralMultiplier_le_of_isModeTruncated`: Parseval `L²` identities and operator bounds.
* `lipschitzWith_spectralMultiplier`, `lipschitzWith_spectralConv`,
  `lipschitzWith_fourierLayerMap`, `lipschitzWith_stackedFourierLayers`: FNO Lipschitz bounds.
* `lipschitzWith_residualSpecLayer`, `alignParam`, `concatLatentParam`, `latentVectorField`,
  `lipschitzWith_latentVectorField`: parameter-conditioned field and uniform Lipschitz bound.
* `norm_centralDiff_le`, `reconLoss_ge_norm_sq`, `reconLoss_le_mul_norm_sq`,
  `reconLoss_eq_zero_iff`, `flowMatchingLoss_eq_zero_iff`,
  `latentConsistencyError_eq_zero_of_flowMatchingLoss_eq_zero`, `rolloutLoss_eq_zero_iff`,
  `totalLoss_components_eq_zero_iff`: periodic `H¹` stability and loss characterizations.

## Source correspondence

* `arxiv.tex` (`arXiv:2605.25413v3`):
  - Section 4.2: FNO spectral convolution and autoencoder Lipschitz bounds.
  - Section 4.3: flow-matching loss vanishing and latent consistency error.
  - Section 4.4: `alignParam`, `concatLatentParam`, `latentVectorField`.
  - Section 4.5: discrete `H¹` bounds and `L_rec`, `L_roll`, total loss.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal
open WithLp

namespace Papers.arxiv_2605_25413

/-! ### Pointwise Lifting Helper on Finite `L²` Grids -/

private theorem lipschitzWith_piLp_map {G V₁ V₂ : Type*} [Fintype G]
    [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup V₂] {f : V₁ → V₂} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    LipschitzWith K (fun u : PiLp 2 (fun _ : G ↦ V₁) ↦ toLp 2 fun x ↦ f (u x)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hsq : dist (toLp 2 fun x ↦ f (u x)) (toLp 2 fun x ↦ f (v x)) ^ 2 ≤
      ((K : ℝ) * dist u v) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, mul_pow, PiLp.dist_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    simpa [PiLp.toLp_apply, mul_pow] using
      pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (u x) (v x)) 2
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).mp hsq

/-! ### Parseval--Plancherel `L²` Bounds for Spectral Convolution and FNO Layers -/

section SpectralLinearity

variable {G V : Type*} [AddCommGroup G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The spectral multiplier maps `0` to `0`. -/
@[simp]
theorem spectralMultiplier_zero (R : AddChar G ℂ → (V →L[ℂ] V)) :
    spectralMultiplier G V R 0 = 0 := by
  ext x; simp [spectralMultiplier_apply]

/-- Additivity of `spectralMultiplier` in the grid field. -/
theorem spectralMultiplier_add (R : AddChar G ℂ → (V →L[ℂ] V))
    (u v : PiLp 2 (fun _ : G ↦ V)) :
    spectralMultiplier G V R (u + v) =
      spectralMultiplier G V R u + spectralMultiplier G V R v := by
  ext x
  simp only [PiLp.add_apply, spectralMultiplier_apply]
  have hfn : (fun χ : AddChar G ℂ ↦ R χ (AddChar.dft (u + v).ofLp χ)) =
      (fun χ ↦ R χ (AddChar.dft u.ofLp χ)) + (fun χ ↦ R χ (AddChar.dft v.ofLp χ)) := by
    ext χ; rw [ofLp_add, AddChar.dft_add, Pi.add_apply, map_add]; rfl
  rw [hfn, AddChar.dftInv_add, Pi.add_apply]

/-- Complex scalar homogeneity of `spectralMultiplier` in the grid field. -/
theorem spectralMultiplier_smul (R : AddChar G ℂ → (V →L[ℂ] V)) (c : ℂ)
    (u : PiLp 2 (fun _ : G ↦ V)) :
    spectralMultiplier G V R (c • u) = c • spectralMultiplier G V R u := by
  ext x
  simp only [PiLp.smul_apply, spectralMultiplier_apply]
  have hfn : (fun χ : AddChar G ℂ ↦ R χ (AddChar.dft (c • u).ofLp χ)) =
      c • (fun χ ↦ R χ (AddChar.dft u.ofLp χ)) := by
    ext χ; rw [ofLp_smul, AddChar.dft_smul, Pi.smul_apply, map_smul]; rfl
  rw [hfn, AddChar.dftInv_smul, Pi.smul_apply]

/-- Subtractivity of `spectralMultiplier` in the grid field. -/
theorem spectralMultiplier_sub (R : AddChar G ℂ → (V →L[ℂ] V))
    (u v : PiLp 2 (fun _ : G ↦ V)) :
    spectralMultiplier G V R (u - v) =
      spectralMultiplier G V R u - spectralMultiplier G V R v := by
  ext x
  simp only [PiLp.sub_apply, spectralMultiplier_apply]
  have hfn : (fun χ : AddChar G ℂ ↦ R χ (AddChar.dft (u - v).ofLp χ)) =
      (fun χ ↦ R χ (AddChar.dft u.ofLp χ)) - (fun χ ↦ R χ (AddChar.dft v.ofLp χ)) := by
    ext χ; rw [ofLp_sub, AddChar.dft_sub, Pi.sub_apply, map_sub]; rfl
  rw [hfn, AddChar.dftInv_sub, Pi.sub_apply]

/-- The spectral convolution maps `0` to `0`. -/
@[simp]
theorem spectralConv_zero (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V)) :
    spectralConv G V W R 0 = 0 := by
  ext x; simp [spectralConv_apply]

/-- Additivity of `spectralConv` in the grid field. -/
theorem spectralConv_add (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (u v : PiLp 2 (fun _ : G ↦ V)) :
    spectralConv G V W R (u + v) = spectralConv G V W R u + spectralConv G V W R v := by
  ext x; simp only [PiLp.add_apply, spectralConv_apply]
  rw [map_add, spectralMultiplier_add, PiLp.add_apply]; abel

/-- Complex scalar homogeneity of `spectralConv` in the grid field. -/
theorem spectralConv_smul (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V)) (c : ℂ)
    (u : PiLp 2 (fun _ : G ↦ V)) :
    spectralConv G V W R (c • u) = c • spectralConv G V W R u := by
  ext x; simp only [PiLp.smul_apply, spectralConv_apply]
  rw [map_smul, spectralMultiplier_smul, PiLp.smul_apply, smul_add]

/-- Subtractivity of `spectralConv` in the grid field. -/
theorem spectralConv_sub (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (u v : PiLp 2 (fun _ : G ↦ V)) :
    spectralConv G V W R (u - v) = spectralConv G V W R u - spectralConv G V W R v := by
  ext x; simp only [PiLp.sub_apply, spectralConv_apply]
  rw [map_sub, spectralMultiplier_sub, PiLp.sub_apply]; abel

end SpectralLinearity

section ParsevalAndLipschitz

variable {G V : Type*} [AddCommGroup G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Parseval--Plancherel `L²` norm identity for the discrete Fourier transform on `PiLp 2`. -/
theorem norm_dft_piLp_sq (u : PiLp 2 (fun _ : G ↦ V)) :
    ∑ χ : AddChar G ℂ, ‖AddChar.dft u.ofLp χ‖ ^ 2 = (Fintype.card G : ℝ) * ‖u‖ ^ 2 := by
  rw [AddChar.sum_norm_dft_sq_eq u.ofLp, PiLp.norm_sq_eq_of_L2 (fun _ : G ↦ V) u]

/-- Parseval--Plancherel `L²` norm identity for the inverse discrete Fourier transform on
`PiLp 2`. -/
theorem norm_dftInv_piLp_sq (F : AddChar G ℂ → V) :
    ‖toLp 2 (AddChar.dftInv F)‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖F χ‖ ^ 2 := by
  have h := norm_dft_piLp_sq (toLp 2 (AddChar.dftInv F))
  rw [ofLp_toLp, AddChar.dft_dftInv] at h
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Sharp Parseval `L²` operator norm bound for `spectralMultiplier`: the group-cardinality
factors from `dft` and `dftInv` cancel identically. -/
theorem norm_spectralMultiplier_le {R : AddChar G ℂ → (V →L[ℂ] V)} {CR : ℝ} (hCR : 0 ≤ CR)
    (hR : ∀ χ : AddChar G ℂ, ‖R χ‖ ≤ CR) (u : PiLp 2 (fun _ : G ↦ V)) :
    ‖spectralMultiplier G V R u‖ ≤ CR * ‖u‖ := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : ‖spectralMultiplier G V R u‖ ^ 2 ≤ (CR * ‖u‖) ^ 2 := by
    rw [spectralMultiplier_def, norm_dftInv_piLp_sq]
    have hsum : ∑ χ : AddChar G ℂ, ‖R χ (AddChar.dft u.ofLp χ)‖ ^ 2 ≤
        CR ^ 2 * ∑ χ : AddChar G ℂ, ‖AddChar.dft u.ofLp χ‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun χ _ ↦ ?_
      have hle : ‖R χ (AddChar.dft u.ofLp χ)‖ ≤ CR * ‖AddChar.dft u.ofLp χ‖ :=
        ((R χ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR χ) (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc
      (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖R χ (AddChar.dft u.ofLp χ)‖ ^ 2
          ≤ (Fintype.card G : ℝ)⁻¹ * (CR ^ 2 * ∑ χ : AddChar G ℂ, ‖AddChar.dft u.ofLp χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (CR * ‖u‖) ^ 2 := by rw [norm_dft_piLp_sq]; field_simp [hcard]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCR (norm_nonneg _))).mp hsq

/-- Sharp Parseval `L²` operator norm bound for a mode-truncated `spectralMultiplier`. -/
theorem norm_spectralMultiplier_le_of_isModeTruncated {M : Set (AddChar G ℂ)}
    {R : AddChar G ℂ → (V →L[ℂ] V)} {CR : ℝ} (hM : IsModeTruncated G V M R) (hCR : 0 ≤ CR)
    (hR : ∀ χ ∈ M, ‖R χ‖ ≤ CR) (u : PiLp 2 (fun _ : G ↦ V)) :
    ‖spectralMultiplier G V R u‖ ≤ CR * ‖u‖ := by
  classical
  refine norm_spectralMultiplier_le hCR (fun χ ↦ ?_) u
  by_cases hχ : χ ∈ M
  · exact hR χ hχ
  · rw [(isModeTruncated_iff G V M R).mp hM χ hχ, norm_zero]; exact hCR

/-- Global `LipschitzWith` bound for `spectralMultiplier` with nonnegative real constant `CR`. -/
theorem lipschitzWith_spectralMultiplier (R : AddChar G ℂ → (V →L[ℂ] V)) {CR : ℝ≥0}
    (hR : ∀ χ : AddChar G ℂ, ‖R χ‖ ≤ CR) :
    LipschitzWith CR (spectralMultiplier G V R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← spectralMultiplier_sub]
  exact norm_spectralMultiplier_le CR.coe_nonneg hR (u - v)

/-- Real-constant `LipschitzWith` bound for `spectralMultiplier`. -/
theorem lipschitzWith_spectralMultiplier' (R : AddChar G ℂ → (V →L[ℂ] V)) {CR : ℝ}
    (hCR : 0 ≤ CR) (hR : ∀ χ : AddChar G ℂ, ‖R χ‖ ≤ CR) :
    LipschitzWith CR.toNNReal (spectralMultiplier G V R) := by
  refine lipschitzWith_spectralMultiplier R fun χ ↦ ?_
  simpa [Real.coe_toNNReal CR hCR] using hR χ

/-- Global `LipschitzWith` bound for a mode-truncated `spectralMultiplier`. -/
theorem lipschitzWith_spectralMultiplier_of_isModeTruncated {M : Set (AddChar G ℂ)}
    (R : AddChar G ℂ → (V →L[ℂ] V)) {CR : ℝ≥0} (hM : IsModeTruncated G V M R)
    (hR : ∀ χ ∈ M, ‖R χ‖ ≤ CR) :
    LipschitzWith CR (spectralMultiplier G V R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← spectralMultiplier_sub]
  exact norm_spectralMultiplier_le_of_isModeTruncated hM CR.coe_nonneg hR (u - v)

/-- Sharp `L²` operator norm bound for `spectralConv`. -/
theorem norm_spectralConv_le (W : V →L[ℂ] V) {R : AddChar G ℂ → (V →L[ℂ] V)} {CR : ℝ}
    (hCR : 0 ≤ CR) (hR : ∀ χ : AddChar G ℂ, ‖R χ‖ ≤ CR) (u : PiLp 2 (fun _ : G ↦ V)) :
    ‖spectralConv G V W R u‖ ≤ (‖W‖ + CR) * ‖u‖ := by
  have heq : spectralConv G V W R u = (toLp 2 fun x ↦ W (u x)) + spectralMultiplier G V R u := by
    ext x; simp [spectralConv_apply]
  have hW : ‖toLp 2 fun x ↦ W (u x)‖ ≤ ‖W‖ * ‖u‖ := by
    have hsq : ‖toLp 2 fun x ↦ W (u x)‖ ^ 2 ≤ (‖W‖ * ‖u‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      simpa [PiLp.toLp_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg W) (norm_nonneg u))).mp hsq
  rw [heq]
  exact (norm_add_le _ _).trans
    ((add_le_add hW (norm_spectralMultiplier_le hCR hR u)).trans_eq (by ring))

/-- Global `LipschitzWith` bound for `spectralConv`. -/
theorem lipschitzWith_spectralConv (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V)) {CR : ℝ≥0}
    (hR : ∀ χ : AddChar G ℂ, ‖R χ‖ ≤ CR) :
    LipschitzWith (‖W‖₊ + CR) (spectralConv G V W R) := by
  have heq : spectralConv G V W R =
      (fun u : PiLp 2 (fun _ : G ↦ V) ↦ toLp 2 fun x ↦ W (u x)) +
        spectralMultiplier G V R := by ext u x; simp [spectralConv_apply]
  rw [heq]
  exact (lipschitzWith_piLp_map W.lipschitzWith).add (lipschitzWith_spectralMultiplier R hR)

/-- Global `LipschitzWith` bound for a single `FourierLayer` map. -/
theorem lipschitzWith_fourierLayerMap (L : FourierLayer G V) {Kσ CR : ℝ≥0}
    (hσ : LipschitzWith Kσ L.σ) (hR : ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR) :
    LipschitzWith (Kσ * (‖L.W‖₊ + CR + ‖L.B‖₊)) (fourierLayerMap L) := by
  have heq : fourierLayerMap L =
      (fun h : PiLp 2 (fun _ : G ↦ V) ↦ toLp 2 fun x ↦ L.σ (h x)) ∘
        (fun h ↦ spectralConv G V L.W L.R h + toLp 2 fun x ↦ L.B (h x)) := by
    ext h x; simp [fourierLayerMap_apply]
  rw [heq]
  exact (lipschitzWith_piLp_map hσ).comp
    ((lipschitzWith_spectralConv L.W L.R hR).add (lipschitzWith_piLp_map L.B.lipschitzWith))

/-- Global `LipschitzWith` bound for a mode-truncated `FourierLayer` map. -/
theorem lipschitzWith_fourierLayerMap_of_isModeTruncated (L : FourierLayer G V)
    {M : Set (AddChar G ℂ)} {Kσ CR : ℝ≥0} (hM : IsModeTruncated G V M L.R)
    (hσ : LipschitzWith Kσ L.σ) (hR : ∀ χ ∈ M, ‖L.R χ‖ ≤ CR) :
    LipschitzWith (Kσ * (‖L.W‖₊ + CR + ‖L.B‖₊)) (fourierLayerMap L) := by
  classical
  refine lipschitzWith_fourierLayerMap L hσ fun χ ↦ ?_
  by_cases hχ : χ ∈ M
  · exact hR χ hχ
  · rw [(isModeTruncated_iff G V M L.R).mp hM χ hχ, norm_zero]; exact CR.coe_nonneg

/-- Global `LipschitzWith` bound for a stacked list of `FourierLayer`s (covering both the FNO
encoder and FNO decoder). -/
theorem lipschitzWith_stackedFourierLayers (layers : List (FourierLayer G V))
    (Kσ CR : FourierLayer G V → ℝ≥0)
    (hσ : ∀ L ∈ layers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ layers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR L) :
    LipschitzWith (layers.map fun L ↦ Kσ L * (‖L.W‖₊ + CR L + ‖L.B‖₊)).prod
      (stackedFourierLayers layers) := by
  induction layers with
  | nil =>
    have heq : stackedFourierLayers ([] : List (FourierLayer G V)) = id := by
      ext u x; simp [stackedFourierLayers_nil]
    simpa [heq] using LipschitzWith.id
  | cons L ls ih =>
    have hL := lipschitzWith_fourierLayerMap L
      (hσ L List.mem_cons_self) (hR L List.mem_cons_self)
    have hls := ih (fun L' hmem ↦ hσ L' (List.mem_cons_of_mem L hmem))
      (fun L' hmem ↦ hR L' (List.mem_cons_of_mem L hmem))
    have heq : stackedFourierLayers (L :: ls) = stackedFourierLayers ls ∘ fourierLayerMap L := by
      ext u x; simp [stackedFourierLayers_cons]
    rw [heq, List.map_cons, List.prod_cons, mul_comm]; exact hls.comp hL

end ParsevalAndLipschitz

/-! ### Parameter-Conditioned Latent Vector Field and Residual Spectral Layers -/

section ParameterConditioning

/-- Spatially aligned parameter embedding `b̃(x) = b`, broadcast constantly across all spatial
grid points `x : G`. -/
@[nolint defsWithUnderscore]
def alignParam {G B : Type*} (b : B) : G → B := fun _ ↦ b

/-- Definitional formula for `alignParam`. -/
theorem alignParam_def {G B : Type*} (b : B) :
    alignParam (G := G) b = fun _ ↦ b := by rfl

/-- Pointwise evaluation formula for `alignParam`. -/
@[simp]
theorem alignParam_apply {G B : Type*} (b : B) (x : G) :
    alignParam (G := G) b x = b := by rfl

/-- Constancy of `alignParam` across grid points. -/
theorem alignParam_const {G B : Type*} (b : B) (x y : G) :
    alignParam (G := G) b x = alignParam (G := G) b y := by rfl

/-- Squared `L²` norm of the spatially aligned constant embedding `alignParam b`. -/
theorem norm_sq_toLp_alignParam {G B : Type*} [Fintype G] [NormedAddCommGroup B] (b : B) :
    ‖toLp 2 (alignParam (G := G) b)‖ ^ 2 = (Fintype.card G : ℝ) * ‖b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [alignParam_apply]

/-- `L²` norm of the spatially aligned constant embedding `alignParam b`. -/
theorem norm_toLp_alignParam {G B : Type*} [Fintype G] [NormedAddCommGroup B] (b : B) :
    ‖toLp 2 (alignParam (G := G) b)‖ = Real.sqrt (Fintype.card G) * ‖b‖ := by
  have hsq : ‖toLp 2 (alignParam (G := G) b)‖ ^ 2 = (Real.sqrt (Fintype.card G) * ‖b‖) ^ 2 := by
    rw [norm_sq_toLp_alignParam, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg b))).mp hsq

/-- Channel-wise concatenation `[z, b̃]` of a latent grid field `z` and the spatially aligned
parameter embedding `alignParam b`. -/
@[nolint defsWithUnderscore]
def concatLatentParam {G V B : Type*} (z : PiLp 2 (fun _ : G ↦ V)) (b : B) :
    PiLp 2 (fun _ : G ↦ V × B) :=
  toLp 2 fun x ↦ (z x, alignParam (G := G) b x)

/-- Definitional formula for `concatLatentParam`. -/
theorem concatLatentParam_def {G V B : Type*} (z : PiLp 2 (fun _ : G ↦ V)) (b : B) :
    concatLatentParam z b = toLp 2 fun x ↦ (z x, alignParam (G := G) b x) := by rfl

/-- Pointwise evaluation formula for `concatLatentParam`. -/
@[simp]
theorem concatLatentParam_apply {G V B : Type*} (z : PiLp 2 (fun _ : G ↦ V)) (b : B) (x : G) :
    concatLatentParam z b x = (z x, b) := by rfl

/-- Fixing `b`, the concatenation `z ↦ concatLatentParam z b` is an isometry on `PiLp 2`. -/
theorem isometry_concatLatentParam {G V B : Type*} [Fintype G]
    [NormedAddCommGroup V] [NormedAddCommGroup B] (b : B) :
    Isometry (fun z : PiLp 2 (fun _ : G ↦ V) ↦ concatLatentParam z b) := by
  refine Isometry.of_dist_eq fun z z' ↦ ?_
  have hsq : dist (concatLatentParam z b) (concatLatentParam z' b) ^ 2 = dist z z' ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [Prod.dist_eq]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Global `LipschitzWith` bound for a single `residualSpecLayer`. -/
theorem lipschitzWith_residualSpecLayer {G V : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (conv1x1 : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V)) (σ : V → V) {Kσ CR : ℝ≥0}
    (hσ : LipschitzWith Kσ σ) (hR : ∀ χ : AddChar G ℂ, ‖R χ‖ ≤ CR) :
    LipschitzWith (Kσ * (CR + ‖conv1x1‖₊)) (residualSpecLayer conv1x1 R σ) := by
  have heq : residualSpecLayer conv1x1 R σ = fourierLayerMap ⟨0, R, conv1x1, σ⟩ :=
    funext (residualSpecLayer_def conv1x1 R σ)
  rw [heq]; simpa using lipschitzWith_fourierLayerMap ⟨0, R, conv1x1, σ⟩ hσ hR

/-- Parameter-conditioned latent vector field `v_θ(z, b) = g_θ([z, b̃])` built from an initial
pointwise `1×1` projection `conv0` on concatenated channels and stacked residual spectral layers
`resLayers`. -/
@[nolint defsWithUnderscore]
noncomputable def latentVectorField {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace B] [AddCommMonoid B] [Module ℂ B]
    (conv0 : V × B →L[ℂ] V) (resLayers : List (FourierLayer G V))
    (z : PiLp 2 (fun _ : G ↦ V)) (b : B) : PiLp 2 (fun _ : G ↦ V) :=
  stackedFourierLayers resLayers (toLp 2 fun x ↦ conv0 (concatLatentParam z b x))

/-- Definitional formula for `latentVectorField`. -/
theorem latentVectorField_def {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace B] [AddCommMonoid B] [Module ℂ B]
    (conv0 : V × B →L[ℂ] V) (resLayers : List (FourierLayer G V))
    (z : PiLp 2 (fun _ : G ↦ V)) (b : B) :
    latentVectorField conv0 resLayers z b =
      stackedFourierLayers resLayers (toLp 2 fun x ↦ conv0 (concatLatentParam z b x)) := by rfl

/-- Evaluation of `latentVectorField` with zero residual layers reduces to `conv0`. -/
@[simp]
theorem latentVectorField_nil {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace B] [AddCommMonoid B] [Module ℂ B]
    (conv0 : V × B →L[ℂ] V) (z : PiLp 2 (fun _ : G ↦ V)) (b : B) :
    latentVectorField conv0 [] z b = toLp 2 fun x ↦ conv0 (z x, b) := by
  rw [latentVectorField_def, stackedFourierLayers_nil]; rfl

/-- Sharp parameter-uniform latent Lipschitz bound for `latentVectorField`: for any fixed
parameter `b`, `z ↦ latentVectorField conv0 resLayers z b` is `LipschitzWith` with constant
`‖conv0.comp (.inl ℂ V B)‖₊ * ∏_ℓ K_{σ,ℓ} * (C_{R,ℓ} + ‖B_ℓ‖₊)`, independent of `b`. -/
theorem lipschitzWith_latentVectorField {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace B] [AddCommMonoid B] [Module ℂ B]
    (conv0 : V × B →L[ℂ] V) (resLayers : List (FourierLayer G V))
    (Kσ CR : FourierLayer G V → ℝ≥0) (hW : ∀ L ∈ resLayers, L.W = 0)
    (hσ : ∀ L ∈ resLayers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ resLayers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR L) (b : B) :
    LipschitzWith
      (‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊ *
        (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod)
      (fun z ↦ latentVectorField conv0 resLayers z b) := by
  have hstack := lipschitzWith_stackedFourierLayers resLayers Kσ CR hσ hR
  have hmap : resLayers.map (fun L ↦ Kσ L * (‖L.W‖₊ + CR L + ‖L.B‖₊)) =
      resLayers.map (fun L ↦ Kσ L * (CR L + ‖L.B‖₊)) :=
    List.map_congr_left fun L hL ↦ by simp [hW L hL]
  rw [hmap] at hstack
  have hpt : LipschitzWith ‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊
      (fun v : V ↦ conv0 (v, b)) := by
    have hsplit : (fun v : V ↦ conv0 (v, b)) =
        (fun v : V ↦ conv0.comp (ContinuousLinearMap.inl ℂ V B) v + conv0 (0, b)) := by
      ext1 v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    simpa using (conv0.comp (ContinuousLinearMap.inl ℂ V B)).lipschitzWith.add
      (LipschitzWith.const (conv0 (0, b)))
  have hinit : LipschitzWith ‖conv0.comp (ContinuousLinearMap.inl ℂ V B)‖₊
      (fun z : PiLp 2 (fun _ : G ↦ V) ↦ toLp 2 fun x ↦ conv0 (concatLatentParam z b x)) := by
    simpa [concatLatentParam_apply] using lipschitzWith_piLp_map (G := G) hpt
  have heq : (fun z ↦ latentVectorField conv0 resLayers z b) = stackedFourierLayers resLayers ∘
      (fun z : PiLp 2 (fun _ : G ↦ V) ↦ toLp 2 fun x ↦ conv0 (concatLatentParam z b x)) :=
    funext fun z ↦ latentVectorField_def conv0 resLayers z b
  rw [heq, mul_comm]; exact hstack.comp hinit

/-- Parameter-uniform latent Lipschitz bound for `latentVectorField` in terms of `‖conv0‖₊`. -/
theorem lipschitzWith_latentVectorField_of_opNNNorm {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (conv0 : V × B →L[ℂ] V) (resLayers : List (FourierLayer G V))
    (Kσ CR : FourierLayer G V → ℝ≥0) (hW : ∀ L ∈ resLayers, L.W = 0)
    (hσ : ∀ L ∈ resLayers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ resLayers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR L) (b : B) :
    LipschitzWith (‖conv0‖₊ * (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod)
      (fun z ↦ latentVectorField conv0 resLayers z b) := by
  refine (lipschitzWith_latentVectorField conv0 resLayers Kσ CR hW hσ hR b).weaken ?_
  gcongr
  have hinl : ‖ContinuousLinearMap.inl ℂ V B‖₊ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℂ V B
  exact (conv0.opNNNorm_comp_le (.inl ℂ V B)).trans
    (by simpa using mul_le_of_le_one_right bot_le hinl)

/-- Parameter-uniform latent Lipschitz bound when the initial `1×1` layer splits as
`h^{(0)}(x) = L_z(z(x)) + L_b(b)`: the constant is `‖L_z‖₊ * ∏_ℓ K_{σ,ℓ} * (C_{R,ℓ} + ‖B_ℓ‖₊)`. -/
theorem lipschitzWith_latentVectorField_split {G V B : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace B] [AddCommMonoid B] [Module ℂ B]
    (Lz : V →L[ℂ] V) (Lb : B →L[ℂ] V) (resLayers : List (FourierLayer G V))
    (Kσ CR : FourierLayer G V → ℝ≥0) (hW : ∀ L ∈ resLayers, L.W = 0)
    (hσ : ∀ L ∈ resLayers, LipschitzWith (Kσ L) L.σ)
    (hR : ∀ L ∈ resLayers, ∀ χ : AddChar G ℂ, ‖L.R χ‖ ≤ CR L) (b : B) :
    LipschitzWith (‖Lz‖₊ * (resLayers.map fun L ↦ Kσ L * (CR L + ‖L.B‖₊)).prod)
      (fun z ↦ latentVectorField
        (Lz.comp (.fst ℂ V B) + Lb.comp (.snd ℂ V B)) resLayers z b) := by
  have hcomp : (Lz.comp (.fst ℂ V B) + Lb.comp (.snd ℂ V B)).comp
      (ContinuousLinearMap.inl ℂ V B) = Lz := by ext v; simp
  simpa [hcomp] using lipschitzWith_latentVectorField
    (Lz.comp (.fst ℂ V B) + Lb.comp (.snd ℂ V B)) resLayers Kσ CR hW hσ hR b

end ParameterConditioning

/-! ### Central Difference Sobolev Bounds and Training Loss Characterizations -/

section CentralDiffAndLosses

/-- Additivity of the discrete periodic central difference `centralDiff`. -/
theorem centralDiff_add {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin d) (h : ℝ)
    (u v : (∀ i : Fin d, ZMod (N i)) → V) :
    centralDiff j h (u + v) = centralDiff j h u + centralDiff j h v := by
  ext x; simp only [Pi.add_apply, centralDiff_apply]; rw [← smul_add]; congr 1; abel

/-- Subtractivity of the discrete periodic central difference `centralDiff`. -/
theorem centralDiff_sub {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin d) (h : ℝ)
    (u v : (∀ i : Fin d, ZMod (N i)) → V) :
    centralDiff j h (u - v) = centralDiff j h u - centralDiff j h v := by
  ext x; simp only [Pi.sub_apply, centralDiff_apply]; rw [← smul_sub]; congr 1; abel

/-- Scalar homogeneity of the discrete periodic central difference `centralDiff`. -/
theorem centralDiff_smul {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin d) (h c : ℝ)
    (u : (∀ i : Fin d, ZMod (N i)) → V) :
    centralDiff j h (c • u) = c • centralDiff j h u := by
  ext x; simp only [Pi.smul_apply, centralDiff_apply]; rw [← smul_sub, smul_comm]

/-- Discrete periodic `L²` bound on `centralDiff`: for `hGrid ≠ 0`,
`‖∇_j u‖_{L²} ≤ |hGrid|⁻¹ * ‖u‖_{L²}`. -/
theorem norm_centralDiff_le {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    (j : Fin d) {hGrid : ℝ} (hh : hGrid ≠ 0)
    (u : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    ‖toLp 2 (centralDiff j hGrid u.ofLp)‖ ≤ |hGrid|⁻¹ * ‖u‖ := by
  let e : ∀ i : Fin d, ZMod (N i) := Pi.single j 1
  have hsq : ‖toLp 2 (centralDiff j hGrid u.ofLp)‖ ^ 2 ≤ (|hGrid|⁻¹ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm (x : ∀ i : Fin d, ZMod (N i)) : ‖toLp 2 (centralDiff j hGrid u.ofLp) x‖ ^ 2 ≤
        (4 * hGrid ^ 2)⁻¹ * (2 * ‖u (x + e)‖ ^ 2 + 2 * ‖u (x - e)‖ ^ 2) := by
      have htri : ‖u (x + e) - u (x - e)‖ ≤ ‖u (x + e)‖ + ‖u (x - e)‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (u (x + e)) (-u (x - e))
      have htri_sq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : ‖u (x + e) - u (x - e)‖ ^ 2 ≤ 2 * ‖u (x + e)‖ ^ 2 + 2 * ‖u (x - e)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u (x + e)‖ - ‖u (x - e)‖)]
      rw [PiLp.toLp_apply, centralDiff_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hinv : (2 * hGrid)⁻¹ ^ 2 = (4 * hGrid ^ 2)⁻¹ := by ring
      rw [hinv]; exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hsum_add : ∑ x : ∀ i : Fin d, ZMod (N i), ‖u (x + e)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; exact Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl
    have hsum_sub : ∑ x : ∀ i : Fin d, ZMod (N i), ‖u (x - e)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; exact Fintype.sum_equiv (Equiv.subRight e) _ _ fun _ ↦ rfl
    refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_add, hsum_sub, mul_pow, inv_pow, sq_abs]
    field_simp [hh]; ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))).mp hsq

/-- Lower bound on the reconstruction loss `reconLoss` by the squared `L²` residual. -/
theorem reconLoss_ge_norm_sq {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    {wH1 : ℝ} (hw : 0 ≤ wH1) (hGrid : ℝ)
    (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    ‖u - uHat‖ ^ 2 ≤ reconLoss wH1 hGrid u uHat := by
  rw [reconLoss_def]
  exact le_add_of_nonneg_right (mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Upper bound on the reconstruction loss `reconLoss` in terms of the squared `L²` residual. -/
theorem reconLoss_le_mul_norm_sq {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    {wH1 hGrid : ℝ} (hw : 0 ≤ wH1) (hh : hGrid ≠ 0)
    (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    reconLoss wH1 hGrid u uHat ≤ (1 + wH1 * (d : ℝ) * hGrid⁻¹ ^ 2) * ‖u - uHat‖ ^ 2 := by
  rw [reconLoss_def]
  have hgrad : ∀ j : Fin d,
      ‖toLp 2 (centralDiff j hGrid u.ofLp) - toLp 2 (centralDiff j hGrid uHat.ofLp)‖ ^ 2 ≤
        hGrid⁻¹ ^ 2 * ‖u - uHat‖ ^ 2 := fun j ↦ by
    have heq : toLp 2 (centralDiff j hGrid u.ofLp) - toLp 2 (centralDiff j hGrid uHat.ofLp) =
        toLp 2 (centralDiff j hGrid (u - uHat).ofLp) := by
      rw [← toLp_sub, ← centralDiff_sub, ← ofLp_sub]
    rw [heq]
    simpa [mul_pow, inv_pow, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_centralDiff_le j hh (u - uHat)) 2
  have hsum : ∑ j : Fin d,
        ‖toLp 2 (centralDiff j hGrid u.ofLp) - toLp 2 (centralDiff j hGrid uHat.ofLp)‖ ^ 2 ≤
      (d : ℝ) * (hGrid⁻¹ ^ 2 * ‖u - uHat‖ ^ 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ hgrad j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (add_le_add (le_refl (‖u - uHat‖ ^ 2))
    (mul_le_mul_of_nonneg_left hsum hw)).trans_eq (by ring)

/-- Vanishing characterization of `reconLoss` for `0 ≤ wH1`: `reconLoss wH1 hGrid u uHat = 0` iff
`u = uHat`. -/
theorem reconLoss_eq_zero_iff {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    {wH1 : ℝ} (hw : 0 ≤ wH1) (hGrid : ℝ)
    (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    reconLoss wH1 hGrid u uHat = 0 ↔ u = uHat := by
  constructor
  · intro hzero
    have hle := reconLoss_ge_norm_sq hw hGrid u uHat; rw [hzero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
  · rintro rfl; rw [reconLoss_def]; simp

/-- Vanishing characterization of `flowMatchingLoss`: for nonempty `TIdx` and `Δt ≠ 0`,
`flowMatchingLoss TIdx v b Δt z zNext = 0` iff every pair `(z t, zNext t)` satisfies the explicit
Euler step `eulerStep v b Δt (z t) = zNext t`. -/
theorem flowMatchingLoss_eq_zero_iff {F B ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {TIdx : Finset ι} (hT : TIdx.Nonempty) {v : F → B → F} {b : B}
    {Δt : ℝ} (hΔt : Δt ≠ 0) {z zNext : ι → F} :
    flowMatchingLoss TIdx v b Δt z zNext = 0 ↔
      ∀ t ∈ TIdx, eulerStep v b Δt (z t) = zNext t := by
  rw [flowMatchingLoss_def]
  have hcard : (TIdx.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.card_pos.ne')
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hcard),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun t _ ↦ ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eulerStep_apply]
  constructor
  · intro hv; rw [hv, smul_inv_smul₀ hΔt, add_sub_cancel]
  · intro heul
    have hsub : zNext t - z t = Δt • v (z t) b := by rw [← heul, add_sub_cancel_left]
    rw [hsub, inv_smul_smul₀ hΔt]

/-- Vanishing flow-matching loss on exact latent transitions `zNext t = Ψ (z t)` implies zero
`latentConsistencyError` at every sampled index `t ∈ TIdx`. -/
theorem latentConsistencyError_eq_zero_of_flowMatchingLoss_eq_zero {F B : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {TIdx : Finset ℕ} (hT : TIdx.Nonempty) {v : F → B → F} {b : B}
    {Δt : ℝ} (hΔt : Δt ≠ 0) {Ψ : F → F} {z : ℕ → F}
    (hloss : flowMatchingLoss TIdx v b Δt z (fun t ↦ Ψ (z t)) = 0) :
    ∀ t ∈ TIdx, latentConsistencyError v b Δt Ψ z t = 0 := by
  intro t ht
  rw [latentConsistencyError_apply, (flowMatchingLoss_eq_zero_iff hT hΔt).mp hloss t ht,
    sub_self, norm_zero]

/-- Vanishing characterization of `rolloutLoss`: for nonempty sample set `S`,
`rolloutLoss S Enc Dec v b Δt K u = 0` iff every decoded latent Euler rollout step `s ∈ [1, K]`
matches `u ω s`. -/
theorem rolloutLoss_eq_zero_iff {E F B ι : Type*} [NormedAddCommGroup E] [Add F] [SMul ℝ F]
    {S : Finset ι} (hS : S.Nonempty) (Enc : E → F) (Dec : F → E) (v : F → B → F)
    (b : ι → B) (Δt : ι → ℝ) (K : ℕ) (u : ι → ℕ → E) :
    rolloutLoss S Enc Dec v b Δt K u = 0 ↔
      ∀ ω ∈ S, ∀ s ∈ Finset.Icc 1 K,
        Dec (latentRollout v (b ω) (Δt ω) (Enc (u ω 0)) s) = u ω s := by
  rw [rolloutLoss_def]
  have hcard : (S.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hcard),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun ω _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun s _ ↦ ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Combined vanishing characterization of `totalLoss` applied to the reconstruction,
flow-matching, and short-horizon rollout losses under strictly positive objective weights. -/
theorem totalLoss_components_eq_zero_iff {d : ℕ} {N : Fin d → ℕ} {V F B ιT ιS : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {wRec wFlow wRoll wH1 hGrid Δt : ℝ}
    (hw1 : 0 < wRec) (hw2 : 0 < wFlow) (hw3 : 0 < wRoll) (hwH1 : 0 ≤ wH1) (hΔt : Δt ≠ 0)
    (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V))
    {TIdx : Finset ιT} (hT : TIdx.Nonempty) (v : F → B → F) (bFlow : B) (z zNext : ιT → F)
    {S : Finset ιS} (hS : S.Nonempty)
    (Enc : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V) → F)
    (Dec : F → PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V))
    (bRoll : ιS → B) (ΔtRoll : ιS → ℝ) (K : ℕ)
    (uTraj : ιS → ℕ → PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    totalLoss wRec wFlow wRoll
        (reconLoss wH1 hGrid u uHat)
        (flowMatchingLoss TIdx v bFlow Δt z zNext)
        (rolloutLoss S Enc Dec v bRoll ΔtRoll K uTraj) = 0 ↔
      u = uHat ∧
        (∀ t ∈ TIdx, eulerStep v bFlow Δt (z t) = zNext t) ∧
        (∀ ω ∈ S, ∀ s ∈ Finset.Icc 1 K,
          Dec (latentRollout v (bRoll ω) (ΔtRoll ω) (Enc (uTraj ω 0)) s) = uTraj ω s) := by
  rw [totalLoss_eq_zero_iff hw1 hw2 hw3 (reconLoss_nonneg hwH1 hGrid u uHat)
      (flowMatchingLoss_nonneg TIdx v bFlow Δt z zNext)
      (rolloutLoss_nonneg S Enc Dec v bRoll ΔtRoll K uTraj),
    reconLoss_eq_zero_iff hwH1 hGrid u uHat, flowMatchingLoss_eq_zero_iff hT hΔt,
    rolloutLoss_eq_zero_iff hS Enc Dec v bRoll ΔtRoll K uTraj]

end CentralDiffAndLosses

end Papers.arxiv_2605_25413
