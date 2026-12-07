module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2606_18221.Defs

import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Pointwise Lifting, Periodic Coordinates, and Global Spectral Branch of LGNO

Mathematical formalization of the pointwise lifting map, periodic trigonometric coordinate
augmentation (Appendix B.1), and 1D/2D global spectral branches (Section 3.2,
`\eqref{eq:spectral_branch}`) of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global
Neural Operator for Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`), verified under standard
Lean axioms:

1. **Pointwise lifting and periodic coordinate embeddings**: `liftField`, `periodicCoordPair1D`,
   `appendPeriodicCoords1D`, and `appendPeriodicCoords2D`, with unit-circle identities
   ($\sin^2 + \cos^2 = 1$) and exact integer-lattice periodicity.
2. **Global 1D spectral branch**: `realToComplex`, `IsBandLimited1D`, `IsConjSymmetric1D`, inverse
   DFT reflection formula `invDFT_eq_smul_dft_comp_neg`, `spectralConvComplex1D`, `spectralConv1D`,
   and `spectralBranch1D`, with linearity, low-pass band-limiting, zero imaginary part under
   conjugate symmetry, and discrete spatial translation equivariance via `ZMod.dft_cyclicTranslate`.
3. **Global 2D spectral branch**: `IsBandLimited2D`, `spectralConvComplex2D`, `spectralConv2D`, and
   `spectralBranch2D` built on canonical `ZMod.dft2D`
   (`PaperLib.Analysis.Fourier.RectangularDFT`) on `ZMod H × ZMod W`, with linearity, low-pass
   band-limiting, and 2D spatial translation equivariance.

## Main declarations

- `Papers.arxiv_2606_18221.liftField`, `Papers.arxiv_2606_18221.periodicCoordPair1D`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords1D`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords1D_sin_sq_add_cos_sq`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords1D_sin_intCast`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords1D_cos_intCast`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords1D_periodic_int`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords2D`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords2D_circle_x`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords2D_circle_y`,
  `Papers.arxiv_2606_18221.appendPeriodicCoords2D_periodic_int`.
- `Papers.arxiv_2606_18221.realToComplex`,
  `Papers.arxiv_2606_18221.IsBandLimited1D`, `Papers.arxiv_2606_18221.IsConjSymmetric1D`,
  `Papers.arxiv_2606_18221.invDFT_eq_smul_dft_comp_neg`,
  `Papers.arxiv_2606_18221.spectralConvComplex1D`,
  `Papers.arxiv_2606_18221.spectralConvComplex1D_add`,
  `Papers.arxiv_2606_18221.spectralConvComplex1D_smul`,
  `Papers.arxiv_2606_18221.spectralConvComplex1D_of_isBandLimited1D`,
  `Papers.arxiv_2606_18221.spectralConvComplex1D_translate`,
  `Papers.arxiv_2606_18221.spectralConvComplex1D_im_eq_zero`,
  `Papers.arxiv_2606_18221.spectralConv1D`, `Papers.arxiv_2606_18221.spectralConv1D_add`,
  `Papers.arxiv_2606_18221.spectralConv1D_smul`,
  `Papers.arxiv_2606_18221.spectralConv1D_translate`,
  `Papers.arxiv_2606_18221.spectralBranch1D`,
  `Papers.arxiv_2606_18221.spectralBranch1D_translate`.
- `Papers.arxiv_2606_18221.IsBandLimited2D`,
  `Papers.arxiv_2606_18221.spectralConvComplex2D`,
  `Papers.arxiv_2606_18221.spectralConvComplex2D_of_isBandLimited2D`,
  `Papers.arxiv_2606_18221.spectralConvComplex2D_translate`,
  `Papers.arxiv_2606_18221.spectralConv2D`, `Papers.arxiv_2606_18221.spectralConv2D_add`,
  `Papers.arxiv_2606_18221.spectralConv2D_smul`,
  `Papers.arxiv_2606_18221.spectralConv2D_translate`,
  `Papers.arxiv_2606_18221.spectralBranch2D`,
  `Papers.arxiv_2606_18221.spectralBranch2D_translate`.

## Source correspondence

- `secs/methods.tex`, Section 3.2 (`\label{subsec:hybrid_backbone}`,
  `\eqref{eq:spectral_branch}`, lines 52–75): `liftField`, `realToComplex`, `IsBandLimited1D`,
  `IsConjSymmetric1D`, `spectralConvComplex1D`, `spectralConv1D`, `spectralBranch1D`,
  `IsBandLimited2D`, `spectralConvComplex2D`, `spectralConv2D`, `spectralBranch2D`.
- `secs/appendix.tex`, Section B.1
  (`\label{apx:implementation_details}`, lines 247–250): `periodicCoordPair1D`,
  `appendPeriodicCoords1D`, `appendPeriodicCoords2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open scoped Matrix

/-! ### 1. Pointwise Lifting and Periodic Coordinate Augmentation -/

section LiftingAndCoordinates

/-- Pointwise affine lifting followed by activation $\mathbf{h}^1(x) = \sigma(P_\theta(u(x)))$. -/
def liftField {ι : Type*} {d dH : ℕ} (σ : ℝ → ℝ)
    (P : NeuralNetwork.AffineLayer d dH) (u : ι → Fin d → ℝ) (x : ι) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ (P.eval (u x))

theorem liftField_def {ι : Type*} {d dH : ℕ} (σ : ℝ → ℝ)
    (P : NeuralNetwork.AffineLayer d dH) (u : ι → Fin d → ℝ) :
    liftField σ P u = fun x ↦ NeuralNetwork.multidimAct σ (P.eval (u x)) := by rfl

@[simp, grind =] theorem liftField_apply {ι : Type*} {d dH : ℕ} (σ : ℝ → ℝ)
    (P : NeuralNetwork.AffineLayer d dH) (u : ι → Fin d → ℝ) (x : ι) (i : Fin dH) :
    liftField σ P u x i = σ ((P.weight *ᵥ u x) i + P.bias i) := by
  change NeuralNetwork.multidimAct σ (P.eval (u x)) i = _
  rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]

/-- Pointwise lifting maps spatially constant fields to spatially constant latent fields. -/
@[simp] theorem liftField_const {ι : Type*} {d dH : ℕ} (σ : ℝ → ℝ)
    (P : NeuralNetwork.AffineLayer d dH) (c : Fin d → ℝ) :
    liftField σ P (fun _ : ι ↦ c) = fun _ : ι ↦ NeuralNetwork.multidimAct σ (P.eval c) := by rfl

/-- Periodic 1D trigonometric coordinate pair $(\sin(2\pi j/N), \cos(2\pi j/N))$. -/
noncomputable def periodicCoordPair1D (N : ℕ) (j : ZMod N) : Fin 2 → ℝ :=
  ![Real.sin (2 * Real.pi * (j.val : ℝ) / (N : ℝ)),
    Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))]

theorem periodicCoordPair1D_def (N : ℕ) (j : ZMod N) :
    periodicCoordPair1D N j = ![Real.sin (2 * Real.pi * (j.val : ℝ) / (N : ℝ)),
      Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))] := by rfl

@[simp, grind =] theorem periodicCoordPair1D_zero (N : ℕ) (j : ZMod N) :
    periodicCoordPair1D N j 0 = Real.sin (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by rfl
@[simp, grind =] theorem periodicCoordPair1D_one (N : ℕ) (j : ZMod N) :
    periodicCoordPair1D N j 1 = Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by rfl

/-- Appends $(\sin(2\pi\,\mathrm{val}(j)/N), \cos(2\pi\,\mathrm{val}(j)/N))$ to a field on
`ZMod N`. -/
noncomputable def appendPeriodicCoords1D {N d : ℕ}
    (u : ZMod N → Fin d → ℝ) (j : ZMod N) : Fin (d + 2) → ℝ :=
  Fin.append (u j) (periodicCoordPair1D N j)

theorem appendPeriodicCoords1D_def {N d : ℕ} (u : ZMod N → Fin d → ℝ) (j : ZMod N) :
    appendPeriodicCoords1D u j = Fin.append (u j) (periodicCoordPair1D N j) := by rfl

@[simp, grind =] theorem appendPeriodicCoords1D_castAdd {N d : ℕ}
    (u : ZMod N → Fin d → ℝ) (j : ZMod N) (c : Fin d) :
    appendPeriodicCoords1D u j (Fin.castAdd 2 c) = u j c := by
  rw [appendPeriodicCoords1D_def, Fin.append_left]

@[simp, grind =] theorem appendPeriodicCoords1D_sin {N d : ℕ}
    (u : ZMod N → Fin d → ℝ) (j : ZMod N) :
    appendPeriodicCoords1D u j (Fin.natAdd d (0 : Fin 2)) =
      Real.sin (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  rw [appendPeriodicCoords1D_def, Fin.append_right, periodicCoordPair1D_zero]

@[simp, grind =] theorem appendPeriodicCoords1D_cos {N d : ℕ}
    (u : ZMod N → Fin d → ℝ) (j : ZMod N) :
    appendPeriodicCoords1D u j (Fin.natAdd d (1 : Fin 2)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  rw [appendPeriodicCoords1D_def, Fin.append_right, periodicCoordPair1D_one]

/-- Unit-circle identity $\sin^2 + \cos^2 = 1$ for `appendPeriodicCoords1D`. -/
theorem appendPeriodicCoords1D_sin_sq_add_cos_sq {N d : ℕ}
    (u : ZMod N → Fin d → ℝ) (j : ZMod N) :
    appendPeriodicCoords1D u j (Fin.natAdd d (0 : Fin 2)) ^ 2 +
      appendPeriodicCoords1D u j (Fin.natAdd d (1 : Fin 2)) ^ 2 = 1 := by
  rw [appendPeriodicCoords1D_sin, appendPeriodicCoords1D_cos]; exact Real.sin_sq_add_cos_sq _

private lemma angle_intCast_eq_add_int_mul_two_pi {N : ℕ} [NeZero N] (k : ℤ) :
    ∃ q : ℤ, 2 * Real.pi * (k : ℝ) / (N : ℝ) =
      2 * Real.pi * (((k : ZMod N).val : ℕ) : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val] :
      ((((k : ZMod N).val : ℕ) : ℤ) : ZMod N) = (k : ZMod N))
  refine ⟨q, ?_⟩
  have hkq : (k : ℝ) = (((k : ZMod N).val : ℕ) : ℝ) + (N : ℝ) * (q : ℝ) := by
    have hqR : (k : ℝ) - (((k : ZMod N).val : ℕ) : ℝ) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [hkq]; field_simp [hN]

/-- For $N \neq 0$, the sine channel at $(k \bmod N)$ equals $\sin(2\pi k / N)$. -/
theorem appendPeriodicCoords1D_sin_intCast {N d : ℕ} [NeZero N]
    (u : ZMod N → Fin d → ℝ) (k : ℤ) :
    appendPeriodicCoords1D u (k : ZMod N) (Fin.natAdd d (0 : Fin 2)) =
      Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [appendPeriodicCoords1D_sin]
  obtain ⟨q, hq⟩ := angle_intCast_eq_add_int_mul_two_pi (N := N) k
  rw [hq, Real.sin_add_int_mul_two_pi]

/-- For $N \neq 0$, the cosine channel at $(k \bmod N)$ equals $\cos(2\pi k / N)$. -/
theorem appendPeriodicCoords1D_cos_intCast {N d : ℕ} [NeZero N]
    (u : ZMod N → Fin d → ℝ) (k : ℤ) :
    appendPeriodicCoords1D u (k : ZMod N) (Fin.natAdd d (1 : Fin 2)) =
      Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [appendPeriodicCoords1D_cos]
  obtain ⟨q, hq⟩ := angle_intCast_eq_add_int_mul_two_pi (N := N) k
  rw [hq, Real.cos_add_int_mul_two_pi]

/-- Exact discrete $N$-periodicity of `appendPeriodicCoords1D` under $k \mapsto k + N$. -/
theorem appendPeriodicCoords1D_periodic_int {N d : ℕ} (u : ZMod N → Fin d → ℝ) (k : ℤ) :
    appendPeriodicCoords1D u (((k + (N : ℤ) : ℤ) : ZMod N)) =
      appendPeriodicCoords1D u (k : ZMod N) := by
  rw [show (((k + (N : ℤ) : ℤ) : ZMod N)) = (k : ZMod N) by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]]

/-- Appends four 2D periodic coordinate channels
$(\sin(2\pi i/H), \cos(2\pi i/H), \sin(2\pi j/W), \cos(2\pi j/W))$ to a field on
`ZMod H × ZMod W`. -/
noncomputable def appendPeriodicCoords2D {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) : Fin (d + 4) → ℝ :=
  Fin.append (u p) ![periodicCoordPair1D H p.1 0, periodicCoordPair1D H p.1 1,
    periodicCoordPair1D W p.2 0, periodicCoordPair1D W p.2 1]

theorem appendPeriodicCoords2D_def {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p = Fin.append (u p) ![periodicCoordPair1D H p.1 0,
      periodicCoordPair1D H p.1 1, periodicCoordPair1D W p.2 0, periodicCoordPair1D W p.2 1] := by
  rfl

@[simp, grind =] theorem appendPeriodicCoords2D_castAdd {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) (c : Fin d) :
    appendPeriodicCoords2D u p (Fin.castAdd 4 c) = u p c := by
  rw [appendPeriodicCoords2D_def, Fin.append_left]

@[simp, grind =] theorem appendPeriodicCoords2D_sin_x {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p (Fin.natAdd d (0 : Fin 4)) =
      Real.sin (2 * Real.pi * (p.1.val : ℝ) / (H : ℝ)) := by
  rw [appendPeriodicCoords2D_def, Fin.append_right]; rfl
@[simp, grind =] theorem appendPeriodicCoords2D_cos_x {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p (Fin.natAdd d (1 : Fin 4)) =
      Real.cos (2 * Real.pi * (p.1.val : ℝ) / (H : ℝ)) := by
  rw [appendPeriodicCoords2D_def, Fin.append_right]; rfl
@[simp, grind =] theorem appendPeriodicCoords2D_sin_y {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p (Fin.natAdd d (2 : Fin 4)) =
      Real.sin (2 * Real.pi * (p.2.val : ℝ) / (W : ℝ)) := by
  rw [appendPeriodicCoords2D_def, Fin.append_right]; rfl
@[simp, grind =] theorem appendPeriodicCoords2D_cos_y {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p (Fin.natAdd d (3 : Fin 4)) =
      Real.cos (2 * Real.pi * (p.2.val : ℝ) / (W : ℝ)) := by
  rw [appendPeriodicCoords2D_def, Fin.append_right]; rfl

/-- Unit-circle identity for the first coordinate pair of `appendPeriodicCoords2D`. -/
theorem appendPeriodicCoords2D_circle_x {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p (Fin.natAdd d (0 : Fin 4)) ^ 2 +
      appendPeriodicCoords2D u p (Fin.natAdd d (1 : Fin 4)) ^ 2 = 1 := by
  rw [appendPeriodicCoords2D_sin_x, appendPeriodicCoords2D_cos_x]; exact Real.sin_sq_add_cos_sq _

/-- Unit-circle identity for the second coordinate pair of `appendPeriodicCoords2D`. -/
theorem appendPeriodicCoords2D_circle_y {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (p : ZMod H × ZMod W) :
    appendPeriodicCoords2D u p (Fin.natAdd d (2 : Fin 4)) ^ 2 +
      appendPeriodicCoords2D u p (Fin.natAdd d (3 : Fin 4)) ^ 2 = 1 := by
  rw [appendPeriodicCoords2D_sin_y, appendPeriodicCoords2D_cos_y]; exact Real.sin_sq_add_cos_sq _

/-- Exact discrete $(H, W)$-periodicity of `appendPeriodicCoords2D` on the integer lattice. -/
theorem appendPeriodicCoords2D_periodic_int {H W d : ℕ}
    (u : (ZMod H × ZMod W) → Fin d → ℝ) (k₁ k₂ : ℤ) :
    appendPeriodicCoords2D u
      ((((k₁ + (H : ℤ) : ℤ) : ZMod H), (((k₂ + (W : ℤ) : ℤ) : ZMod W)))) =
      appendPeriodicCoords2D u ((k₁ : ZMod H), (k₂ : ZMod W)) := by
  have h1 : (((k₁ + (H : ℤ) : ℤ) : ZMod H)) = (k₁ : ZMod H) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have h2 : (((k₂ + (W : ℤ) : ℤ) : ZMod W)) = (k₂ : ZMod W) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  rw [h1, h2]

end LiftingAndCoordinates

/-! ### 2. Global Spectral Branch in 1D -/

section SpectralBranch1D

/-- Real-to-complex lifting of a multi-channel field on any spatial index type `ι`. -/
def realToComplex {ι : Type*} {d : ℕ} (v : ι → Fin d → ℝ) : ι → Fin d → ℂ := fun x m ↦ (v x m : ℂ)

theorem realToComplex_def {ι : Type*} {d : ℕ} (v : ι → Fin d → ℝ) :
    realToComplex v = fun x m ↦ (v x m : ℂ) := by rfl

@[simp, grind =] theorem realToComplex_apply {ι : Type*} {d : ℕ} (v : ι → Fin d → ℝ) (x : ι)
    (m : Fin d) : realToComplex v x m = (v x m : ℂ) := by rfl

@[simp] theorem realToComplex_zero {ι : Type*} {d : ℕ} :
    realToComplex (0 : ι → Fin d → ℝ) = 0 := by ext x m; simp

@[simp] theorem realToComplex_const_zero {ι : Type*} {d : ℕ} :
    realToComplex (fun (_ : ι) (_ : Fin d) ↦ (0 : ℝ)) = 0 := by ext x m; simp

@[simp] theorem realToComplex_add {ι : Type*} {d : ℕ} (u v : ι → Fin d → ℝ) :
    realToComplex (fun x m ↦ u x m + v x m) = realToComplex u + realToComplex v := by ext x m; simp

@[simp] theorem realToComplex_sub {ι : Type*} {d : ℕ} (u v : ι → Fin d → ℝ) :
    realToComplex (fun x m ↦ u x m - v x m) = realToComplex u - realToComplex v := by ext x m; simp

/-- Low-pass 1D band-limiting predicate: $R(k) = 0$ for $k \notin \text{modes}$. -/
def IsBandLimited1D {N dH : ℕ} (modes : Finset (ZMod N))
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) : Prop := ∀ k, k ∉ modes → R k = 0

theorem isBandLimited1D_def {N dH : ℕ} (modes : Finset (ZMod N))
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) :
    IsBandLimited1D modes R = ∀ k, k ∉ modes → R k = 0 := by rfl

@[simp, grind =] theorem isBandLimited1D_iff {N dH : ℕ} {modes : Finset (ZMod N)}
    {R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ} :
    IsBandLimited1D modes R ↔ ∀ k, k ∉ modes → R k = 0 := by rfl

theorem isBandLimited1D_zero {N dH : ℕ} (modes : Finset (ZMod N)) :
    IsBandLimited1D modes (0 : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) := fun _ _ ↦ rfl

/-- Conjugate-symmetry predicate $R(-k) = \overline{R(k)}$ for 1D Fourier multipliers. -/
def IsConjSymmetric1D {N dH : ℕ} (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) : Prop :=
  ∀ k, R (-k) = (R k).map star

theorem isConjSymmetric1D_def {N dH : ℕ} (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) :
    IsConjSymmetric1D R = ∀ k, R (-k) = (R k).map star := by rfl

@[simp, grind =] theorem isConjSymmetric1D_iff {N dH : ℕ}
    {R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ} :
    IsConjSymmetric1D R ↔ ∀ k, R (-k) = (R k).map star := by rfl

theorem isConjSymmetric1D_zero {N dH : ℕ} :
    IsConjSymmetric1D (0 : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) := by intro k; ext i j; simp

/-- The identity Fourier multiplier $R(k) = I$ satisfies `IsConjSymmetric1D`. -/
theorem isConjSymmetric1D_const_one {N dH : ℕ} :
    IsConjSymmetric1D (fun _ : ZMod N ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) := by
  intro k; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Inverse DFT reflection formula: `ZMod.dft.symm Ψ = (N : ℂ)⁻¹ • ZMod.dft (Ψ ∘ Neg.neg)`. -/
theorem invDFT_eq_smul_dft_comp_neg {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) :
    (ZMod.dft.symm Ψ : ZMod N → E) = (N : ℂ)⁻¹ • ZMod.dft (Ψ ∘ Neg.neg) := by
  ext j; rw [ZMod.invDFT_apply, Pi.smul_apply, ZMod.dft_apply]
  refine congrArg ((N : ℂ)⁻¹ • ·) (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun k ↦ ?_)
  simp only [Equiv.neg_apply, Function.comp_apply, neg_mul, neg_neg]

/-- Complex 1D spectral convolution $\mathcal{F}^{-1}(k \mapsto R(k)\,\widehat{h}(k))$. -/
noncomputable def spectralConvComplex1D {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h : ZMod N → Fin dH → ℂ) : ZMod N → Fin dH → ℂ :=
  ZMod.dft.symm (fun k ↦ R k *ᵥ ZMod.dft h k)

theorem spectralConvComplex1D_def {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h : ZMod N → Fin dH → ℂ) :
    spectralConvComplex1D R h = ZMod.dft.symm (fun k ↦ R k *ᵥ ZMod.dft h k) := by rfl

/-- Identity multiplier recovery: `spectralConvComplex1D (fun _ ↦ 1) h = h`. -/
@[simp, grind =] theorem spectralConvComplex1D_one {N dH : ℕ} [NeZero N]
    (h : ZMod N → Fin dH → ℂ) :
    spectralConvComplex1D (fun _ : ZMod N ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) h = h := by
  rw [spectralConvComplex1D_def]; simp only [Matrix.one_mulVec]; exact ZMod.dft.symm_apply_apply h

@[simp, grind =] theorem spectralConvComplex1D_zero_mul {N dH : ℕ} [NeZero N]
    (h : ZMod N → Fin dH → ℂ) :
    spectralConvComplex1D (0 : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) h = 0 := by
  rw [spectralConvComplex1D_def]; simp only [Pi.zero_apply, Matrix.zero_mulVec]
  exact map_zero ZMod.dft.symm

/-- Additivity of `spectralConvComplex1D` in the input field. -/
theorem spectralConvComplex1D_add {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h₁ h₂ : ZMod N → Fin dH → ℂ) :
    spectralConvComplex1D R (h₁ + h₂) =
      spectralConvComplex1D R h₁ + spectralConvComplex1D R h₂ := by
  rw [spectralConvComplex1D_def, spectralConvComplex1D_def, spectralConvComplex1D_def]
  have hmode : (fun k ↦ R k *ᵥ ZMod.dft (h₁ + h₂) k) =
      (fun k ↦ R k *ᵥ ZMod.dft h₁ k) + fun k ↦ R k *ᵥ ZMod.dft h₂ k := by
    ext k i; simp only [map_add, Pi.add_apply, Matrix.mulVec_add]
  rw [hmode, map_add]

/-- Complex scalar homogeneity of `spectralConvComplex1D`. -/
theorem spectralConvComplex1D_smul {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (α : ℂ) (h : ZMod N → Fin dH → ℂ) :
    spectralConvComplex1D R (α • h) = α • spectralConvComplex1D R h := by
  rw [spectralConvComplex1D_def, spectralConvComplex1D_def]
  have hmode : (fun k ↦ R k *ᵥ ZMod.dft (α • h) k) = α • fun k ↦ R k *ᵥ ZMod.dft h k := by
    ext k i; simp only [map_smul, Pi.smul_apply, Matrix.mulVec_smul]
  rw [hmode, map_smul]

/-- Under `IsBandLimited1D modes R`, `spectralConvComplex1D R h j` sums only over `modes`. -/
theorem spectralConvComplex1D_of_isBandLimited1D {N dH : ℕ} [NeZero N]
    {modes : Finset (ZMod N)} {R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ}
    (hR : IsBandLimited1D modes R) (h : ZMod N → Fin dH → ℂ) (j : ZMod N) :
    spectralConvComplex1D R h j =
      (N : ℂ)⁻¹ • ∑ k ∈ modes, ZMod.stdAddChar (j * k) • (R k *ᵥ ZMod.dft h k) := by
  rw [spectralConvComplex1D_def, ZMod.invDFT_apply]; refine congrArg ((N : ℂ)⁻¹ • ·) ?_; symm
  have hzero : ∀ k ∈ (Finset.univ : Finset (ZMod N)), k ∉ modes →
      ZMod.stdAddChar (j * k) • (R k *ᵥ ZMod.dft h k) = 0 := fun k _ hk ↦ by
    rw [isBandLimited1D_iff.mp hR k hk, Matrix.zero_mulVec, smul_zero]
  simpa only [mul_comm] using Finset.sum_subset (Finset.subset_univ modes) hzero

/-- Inverse discrete Fourier phase-modulation property on `ZMod N`. -/
theorem invDFT_phase_shift {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) (a j : ZMod N) :
    ZMod.dft.symm (fun k ↦ ZMod.stdAddChar (-(a * k)) • Ψ k) j = ZMod.dft.symm Ψ (j - a) := by
  rw [ZMod.invDFT_apply, ZMod.invDFT_apply]
  refine congrArg ((N : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← mul_smul, ← AddChar.map_add_eq_mul]; congr 2; ring

/-- Exact spatial translation equivariance of `spectralConvComplex1D` via
`ZMod.dft_cyclicTranslate`. -/
theorem spectralConvComplex1D_translate {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h : ZMod N → Fin dH → ℂ) (a : ZMod N) :
    spectralConvComplex1D R (fun j ↦ h (j - a)) =
      fun j ↦ spectralConvComplex1D R h (j - a) := by
  ext j i; rw [spectralConvComplex1D_def, spectralConvComplex1D_def]
  have htr : (fun l ↦ h (l - a)) = ZMod.cyclicTranslate a h := (ZMod.cyclicTranslate_def a h).symm
  have hmode : (fun k ↦ R k *ᵥ ZMod.dft (fun l ↦ h (l - a)) k) =
      fun k ↦ ZMod.stdAddChar (-(a * k)) • (R k *ᵥ ZMod.dft h k) := by
    ext k m; rw [htr, ZMod.dft_cyclicTranslate, Matrix.mulVec_smul]
  rw [hmode, invDFT_phase_shift]

private lemma star_stdAddChar_zmod {N : ℕ} [NeZero N] (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

private lemma dft_realToComplex_neg {N dH : ℕ} [NeZero N]
    (h : ZMod N → Fin dH → ℝ) (k : ZMod N) (m : Fin dH) :
    ZMod.dft (realToComplex h) (-k) m =
      (starRingEnd ℂ) (ZMod.dft (realToComplex h) k m) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ZMod.stdAddChar (-(j * -k)) * realToComplex h j m =
    (starRingEnd ℂ) (ZMod.stdAddChar (-(j * k)) * realToComplex h j m)
  rw [realToComplex_apply, map_mul, star_stdAddChar_zmod, Complex.conj_ofReal]; congr 2; ring

/-- Real-valuedness under conjugate symmetry: when `IsConjSymmetric1D R` holds and $h$ is real,
`(spectralConvComplex1D R (realToComplex h) j i).im = 0`. -/
theorem spectralConvComplex1D_im_eq_zero {N dH : ℕ} [NeZero N]
    {R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ} (hR : IsConjSymmetric1D R)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) (i : Fin dH) :
    (spectralConvComplex1D R (realToComplex h) j i).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  let Ψ : ZMod N → Fin dH → ℂ := fun k ↦ R k *ᵥ ZMod.dft (realToComplex h) k
  have hΨ : ∀ k : ZMod N, Ψ (-k) i = (starRingEnd ℂ) (Ψ k i) := fun k ↦ by
    simp only [Ψ, Matrix.mulVec, dotProduct, isConjSymmetric1D_iff.mp hR k, Matrix.map_apply,
      dft_realToComplex_neg]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_mul]; rfl
  have hexp : spectralConvComplex1D R (realToComplex h) j i =
      (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar (k * j) * Ψ k i := by
    rw [spectralConvComplex1D_def, ZMod.invDFT_apply, Pi.smul_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Ψ]
  rw [hexp, map_mul, map_inv₀, map_natCast, map_sum]; congr 1
  have hterm : ∀ k : ZMod N, (starRingEnd ℂ) (ZMod.stdAddChar (k * j) * Ψ k i) =
      ZMod.stdAddChar ((-k) * j) * Ψ (-k) i := fun k ↦ by
    rw [map_mul, ← hΨ k, star_stdAddChar_zmod]; congr 2; ring
  simp_rw [hterm]; exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun _ ↦ rfl

/-- Real 1D spectral convolution extracting the real part of `spectralConvComplex1D`. -/
noncomputable def spectralConv1D {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) (i : Fin dH) : ℝ :=
  (spectralConvComplex1D R (realToComplex h) j i).re

theorem spectralConv1D_def {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h : ZMod N → Fin dH → ℝ) :
    spectralConv1D R h = fun j i ↦ (spectralConvComplex1D R (realToComplex h) j i).re := by rfl

@[simp, grind =] theorem spectralConv1D_apply {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) (i : Fin dH) :
    spectralConv1D R h j i = (spectralConvComplex1D R (realToComplex h) j i).re := by rfl

/-- Under `IsConjSymmetric1D R`, `realToComplex (spectralConv1D R h)` equals
`spectralConvComplex1D R (realToComplex h)` identically. -/
theorem realToComplex_spectralConv1D_of_isConjSymmetric1D {N dH : ℕ} [NeZero N]
    {R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ} (hR : IsConjSymmetric1D R)
    (h : ZMod N → Fin dH → ℝ) :
    realToComplex (spectralConv1D R h) = spectralConvComplex1D R (realToComplex h) := by
  ext j i; exact Complex.ext rfl (spectralConvComplex1D_im_eq_zero hR h j i).symm

/-- Identity multiplier recovery on real fields: `spectralConv1D (fun _ ↦ 1) h = h`. -/
@[simp] theorem spectralConv1D_one {N dH : ℕ} [NeZero N] (h : ZMod N → Fin dH → ℝ) :
    spectralConv1D (fun _ : ZMod N ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) h = h := by
  ext j i
  rw [spectralConv1D_apply, spectralConvComplex1D_one, realToComplex_apply, Complex.ofReal_re]

/-- Real additivity of `spectralConv1D`. -/
theorem spectralConv1D_add {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h₁ h₂ : ZMod N → Fin dH → ℝ) :
    spectralConv1D R (h₁ + h₂) = spectralConv1D R h₁ + spectralConv1D R h₂ := by
  ext j i
  have hrc : realToComplex (h₁ + h₂) = realToComplex h₁ + realToComplex h₂ := by ext x m; simp
  simp only [spectralConv1D_apply, hrc, spectralConvComplex1D_add, Pi.add_apply, Complex.add_re]

/-- Real scalar homogeneity of `spectralConv1D`. -/
theorem spectralConv1D_smul {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (c : ℝ) (h : ZMod N → Fin dH → ℝ) :
    spectralConv1D R (c • h) = c • spectralConv1D R h := by
  ext j i
  have hrc : realToComplex (c • h) = (c : ℂ) • realToComplex h := by ext x m; simp
  simp only [spectralConv1D_apply, hrc, spectralConvComplex1D_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Spatial translation equivariance of `spectralConv1D`. -/
theorem spectralConv1D_translate {N dH : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h : ZMod N → Fin dH → ℝ) (a : ZMod N) :
    spectralConv1D R (fun j ↦ h (j - a)) = fun j ↦ spectralConv1D R h (j - a) := by
  ext j i
  have htc : realToComplex (fun l ↦ h (l - a)) = fun l ↦ realToComplex h (l - a) := by
    ext l m; rfl
  rw [spectralConv1D_apply, htc, spectralConvComplex1D_translate, spectralConv1D_apply]

/-- One-dimensional global spectral branch
$\mathbf{g}(j) = \sigma(W^s h(j) + \mathcal{F}^{-1}(R \widehat{h})(j))$. -/
noncomputable def spectralBranch1D {N dH : ℕ} [NeZero N]
    (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ (Ws *ᵥ h j + spectralConv1D R h j)

theorem spectralBranch1D_def {N dH : ℕ} [NeZero N] (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ)
    (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ) (h : ZMod N → Fin dH → ℝ) (j : ZMod N) :
    spectralBranch1D σ Ws R h j = NeuralNetwork.multidimAct σ (Ws *ᵥ h j + spectralConv1D R h j) :=
  by rfl

@[simp, grind =] theorem spectralBranch1D_apply {N dH : ℕ} [NeZero N]
    (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) (i : Fin dH) :
    spectralBranch1D σ Ws R h j i = σ ((Ws *ᵥ h j) i + spectralConv1D R h j i) := by
  rw [spectralBranch1D_def, NeuralNetwork.multidimAct_apply, Pi.add_apply]

/-- Strict spatial translation equivariance of `spectralBranch1D`. -/
theorem spectralBranch1D_translate {N dH : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (a : ZMod N) :
    spectralBranch1D σ Ws R (fun j ↦ h (j - a)) = fun j ↦ spectralBranch1D σ Ws R h (j - a) := by
  ext j i; rw [spectralBranch1D_apply, spectralConv1D_translate, spectralBranch1D_apply]

end SpectralBranch1D

/-! ### 3. Global Spectral Branch in 2D via Canonical `ZMod.dft2D` -/

section SpectralBranch2D

/-- Low-pass 2D band-limiting predicate: $R(\mathbf{k}) = 0$ for $\mathbf{k} \notin \text{modes}$.
-/
def IsBandLimited2D {H W dH : ℕ} (modes : Finset (ZMod H × ZMod W))
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) : Prop := ∀ k, k ∉ modes → R k = 0

theorem isBandLimited2D_def {H W dH : ℕ} (modes : Finset (ZMod H × ZMod W))
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) :
    IsBandLimited2D modes R = ∀ k, k ∉ modes → R k = 0 := by rfl

@[simp, grind =] theorem isBandLimited2D_iff {H W dH : ℕ} {modes : Finset (ZMod H × ZMod W)}
    {R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ} :
    IsBandLimited2D modes R ↔ ∀ k, k ∉ modes → R k = 0 := by rfl

theorem isBandLimited2D_zero {H W dH : ℕ} (modes : Finset (ZMod H × ZMod W)) :
    IsBandLimited2D modes (0 : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) := fun _ _ ↦ rfl

/-- Complex 2D spectral convolution
$\mathcal{F}_{2\mathrm{D}}^{-1}(\mathbf{k} \mapsto R(\mathbf{k})\,\widehat{h}(\mathbf{k}))$ built
directly on canonical `ZMod.dft2D` (`PaperLib.Analysis.Fourier.RectangularDFT`). -/
noncomputable def spectralConvComplex2D {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℂ) : (ZMod H × ZMod W) → Fin dH → ℂ :=
  ZMod.dft2D.symm (fun k ↦ R k *ᵥ ZMod.dft2D h k)

theorem spectralConvComplex2D_def {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) (h : (ZMod H × ZMod W) → Fin dH → ℂ) :
    spectralConvComplex2D R h = ZMod.dft2D.symm (fun k ↦ R k *ᵥ ZMod.dft2D h k) := by rfl

/-- Identity multiplier recovery in 2D: `spectralConvComplex2D (fun _ ↦ 1) h = h`. -/
@[simp, grind =] theorem spectralConvComplex2D_one {H W dH : ℕ} [NeZero H] [NeZero W]
    (h : (ZMod H × ZMod W) → Fin dH → ℂ) :
    spectralConvComplex2D (fun _ : ZMod H × ZMod W ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) h = h := by
  rw [spectralConvComplex2D_def]; simp only [Matrix.one_mulVec]; exact ZMod.dft2D.symm_apply_apply h

/-- Additivity of `spectralConvComplex2D` in the input field. -/
theorem spectralConvComplex2D_add {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h₁ h₂ : (ZMod H × ZMod W) → Fin dH → ℂ) :
    spectralConvComplex2D R (h₁ + h₂) =
      spectralConvComplex2D R h₁ + spectralConvComplex2D R h₂ := by
  rw [spectralConvComplex2D_def, spectralConvComplex2D_def, spectralConvComplex2D_def]
  have hmode : (fun k ↦ R k *ᵥ ZMod.dft2D (h₁ + h₂) k) =
      (fun k ↦ R k *ᵥ ZMod.dft2D h₁ k) + fun k ↦ R k *ᵥ ZMod.dft2D h₂ k := by
    ext k i; simp only [map_add, Pi.add_apply, Matrix.mulVec_add]
  rw [hmode, map_add]

/-- Complex scalar homogeneity of `spectralConvComplex2D`. -/
theorem spectralConvComplex2D_smul {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) (α : ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℂ) :
    spectralConvComplex2D R (α • h) = α • spectralConvComplex2D R h := by
  rw [spectralConvComplex2D_def, spectralConvComplex2D_def]
  have hmode : (fun k ↦ R k *ᵥ ZMod.dft2D (α • h) k) = α • fun k ↦ R k *ᵥ ZMod.dft2D h k := by
    ext k i; simp only [map_smul, Pi.smul_apply, Matrix.mulVec_smul]
  rw [hmode, map_smul]

/-- Under `IsBandLimited2D modes R`, `spectralConvComplex2D R h p` sums only over `modes`. -/
theorem spectralConvComplex2D_of_isBandLimited2D {H W dH : ℕ} [NeZero H] [NeZero W]
    {modes : Finset (ZMod H × ZMod W)}
    {R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ}
    (hR : IsBandLimited2D modes R) (h : (ZMod H × ZMod W) → Fin dH → ℂ) (p : ZMod H × ZMod W) :
    spectralConvComplex2D R h p =
      ((H : ℂ)⁻¹ * (W : ℂ)⁻¹) • ∑ k ∈ modes,
        (ZMod.stdAddChar (p.1 * k.1) * ZMod.stdAddChar (p.2 * k.2)) • (R k *ᵥ ZMod.dft2D h k) := by
  rw [spectralConvComplex2D_def, ZMod.dft2D_symm_apply]
  have hinv : ((H * W : ℕ) : ℂ)⁻¹ = (H : ℂ)⁻¹ * (W : ℂ)⁻¹ := by push_cast; rw [mul_inv]
  rw [hinv]
  refine congrArg (((H : ℂ)⁻¹ * (W : ℂ)⁻¹) • ·) ?_; symm
  refine Finset.sum_subset (Finset.subset_univ modes) fun k _ hk ↦ ?_
  rw [isBandLimited2D_iff.mp hR k hk, Matrix.zero_mulVec, smul_zero]

private lemma dft2D_sub_right {H W : ℕ} [NeZero H] [NeZero W] {E : Type*} [AddCommGroup E]
    [Module ℂ E] (Φ : (ZMod H × ZMod W) → E) (a k : ZMod H × ZMod W) :
    ZMod.dft2D (fun p ↦ Φ (p - a)) k =
      (ZMod.stdAddChar (-(a.1 * k.1)) * ZMod.stdAddChar (-(a.2 * k.2))) • ZMod.dft2D Φ k := by
  rcases k with ⟨k₁, k₂⟩; rcases a with ⟨a₁, a₂⟩
  rw [ZMod.dft2D_eq_iterated_dft, ZMod.dft2D_eq_iterated_dft]
  have h2 : (fun m : ZMod H ↦ ZMod.dft (fun n : ZMod W ↦ Φ ((m, n) - (a₁, a₂))) k₂) =
      ZMod.stdAddChar (-(a₂ * k₂)) •
        ZMod.cyclicTranslate a₁ (fun m : ZMod H ↦ ZMod.dft (fun n : ZMod W ↦ Φ (m, n)) k₂) := by
    ext m
    have htr : (fun n : ZMod W ↦ Φ ((m, n) - (a₁, a₂))) =
        ZMod.cyclicTranslate a₂ (fun n ↦ Φ (m - a₁, n)) := by
      ext n; rw [ZMod.cyclicTranslate_apply]; rfl
    rw [htr, ZMod.dft_cyclicTranslate, Pi.smul_apply, ZMod.cyclicTranslate_apply]
  rw [h2, map_smul, Pi.smul_apply, ZMod.dft_cyclicTranslate, smul_smul, mul_comm]

private lemma invDFT2D_phase_shift {H W : ℕ} [NeZero H] [NeZero W]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (Ψ : (ZMod H × ZMod W) → E) (a p : ZMod H × ZMod W) :
    ZMod.dft2D.symm
        (fun k ↦ (ZMod.stdAddChar (-(a.1 * k.1)) * ZMod.stdAddChar (-(a.2 * k.2))) • Ψ k) p =
      ZMod.dft2D.symm Ψ (p - a) := by
  rw [ZMod.dft2D_symm_apply, ZMod.dft2D_symm_apply]
  refine congrArg (((H * W : ℕ) : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← mul_smul]; congr 1; simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 : ZMod.stdAddChar (p.1 * k.1) * ZMod.stdAddChar (-(a.1 * k.1)) =
      ZMod.stdAddChar ((p.1 - a.1) * k.1) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have h2 : ZMod.stdAddChar (p.2 * k.2) * ZMod.stdAddChar (-(a.2 * k.2)) =
      ZMod.stdAddChar ((p.2 - a.2) * k.2) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  calc (ZMod.stdAddChar (p.1 * k.1) * ZMod.stdAddChar (p.2 * k.2)) *
        (ZMod.stdAddChar (-(a.1 * k.1)) * ZMod.stdAddChar (-(a.2 * k.2)))
      = (ZMod.stdAddChar (p.1 * k.1) * ZMod.stdAddChar (-(a.1 * k.1))) *
          (ZMod.stdAddChar (p.2 * k.2) * ZMod.stdAddChar (-(a.2 * k.2))) := by ring
    _ = ZMod.stdAddChar ((p.1 - a.1) * k.1) * ZMod.stdAddChar ((p.2 - a.2) * k.2) := by rw [h1, h2]

/-- Exact 2D spatial translation equivariance of `spectralConvComplex2D`. -/
theorem spectralConvComplex2D_translate {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℂ) (a : ZMod H × ZMod W) :
    spectralConvComplex2D R (fun p ↦ h (p - a)) = fun p ↦ spectralConvComplex2D R h (p - a) := by
  ext p i; rw [spectralConvComplex2D_def, spectralConvComplex2D_def]
  have hmode : (fun k ↦ R k *ᵥ ZMod.dft2D (fun q ↦ h (q - a)) k) =
      fun k ↦ (ZMod.stdAddChar (-(a.1 * k.1)) * ZMod.stdAddChar (-(a.2 * k.2))) •
        (R k *ᵥ ZMod.dft2D h k) := by ext k m; rw [dft2D_sub_right, Matrix.mulVec_smul]
  rw [hmode, invDFT2D_phase_shift]

/-- Real 2D spectral convolution extracting the real part of `spectralConvComplex2D`. -/
noncomputable def spectralConv2D {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) (i : Fin dH) : ℝ :=
  (spectralConvComplex2D R (realToComplex h) p i).re

theorem spectralConv2D_def {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) (h : (ZMod H × ZMod W) → Fin dH → ℝ) :
    spectralConv2D R h = fun p i ↦ (spectralConvComplex2D R (realToComplex h) p i).re := by rfl

@[simp, grind =] theorem spectralConv2D_apply {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) (i : Fin dH) :
    spectralConv2D R h p i = (spectralConvComplex2D R (realToComplex h) p i).re := by rfl

/-- Identity multiplier recovery on 2D real fields: `spectralConv2D (fun _ ↦ 1) h = h`. -/
@[simp] theorem spectralConv2D_one {H W dH : ℕ} [NeZero H] [NeZero W]
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) :
    spectralConv2D (fun _ : ZMod H × ZMod W ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) h = h := by
  ext p i
  rw [spectralConv2D_apply, spectralConvComplex2D_one, realToComplex_apply, Complex.ofReal_re]

/-- Real additivity of `spectralConv2D`. -/
theorem spectralConv2D_add {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h₁ h₂ : (ZMod H × ZMod W) → Fin dH → ℝ) :
    spectralConv2D R (h₁ + h₂) = spectralConv2D R h₁ + spectralConv2D R h₂ := by
  ext p i
  have hrc : realToComplex (h₁ + h₂) = realToComplex h₁ + realToComplex h₂ := by ext x m; simp
  simp only [spectralConv2D_apply, hrc, spectralConvComplex2D_add, Pi.add_apply, Complex.add_re]

/-- Real scalar homogeneity of `spectralConv2D`. -/
theorem spectralConv2D_smul {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ) (c : ℝ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) :
    spectralConv2D R (c • h) = c • spectralConv2D R h := by
  ext p i
  have hrc : realToComplex (c • h) = (c : ℂ) • realToComplex h := by ext x m; simp
  simp only [spectralConv2D_apply, hrc, spectralConvComplex2D_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Spatial translation equivariance of `spectralConv2D`. -/
theorem spectralConv2D_translate {H W dH : ℕ} [NeZero H] [NeZero W]
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (a : ZMod H × ZMod W) :
    spectralConv2D R (fun p ↦ h (p - a)) = fun p ↦ spectralConv2D R h (p - a) := by
  ext p i
  have htc : realToComplex (fun q ↦ h (q - a)) = fun q ↦ realToComplex h (q - a) := by
    ext q m; rfl
  rw [spectralConv2D_apply, htc, spectralConvComplex2D_translate, spectralConv2D_apply]

/-- Two-dimensional global spectral branch
$\mathbf{g}(p) = \sigma(W^s h(p) + \mathcal{F}_{2\mathrm{D}}^{-1}(R \widehat{h})(p))$. -/
noncomputable def spectralBranch2D {H W dH : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ (Ws *ᵥ h p + spectralConv2D R h p)

theorem spectralBranch2D_def {H W dH : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) :
    spectralBranch2D σ Ws R h p = NeuralNetwork.multidimAct σ (Ws *ᵥ h p + spectralConv2D R h p) :=
  by rfl

@[simp, grind =] theorem spectralBranch2D_apply {H W dH : ℕ} [NeZero H] [NeZero W]
    (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ)
    (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) (i : Fin dH) :
    spectralBranch2D σ Ws R h p i = σ ((Ws *ᵥ h p) i + spectralConv2D R h p i) := by
  rw [spectralBranch2D_def, NeuralNetwork.multidimAct_apply, Pi.add_apply]

/-- Strict spatial translation equivariance of `spectralBranch2D`. -/
theorem spectralBranch2D_translate {H W dH : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (a : ZMod H × ZMod W) :
    spectralBranch2D σ Ws R (fun p ↦ h (p - a)) = fun p ↦ spectralBranch2D σ Ws R h (p - a) := by
  ext p i; rw [spectralBranch2D_apply, spectralConv2D_translate, spectralBranch2D_apply]

end SpectralBranch2D

end Papers.arxiv_2606_18221
