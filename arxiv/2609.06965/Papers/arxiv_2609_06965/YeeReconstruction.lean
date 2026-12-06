module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin,
   Xing-Long Lyu, "Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery
   for 3D Quasiperiodic Maxwell's Eigenproblems", arXiv:2609.06965,
   https://arxiv.org/abs/2609.06965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06965.ProjectionGrid
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Physical-Space Staggered Yee Operators and Multi-Center Taylor Reconstruction

This module formalizes Subsections 5.1 and 5.2 of Sun, Li, Lin, and Lyu (`arXiv:2609.06965`):
- staggered 3D Yee grid locations `r_ζ^{(ℓ)}`, forward differences `𝒞_d`, formal adjoints
  `𝒞_d^♯` with discrete integration-by-parts identities, discrete curl `𝒞`, curl-curl
  `𝒜 = 𝒞^♯ 𝒞`, and diagonal permittivity mass operator `ℬ`;
- interior sampling box `Ω_n = {-n, ..., n}^3` of cardinality `(2n+1)^3`, enlarged stencil box
  `Ω_n^+ = {-(n+1), ..., n+1}^3` of cardinality `(2n+3)^3`, and cropped operators `Â` and `B̂`;
- direct Yee reconstruction `û^{(ℓ)}(r_ζ^{(ℓ)})`, dense phase matrix `Φ^{(ℓ)}`, multi-index
  cardinality `L_p = (p+3 choose 3)`, Fourier moments `γ_α^{(ℓ)}`, multi-center Taylor
  reconstruction, and the Taylor field-reconstruction error bound.

## Main declarations

- `Papers.arxiv_2609_06965.yeePoint`, `yeeFwdDiff`, `yeeAdjDiff`, `yeeCurl`, `yeeAdjCurl`,
  `yeeCurlCurl`, `yeeMassOp`
- `Papers.arxiv_2609_06965.InteriorBox`, `EnlargedBox`, `card_interiorBox`, `card_enlargedBox`,
  `croppedYeeA`, `croppedYeeB`
- `Papers.arxiv_2609_06965.directYeeField`, `directPhaseMatrix`, `MultiIndex3`,
  `card_multiIndex3`, `fourierMoment`, `taylorYeeField`, `centeredPhaseRadius`,
  `norm_exp_I_mul_sub_taylor_le`, `taylorYeeField_error_le`

## Source correspondence

- `main_arxiv.tex` (Section 5, Eqs. (5.1)–(5.9)).

## Formalization Notes

None.
-/

public section

open Matrix Finset BigOperators

namespace Papers.arxiv_2609_06965

/-! ### Staggered Yee Grid, Operators, and Cropped Sampling Windows -/

/-- Staggered 3D Yee grid point `r_ζ^{(c)}` on a uniform mesh of spacing `h`:
`r_ζ^{(0)} = ((i + 1/2)h, jh, kh)`, `r_ζ^{(1)} = (ih, (j + 1/2)h, kh)`, and
`r_ζ^{(2)} = (ih, jh, (k + 1/2)h)`. -/
@[nolint defsWithUnderscore]
noncomputable def yeePoint (h : ℝ) (c : Fin 3) (ζ : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun d ↦ ((ζ d : ℝ) + if d = c then (1 / 2 : ℝ) else 0) * h

/-- Definitional expansion of `yeePoint`. -/
theorem yeePoint_def (h : ℝ) (c : Fin 3) (ζ : Fin 3 → ℤ) :
    yeePoint h c ζ = fun d ↦ ((ζ d : ℝ) + if d = c then (1 / 2 : ℝ) else 0) * h := by
  ext d
  simp [yeePoint]

/-- Coordinate evaluation of `yeePoint`. -/
@[simp]
theorem yeePoint_apply (h : ℝ) (c : Fin 3) (ζ : Fin 3 → ℤ) (d : Fin 3) :
    yeePoint h c ζ d = ((ζ d : ℝ) + if d = c then (1 / 2 : ℝ) else 0) * h := by
  simp [yeePoint]

/-- Explicit coordinates of `r_ζ^{(0)} = ((i + 1/2)h, jh, kh)`. -/
theorem yeePoint_zero (h : ℝ) (ζ : Fin 3 → ℤ) :
    yeePoint h 0 ζ = ![((ζ 0 : ℝ) + 1 / 2) * h, (ζ 1 : ℝ) * h, (ζ 2 : ℝ) * h] := by
  ext d
  fin_cases d <;> simp

/-- Explicit coordinates of `r_ζ^{(1)} = (ih, (j + 1/2)h, kh)`. -/
theorem yeePoint_one (h : ℝ) (ζ : Fin 3 → ℤ) :
    yeePoint h 1 ζ = ![(ζ 0 : ℝ) * h, ((ζ 1 : ℝ) + 1 / 2) * h, (ζ 2 : ℝ) * h] := by
  ext d
  fin_cases d <;> simp

/-- Explicit coordinates of `r_ζ^{(2)} = (ih, jh, (k + 1/2)h)`. -/
theorem yeePoint_two (h : ℝ) (ζ : Fin 3 → ℤ) :
    yeePoint h 2 ζ = ![(ζ 0 : ℝ) * h, (ζ 1 : ℝ) * h, ((ζ 2 : ℝ) + 1 / 2) * h] := by
  ext d
  fin_cases d <;> simp

/-- Forward difference operator `𝒞_d` in coordinate direction `d` on a Yee mesh of size `h`. -/
@[nolint defsWithUnderscore]
noncomputable def yeeFwdDiff
    (h : ℝ) (d : Fin 3) (f : (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) : ℂ :=
  (f (Function.update ζ d (ζ d + 1)) - f ζ) / (h : ℂ)

/-- Definitional expansion of `yeeFwdDiff`. -/
theorem yeeFwdDiff_def (h : ℝ) (d : Fin 3) (f : (Fin 3 → ℤ) → ℂ) :
    yeeFwdDiff h d f = fun ζ ↦ (f (Function.update ζ d (ζ d + 1)) - f ζ) / (h : ℂ) := by
  ext ζ
  simp [yeeFwdDiff]

/-- Pointwise evaluation of `yeeFwdDiff`. -/
@[simp]
theorem yeeFwdDiff_apply (h : ℝ) (d : Fin 3) (f : (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeFwdDiff h d f ζ = (f (Function.update ζ d (ζ d + 1)) - f ζ) / (h : ℂ) := by
  simp [yeeFwdDiff]

/-- Formal adjoint `𝒞_d^♯` of the forward difference operator `𝒞_d` in direction `d`. -/
@[nolint defsWithUnderscore]
noncomputable def yeeAdjDiff
    (h : ℝ) (d : Fin 3) (f : (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) : ℂ :=
  (f (Function.update ζ d (ζ d - 1)) - f ζ) / (h : ℂ)

/-- Definitional expansion of `yeeAdjDiff`. -/
theorem yeeAdjDiff_def (h : ℝ) (d : Fin 3) (f : (Fin 3 → ℤ) → ℂ) :
    yeeAdjDiff h d f = fun ζ ↦ (f (Function.update ζ d (ζ d - 1)) - f ζ) / (h : ℂ) := by
  ext ζ
  simp [yeeAdjDiff]

/-- Pointwise evaluation of `yeeAdjDiff`. -/
@[simp]
theorem yeeAdjDiff_apply (h : ℝ) (d : Fin 3) (f : (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeAdjDiff h d f ζ = (f (Function.update ζ d (ζ d - 1)) - f ζ) / (h : ℂ) := by
  simp [yeeAdjDiff]

private def shiftPosEquiv (d : Fin 3) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun ζ := Function.update ζ d (ζ d + 1)
  invFun ζ := Function.update ζ d (ζ d - 1)
  left_inv ζ := by
    ext i
    by_cases hi : i = d <;> simp [hi]
  right_inv ζ := by
    ext i
    by_cases hi : i = d <;> simp [hi]

/-- Discrete integration-by-parts identity establishing that `yeeAdjDiff h d` is the formal
`ℓ^2` adjoint of `yeeFwdDiff h d` on compactly supported grid fields. -/
theorem sum_conj_mul_yeeFwdDiff
    (h : ℝ) (d : Fin 3) (S B : Finset (Fin 3 → ℤ)) (hB : S ⊆ B)
    (u v : (Fin 3 → ℤ) → ℂ)
    (hu : ∀ ζ, ζ ∉ S → u ζ = 0) (hv : ∀ ζ, ζ ∉ S → v ζ = 0) :
    ∑ ζ ∈ B, star (u ζ) * yeeFwdDiff h d v ζ =
      ∑ ζ ∈ B, star (yeeAdjDiff h d u ζ) * v ζ := by
  let T : Finset (Fin 3 → ℤ) := S.filter fun ζ ↦ Function.update ζ d (ζ d + 1) ∈ S
  have hT_sub : T ⊆ B := (Finset.filter_subset _ _).trans hB
  have himg_sub : T.image (shiftPosEquiv d) ⊆ B := by
    intro η hη
    rcases Finset.mem_image.mp hη with ⟨ζ, hζ, rfl⟩
    exact hB (Finset.mem_filter.mp hζ).2
  have h1 :
      ∑ ζ ∈ B, star (u ζ) * v (Function.update ζ d (ζ d + 1)) =
        ∑ ζ ∈ T, star (u ζ) * v (Function.update ζ d (ζ d + 1)) := by
    refine (Finset.sum_subset hT_sub ?_).symm
    intro ζ _ hnot
    by_cases hζS : ζ ∈ S
    · have hshift : Function.update ζ d (ζ d + 1) ∉ S := fun hs ↦
        hnot (Finset.mem_filter.mpr ⟨hζS, hs⟩)
      simp [hv _ hshift]
    · simp [hu ζ hζS]
  have h2 :
      ∑ η ∈ B, star (u (Function.update η d (η d - 1))) * v η =
        ∑ η ∈ T.image (shiftPosEquiv d), star (u (Function.update η d (η d - 1))) * v η := by
    refine (Finset.sum_subset himg_sub ?_).symm
    intro η _ hnot
    by_cases hηS : η ∈ S
    · have hpre : Function.update η d (η d - 1) ∉ S := by
        intro hmem
        apply hnot
        refine Finset.mem_image.mpr ⟨Function.update η d (η d - 1), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          have hright : Function.update (Function.update η d (η d - 1)) d
              (Function.update η d (η d - 1) d + 1) = η :=
            (shiftPosEquiv d).right_inv η
          rw [hright]
          exact hηS
        · exact (shiftPosEquiv d).right_inv η
      simp [hu _ hpre]
    · simp [hv η hηS]
  have h_shift :
      ∑ ζ ∈ B, star (u ζ) * v (Function.update ζ d (ζ d + 1)) =
        ∑ ζ ∈ B, star (u (Function.update ζ d (ζ d - 1))) * v ζ := by
    rw [h1, h2, Finset.sum_image (fun x _ y _ hxy ↦ (shiftPosEquiv d).injective hxy)]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    change star (u ζ) * v (shiftPosEquiv d ζ) =
      star (u ((shiftPosEquiv d).symm (shiftPosEquiv d ζ))) * v (shiftPosEquiv d ζ)
    simp
  calc
    ∑ ζ ∈ B, star (u ζ) * yeeFwdDiff h d v ζ
        = (∑ ζ ∈ B, star (u ζ) * v (Function.update ζ d (ζ d + 1)) -
            ∑ ζ ∈ B, star (u ζ) * v ζ) / (h : ℂ) := by
          have hexp : ∀ ζ ∈ B, star (u ζ) * yeeFwdDiff h d v ζ =
              (star (u ζ) * v (Function.update ζ d (ζ d + 1)) - star (u ζ) * v ζ) / (h : ℂ) := by
            intro ζ _
            simp only [yeeFwdDiff_apply]
            ring
          rw [Finset.sum_congr rfl hexp, ← Finset.sum_div, Finset.sum_sub_distrib]
    _ = (∑ ζ ∈ B, star (u (Function.update ζ d (ζ d - 1))) * v ζ -
            ∑ ζ ∈ B, star (u ζ) * v ζ) / (h : ℂ) := by
          rw [h_shift]
    _ = ∑ ζ ∈ B, star (yeeAdjDiff h d u ζ) * v ζ := by
          have hexp : ∀ ζ ∈ B, star (yeeAdjDiff h d u ζ) * v ζ =
              (star (u (Function.update ζ d (ζ d - 1))) * v ζ - star (u ζ) * v ζ) / (h : ℂ) := by
            intro ζ _
            simp only [yeeAdjDiff_apply, star_div₀, Complex.star_def, Complex.conj_ofReal,
              star_sub]
            ring
          rw [Finset.sum_congr rfl hexp, ← Finset.sum_div, Finset.sum_sub_distrib]

/-- Discrete Yee curl operator `𝒞` (Eq. (5.1)). -/
@[nolint defsWithUnderscore]
noncomputable def yeeCurl (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) :
    Fin 3 → (Fin 3 → ℤ) → ℂ
  | 0, ζ => -yeeFwdDiff h 2 (u 1) ζ + yeeFwdDiff h 1 (u 2) ζ
  | 1, ζ => yeeFwdDiff h 2 (u 0) ζ - yeeFwdDiff h 0 (u 2) ζ
  | 2, ζ => -yeeFwdDiff h 1 (u 0) ζ + yeeFwdDiff h 0 (u 1) ζ

/-- Component evaluation of `yeeCurl`. -/
@[simp]
theorem yeeCurl_zero (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeCurl h u 0 ζ = -yeeFwdDiff h 2 (u 1) ζ + yeeFwdDiff h 1 (u 2) ζ := by
  simp [yeeCurl]

/-- Component evaluation of `yeeCurl`. -/
@[simp]
theorem yeeCurl_one (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeCurl h u 1 ζ = yeeFwdDiff h 2 (u 0) ζ - yeeFwdDiff h 0 (u 2) ζ := by
  simp [yeeCurl]

/-- Component evaluation of `yeeCurl`. -/
@[simp]
theorem yeeCurl_two (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeCurl h u 2 ζ = -yeeFwdDiff h 1 (u 0) ζ + yeeFwdDiff h 0 (u 1) ζ := by
  simp [yeeCurl]

/-- Formal adjoint `𝒞^♯` of the discrete Yee curl operator `𝒞`. -/
@[nolint defsWithUnderscore]
noncomputable def yeeAdjCurl (h : ℝ) (w : Fin 3 → (Fin 3 → ℤ) → ℂ) :
    Fin 3 → (Fin 3 → ℤ) → ℂ
  | 0, ζ => yeeAdjDiff h 2 (w 1) ζ - yeeAdjDiff h 1 (w 2) ζ
  | 1, ζ => -yeeAdjDiff h 2 (w 0) ζ + yeeAdjDiff h 0 (w 2) ζ
  | 2, ζ => yeeAdjDiff h 1 (w 0) ζ - yeeAdjDiff h 0 (w 1) ζ

/-- Component evaluation of `yeeAdjCurl`. -/
@[simp]
theorem yeeAdjCurl_zero (h : ℝ) (w : Fin 3 → (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeAdjCurl h w 0 ζ = yeeAdjDiff h 2 (w 1) ζ - yeeAdjDiff h 1 (w 2) ζ := by
  simp [yeeAdjCurl]

/-- Component evaluation of `yeeAdjCurl`. -/
@[simp]
theorem yeeAdjCurl_one (h : ℝ) (w : Fin 3 → (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeAdjCurl h w 1 ζ = -yeeAdjDiff h 2 (w 0) ζ + yeeAdjDiff h 0 (w 2) ζ := by
  simp [yeeAdjCurl]

/-- Component evaluation of `yeeAdjCurl`. -/
@[simp]
theorem yeeAdjCurl_two (h : ℝ) (w : Fin 3 → (Fin 3 → ℤ) → ℂ) (ζ : Fin 3 → ℤ) :
    yeeAdjCurl h w 2 ζ = yeeAdjDiff h 1 (w 0) ζ - yeeAdjDiff h 0 (w 1) ζ := by
  simp [yeeAdjCurl]

/-- Discrete Yee curl-curl operator `𝒜 = 𝒞^♯ 𝒞` (Eq. (5.1)). -/
@[nolint defsWithUnderscore]
noncomputable def yeeCurlCurl (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) :
    Fin 3 → (Fin 3 → ℤ) → ℂ :=
  yeeAdjCurl h (yeeCurl h u)

/-- Definitional expansion of `yeeCurlCurl`. -/
theorem yeeCurlCurl_def (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) :
    yeeCurlCurl h u = yeeAdjCurl h (yeeCurl h u) := by
  simp [yeeCurlCurl]

/-- Pointwise evaluation of `yeeCurlCurl`. -/
@[simp]
theorem yeeCurlCurl_apply (h : ℝ) (u : Fin 3 → (Fin 3 → ℤ) → ℂ) (c : Fin 3) (ζ : Fin 3 → ℤ) :
    yeeCurlCurl h u c ζ = yeeAdjCurl h (yeeCurl h u) c ζ := by
  simp [yeeCurlCurl]

/-- Diagonal permittivity mass operator `(ℬ u)_c(ζ) = ε_{c c}(r_ζ^{(c)}) u_c(ζ)`. -/
@[nolint defsWithUnderscore]
noncomputable def yeeMassOp (h : ℝ) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (u : Fin 3 → (Fin 3 → ℤ) → ℂ) (c : Fin 3) (ζ : Fin 3 → ℤ) : ℂ :=
  (ε c (yeePoint h c ζ) : ℂ) * u c ζ

/-- Definitional expansion of `yeeMassOp`. -/
theorem yeeMassOp_def (h : ℝ) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (u : Fin 3 → (Fin 3 → ℤ) → ℂ) :
    yeeMassOp h ε u = fun c ζ ↦ (ε c (yeePoint h c ζ) : ℂ) * u c ζ := by
  ext c ζ
  simp [yeeMassOp]

/-- Pointwise evaluation of `yeeMassOp`. -/
@[simp]
theorem yeeMassOp_apply (h : ℝ) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (u : Fin 3 → (Fin 3 → ℤ) → ℂ) (c : Fin 3) (ζ : Fin 3 → ℤ) :
    yeeMassOp h ε u c ζ = (ε c (yeePoint h c ζ) : ℂ) * u c ζ := by
  simp [yeeMassOp]

/-- Interior sampling box `Ω_n = {-n, ..., n}^3`. -/
@[nolint defsWithUnderscore]
abbrev InteriorBox (n : ℕ) :=
  Fin 3 → Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Enlarged sampling box `Ω_n^+ = {-(n+1), ..., n+1}^3` of `L^∞`-distance `≤ 1` from `Ω_n`. -/
@[nolint defsWithUnderscore]
abbrev EnlargedBox (n : ℕ) :=
  Fin 3 → Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)

/-- Cardinality `#Ω_n = (2n + 1)^3`. -/
theorem card_interiorBox (n : ℕ) : Fintype.card (InteriorBox n) = (2 * n + 1) ^ 3 := by
  simp only [Fintype.card_pi, Fintype.card_coe, Int.card_Icc, sub_neg_eq_add]
  have h : ((n : ℤ) + 1 + (n : ℤ)).toNat = 2 * n + 1 := by omega
  simp [h]

/-- Cardinality `#Ω_n^+ = (2n + 3)^3`. -/
theorem card_enlargedBox (n : ℕ) : Fintype.card (EnlargedBox n) = (2 * n + 3) ^ 3 := by
  simp only [Fintype.card_pi, Fintype.card_coe, Int.card_Icc, sub_neg_eq_add]
  have h : ((n : ℤ) + 1 + 1 + ((n : ℤ) + 1)).toNat = 2 * n + 3 := by omega
  simp [h]

/-- Underlying `ℤ^3` lattice point of an element of `Ω_n`. -/
@[expose, nolint defsWithUnderscore]
def interiorToGrid {n : ℕ} (ζ : InteriorBox n) : Fin 3 → ℤ :=
  fun d ↦ (ζ d : ℤ)

/-- Underlying `ℤ^3` lattice point of an element of `Ω_n^+`. -/
@[expose, nolint defsWithUnderscore]
def enlargedToGrid {n : ℕ} (ζ : EnlargedBox n) : Fin 3 → ℤ :=
  fun d ↦ (ζ d : ℤ)

/-- Canonical inclusion `Ω_n ↪ Ω_n^+`. -/
@[expose, nolint defsWithUnderscore]
def interiorToEnlarged {n : ℕ} (ζ : InteriorBox n) : EnlargedBox n :=
  fun d ↦ ⟨(ζ d : ℤ), by
    have h := (ζ d).2
    simp only [Finset.mem_Icc] at h ⊢
    omega⟩

/-- Forward nearest-neighbor shift `ζ + e_d ∈ Ω_n^+` for `ζ ∈ Ω_n`. -/
@[expose, nolint defsWithUnderscore]
def interiorShiftPos {n : ℕ} (ζ : InteriorBox n) (d : Fin 3) : EnlargedBox n :=
  fun i ↦ ⟨(ζ i : ℤ) + if i = d then 1 else 0, by
    have h := (ζ i).2
    simp only [Finset.mem_Icc] at h ⊢
    split_ifs <;> omega⟩

/-- Backward nearest-neighbor shift `ζ - e_d ∈ Ω_n^+` for `ζ ∈ Ω_n`. -/
@[expose, nolint defsWithUnderscore]
def interiorShiftNeg {n : ℕ} (ζ : InteriorBox n) (d : Fin 3) : EnlargedBox n :=
  fun i ↦ ⟨(ζ i : ℤ) - if i = d then 1 else 0, by
    have h := (ζ i).2
    simp only [Finset.mem_Icc] at h ⊢
    split_ifs <;> omega⟩

@[simp]
theorem enlargedToGrid_interiorToEnlarged {n : ℕ} (ζ : InteriorBox n) :
    enlargedToGrid (interiorToEnlarged ζ) = interiorToGrid ζ :=
  rfl

@[simp]
theorem enlargedToGrid_interiorShiftPos {n : ℕ} (ζ : InteriorBox n) (d : Fin 3) :
    enlargedToGrid (interiorShiftPos ζ d) =
      Function.update (interiorToGrid ζ) d (interiorToGrid ζ d + 1) := by
  ext i
  by_cases hi : i = d <;> simp [enlargedToGrid, interiorShiftPos, interiorToGrid, hi]

@[simp]
theorem enlargedToGrid_interiorShiftNeg {n : ℕ} (ζ : InteriorBox n) (d : Fin 3) :
    enlargedToGrid (interiorShiftNeg ζ d) =
      Function.update (interiorToGrid ζ) d (interiorToGrid ζ d - 1) := by
  ext i
  by_cases hi : i = d <;> simp [enlargedToGrid, interiorShiftNeg, interiorToGrid, hi]

/-- Restriction `û_o` of a field `û` on `Ω_n^+` to the interior box `Ω_n`. -/
@[nolint defsWithUnderscore]
def restrictToInterior {n : ℕ} (u : EnlargedBox n → Fin 3 → ℂ) :
    InteriorBox n → Fin 3 → ℂ :=
  fun ζ c ↦ u (interiorToEnlarged ζ) c

/-- Definitional expansion of `restrictToInterior`. -/
theorem restrictToInterior_def {n : ℕ} (u : EnlargedBox n → Fin 3 → ℂ) :
    restrictToInterior u = fun ζ c ↦ u (interiorToEnlarged ζ) c := by
  ext ζ c
  simp [restrictToInterior]

/-- Pointwise evaluation of `restrictToInterior`. -/
@[simp]
theorem restrictToInterior_apply {n : ℕ} (u : EnlargedBox n → Fin 3 → ℂ)
    (ζ : InteriorBox n) (c : Fin 3) :
    restrictToInterior u ζ c = u (interiorToEnlarged ζ) c := by
  simp [restrictToInterior]

/-- Zero-extension of a field on `Ω_n^+` to all of `ℤ^3`. -/
@[nolint defsWithUnderscore]
noncomputable def extendEnlargedZero {n : ℕ} (u : EnlargedBox n → Fin 3 → ℂ) :
    Fin 3 → (Fin 3 → ℤ) → ℂ :=
  fun c η ↦
    if hη : ∀ d : Fin 3, η d ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) then
      u (fun d ↦ ⟨η d, hη d⟩) c
    else
      0

@[simp]
theorem extendEnlargedZero_enlargedToGrid {n : ℕ} (u : EnlargedBox n → Fin 3 → ℂ)
    (c : Fin 3) (ζ : EnlargedBox n) :
    extendEnlargedZero u c (enlargedToGrid ζ) = u ζ c := by
  have hζ : ∀ d : Fin 3, enlargedToGrid ζ d ∈
      Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := fun d ↦ (ζ d).2
  unfold extendEnlargedZero
  split_ifs
  rfl

/-- Additivity of `extendEnlargedZero`. -/
@[simp]
theorem extendEnlargedZero_add {n : ℕ} (u v : EnlargedBox n → Fin 3 → ℂ) :
    extendEnlargedZero (u + v) = extendEnlargedZero u + extendEnlargedZero v := by
  ext c η
  simp only [extendEnlargedZero, Pi.add_apply]
  split_ifs
  · rfl
  · rw [add_zero]

/-- Cropped Yee stiffness operator `Â = 𝒜_{Ω_n, Ω_n^+}` (Eq. (5.2a)). -/
@[nolint defsWithUnderscore]
noncomputable def croppedYeeA (h : ℝ) (n : ℕ) (u : EnlargedBox n → Fin 3 → ℂ) :
    InteriorBox n → Fin 3 → ℂ :=
  fun ζ c ↦ yeeCurlCurl h (extendEnlargedZero u) c (interiorToGrid ζ)

/-- Definitional expansion of `croppedYeeA`. -/
theorem croppedYeeA_def (h : ℝ) (n : ℕ) (u : EnlargedBox n → Fin 3 → ℂ) :
    croppedYeeA h n u = fun ζ c ↦ yeeCurlCurl h (extendEnlargedZero u) c (interiorToGrid ζ) := by
  ext ζ c
  simp [croppedYeeA]

/-- Pointwise evaluation of `croppedYeeA`. -/
@[simp]
theorem croppedYeeA_apply (h : ℝ) (n : ℕ) (u : EnlargedBox n → Fin 3 → ℂ)
    (ζ : InteriorBox n) (c : Fin 3) :
    croppedYeeA h n u ζ c = yeeCurlCurl h (extendEnlargedZero u) c (interiorToGrid ζ) := by
  simp [croppedYeeA]

/-- Cropped Yee mass operator `B̂ = ℬ_{Ω_n, Ω_n}` (Eq. (5.2b)). -/
@[nolint defsWithUnderscore]
noncomputable def croppedYeeB (h : ℝ) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ) (n : ℕ)
    (u : InteriorBox n → Fin 3 → ℂ) : InteriorBox n → Fin 3 → ℂ :=
  fun ζ c ↦ (ε c (yeePoint h c (interiorToGrid ζ)) : ℂ) * u ζ c

/-- Definitional expansion of `croppedYeeB`. -/
theorem croppedYeeB_def (h : ℝ) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ) (n : ℕ)
    (u : InteriorBox n → Fin 3 → ℂ) :
    croppedYeeB h ε n u = fun ζ c ↦ (ε c (yeePoint h c (interiorToGrid ζ)) : ℂ) * u ζ c := by
  ext ζ c
  simp [croppedYeeB]

/-- Pointwise evaluation of `croppedYeeB`. -/
@[simp]
theorem croppedYeeB_apply (h : ℝ) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ) (n : ℕ)
    (u : InteriorBox n → Fin 3 → ℂ) (ζ : InteriorBox n) (c : Fin 3) :
    croppedYeeB h ε n u ζ c = (ε c (yeePoint h c (interiorToGrid ζ)) : ℂ) * u ζ c := by
  simp [croppedYeeB]

/-! ### Direct and Multi-Center Taylor Yee Field Reconstruction -/

/-- Direct Yee field reconstruction `û^{(c)}(r_ζ^{(c)})`
(Eq. (5.3)). -/
@[nolint defsWithUnderscore]
noncomputable def directYeeField
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (U : Fin 3 × FourierModeIdx N → ℂ)
    (c : Fin 3) (ζ : Fin 3 → ℤ) : ℂ :=
  ∑ j : FourierModeIdx N,
    U (c, j) *
      Complex.exp
        (Complex.I *
          ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (yeePoint h c ζ d : ℂ))

/-- Definitional expansion of `directYeeField`. -/
theorem directYeeField_def
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (U : Fin 3 × FourierModeIdx N → ℂ) :
    directYeeField P T k N h U = fun c ζ ↦
      ∑ j : FourierModeIdx N,
        U (c, j) *
          Complex.exp
            (Complex.I *
              ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (yeePoint h c ζ d : ℂ)) := by
  ext c ζ
  simp [directYeeField]

/-- Pointwise evaluation of `directYeeField`. -/
@[simp]
theorem directYeeField_apply
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (U : Fin 3 × FourierModeIdx N → ℂ)
    (c : Fin 3) (ζ : Fin 3 → ℤ) :
    directYeeField P T k N h U c ζ =
      ∑ j : FourierModeIdx N,
        U (c, j) *
          Complex.exp
            (Complex.I *
              ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (yeePoint h c ζ d : ℂ)) := by
  simp [directYeeField]

/-- Dense phase matrix `Φ^{(c)} ∈ ℂ^{N_g × N_F}` on `Ω_n^+` (Eq. (5.4)). -/
@[nolint defsWithUnderscore]
noncomputable def directPhaseMatrix
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (n : ℕ) (c : Fin 3) :
    Matrix (EnlargedBox n) (FourierModeIdx N) ℂ :=
  fun ζ j ↦
    Complex.exp
      (Complex.I *
        ∑ d : Fin 3,
          (effectiveWaveVec P T k N j d : ℂ) * (yeePoint h c (enlargedToGrid ζ) d : ℂ))

/-- Entrywise evaluation of `directPhaseMatrix`. -/
@[simp]
theorem directPhaseMatrix_apply
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (n : ℕ) (c : Fin 3) (ζ : EnlargedBox n) (j : FourierModeIdx N) :
    directPhaseMatrix P T k N h n c ζ j =
      Complex.exp
        (Complex.I *
          ∑ d : Fin 3,
            (effectiveWaveVec P T k N j d : ℂ) * (yeePoint h c (enlargedToGrid ζ) d : ℂ)) := by
  simp [directPhaseMatrix]

/-- Direct Yee reconstruction on `Ω_n^+` equals matrix-vector multiplication by `Φ^{(c)}`. -/
theorem directPhaseMatrix_mulVec
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (n : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ)
    (c : Fin 3) (ζ : EnlargedBox n) :
    (directPhaseMatrix P T k N h n c *ᵥ fun j ↦ U (c, j)) ζ =
      directYeeField P T k N h U c (enlargedToGrid ζ) := by
  simp only [mulVec, dotProduct, directPhaseMatrix_apply, directYeeField_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- 3D multi-indices `α = (α_0, α_1, α_2) ∈ ℕ^3` of total degree `|α| ≤ p`. -/
@[nolint defsWithUnderscore]
abbrev MultiIndex3 (p : ℕ) :=
  {α : Fin 3 → ℕ // α 0 + α 1 + α 2 ≤ p}

/-- `Fintype` instance for `MultiIndex3 p` via filtering a finite bounding box. -/
@[nolint defsWithUnderscore]
scoped instance instFintypeMultiIndex3 (p : ℕ) : Fintype (MultiIndex3 p) :=
  Fintype.ofEquiv
    { α : Fin 3 → Fin (p + 1) // (α 0 : ℕ) + (α 1 : ℕ) + (α 2 : ℕ) ≤ p }
    { toFun := fun ⟨α, hα⟩ ↦ ⟨fun i ↦ (α i : ℕ), hα⟩
      invFun := fun ⟨α, hα⟩ ↦
        ⟨fun i ↦ ⟨α i, by
          have h0 : α 0 ≤ p := by omega
          have h1 : α 1 ≤ p := by omega
          have h2 : α 2 ≤ p := by omega
          fin_cases i
          · exact Nat.lt_succ_of_le h0
          · exact Nat.lt_succ_of_le h1
          · exact Nat.lt_succ_of_le h2⟩, hα⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext i; rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext i; rfl }

private def multiIndexStarsBars {p : ℕ} (α : MultiIndex3 p) : Fin 3 → Fin (p + 3)
  | 0 => ⟨α.1 0, by have := α.2; omega⟩
  | 1 => ⟨α.1 0 + α.1 1 + 1, by have := α.2; omega⟩
  | 2 => ⟨α.1 0 + α.1 1 + α.1 2 + 2, by have := α.2; omega⟩

private lemma multiIndexStarsBars_strictMono {p : ℕ} (α : MultiIndex3 p) :
    StrictMono (multiIndexStarsBars α) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · simp at hij
    · simp [Fin.lt_def, multiIndexStarsBars]
    · simp [Fin.lt_def, multiIndexStarsBars]; omega
  · fin_cases j
    · simp at hij
    · simp at hij
    · simp [Fin.lt_def, multiIndexStarsBars]
  · fin_cases j <;> simp at hij

private def multiIndexToSubset {p : ℕ} (α : MultiIndex3 p) :
    {s : Finset (Fin (p + 3)) // s.card = 3} :=
  ⟨Finset.univ.image (multiIndexStarsBars α), by
    simp [Finset.card_image_of_injective _ (multiIndexStarsBars_strictMono α).injective]⟩

private def subsetToMultiIndex {p : ℕ} (s : {s : Finset (Fin (p + 3)) // s.card = 3}) :
    MultiIndex3 p :=
  let g := s.1.orderEmbOfFin s.2
  have hg01 : (g 0).1 < (g 1).1 := g.strictMono (by decide : (0 : Fin 3) < 1)
  have hg12 : (g 1).1 < (g 2).1 := g.strictMono (by decide : (1 : Fin 3) < 2)
  have hg2 : (g 2).1 < p + 3 := (g 2).2
  let α : Fin 3 → ℕ
    | 0 => (g 0).1
    | 1 => (g 1).1 - (g 0).1 - 1
    | 2 => (g 2).1 - (g 1).1 - 1
  ⟨α, by
    change (g 0).1 + ((g 1).1 - (g 0).1 - 1) + ((g 2).1 - (g 1).1 - 1) ≤ p
    omega⟩

private lemma multiIndexEquivSubset_left {p : ℕ} (α : MultiIndex3 p) :
    subsetToMultiIndex (multiIndexToSubset α) = α := by
  ext i
  have hcard : (Finset.univ.image (multiIndexStarsBars α)).card = 3 := by
    simp [Finset.card_image_of_injective _ (multiIndexStarsBars_strictMono α).injective]
  have h_emb : (Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard =
      OrderEmbedding.ofStrictMono (multiIndexStarsBars α) (multiIndexStarsBars_strictMono α) :=
    (Finset.orderEmbOfFin_unique' hcard fun a ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ a)).symm
  have h0 : ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 0).1 = α.1 0 := by
    rw [h_emb]; rfl
  have h1 : ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 1).1 =
      α.1 0 + α.1 1 + 1 := by
    rw [h_emb]; rfl
  have h2 : ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 2).1 =
      α.1 0 + α.1 1 + α.1 2 + 2 := by
    rw [h_emb]; rfl
  change (match i with
    | 0 => ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 0).1
    | 1 => ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 1).1 -
        ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 0).1 - 1
    | 2 => ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 2).1 -
        ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 1).1 - 1) = α.1 i
  fin_cases i
  · exact h0
  · change ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 1).1 -
        ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 0).1 - 1 = α.1 1
    rw [h0, h1]
    omega
  · change ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 2).1 -
        ((Finset.univ.image (multiIndexStarsBars α)).orderEmbOfFin hcard 1).1 - 1 = α.1 2
    rw [h1, h2]
    omega

private lemma multiIndexEquivSubset_right {p : ℕ}
    (s : {s : Finset (Fin (p + 3)) // s.card = 3}) :
    multiIndexToSubset (subsetToMultiIndex s) = s := by
  ext x
  let g := s.1.orderEmbOfFin s.2
  have hg01 : (g 0).1 < (g 1).1 := g.strictMono (by decide : (0 : Fin 3) < 1)
  have hg12 : (g 1).1 < (g 2).1 := g.strictMono (by decide : (1 : Fin 3) < 2)
  have h0 : multiIndexStarsBars (subsetToMultiIndex s) 0 = g 0 := by
    ext; rfl
  have h1 : multiIndexStarsBars (subsetToMultiIndex s) 1 = g 1 := by
    ext
    change (g 0).1 + ((g 1).1 - (g 0).1 - 1) + 1 = (g 1).1
    omega
  have h2 : multiIndexStarsBars (subsetToMultiIndex s) 2 = g 2 := by
    ext
    change (g 0).1 + ((g 1).1 - (g 0).1 - 1) + ((g 2).1 - (g 1).1 - 1) + 2 = (g 2).1
    omega
  have hrange : Set.range g = (s.1 : Set (Fin (p + 3))) := Finset.range_orderEmbOfFin s.1 s.2
  simp only [multiIndexToSubset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : ∀ i : Fin 3, g i ∈ s.1 := fun i ↦ by
      rw [← Finset.mem_coe, ← hrange]
      exact ⟨i, rfl⟩
    fin_cases i
    · change multiIndexStarsBars (subsetToMultiIndex s) 0 ∈ s.1
      rw [h0]; exact hmem 0
    · change multiIndexStarsBars (subsetToMultiIndex s) 1 ∈ s.1
      rw [h1]; exact hmem 1
    · change multiIndexStarsBars (subsetToMultiIndex s) 2 ∈ s.1
      rw [h2]; exact hmem 2
  · intro hx
    rw [← Finset.mem_coe, ← hrange] at hx
    rcases hx with ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private def multiIndexEquivSubset (p : ℕ) :
    MultiIndex3 p ≃ {s : Finset (Fin (p + 3)) // s.card = 3} where
  toFun := multiIndexToSubset
  invFun := subsetToMultiIndex
  left_inv := multiIndexEquivSubset_left
  right_inv := multiIndexEquivSubset_right

/-- Total number of 3D multi-indices of degree `≤ p` is `L_p = (p + 3 choose 3)`. -/
theorem card_multiIndex3 (p : ℕ) : Fintype.card (MultiIndex3 p) = Nat.choose (p + 3) 3 := by
  rw [Fintype.card_congr (multiIndexEquivSubset p)]
  have h2 : Fintype.card {s : Finset (Fin (p + 3)) // s.card = 3} =
      (Finset.univ.filter (fun s : Finset (Fin (p + 3)) ↦ s.card = 3)).card := by
    simp [Fintype.card_subtype]
  have hpow : (Finset.univ.powersetCard 3 : Finset (Finset (Fin (p + 3)))) =
      (Finset.univ.powerset).filter (fun s : Finset (Fin (p + 3)) ↦ s.card = 3) :=
    Finset.powersetCard_eq_filter
  have hpow_univ : (Finset.univ : Finset (Fin (p + 3))).powerset = Finset.univ := by
    ext s; simp
  rw [h2, ← hpow_univ, ← hpow, Finset.card_powersetCard]
  simp

/-- Total degree `|α| = α_0 + α_1 + α_2` of a 3D multi-index. -/
@[nolint defsWithUnderscore]
def multiIndexNorm (α : Fin 3 → ℕ) : ℕ :=
  α 0 + α 1 + α 2

/-- Multi-index factorial `α! = α_0! α_1! α_2!`. -/
@[nolint defsWithUnderscore]
def multiIndexFactorial (α : Fin 3 → ℕ) : ℕ :=
  (α 0).factorial * (α 1).factorial * (α 2).factorial

/-- Multi-index power `v^α = v_0^{α_0} v_1^{α_1} v_2^{α_2}` in `ℂ`. -/
@[nolint defsWithUnderscore]
def multiIndexPow (v : Fin 3 → ℝ) (α : Fin 3 → ℕ) : ℂ :=
  (v 0 : ℂ) ^ α 0 * (v 1 : ℂ) ^ α 1 * (v 2 : ℂ) ^ α 2

@[simp]
theorem multiIndexNorm_apply (α : Fin 3 → ℕ) :
    multiIndexNorm α = α 0 + α 1 + α 2 := by
  simp [multiIndexNorm]

@[simp]
theorem multiIndexFactorial_apply (α : Fin 3 → ℕ) :
    multiIndexFactorial α = (α 0).factorial * (α 1).factorial * (α 2).factorial := by
  simp [multiIndexFactorial]

@[simp]
theorem multiIndexPow_apply (v : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    multiIndexPow v α = (v 0 : ℂ) ^ α 0 * (v 1 : ℂ) ^ α 1 * (v 2 : ℂ) ^ α 2 := by
  simp [multiIndexPow]

/-- Fourier moment `γ_α^{(c)}` centered at `r₀`
(Eq. (5.6)). -/
@[nolint defsWithUnderscore]
noncomputable def fourierMoment
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ)
    (c : Fin 3) (r₀ : Fin 3 → ℝ) (α : Fin 3 → ℕ) : ℂ :=
  ∑ j : FourierModeIdx N,
    U (c, j) *
      Complex.exp
        (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
      multiIndexPow (effectiveWaveVec P T k N j) α

/-- Definitional expansion of `fourierMoment`. -/
theorem fourierMoment_def
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ) (c : Fin 3) (r₀ : Fin 3 → ℝ) :
    fourierMoment P T k N U c r₀ = fun α ↦
      ∑ j : FourierModeIdx N,
        U (c, j) *
          Complex.exp
            (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
          multiIndexPow (effectiveWaveVec P T k N j) α := by
  ext α
  simp [fourierMoment]

/-- Pointwise evaluation of `fourierMoment`. -/
@[simp]
theorem fourierMoment_apply
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ)
    (c : Fin 3) (r₀ : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    fourierMoment P T k N U c r₀ α =
      ∑ j : FourierModeIdx N,
        U (c, j) *
          Complex.exp
            (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
          multiIndexPow (effectiveWaveVec P T k N j) α := by
  simp [fourierMoment]

/-- Order-`p` Taylor-reconstructed Yee field centered at `r₀`
(Eq. (5.7)). -/
@[nolint defsWithUnderscore]
noncomputable def taylorYeeField
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ) (p : ℕ)
    (c : Fin 3) (r₀ r : Fin 3 → ℝ) : ℂ :=
  ∑ α : MultiIndex3 p,
    (Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
      multiIndexPow (r - r₀) α.1 *
      fourierMoment P T k N U c r₀ α.1

/-- Definitional expansion of `taylorYeeField`. -/
theorem taylorYeeField_def
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ) (p : ℕ)
    (c : Fin 3) (r₀ : Fin 3 → ℝ) :
    taylorYeeField P T k N U p c r₀ = fun r ↦
      ∑ α : MultiIndex3 p,
        (Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
          multiIndexPow (r - r₀) α.1 *
          fourierMoment P T k N U c r₀ α.1 := by
  ext r
  simp [taylorYeeField]

/-- Pointwise evaluation of `taylorYeeField`. -/
@[simp]
theorem taylorYeeField_apply
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ) (p : ℕ)
    (c : Fin 3) (r₀ r : Fin 3 → ℝ) :
    taylorYeeField P T k N U p c r₀ r =
      ∑ α : MultiIndex3 p,
        (Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
          multiIndexPow (r - r₀) α.1 *
          fourierMoment P T k N U c r₀ α.1 := by
  simp [taylorYeeField]

/-- Centered phase radius `r_{\mathrm{ph}}^{(c)}` on a subdomain `Ω_s` with center `r₀`
(Eq. (5.8)). -/
@[nolint defsWithUnderscore]
noncomputable def centeredPhaseRadius
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (c : Fin 3) (Ωs : Finset (Fin 3 → ℤ)) (r₀ : Fin 3 → ℝ) : ℝ :=
  let m : NNReal := (Ωs ×ˢ (Finset.univ : Finset (FourierModeIdx N))).sup fun p ↦
    Real.toNNReal |∑ d : Fin 3, effectiveWaveVec P T k N p.2 d * (yeePoint h c p.1 d - r₀ d)|
  (m : ℝ)

/-- Nonnegativity of `centeredPhaseRadius`. -/
theorem centeredPhaseRadius_nonneg
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (c : Fin 3) (Ωs : Finset (Fin 3 → ℤ)) (r₀ : Fin 3 → ℝ) :
    0 ≤ centeredPhaseRadius P T k N h c Ωs r₀ := by
  unfold centeredPhaseRadius
  exact NNReal.coe_nonneg _

/-- Phase bound `|q_j^T (r_ζ^{(c)} - r₀)| ≤ r_{\mathrm{ph}}^{(c)}` for `ζ ∈ Ω_s`. -/
theorem abs_dot_sub_le_centeredPhaseRadius
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (c : Fin 3) (Ωs : Finset (Fin 3 → ℤ)) (r₀ : Fin 3 → ℝ)
    {ζ : Fin 3 → ℤ} (hζ : ζ ∈ Ωs) (j : FourierModeIdx N) :
    |∑ d : Fin 3, effectiveWaveVec P T k N j d * (yeePoint h c ζ d - r₀ d)| ≤
      centeredPhaseRadius P T k N h c Ωs r₀ := by
  have hmem : (ζ, j) ∈ Ωs ×ˢ (Finset.univ : Finset (FourierModeIdx N)) :=
    Finset.mem_product.mpr ⟨hζ, Finset.mem_univ j⟩
  set f : (Fin 3 → ℤ) × FourierModeIdx N → NNReal := fun p ↦
    Real.toNNReal |∑ d : Fin 3, effectiveWaveVec P T k N p.2 d * (yeePoint h c p.1 d - r₀ d)|
  have hle : f (ζ, j) ≤ (Ωs ×ˢ (Finset.univ : Finset (FourierModeIdx N))).sup f :=
    Finset.le_sup (f := f) hmem
  have hle' : ((f (ζ, j) : NNReal) : ℝ) ≤
      (((Ωs ×ˢ (Finset.univ : Finset (FourierModeIdx N))).sup f : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  have hcoe : ((f (ζ, j) : NNReal) : ℝ) =
      |∑ d : Fin 3, effectiveWaveVec P T k N j d * (yeePoint h c ζ d - r₀ d)| :=
    Real.coe_toNNReal _ (abs_nonneg _)
  rw [hcoe] at hle'
  exact hle'

private noncomputable def expRemainder (p : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * t) -
    ∑ m ∈ Finset.range (p + 1), (Complex.I * t) ^ m / m.factorial

private lemma expRemainder_zero (p : ℕ) : expRemainder p 0 = 0 := by
  simp [expRemainder, Finset.sum_range_succ']

private lemma hasDerivAt_I_mul_ofReal (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
  simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I

private lemma hasDerivAt_exp_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  simpa [mul_comm] using (hasDerivAt_I_mul_ofReal t).cexp

private lemma hasDerivAt_expRemainder_zero (t : ℝ) :
    HasDerivAt (expRemainder 0) (Complex.I * Complex.exp (Complex.I * t)) t := by
  have h1 := hasDerivAt_exp_I_mul t
  have h2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) 0 t := hasDerivAt_const t (1 : ℂ)
  have hsub := (h1.sub h2).congr_deriv (sub_zero _)
  refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [expRemainder]

private lemma hasDerivAt_expRemainder_succ (p : ℕ) (t : ℝ) :
    HasDerivAt (expRemainder (p + 1)) (Complex.I * expRemainder p t) t := by
  have h_exp := hasDerivAt_exp_I_mul t
  have h_term : ∀ m ∈ Finset.range (p + 2),
      HasDerivAt (fun s : ℝ ↦ (Complex.I * (s : ℂ)) ^ m / m.factorial)
        (if m = 0 then 0 else Complex.I * ((Complex.I * (t : ℂ)) ^ (m - 1) / (m - 1).factorial))
        t := by
    intro m _
    cases m with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const t (1 : ℂ)
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow := (hasDerivAt_I_mul_ofReal t).pow (k + 1)
      have hdiv := hpow.div_const ((k + 1).factorial : ℂ)
      refine hdiv.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
  have h_sum := HasDerivAt.sum h_term
  have h_sum_val :
      (∑ m ∈ Finset.range (p + 2),
        if m = 0 then (0 : ℂ)
        else Complex.I * ((Complex.I * (t : ℂ)) ^ (m - 1) / (m - 1).factorial)) =
      Complex.I * ∑ m ∈ Finset.range (p + 1), (Complex.I * (t : ℂ)) ^ m / m.factorial := by
    rw [Finset.sum_range_succ']
    simp [Finset.mul_sum]
  rw [h_sum_val] at h_sum
  have hsub := h_exp.sub h_sum
  have hsub' := hsub.congr_deriv (by simp [expRemainder, mul_sub] :
    Complex.I * Complex.exp (Complex.I * (t : ℂ)) -
      Complex.I * ∑ m ∈ Finset.range (p + 1), (Complex.I * (t : ℂ)) ^ m / ↑m.factorial =
    Complex.I * expRemainder p t)
  refine hsub'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [expRemainder]

/-- 1D imaginary exponential Taylor remainder bound
`‖e^{i t} - ∑_{m ≤ p} (i t)^m / m!‖ ≤ |t|^{p+1} / (p+1)!`. -/
theorem norm_exp_I_mul_sub_taylor_le (t : ℝ) (p : ℕ) :
    ‖Complex.exp (Complex.I * t) -
      ∑ m ∈ Finset.range (p + 1), (Complex.I * t) ^ m / m.factorial‖ ≤
      |t| ^ (p + 1) / (p + 1).factorial := by
  change ‖expRemainder p t‖ ≤ |t| ^ (p + 1) / (p + 1).factorial
  induction p generalizing t with
  | zero =>
    have hftc : expRemainder 0 t - expRemainder 0 0 =
        ∫ y in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * y) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_expRemainder_zero y) ?_).symm
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).const_mul Complex.I).intervalIntegrable
        0 t
    rw [expRemainder_zero, sub_zero] at hftc
    rw [hftc]
    have hbound : ∀ y ∈ Set.uIoc (0 : ℝ) t,
        ‖Complex.I * Complex.exp (Complex.I * y)‖ ≤ (1 : ℝ) := by
      intro y _
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      simp
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa [pow_one, Nat.factorial_one, div_one] using hle
  | succ p ih =>
    have hcont : Continuous fun y : ℝ ↦ Complex.I * expRemainder p y := by
      unfold expRemainder
      fun_prop
    have hftc : expRemainder (p + 1) t - expRemainder (p + 1) 0 =
        ∫ y in (0 : ℝ)..t, Complex.I * expRemainder p y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_expRemainder_succ p y) (hcont.intervalIntegrable 0 t)).symm
    rw [expRemainder_zero, sub_zero] at hftc
    rw [hftc]
    have hbound : ∀ y : ℝ,
        ‖Complex.I * expRemainder p y‖ ≤ |y| ^ (p + 1) / (p + 1).factorial := by
      intro y
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih y
    have h_int_abs : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (p + 1) / (p + 1).factorial)
        MeasureTheory.volume 0 t :=
      (by fun_prop : Continuous fun y : ℝ ↦ |y| ^ (p + 1) / (p + 1).factorial).intervalIntegrable
        0 t
    have hint_bound := intervalIntegral.norm_integral_le_abs_of_norm_le
      (f := fun y : ℝ ↦ Complex.I * expRemainder p y)
      (g := fun y : ℝ ↦ |y| ^ (p + 1) / (p + 1).factorial)
      (Filter.Eventually.of_forall hbound) h_int_abs
    have hint_eval :
        |∫ y in (0 : ℝ)..t, |y| ^ (p + 1) / (p + 1).factorial| =
          |t| ^ (p + 2) / (p + 2).factorial := by
      rw [intervalIntegral.integral_div]
      rcases le_total 0 t with ht | ht
      · have heq : ∫ y in (0 : ℝ)..t, |y| ^ (p + 1) = ∫ y in (0 : ℝ)..t, y ^ (p + 1) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le ht] at hy
          rw [abs_of_nonneg hy.1]
        rw [heq, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, abs_div]
        have hpos_num : 0 ≤ t ^ (p + 2) := pow_nonneg ht _
        have hpos_den : 0 ≤ ((p + 1).factorial : ℝ) := Nat.cast_nonneg _
        have hpos_p2 : 0 ≤ ((p + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [abs_of_nonneg hpos_num, abs_of_nonneg hpos_den, abs_of_nonneg hpos_p2,
          abs_of_nonneg ht, div_div]
        congr 1
        exact_mod_cast (Nat.factorial_succ (p + 1)).symm
      · rw [intervalIntegral.integral_symm]
        have heq : ∫ y in t..(0 : ℝ), |y| ^ (p + 1) =
            ∫ y in t..(0 : ℝ), (-y) ^ (p + 1) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le ht] at hy
          rw [abs_of_nonpos hy.2]
        rw [heq]
        have hcomp : ∫ y in t..(0 : ℝ), (-y) ^ (p + 1) =
            ∫ y in (0 : ℝ)..(-t), y ^ (p + 1) := by
          simpa using intervalIntegral.integral_comp_neg (fun y : ℝ ↦ y ^ (p + 1)) (a := t) (b := 0)
        rw [hcomp, integral_pow]
        have hnt : 0 ≤ -t := neg_nonneg.mpr ht
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, neg_div, abs_neg, abs_div,
          abs_of_nonpos ht]
        have hpos_num : 0 ≤ (-t) ^ (p + 2) := pow_nonneg hnt _
        have hpos_den : 0 ≤ ((p + 1).factorial : ℝ) := Nat.cast_nonneg _
        have hpos_p2 : 0 ≤ ((p + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [abs_of_nonneg hpos_num, abs_of_nonneg hpos_den, abs_of_nonneg hpos_p2,
          div_div]
        congr 1
        exact_mod_cast (Nat.factorial_succ (p + 1)).symm
    exact hint_bound.trans_eq hint_eval

/-- Multinomial expansion of `(i q^T δ)^m / m!` in 3D multi-indices of total degree `m`. -/
theorem complex_I_mul_dot_pow_div_factorial (q δ : Fin 3 → ℝ) (m : ℕ) :
    (Complex.I * ∑ d : Fin 3, (q d : ℂ) * (δ d : ℂ)) ^ m / (m.factorial : ℂ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        (Complex.I ^ m / (multiIndexFactorial α : ℂ)) *
          multiIndexPow q α * multiIndexPow δ α := by
  have hmul :
      Complex.I * ∑ d : Fin 3, (q d : ℂ) * (δ d : ℂ) =
        ∑ d : Fin 3, Complex.I * (q d : ℂ) * (δ d : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hmul, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_piAntidiag] at hα
  have hsum : α 0 + α 1 + α 2 = m := by
    simpa [Fin.sum_univ_three] using hα.1
  have hspec : (multiIndexFactorial α : ℂ) * (Nat.multinomial Finset.univ α : ℂ) =
      (m.factorial : ℂ) := by
    have hnat : multiIndexFactorial α * Nat.multinomial Finset.univ α = m.factorial := by
      have hs := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin 3))) (f := α)
      simpa [Fin.prod_univ_three, Fin.sum_univ_three, multiIndexFactorial_apply, hsum,
        mul_assoc] using hs
    exact_mod_cast hnat
  have hfac_ne : (multiIndexFactorial α : ℂ) ≠ 0 := by
    have : 0 < multiIndexFactorial α := by
      unfold multiIndexFactorial
      positivity
    exact Nat.cast_ne_zero.mpr this.ne'
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcoeff : (Nat.multinomial Finset.univ α : ℂ) / (m.factorial : ℂ) =
      1 / (multiIndexFactorial α : ℂ) := by
    rw [div_eq_div_iff hm_ne hfac_ne, one_mul, mul_comm, hspec]
  have hprod :
      (∏ d ∈ (Finset.univ : Finset (Fin 3)), (Complex.I * (q d : ℂ) * (δ d : ℂ)) ^ α d) =
        Complex.I ^ m * multiIndexPow q α * multiIndexPow δ α := by
    simp only [Fin.prod_univ_three, multiIndexPow_apply, mul_pow]
    rw [← hsum]
    simp only [pow_add]
    ring
  rw [hprod]
  calc
    (Nat.multinomial Finset.univ α : ℂ) *
        (Complex.I ^ m * multiIndexPow q α * multiIndexPow δ α) / (m.factorial : ℂ)
        = ((Nat.multinomial Finset.univ α : ℂ) / (m.factorial : ℂ)) *
            (Complex.I ^ m * multiIndexPow q α * multiIndexPow δ α) := by ring
    _ = (1 / (multiIndexFactorial α : ℂ)) *
          (Complex.I ^ m * multiIndexPow q α * multiIndexPow δ α) := by rw [hcoeff]
    _ = (Complex.I ^ m / (multiIndexFactorial α : ℂ)) *
          multiIndexPow q α * multiIndexPow δ α := by ring

private lemma taylorYeeField_eq_sum_range
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (U : Fin 3 × FourierModeIdx N → ℂ) (p : ℕ)
    (c : Fin 3) (r₀ r : Fin 3 → ℝ) :
    taylorYeeField P T k N U p c r₀ r =
      ∑ j : FourierModeIdx N,
        U (c, j) *
          Complex.exp
            (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
          ∑ m ∈ Finset.range (p + 1),
            (Complex.I *
              ∑ d : Fin 3,
                (effectiveWaveVec P T k N j d : ℂ) * ((r - r₀) d : ℂ)) ^ m / m.factorial := by
  simp only [taylorYeeField_apply, fourierMoment_apply]
  have h_reidx :
      ∑ α : MultiIndex3 p,
        (Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
          multiIndexPow (r - r₀) α.1 *
          (∑ j : FourierModeIdx N,
            U (c, j) *
              Complex.exp
                (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
              multiIndexPow (effectiveWaveVec P T k N j) α.1) =
      ∑ j : FourierModeIdx N,
        U (c, j) *
          Complex.exp
            (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
          (∑ α : MultiIndex3 p,
            (Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
              multiIndexPow (effectiveWaveVec P T k N j) α.1 *
              multiIndexPow (r - r₀) α.1) := by
    have hmul1 : ∀ α : MultiIndex3 p,
        (Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
          multiIndexPow (r - r₀) α.1 *
          (∑ j : FourierModeIdx N,
            U (c, j) *
              Complex.exp
                (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)) *
              multiIndexPow (effectiveWaveVec P T k N j) α.1) =
        ∑ j : FourierModeIdx N,
          (U (c, j) *
            Complex.exp
              (Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ))) *
          ((Complex.I ^ multiIndexNorm α.1 / (multiIndexFactorial α.1 : ℂ)) *
            multiIndexPow (effectiveWaveVec P T k N j) α.1 *
            multiIndexPow (r - r₀) α.1) := by
      intro α
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun α _ ↦ hmul1 α, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [h_reidx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp_rw [complex_I_mul_dot_pow_div_factorial]
  have hsig :
      (∑ x ∈ (Finset.range (p + 1)).sigma
          (fun m ↦ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m),
        (Complex.I ^ x.1 / (multiIndexFactorial x.2 : ℂ)) *
          multiIndexPow (effectiveWaveVec P T k N j) x.2 * multiIndexPow (r - r₀) x.2) =
      ∑ m ∈ Finset.range (p + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          (Complex.I ^ m / (multiIndexFactorial α : ℂ)) *
            multiIndexPow (effectiveWaveVec P T k N j) α * multiIndexPow (r - r₀) α :=
    Finset.sum_sigma (Finset.range (p + 1))
      (fun m ↦ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m)
      (fun x ↦ (Complex.I ^ x.1 / (multiIndexFactorial x.2 : ℂ)) *
        multiIndexPow (effectiveWaveVec P T k N j) x.2 * multiIndexPow (r - r₀) x.2)
  rw [← hsig]
  refine Finset.sum_bij (fun α _ ↦ ⟨multiIndexNorm α.1, α.1⟩) ?_ ?_ ?_ ?_
  · intro α _
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
    refine ⟨Nat.lt_succ_of_le α.2, ?_, fun d _ ↦ Finset.mem_univ d⟩
    simp [multiIndexNorm_apply, Fin.sum_univ_three]
  · intro α₁ _ α₂ _ heq
    have hval : α₁.1 = α₂.1 := congrArg Sigma.snd heq
    exact Subtype.ext hval
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hx
    have hdeg : x.2 0 + x.2 1 + x.2 2 ≤ p := by
      have hsum : x.2 0 + x.2 1 + x.2 2 = x.1 := by simpa [Fin.sum_univ_three] using hx.2.1
      omega
    refine ⟨⟨x.2, hdeg⟩, Finset.mem_univ _, ?_⟩
    have hm : multiIndexNorm x.2 = x.1 := by
      simpa [multiIndexNorm_apply, Fin.sum_univ_three] using hx.2.1
    exact Sigma.ext hm (heq_of_eq rfl)
  · intro α _
    rfl

/-- Multi-center Taylor Yee field reconstruction error bound
(Eq. (5.9)): for every `ζ ∈ Ω_s`,
`|û^{(c)}(r_ζ^{(c)}) - û_{T,p}^{(c)}(r_ζ^{(c)})| ≤`
`((r_{ph}^{(c)})^{p+1} / (p+1)!) ∑_j |U_{c,j}|`. -/
theorem taylorYeeField_error_le
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (U : Fin 3 × FourierModeIdx N → ℂ) (p : ℕ)
    (c : Fin 3) (Ωs : Finset (Fin 3 → ℤ)) (r₀ : Fin 3 → ℝ)
    {ζ : Fin 3 → ℤ} (hζ : ζ ∈ Ωs) :
    ‖directYeeField P T k N h U c ζ -
        taylorYeeField P T k N U p c r₀ (yeePoint h c ζ)‖ ≤
      (centeredPhaseRadius P T k N h c Ωs r₀ ^ (p + 1) / (p + 1).factorial) *
        ∑ j : FourierModeIdx N, ‖U (c, j)‖ := by
  rw [directYeeField_apply, taylorYeeField_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set φ₀ : ℂ := Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (r₀ d : ℂ)
  set t : ℝ := ∑ d : Fin 3, effectiveWaveVec P T k N j d * (yeePoint h c ζ d - r₀ d)
  have hsplit :
      Complex.I * ∑ d : Fin 3, (effectiveWaveVec P T k N j d : ℂ) * (yeePoint h c ζ d : ℂ) =
        φ₀ + Complex.I * (t : ℂ) := by
    simp only [φ₀, t, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hsub_eq :
      (Complex.I *
          ∑ d : Fin 3,
            (effectiveWaveVec P T k N j d : ℂ) * ((yeePoint h c ζ - r₀) d : ℂ)) =
        Complex.I * (t : ℂ) := by
    simp only [t, Pi.sub_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
  rw [hsplit, Complex.exp_add, hsub_eq]
  have hfactor :
      U (c, j) * (Complex.exp φ₀ * Complex.exp (Complex.I * (t : ℂ))) -
        U (c, j) * Complex.exp φ₀ *
          ∑ m ∈ Finset.range (p + 1), (Complex.I * (t : ℂ)) ^ m / m.factorial =
      U (c, j) * Complex.exp φ₀ *
        (Complex.exp (Complex.I * (t : ℂ)) -
          ∑ m ∈ Finset.range (p + 1), (Complex.I * (t : ℂ)) ^ m / m.factorial) := by
    ring
  rw [hfactor, norm_mul, norm_mul]
  have hnorm_exp0 : ‖Complex.exp φ₀‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : φ₀.re = 0 := by
      simp [φ₀, Complex.re_sum]
    rw [hre, Real.exp_zero]
  rw [hnorm_exp0, mul_one, mul_comm ‖U (c, j)‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_exp_I_mul_sub_taylor_le t p).trans ?_
  have ht_le : |t| ≤ centeredPhaseRadius P T k N h c Ωs r₀ :=
    abs_dot_sub_le_centeredPhaseRadius P T k N h c Ωs r₀ hζ j
  gcongr

/-! ### Non-Vacuity and Non-Collapse Witnesses -/

/-- Non-collapse and non-vacuity witness for `yeeFwdDiff`, `yeeAdjDiff`, and
`taylorYeeField_error_le` (`N = 1`, `p = 1`, `h = 2`). -/
theorem witness_yeeDiff_and_taylor_nondegenerate :
    let f : (Fin 3 → ℤ) → ℂ := fun ζ ↦ (ζ 0 : ℂ)
    let P : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = j then 1 else 0
    let T : Fin 6 → ℝ := fun _ ↦ 1
    let k : Fin 6 → ℝ := fun _ ↦ 0
    let U : Fin 3 × FourierModeIdx 1 → ℂ := fun _ ↦ 1
    let Ωs : Finset (Fin 3 → ℤ) := {0}
    yeeFwdDiff 2 0 f 0 ≠ 0 ∧
      yeeAdjDiff 2 0 f 0 ≠ 0 ∧
      ‖directYeeField P T k 1 2 U 0 0 -
          taylorYeeField P T k 1 U 1 0 0 (yeePoint 2 0 0)‖ ≤
        (centeredPhaseRadius P T k 1 2 0 Ωs 0 ^ 2 / (2 : ℕ).factorial) *
          ∑ j : FourierModeIdx 1, ‖U (0, j)‖ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [yeeFwdDiff]
  · simp [yeeAdjDiff]
  · exact taylorYeeField_error_le _ _ _ 1 2 _ 1 0 {0} 0 (Finset.mem_singleton_self 0)

end Papers.arxiv_2609_06965
