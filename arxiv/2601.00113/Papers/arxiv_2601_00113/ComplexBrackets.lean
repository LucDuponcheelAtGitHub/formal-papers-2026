module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Razvan Teodorescu, "The
   Lagrangian and symplectic structures of the Kuramoto oscillator model", arXiv:2601.00113
   (v2), https://arxiv.org/abs/2601.00113. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00113.Basic
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex Bilinear Bracket Formalism and Synchronization of Identical Oscillators

Formalization of Sections 2.2.2–2.2.3 of Kouchekian and Teodorescu (`arXiv:2601.00113v2`): the
complex Kuramoto equations on the unit circle (`z_j = e^{i θ_j}`), bilinear brackets `[u, v]` and
`{u, v}`, complex order parameter `r`, two- and three-oscillator phase-locking, synchronization
regimes (Definition 1), and identical-frequency equivalence (Theorems 3 and 4).

## Main declarations

- `Papers.arxiv_2601_00113.antisymmBracket`, `symmBracket`, `coe_antisymmBracket`,
  `coe_symmBracket`: bilinear brackets `[u, v]` and `{u, v}` on `ℂ × ℂ → ℝ`.
- `Papers.arxiv_2601_00113.complexMeanField`, `complexOrderParam`, `complexKuramotoRHS`,
  `IsComplexKuramotoSolution`: complex mean field and ODE bridged to `Dynamics.kuramotoMeanField`
  and `Basic.lean`.
- `Papers.arxiv_2601_00113.antisymmBracket_jacobi`, `antisymmBracket_I_smul_left`,
  `brackets_I_smul_counterexample`, `antisymmBracket_eq_zero_iff_arg`,
  `symmBracket_eq_zero_iff_arg`: Theorem 1 and its `i`-factor erratum witness.
- `Papers.arxiv_2601_00113.antisymmBracket_sub_meanField_of_phaseLocked`,
  `phaseLocked_same_freq_two_points`, `thm2_distinct_phaseLocked_locks_with_meanField`,
  `thm2_phaseLocked_with_meanField_counterexample`, `three_phaseLocked_eq_three`,
  `sol_3_satisfies_eq_three`: Theorem 2, its coincident-phase global dynamical counterexample,
  its distinct-phase locking theorem, and the three-oscillator phase-locking family.
- `Papers.arxiv_2601_00113.thm3_identical_freq_phaseLocked`, `IsUnsynchronized`,
  `IsPartiallySynchronized`, `IsFullySynchronized`, `IsSynchronized`,
  `thm4_identical_freq_synchronized`, `thm4_identical_freq_synchronized_angular`: Definition 1 and
  Theorems 3 and 4 for identical frequencies.
-/

public section

namespace Papers.arxiv_2601_00113

open Finset

section ComplexFormulation

/-- The antisymmetric bilinear bracket `[u, v] := (2i)⁻¹ (u v̄ - v ū) = Im(u v̄)`. -/
noncomputable def antisymmBracket (u v : ℂ) : ℝ := (u * starRingEnd ℂ v).im
/-- The symmetric bilinear bracket `{u, v} := 2⁻¹ (u v̄ + v ū) = Re(u v̄)`. -/
noncomputable def symmBracket (u v : ℂ) : ℝ := (u * starRingEnd ℂ v).re

theorem antisymmBracket_def (u v : ℂ) : antisymmBracket u v = (u * starRingEnd ℂ v).im := by rfl
theorem symmBracket_def (u v : ℂ) : symmBracket u v = (u * starRingEnd ℂ v).re := by rfl
@[simp] theorem antisymmBracket_eq_im (u v : ℂ) :
    antisymmBracket u v = (u * starRingEnd ℂ v).im := by rfl
@[simp] theorem symmBracket_eq_re (u v : ℂ) :
    symmBracket u v = (u * starRingEnd ℂ v).re := by rfl

/-- Complex-valued identity matching `[u, v] = (2i)⁻¹ (u v̄ - v ū)`. -/
theorem coe_antisymmBracket (u v : ℂ) :
    (antisymmBracket u v : ℂ) =
      (2 * Complex.I)⁻¹ * (u * starRingEnd ℂ v - v * starRingEnd ℂ u) := by
  rw [antisymmBracket_eq_im]; field_simp [Complex.I_ne_zero]; apply Complex.ext <;> simp <;> ring

/-- Complex-valued identity matching `{u, v} = 2⁻¹ (u v̄ + v ū)`. -/
theorem coe_symmBracket (u v : ℂ) :
    (symmBracket u v : ℂ) = (2 : ℂ)⁻¹ * (u * starRingEnd ℂ v + v * starRingEnd ℂ u) := by
  rw [symmBracket_eq_re]; field_simp; apply Complex.ext <;> simp <;> ring

theorem antisymmBracket_self (u : ℂ) : antisymmBracket u u = 0 := by simp [Complex.mul_im]; ring
theorem antisymmBracket_add_left (u₁ u₂ v : ℂ) :
    antisymmBracket (u₁ + u₂) v = antisymmBracket u₁ v + antisymmBracket u₂ v := by simp [add_mul]
theorem antisymmBracket_sub_left (u₁ u₂ v : ℂ) :
    antisymmBracket (u₁ - u₂) v = antisymmBracket u₁ v - antisymmBracket u₂ v := by simp [sub_mul]
theorem antisymmBracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ) (v : ℂ) :
    antisymmBracket (∑ i ∈ s, f i) v = ∑ i ∈ s, antisymmBracket (f i) v := by
  simp [Finset.sum_mul, Complex.im_sum]
theorem antisymmBracket_smul_real_right (α : ℝ) (u v : ℂ) :
    antisymmBracket u ((α : ℂ) * v) = α * antisymmBracket u v := by
  simp only [antisymmBracket_eq_im, map_mul, Complex.conj_ofReal]
  rw [show u * ((α : ℂ) * starRingEnd ℂ v) = (α : ℂ) * (u * starRingEnd ℂ v) by ring]; simp

/-- Antisymmetric bracket of two unit-circle phases `e^{i α}` and `e^{i β}` equals `sin(α - β)`. -/
theorem antisymmBracket_exp_I (α β : ℝ) :
    antisymmBracket (Complex.exp (Complex.I * (α : ℂ))) (Complex.exp (Complex.I * (β : ℂ))) =
      Real.sin (α - β) := by
  rw [antisymmBracket_eq_im, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  rw [show Complex.I * (α : ℂ) + -Complex.I * (β : ℂ) = ((α - β : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- Symmetric bracket of two unit-circle phases `e^{i α}` and `e^{i β}` equals `cos(α - β)`. -/
theorem symmBracket_exp_I (α β : ℝ) :
    symmBracket (Complex.exp (Complex.I * (α : ℂ))) (Complex.exp (Complex.I * (β : ℂ))) =
      Real.cos (α - β) := by
  rw [symmBracket_eq_re, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  rw [show Complex.I * (α : ℂ) + -Complex.I * (β : ℂ) = ((α - β : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Complex mean field `r = N⁻¹ ∑_k z_k` for complex oscillator states `z : Fin N → ℂ`. -/
noncomputable def complexMeanField (N : ℕ) (z : Fin N → ℂ) : ℂ := ((N : ℂ)⁻¹) * ∑ k : Fin N, z k
theorem complexMeanField_def (N : ℕ) (z : Fin N → ℂ) :
    complexMeanField N z = ((N : ℂ)⁻¹) * ∑ k : Fin N, z k := by rfl

/-- Complex order parameter `r(θ) = N⁻¹ ∑_k e^{i θ_k}` for angular coordinates `θ`. -/
noncomputable def complexOrderParam (N : ℕ) (θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))
theorem complexOrderParam_def (N : ℕ) (θ : Fin N → ℝ) :
    complexOrderParam N θ = ((N : ℂ)⁻¹) * ∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) := by rfl
theorem complexOrderParam_eq_complexMeanField (N : ℕ) (θ : Fin N → ℝ) :
    complexOrderParam N θ =
      complexMeanField N (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))) := by rfl

/-- Bridge to the canonical `Dynamics.kuramotoMeanField` carrier. -/
theorem complexOrderParam_eq_kuramotoMeanField (N : ℕ) (θ : Fin N → ℝ) :
    complexOrderParam N θ = Dynamics.kuramotoMeanField N θ := by
  rw [complexOrderParam_def, Dynamics.kuramotoMeanField_def]; push_cast; rfl
/-- Bridge to the canonical `Dynamics.kuramotoOrderParam` carrier. -/
theorem norm_complexOrderParam_eq_kuramotoOrderParam (N : ℕ) (θ : Fin N → ℝ) :
    ‖complexOrderParam N θ‖ = Dynamics.kuramotoOrderParam N θ := by
  rw [complexOrderParam_eq_kuramotoMeanField, Dynamics.kuramotoOrderParam_def]
theorem norm_complexOrderParam_nonneg (N : ℕ) (θ : Fin N → ℝ) : 0 ≤ ‖complexOrderParam N θ‖ := by
  rw [norm_complexOrderParam_eq_kuramotoOrderParam]; exact Dynamics.kuramotoOrderParam_nonneg N θ
theorem norm_complexOrderParam_le_one (N : ℕ) (θ : Fin N → ℝ) : ‖complexOrderParam N θ‖ ≤ 1 := by
  rw [norm_complexOrderParam_eq_kuramotoOrderParam]; exact Dynamics.kuramotoOrderParam_le_one N θ

/-- Complex Kuramoto vector field matching the expanded commutator form. -/
noncomputable def complexKuramotoRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (z : Fin N → ℂ) (j : Fin N) : ℂ :=
  z j * (Complex.I * (ω j : ℂ) + ((lam : ℂ) / (2 * (N : ℂ))) *
    ∑ k : Fin N, (z k * starRingEnd ℂ (z j) - starRingEnd ℂ (z k) * z j))
theorem complexKuramotoRHS_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : Fin N → ℂ) (j : Fin N) :
    complexKuramotoRHS N ω lam z j =
      z j * (Complex.I * (ω j : ℂ) + ((lam : ℂ) / (2 * (N : ℂ))) *
        ∑ k : Fin N, (z k * starRingEnd ℂ (z j) - starRingEnd ℂ (z k) * z j)) := by rfl

/-- Equivalence of the expanded and bracket forms: `ż_j = i z_j (ω_j + λ [r, z_j])`. -/
theorem complexKuramotoRHS_eq_eq11 (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : Fin N → ℂ) (j : Fin N) :
    complexKuramotoRHS N ω lam z j =
      Complex.I * z j *
        ((ω j : ℂ) + (lam : ℂ) * (antisymmBracket (complexMeanField N z) (z j) : ℂ)) := by
  rw [complexKuramotoRHS_def]
  have hsum : (∑ k : Fin N, (z k * starRingEnd ℂ (z j) - starRingEnd ℂ (z k) * z j)) =
      (2 * Complex.I) * (antisymmBracket (∑ k : Fin N, z k) (z j) : ℂ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum,
      coe_antisymmBracket, mul_comm (starRingEnd ℂ _) (z j), ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_mul]
  have hmean : (antisymmBracket (complexMeanField N z) (z j) : ℂ) =
      ((N : ℂ)⁻¹) * (antisymmBracket (∑ k : Fin N, z k) (z j) : ℂ) := by
    rw [complexMeanField_def, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    simp [mul_assoc]
  rw [hsum, hmean]
  by_cases hN : N = 0
  · exact Fin.elim0 (hN ▸ j)
  · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN; field_simp [hNc]

/-- On unit-circle states `z_k = e^{i θ_k}`, the complex vector field equals `i z_j F_j(θ)`. -/
theorem complexKuramotoRHS_exp_I (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    complexKuramotoRHS N ω lam (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))) j =
      Complex.I * Complex.exp (Complex.I * (θ j : ℂ)) * (kuramotoRHS N ω lam θ j : ℂ) := by
  rw [complexKuramotoRHS_eq_eq11, kuramotoRHS_def]
  have hbr : antisymmBracket
      (complexMeanField N (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))))
      (Complex.exp (Complex.I * (θ j : ℂ))) = ((N : ℝ)⁻¹) * ∑ k : Fin N, Real.sin (θ k - θ j) := by
    rw [complexMeanField_def, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      antisymmBracket_eq_im, mul_assoc, Complex.im_ofReal_mul, ← antisymmBracket_eq_im,
      antisymmBracket_sum_left]
    simp_rw [antisymmBracket_exp_I]
  rw [hbr]; push_cast; ring

/-- A differentiable trajectory `z : ℝ → Fin N → ℂ` solves the complex Kuramoto ODE. -/
def IsComplexKuramotoSolution (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : ℝ → Fin N → ℂ) : Prop :=
  ∀ t (j : Fin N), HasDerivAt (fun s ↦ z s j) (complexKuramotoRHS N ω lam (z t) j) t
@[simp] theorem isComplexKuramotoSolution_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (z : ℝ → Fin N → ℂ) : IsComplexKuramotoSolution N ω lam z ↔
      ∀ t (j : Fin N), HasDerivAt (fun s ↦ z s j) (complexKuramotoRHS N ω lam (z t) j) t := by rfl

/-- Lifting an angular Kuramoto solution `θ` via `z_j(t) = e^{i θ_j(t)}` solves the complex ODE. -/
theorem hasDerivAt_exp_I_of_isKuramotoSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hθ : IsKuramotoSolution N ω lam θ) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ Complex.exp (Complex.I * (θ s j : ℂ)))
      (complexKuramotoRHS N ω lam (fun k ↦ Complex.exp (Complex.I * (θ t k : ℂ))) j) t := by
  rw [complexKuramotoRHS_exp_I]
  convert (((hθ t j).ofReal_comp).const_mul Complex.I).cexp using 1; ring

theorem isComplexKuramotoSolution_exp_I_of_isKuramotoSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hθ : IsKuramotoSolution N ω lam θ) :
    IsComplexKuramotoSolution N ω lam (fun t k ↦ Complex.exp (Complex.I * (θ t k : ℂ))) :=
  fun t j ↦ hasDerivAt_exp_I_of_isKuramotoSolution hθ t j

end ComplexFormulation

section BracketProperties

/-- Theorem 1 (skew-symmetry): `[u, v] = -[v, u]`. -/
theorem antisymmBracket_skew (u v : ℂ) : antisymmBracket u v = -antisymmBracket v u := by
  simp only [antisymmBracket_eq_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Theorem 1 (Jacobi identity): `[u, [v, w]] + [w, [u, v]] + [v, [w, u]] = 0`. -/
theorem antisymmBracket_jacobi (u v w : ℂ) :
    antisymmBracket u (antisymmBracket v w : ℂ) +
      antisymmBracket w (antisymmBracket u v : ℂ) +
      antisymmBracket v (antisymmBracket w u : ℂ) = 0 := by
  simp only [antisymmBracket_eq_im, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring

/-- Theorem 1 (symmetry): `{u, v} = {v, u}`. -/
theorem symmBracket_comm (u v : ℂ) : symmBracket u v = symmBracket v u := by
  simp only [symmBracket_eq_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Theorem 1 (real homogeneity): `[α u, v] = α [u, v]` for `α ∈ ℝ`. -/
theorem antisymmBracket_smul_real_left (α : ℝ) (u v : ℂ) :
    antisymmBracket ((α : ℂ) * u) v = α * antisymmBracket u v := by
  simp only [antisymmBracket_eq_im, mul_assoc, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Corrected Theorem 1 identity: `[i α u, v] = α {u, v}` (the paper has an extraneous `i`). -/
theorem antisymmBracket_I_smul_left (α : ℝ) (u v : ℂ) :
    antisymmBracket (Complex.I * (α : ℂ) * u) v = α * symmBracket u v := by
  simp only [antisymmBracket_eq_im, symmBracket_eq_re, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]; ring

/-- Erratum witness for Theorem 1: for `α ≠ 0` and `{u, v} ≠ 0`, `[i α u, v] ≠ i α {u, v}`. -/
theorem brackets_I_smul_ne_paper_rhs {α : ℝ} {u v : ℂ} (hα : α ≠ 0) (huv : symmBracket u v ≠ 0) :
    (antisymmBracket (Complex.I * (α : ℂ) * u) v : ℂ) ≠
      Complex.I * (α : ℂ) * (symmBracket u v : ℂ) := by
  rw [antisymmBracket_I_smul_left]; intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero] at hre
  exact mul_ne_zero hα huv hre

/-- Concrete counterexample to `[i α u, v] = i α {u, v}` at `α = 1`, `u = 1`, `v = 1`. -/
theorem brackets_I_smul_counterexample :
    (antisymmBracket (Complex.I * (1 : ℂ) * 1) 1 : ℂ) ≠
      Complex.I * (1 : ℂ) * (symmBracket 1 1 : ℂ) :=
  brackets_I_smul_ne_paper_rhs one_ne_zero (by simp)

private theorem div_im_eq_antisymmBracket_div_normSq (u v : ℂ) :
    (u / v).im = antisymmBracket u v / Complex.normSq v := by
  rw [antisymmBracket_eq_im, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, div_eq_mul_inv]; ring

private theorem div_re_eq_symmBracket_div_normSq (u v : ℂ) :
    (u / v).re = symmBracket u v / Complex.normSq v := by
  rw [symmBracket_eq_re, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, div_eq_mul_inv]; ring

/-- Vanishing of `[u, v]` for `v ≠ 0` is equivalent to `u` being a real multiple of `v`. -/
theorem antisymmBracket_eq_zero_iff_exists_real_mul {u v : ℂ} (hv : v ≠ 0) :
    antisymmBracket u v = 0 ↔ ∃ c : ℝ, u = (c : ℂ) * v := by
  refine ⟨fun h ↦ ⟨(u / v).re, ?_⟩, fun ⟨c, hc⟩ ↦ by
    rw [hc, antisymmBracket_smul_real_left, antisymmBracket_self, mul_zero]⟩
  have him : (u / v).im = 0 := by rw [div_im_eq_antisymmBracket_div_normSq, h, zero_div]
  rw [← (Complex.ext rfl (by simp [him]) : u / v = ((u / v).re : ℂ)), div_mul_cancel₀ u hv]

/-- Theorem 1 (zero locus of `[u, v]`): for `u, v ∈ ℂ*`, `[u, v] = 0 ↔ arg(u / v) ∈ {0, π}`. -/
theorem antisymmBracket_eq_zero_iff_arg {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    antisymmBracket u v = 0 ↔ Complex.arg (u / v) = 0 ∨ Complex.arg (u / v) = Real.pi := by
  have him_iff : antisymmBracket u v = 0 ↔ (u / v).im = 0 := by
    rw [div_im_eq_antisymmBracket_div_normSq, div_eq_zero_iff]
    exact ⟨Or.inl, fun h ↦ h.resolve_right (Complex.normSq_pos.mpr hv).ne'⟩
  rw [him_iff]; refine ⟨fun him ↦ ?_, fun h ↦ h.elim (fun h0 ↦ (Complex.arg_eq_zero_iff.mp h0).2)
    (fun hpi ↦ (Complex.arg_eq_pi_iff.mp hpi).2)⟩
  rcases lt_or_gt_of_ne (fun hre ↦ div_ne_zero hu hv (Complex.ext hre him)) with hneg | hpos
  · exact Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hneg, him⟩)
  · exact Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hpos.le, him⟩)

/-- Vanishing of `{u, v}` for `v ≠ 0` is equivalent to `u` being a purely imaginary multiple. -/
theorem symmBracket_eq_zero_iff_exists_imag_mul {u v : ℂ} (hv : v ≠ 0) :
    symmBracket u v = 0 ↔ ∃ c : ℝ, u = Complex.I * (c : ℂ) * v := by
  refine ⟨fun h ↦ ⟨(u / v).im, ?_⟩, fun ⟨c, hc⟩ ↦ by
    rw [hc]; simp only [symmBracket_eq_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring⟩
  have hre : (u / v).re = 0 := by rw [div_re_eq_symmBracket_div_normSq, h, zero_div]
  rw [← (by apply Complex.ext <;> simp [hre] : u / v = Complex.I * ((u / v).im : ℂ)),
    div_mul_cancel₀ u hv]

/-- Theorem 1 (zero locus of `{u, v}`): for `u, v ∈ ℂ*`,
`{u, v} = 0 ↔ arg(u / v) ∈ {-π/2, π/2}`. -/
theorem symmBracket_eq_zero_iff_arg {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    symmBracket u v = 0 ↔
      Complex.arg (u / v) = -(Real.pi / 2) ∨ Complex.arg (u / v) = Real.pi / 2 := by
  have hre_iff : symmBracket u v = 0 ↔ (u / v).re = 0 := by
    rw [div_re_eq_symmBracket_div_normSq, div_eq_zero_iff]
    exact ⟨Or.inl, fun h ↦ h.resolve_right (Complex.normSq_pos.mpr hv).ne'⟩
  rw [hre_iff]; refine ⟨fun hre ↦ ?_, fun h ↦ h.elim
    (fun h1 ↦ (Complex.arg_eq_neg_pi_div_two_iff.mp h1).1)
    (fun h2 ↦ (Complex.arg_eq_pi_div_two_iff.mp h2).1)⟩
  rcases lt_or_gt_of_ne (fun him ↦ div_ne_zero hu hv (Complex.ext hre him)) with hneg | hpos
  · exact Or.inl (Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, hneg⟩)
  · exact Or.inr (Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, hpos⟩)

end BracketProperties

section PhaseLocking

/-- Complex phase-locking condition `ż_j / z_j = ż_k / z_k` at a state `z : Fin N → ℂ`. -/
def IsComplexPhaseLockedAt (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : Fin N → ℂ) (j k : Fin N) :
    Prop := complexKuramotoRHS N ω lam z j / z j = complexKuramotoRHS N ω lam z k / z k
@[simp] theorem isComplexPhaseLockedAt_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : Fin N → ℂ)
    (j k : Fin N) : IsComplexPhaseLockedAt N ω lam z j k ↔
      complexKuramotoRHS N ω lam z j / z j = complexKuramotoRHS N ω lam z k / z k := by rfl

/-- Bridge between complex and angular phase-locking on unit-circle states `z_m = e^{i θ_m}`. -/
theorem isComplexPhaseLockedAt_exp_I_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ)
    (j k : Fin N) :
    IsComplexPhaseLockedAt N ω lam (fun m ↦ Complex.exp (Complex.I * (θ m : ℂ))) j k ↔
      IsPhaseLockedAt N ω lam θ j k := by
  simp only [isComplexPhaseLockedAt_iff, isPhaseLockedAt_iff, complexKuramotoRHS_exp_I]
  rw [mul_right_comm, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _),
    mul_right_comm, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  exact ⟨fun h ↦ Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h),
    fun h ↦ by rw [h]⟩

/-- Theorem 2 (part 1): if oscillators `j, k` are phase-locked with `z_j, z_k ≠ 0` and `λ ≠ 0`,
then `[z_j - z_k, r] = (ω_j - ω_k) / λ`. -/
theorem antisymmBracket_sub_meanField_of_phaseLocked {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {z : Fin N → ℂ} {j k : Fin N} (hlam : lam ≠ 0) (hzj : z j ≠ 0) (hzk : z k ≠ 0)
    (hlock : IsComplexPhaseLockedAt N ω lam z j k) :
    antisymmBracket (z j - z k) (complexMeanField N z) = (ω j - ω k) / lam := by
  rw [isComplexPhaseLockedAt_iff, complexKuramotoRHS_eq_eq11, complexKuramotoRHS_eq_eq11,
    mul_right_comm, mul_div_cancel_right₀ _ hzj,
    mul_right_comm, mul_div_cancel_right₀ _ hzk] at hlock
  have hreal : ω j + lam * antisymmBracket (complexMeanField N z) (z j) =
      ω k + lam * antisymmBracket (complexMeanField N z) (z k) :=
    Complex.ofReal_injective (by simpa using mul_left_cancel₀ Complex.I_ne_zero hlock)
  rw [antisymmBracket_skew (complexMeanField N z) (z j),
    antisymmBracket_skew (complexMeanField N z) (z k)] at hreal
  rw [antisymmBracket_sub_left, eq_div_iff hlam]; linarith

/-- Normalized form from Theorem 2 when `ω_j ≠ ω_k`: `[(z_j - z_k)/(ω_j - ω_k), r] = λ⁻¹`. -/
theorem antisymmBracket_div_freq_of_phaseLocked {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {z : Fin N → ℂ} {j k : Fin N} (hlam : lam ≠ 0) (hzj : z j ≠ 0) (hzk : z k ≠ 0)
    (hω : ω j ≠ ω k) (hlock : IsComplexPhaseLockedAt N ω lam z j k) :
    antisymmBracket ((z j - z k) / ((ω j - ω k : ℝ) : ℂ)) (complexMeanField N z) = lam⁻¹ := by
  rw [div_eq_inv_mul, show (((ω j - ω k : ℝ) : ℂ)⁻¹) = (((ω j - ω k)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    antisymmBracket_smul_real_left, antisymmBracket_sub_meanField_of_phaseLocked hlam hzj hzk hlock]
  field_simp [sub_ne_zero.mpr hω, hlam]

/-- Theorem 2 (equal-frequency chord condition): if `ω_j = ω_k` and `j, k` phase-lock with
`λ ≠ 0`, then `[z_j - z_k, r] = 0`, and when `r ≠ 0`, `(z_j - z_k) / r ∈ ℝ`. -/
theorem eq_two_of_phaseLocked_same_freq {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {z : Fin N → ℂ} {j k : Fin N} (hlam : lam ≠ 0) (hzj : z j ≠ 0) (hzk : z k ≠ 0)
    (hω : ω j = ω k) (hlock : IsComplexPhaseLockedAt N ω lam z j k) :
    antisymmBracket (z j - z k) (complexMeanField N z) = 0 ∧
      (complexMeanField N z ≠ 0 → ∃ c : ℝ, (z j - z k) / complexMeanField N z = (c : ℂ)) := by
  have hbr : antisymmBracket (z j - z k) (complexMeanField N z) = 0 := by
    rw [antisymmBracket_sub_meanField_of_phaseLocked hlam hzj hzk hlock, hω, sub_self, zero_div]
  refine ⟨hbr, fun hr ↦ ?_⟩
  rcases (antisymmBracket_eq_zero_iff_exists_real_mul hr).mp hbr with ⟨c, hc⟩
  exact ⟨c, by rw [hc, mul_div_cancel_right₀ _ hr]⟩

/-- Repaired geometric conclusion of Theorem 2: for unit-circle phase-locked oscillators with
`ω_j = ω_k`, `λ ≠ 0`, and `r ≠ 0`, writing `u = r / ‖r‖` and `w = z_j / u`, oscillator `z_k`
lies at one of the two mirror points `w u = z_j` or `-w̄ u`. -/
theorem phaseLocked_same_freq_two_points {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {z : Fin N → ℂ}
    {j k : Fin N} (hlam : lam ≠ 0) (hzj : ‖z j‖ = 1) (hzk : ‖z k‖ = 1)
    (hr : complexMeanField N z ≠ 0) (hω : ω j = ω k)
    (hlock : IsComplexPhaseLockedAt N ω lam z j k) :
    let r := complexMeanField N z; let u := r / (‖r‖ : ℂ); let w := z j / u
    z k = w * u ∨ z k = -(starRingEnd ℂ w) * u := by
  intro r u w
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hu_norm : ‖u‖ = 1 := by simp [u, hrpos.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hbr : antisymmBracket (z j - z k) r = 0 :=
    (eq_two_of_phaseLocked_same_freq hlam (norm_ne_zero_iff.mp (by rw [hzj]; simp))
      (norm_ne_zero_iff.mp (by rw [hzk]; simp)) hω hlock).1
  have hbr_u : antisymmBracket (z j - z k) u = 0 := by
    rw [show r = (‖r‖ : ℂ) * u by
        simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hrpos.ne')],
      antisymmBracket_smul_real_right] at hbr
    exact (mul_eq_zero.mp hbr).resolve_left hrpos.ne'
  have hw_im : (z k / u).im = w.im := by
    have hconj_u : u⁻¹ = starRingEnd ℂ u := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu_norm]; simp
    have him := sub_eq_zero.mp (by rwa [← antisymmBracket_sub_left])
    simpa [w, div_eq_mul_inv, hconj_u] using him.symm
  have hre_sq : (z k / u).re ^ 2 = w.re ^ 2 := by
    have h1 := Complex.normSq_apply w; have h2 := Complex.normSq_apply (z k / u)
    rw [Complex.normSq_eq_norm_sq, show ‖w‖ = 1 by simp [w, hzj, hu_norm]] at h1
    rw [Complex.normSq_eq_norm_sq, show ‖z k / u‖ = 1 by simp [hzk, hu_norm], hw_im] at h2
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with hre_pos | hre_neg
  · left; rw [← (Complex.ext hre_pos hw_im : z k / u = w), div_mul_cancel₀ _ hu0]
  · right; rw [← (by apply Complex.ext <;> simp [hre_neg, hw_im] : z k / u = -(starRingEnd ℂ w)),
      div_mul_cancel₀ _ hu0]

/-- Relative-angle form of Theorem 2: `sin(θ_k - θ₀) = sin(θ_j - θ₀)` and
`e^{i(θ_k - θ₀)} ∈ {e^{i(θ_j - θ₀)}, e^{i(π - (θ_j - θ₀))}}`. -/
theorem phaseLocked_same_freq_sin_rel {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {θ : Fin N → ℝ}
    {j k : Fin N} {θ₀ : ℝ} (hlam : lam ≠ 0) (hr : complexOrderParam N θ ≠ 0)
    (hpolar : complexOrderParam N θ =
      (‖complexOrderParam N θ‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (hω : ω j = ω k) (hlock : IsPhaseLockedAt N ω lam θ j k) :
    Real.sin (θ k - θ₀) = Real.sin (θ j - θ₀) ∧
      (Complex.exp (Complex.I * ((θ k - θ₀ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((θ j - θ₀ : ℝ) : ℂ)) ∨
        Complex.exp (Complex.I * ((θ k - θ₀ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((Real.pi - (θ j - θ₀) : ℝ) : ℂ))) := by
  have hbr := (eq_two_of_phaseLocked_same_freq hlam (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    hω ((isComplexPhaseLockedAt_exp_I_iff N ω lam θ j k).mpr hlock)).1
  rw [← complexOrderParam_eq_complexMeanField, hpolar,
    antisymmBracket_smul_real_right, antisymmBracket_sub_left] at hbr
  have hsin : Real.sin (θ k - θ₀) = Real.sin (θ j - θ₀) := by
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hbr).resolve_left (norm_pos_iff.mpr hr).ne')
    rw [antisymmBracket_exp_I, antisymmBracket_exp_I] at h1; exact h1.symm
  refine ⟨hsin, ?_⟩
  have hcos_sq : Real.cos (θ k - θ₀) ^ 2 = Real.cos (θ j - θ₀) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (θ k - θ₀); have h2 := Real.sin_sq_add_cos_sq (θ j - θ₀)
    rw [hsin] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hc | hc <;> [left; right] <;>
    rw [mul_comm Complex.I, mul_comm Complex.I]
  · exact Complex.ext (by simp only [Complex.exp_ofReal_mul_I_re, hc])
      (by simp only [Complex.exp_ofReal_mul_I_im, hsin])
  · exact Complex.ext (by simp only [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, hc])
      (by simp only [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, hsin])

/-- Instantaneous velocity of the complex mean field `ṙ = N⁻¹ ∑_j ż_j`. -/
noncomputable def complexMeanFieldRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : Fin N → ℂ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ j : Fin N, complexKuramotoRHS N ω lam z j
theorem complexMeanFieldRHS_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (z : Fin N → ℂ) :
    complexMeanFieldRHS N ω lam z =
      ((N : ℂ)⁻¹) * ∑ j : Fin N, complexKuramotoRHS N ω lam z j := by rfl

/-- Positive dynamical counterpart of Theorem 2 in the distinct-phase case (`z_j ≠ z_k`): if two
oscillators with equal natural frequency `ω j = ω k` are dynamically phase-locked on a Kuramoto
trajectory (`λ ≠ 0`) with distinct unit-circle positions `e^{i θ_j(t)} ≠ e^{i θ_k(t)}` and smooth
nonzero polar mean field `r(t) = ‖r(t)‖ e^{i ψ(t)}`, then the mean-field phase velocity `ψ'`
locks to the common oscillator velocity `θ̇_j = θ̇_k`. -/
theorem thm2_distinct_phaseLocked_locks_with_meanField {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} {ψ : ℝ → ℝ} {j k : Fin N} {t ψ' : ℝ}
    (hlam : lam ≠ 0) (hω : ω j = ω k) (hsol : IsKuramotoSolution N ω lam θ)
    (hlock : ∀ s, IsPhaseLockedAt N ω lam (θ s) j k)
    (hne : ∀ s, Complex.exp (Complex.I * (θ s j : ℂ)) ≠ Complex.exp (Complex.I * (θ s k : ℂ)))
    (hr : ∀ s, complexOrderParam N (θ s) ≠ 0)
    (hpolar : ∀ s, complexOrderParam N (θ s) =
      (‖complexOrderParam N (θ s)‖ : ℂ) * Complex.exp (Complex.I * (ψ s : ℂ)))
    (hψ : HasDerivAt ψ ψ' t) :
    ψ' = kuramotoRHS N ω lam (θ t) j := by
  have hexp : ∀ s, Complex.exp (Complex.I * ((θ s j + θ s k - 2 * ψ s : ℝ) : ℂ)) = -1 := by
    intro s
    have hrel := (phaseLocked_same_freq_sin_rel hlam (hr s) (hpolar s) hω (hlock s)).2
    rcases hrel with heq | hrefl
    · exfalso; apply hne s
      have hm := congrArg (· * Complex.exp (Complex.I * (ψ s : ℂ))) heq
      simp only [← Complex.exp_add] at hm
      convert hm.symm using 2 <;> push_cast <;> ring
    · have hm := congrArg (· * Complex.exp (Complex.I * ((θ s j - ψ s : ℝ) : ℂ))) hrefl
      simp only [← Complex.exp_add] at hm
      have hlhs : Complex.I * ((θ s k - ψ s : ℝ) : ℂ) + Complex.I * ((θ s j - ψ s : ℝ) : ℂ) =
          Complex.I * ((θ s j + θ s k - 2 * ψ s : ℝ) : ℂ) := by push_cast; ring
      have hrhs : Complex.I * ((Real.pi - (θ s j - ψ s) : ℝ) : ℂ) +
          Complex.I * ((θ s j - ψ s : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [hlhs, hrhs, Complex.exp_pi_mul_I] at hm
      exact hm
  have hsin0 : ∀ s, Real.sin (θ s j + θ s k - 2 * ψ s) = 0 := fun s ↦ by
    have him := congrArg Complex.im (hexp s)
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] at him
    simpa using him
  have hcos1 : Real.cos (θ t j + θ t k - 2 * ψ t) = -1 := by
    have hre := congrArg Complex.re (hexp t)
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] at hre
    simpa using hre
  have harg : HasDerivAt (fun s ↦ θ s j + θ s k - 2 * ψ s)
      (kuramotoRHS N ω lam (θ t) j + kuramotoRHS N ω lam (θ t) k - 2 * ψ') t :=
    ((hsol t j).add (hsol t k)).sub (hψ.const_mul 2)
  have hdsin : HasDerivAt (fun s ↦ Real.sin (θ s j + θ s k - 2 * ψ s))
      (Real.cos (θ t j + θ t k - 2 * ψ t) *
        (kuramotoRHS N ω lam (θ t) j + kuramotoRHS N ω lam (θ t) k - 2 * ψ')) t :=
    (Real.hasDerivAt_sin _).comp t harg
  have hzero : HasDerivAt (fun s ↦ Real.sin (θ s j + θ s k - 2 * ψ s)) 0 t := by
    simpa only [hsin0] using hasDerivAt_const t (0 : ℝ)
  have heq0 := hdsin.unique hzero
  have hjk := (isPhaseLockedAt_iff N ω lam (θ t) j k).mp (hlock t)
  rw [hcos1] at heq0
  linarith

/-- Global dynamical erratum counterexample to Theorem 2 (`z_j = z_k` case): at `N = 3`,
strictly positive `ω = ![1, 1, 3]`, `λ = 2`, the explicit global Kuramoto trajectory
`θ₀(t) = θ₁(t) = (5/3) t - (2/3) arctan(2 t)`, `θ₂(t) = (5/3) t + (4/3) arctan(2 t) - π/2`
satisfies `IsKuramotoSolution` and `IsComplexKuramotoSolution` for all `t ∈ ℝ` with oscillators
`0, 1` globally phase-locked (`θ t 0 = θ t 1`) and `r(t) ≠ 0` everywhere, yet `[z_0(0), r(0)] ≠ 0`
and `(ż_0(0) / z_0(0)).im = 1/3 ≠ 17/15 = (ṙ(0) / r(0)).im`. -/
theorem thm2_phaseLocked_with_meanField_counterexample :
    let ω : Fin 3 → ℝ := ![1, 1, 3]
    let θ : ℝ → Fin 3 → ℝ := fun t ↦
      ![(5 / 3 : ℝ) * t - (2 / 3 : ℝ) * Real.arctan (2 * t),
        (5 / 3 : ℝ) * t - (2 / 3 : ℝ) * Real.arctan (2 * t),
        (5 / 3 : ℝ) * t + (4 / 3 : ℝ) * Real.arctan (2 * t) - Real.pi / 2]
    let z : ℝ → Fin 3 → ℂ := fun t m ↦ Complex.exp (Complex.I * (θ t m : ℂ))
    (∀ m, 0 < ω m) ∧ ω 0 = ω 1 ∧ IsKuramotoSolution 3 ω 2 θ ∧
      IsComplexKuramotoSolution 3 ω 2 z ∧ (∀ t, θ t 0 = θ t 1) ∧
      (∀ t, complexMeanField 3 (z t) ≠ 0) ∧
      antisymmBracket (z 0 0) (complexMeanField 3 (z 0)) ≠ 0 ∧
      (complexKuramotoRHS 3 ω 2 (z 0) 0 / z 0 0).im ≠
        (complexMeanFieldRHS 3 ω 2 (z 0) / complexMeanField 3 (z 0)).im := by
  intro ω θ z
  have hΔ : ∀ t, θ t 2 - θ t 0 = 2 * Real.arctan (2 * t) - Real.pi / 2 := fun t ↦ by
    simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hsinΔ : ∀ t, Real.sin (θ t 2 - θ t 0) = (4 * t ^ 2 - 1) / (1 + 4 * t ^ 2) := fun t ↦ by
    have hpos : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
    rw [hΔ t, Real.sin_sub_pi_div_two, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (2 * t) ^ 2)]
    have h4 : 1 + (2 * t) ^ 2 = 1 + 4 * t ^ 2 := by ring
    rw [h4]
    field_simp [hpos.ne']
    ring
  have hat : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.arctan (2 * s)) (2 / (1 + 4 * t ^ 2)) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.arctan (2 * s))
          (1 / (1 + (2 * t) ^ 2) * 2) t := (Real.hasDerivAt_arctan (2 * t)).comp t hlin
      have h2 : 1 / (1 + (2 * t) ^ 2) * 2 = 2 / (1 + 4 * t ^ 2) := by
        have hpos : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
        have h4 : 1 + (2 * t) ^ 2 = 1 + 4 * t ^ 2 := by ring
        rw [h4]; field_simp [hpos.ne']
      exact h2 ▸ h1
  have hsol : IsKuramotoSolution 3 ω 2 θ := by
    intro t j
    have hpos : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
    have h01 : θ t 0 = θ t 1 := rfl
    have hlin53 : HasDerivAt (fun s : ℝ ↦ (5 / 3 : ℝ) * s) (5 / 3 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (5 / 3 : ℝ)
    fin_cases j
    · change HasDerivAt (fun s ↦ θ s 0) (kuramotoRHS 3 ω 2 (θ t) 0) t
      have hd : HasDerivAt (fun s ↦ θ s 0)
          ((5 / 3 : ℝ) - (2 / 3 : ℝ) * (2 / (1 + 4 * t ^ 2))) t :=
        hlin53.fun_sub ((hat t).const_mul (2 / 3 : ℝ))
      have hrhs : kuramotoRHS 3 ω 2 (θ t) 0 =
          (5 / 3 : ℝ) - (2 / 3 : ℝ) * (2 / (1 + 4 * t ^ 2)) := by
        rw [kuramotoRHS_def, Fin.sum_univ_three]
        simp only [ω, Matrix.cons_val_zero, Nat.cast_ofNat, sub_self, Real.sin_zero, h01,
          zero_add, add_zero]
        rw [← h01, hsinΔ t]
        field_simp [hpos.ne']; ring
      rwa [hrhs]
    · change HasDerivAt (fun s ↦ θ s 1) (kuramotoRHS 3 ω 2 (θ t) 1) t
      have hd : HasDerivAt (fun s ↦ θ s 1)
          ((5 / 3 : ℝ) - (2 / 3 : ℝ) * (2 / (1 + 4 * t ^ 2))) t :=
        hlin53.fun_sub ((hat t).const_mul (2 / 3 : ℝ))
      have hrhs : kuramotoRHS 3 ω 2 (θ t) 1 =
          (5 / 3 : ℝ) - (2 / 3 : ℝ) * (2 / (1 + 4 * t ^ 2)) := by
        rw [kuramotoRHS_def, Fin.sum_univ_three]
        simp only [ω, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_ofNat, sub_self,
          Real.sin_zero, ← h01, zero_add, add_zero]
        rw [hsinΔ t]
        field_simp [hpos.ne']; ring
      rwa [hrhs]
    · change HasDerivAt (fun s ↦ θ s 2) (kuramotoRHS 3 ω 2 (θ t) 2) t
      have hd : HasDerivAt (fun s ↦ θ s 2)
          ((5 / 3 : ℝ) + (4 / 3 : ℝ) * (2 / (1 + 4 * t ^ 2))) t :=
        (hlin53.fun_add ((hat t).const_mul (4 / 3 : ℝ))).sub_const (Real.pi / 2)
      have hrhs : kuramotoRHS 3 ω 2 (θ t) 2 =
          (5 / 3 : ℝ) + (4 / 3 : ℝ) * (2 / (1 + 4 * t ^ 2)) := by
        rw [kuramotoRHS_def, Fin.sum_univ_three]
        simp only [ω, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_ofNat,
          sub_self, Real.sin_zero, ← h01, add_zero]
        have hneg : Real.sin (θ t 0 - θ t 2) = -Real.sin (θ t 2 - θ t 0) := by
          rw [← Real.sin_neg, neg_sub]
        rw [hneg, hsinΔ t]
        field_simp [hpos.ne']; ring
      rwa [hrhs]
  have hr_ne : ∀ t, complexMeanField 3 (z t) ≠ 0 := fun t h0 ↦ by
    rw [complexMeanField_def, Fin.sum_univ_three] at h0
    have hsum : z t 0 + z t 1 + z t 2 = 0 := by
      have h3 : ((3 : ℕ) : ℂ)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h3
    have hz01 : z t 1 = z t 0 := rfl
    rw [hz01] at hsum
    have heq : (2 : ℂ) * z t 0 = -z t 2 := by linear_combination hsum
    have hnorm := congrArg norm heq
    have hu : ∀ m, ‖z t m‖ = 1 := fun m ↦ by simp [z, mul_comm Complex.I]
    simp only [norm_mul, Complex.norm_ofNat, norm_neg, hu] at hnorm
    norm_num at hnorm
  have hz00 : z 0 0 = 1 := by simp [z, θ]
  have hz01 : z 0 1 = 1 := by simp [z, θ]
  have hz02 : z 0 2 = -Complex.I := by
    simp only [z, θ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
      Real.arctan_zero, add_zero, zero_sub]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hr0 : complexMeanField 3 (z 0) = (2 - Complex.I) / 3 := by
    rw [complexMeanField_def, Fin.sum_univ_three, hz00, hz01, hz02]; ring
  have hF0 : kuramotoRHS 3 ω 2 (θ 0) 0 = 1 / 3 := by
    rw [kuramotoRHS_def, Fin.sum_univ_three]
    simp [ω, θ]; norm_num
  have hF1 : kuramotoRHS 3 ω 2 (θ 0) 1 = 1 / 3 := hF0
  have hF2 : kuramotoRHS 3 ω 2 (θ 0) 2 = 13 / 3 := by
    rw [kuramotoRHS_def, Fin.sum_univ_three]
    simp [ω, θ]; norm_num
  refine ⟨fun m ↦ by fin_cases m <;> norm_num [ω], rfl, hsol,
    isComplexKuramotoSolution_exp_I_of_isKuramotoSolution hsol, fun _ ↦ rfl, hr_ne,
    by rw [hz00, hr0, antisymmBracket_eq_im]; simp [map_ofNat], ?_⟩
  have hstep : ∀ m, complexKuramotoRHS 3 ω 2 (z 0) m =
      Complex.I * z 0 m * (kuramotoRHS 3 ω 2 (θ 0) m : ℂ) := complexKuramotoRHS_exp_I 3 ω 2 (θ 0)
  have hm_rhs : complexMeanFieldRHS 3 ω 2 (z 0) = (13 + 2 * Complex.I) / 9 := by
    rw [complexMeanFieldRHS_def, Fin.sum_univ_three, hstep 0, hstep 1, hstep 2,
      hz00, hz01, hz02, hF0, hF1, hF2]
    apply Complex.ext <;> simp <;> norm_num
  have hdiv : complexMeanFieldRHS 3 ω 2 (z 0) / complexMeanField 3 (z 0) =
      (24 + 17 * Complex.I) / 15 := by
    have h2I : (2 - Complex.I : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
    rw [hm_rhs, hr0]; field_simp [h2I]; apply Complex.ext <;> simp <;> norm_num
  rw [hstep 0, hF0, hz00, div_one, hdiv]; simp; norm_num

/-- Three-oscillator bracket relation for phase-locked oscillators with distinct frequencies. -/
theorem three_phaseLocked_div_bracket_eq_zero {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {z : Fin N → ℂ} {j k l : Fin N} (hlam : lam ≠ 0) (hzj : z j ≠ 0) (hzk : z k ≠ 0)
    (hzl : z l ≠ 0) (hωjk : ω j ≠ ω k) (hωkl : ω k ≠ ω l)
    (hjk : IsComplexPhaseLockedAt N ω lam z j k) (hkl : IsComplexPhaseLockedAt N ω lam z k l) :
    antisymmBracket ((z j - z k) / ((ω j - ω k : ℝ) : ℂ) -
      (z k - z l) / ((ω k - ω l : ℝ) : ℂ)) (complexMeanField N z) = 0 := by
  rw [antisymmBracket_sub_left, antisymmBracket_div_freq_of_phaseLocked hlam hzj hzk hωjk hjk,
    antisymmBracket_div_freq_of_phaseLocked hlam hzk hzl hωkl hkl, sub_self]

/-- Three-oscillator linear relation: `[(ω_k-ω_l) z_j + (ω_l-ω_j) z_k + (ω_j-ω_k) z_l, r] = 0`. -/
theorem three_phaseLocked_linear_combo {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {z : Fin N → ℂ}
    {j k l : Fin N} (hlam : lam ≠ 0) (hzj : z j ≠ 0) (hzk : z k ≠ 0) (hzl : z l ≠ 0)
    (hjk : IsComplexPhaseLockedAt N ω lam z j k) (hkl : IsComplexPhaseLockedAt N ω lam z k l) :
    let w := ((ω k - ω l : ℝ) : ℂ) * z j + ((ω l - ω j : ℝ) : ℂ) * z k +
      ((ω j - ω k : ℝ) : ℂ) * z l
    antisymmBracket w (complexMeanField N z) = 0 ∧
      (complexMeanField N z ≠ 0 → ∃ c : ℝ, w / complexMeanField N z = (c : ℂ)) := by
  intro w
  have hbr : antisymmBracket w (complexMeanField N z) = 0 := by
    rw [show w = ((ω k - ω l : ℝ) : ℂ) * (z j - z k) - ((ω j - ω k : ℝ) : ℂ) * (z k - z l) by
        dsimp only [w]; push_cast; ring,
      antisymmBracket_sub_left, antisymmBracket_smul_real_left, antisymmBracket_smul_real_left,
      antisymmBracket_sub_meanField_of_phaseLocked hlam hzj hzk hjk,
      antisymmBracket_sub_meanField_of_phaseLocked hlam hzk hzl hkl]; ring
  exact ⟨hbr, fun hr ↦ let ⟨c, hc⟩ := (antisymmBracket_eq_zero_iff_exists_real_mul hr).mp hbr
    ⟨c, by rw [hc, mul_div_cancel_right₀ _ hr]⟩⟩

/-- Three-oscillator relative-phase identity (`eq_three`). -/
theorem three_phaseLocked_eq_three {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {θ : Fin N → ℝ}
    {j k l : Fin N} {θ₀ : ℝ} (hlam : lam ≠ 0) (hr : complexOrderParam N θ ≠ 0)
    (hpolar : complexOrderParam N θ =
      (‖complexOrderParam N θ‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (hjk : IsPhaseLockedAt N ω lam θ j k) (hkl : IsPhaseLockedAt N ω lam θ k l) :
    (ω k - ω l) * Real.sin (θ j - θ₀) + (ω l - ω j) * Real.sin (θ k - θ₀) +
      (ω j - ω k) * Real.sin (θ l - θ₀) = 0 := by
  have hlin := (three_phaseLocked_linear_combo hlam (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    ((isComplexPhaseLockedAt_exp_I_iff N ω lam θ j k).mpr hjk)
    ((isComplexPhaseLockedAt_exp_I_iff N ω lam θ k l).mpr hkl)).1
  rw [← complexOrderParam_eq_complexMeanField, hpolar, antisymmBracket_smul_real_right] at hlin
  have h0 := (mul_eq_zero.mp hlin).resolve_left (norm_pos_iff.mpr hr).ne'
  simp only [antisymmBracket_add_left, antisymmBracket_smul_real_left] at h0
  rwa [antisymmBracket_exp_I, antisymmBracket_exp_I, antisymmBracket_exp_I] at h0

/-- The affine solution family `sin φ_m = α (ω_m - β)` (`sol_3`) satisfies `eq_three`. -/
theorem sol_3_satisfies_eq_three {N : ℕ} (ω φ : Fin N → ℝ) (α β : ℝ)
    (hsol : ∀ m, Real.sin (φ m) = α * (ω m - β)) (j k l : Fin N) :
    (ω k - ω l) * Real.sin (φ j) + (ω l - ω j) * Real.sin (φ k) +
      (ω j - ω k) * Real.sin (φ l) = 0 := by rw [hsol j, hsol k, hsol l]; ring

/-- Any oscillator at velocity `Ω_lock` satisfies `sin(θ_m - θ₀) = (λ ‖r‖)⁻¹ (ω_m - Ω_lock)`. -/
theorem sin_rel_eq_affine_of_velocity {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {θ : Fin N → ℝ}
    {θ₀ Ω_lock : ℝ} (hlam : lam ≠ 0) (hr : complexOrderParam N θ ≠ 0)
    (hpolar : complexOrderParam N θ =
      (‖complexOrderParam N θ‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (m : Fin N) (hvel : kuramotoRHS N ω lam θ m = Ω_lock) :
    Real.sin (θ m - θ₀) = (lam * ‖complexOrderParam N θ‖)⁻¹ * (ω m - Ω_lock) := by
  let z : Fin N → ℂ := fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))
  have hreal : kuramotoRHS N ω lam θ m =
      ω m + lam * antisymmBracket (complexMeanField N z) (z m) :=
    Complex.ofReal_injective (by
      simpa using mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
        ((complexKuramotoRHS_exp_I N ω lam θ m).symm.trans
          (complexKuramotoRHS_eq_eq11 N ω lam z m)))
  have hbr : antisymmBracket (complexMeanField N z) (z m) =
      -‖complexOrderParam N θ‖ * Real.sin (θ m - θ₀) := by
    rw [← complexOrderParam_eq_complexMeanField]; nth_rw 1 [hpolar]
    rw [antisymmBracket_smul_real_left, antisymmBracket_exp_I,
      show θ₀ - θ m = -(θ m - θ₀) by ring, Real.sin_neg]; ring
  rw [hvel, hbr] at hreal
  rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hlam (norm_pos_iff.mpr hr).ne')]; linarith

end PhaseLocking

section IdenticalOscillators

/-- Static core of Theorem 3: mutually phase-locked identical-frequency oscillators satisfy
`[r, z_j] = 0` for every `j`. -/
theorem antisymmBracket_meanField_eq_zero_of_all_phaseLocked {N : ℕ} {Ω lam : ℝ} {z : Fin N → ℂ}
    (hlam : lam ≠ 0) (hunit : ∀ j, ‖z j‖ = 1)
    (hlock : ∀ j k, IsComplexPhaseLockedAt N (fun _ ↦ Ω) lam z j k) (j : Fin N) :
    antisymmBracket (complexMeanField N z) (z j) = 0 := by
  by_cases hN : N = 0
  · exact Fin.elim0 (hN ▸ j)
  · have hz_ne : ∀ k, z k ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (by rw [hunit k]; exact one_ne_zero)
    have hconst : ∀ k, antisymmBracket (z k) (complexMeanField N z) =
        antisymmBracket (z j) (complexMeanField N z) := fun k ↦ by
      have h := antisymmBracket_sub_meanField_of_phaseLocked hlam (hz_ne k) (hz_ne j) (hlock k j)
      rw [sub_self, zero_div, antisymmBracket_sub_left] at h; linarith
    have hsum : ∑ k : Fin N, antisymmBracket (z k) (complexMeanField N z) = 0 := by
      have hmean : ∑ k : Fin N, z k = ((N : ℝ) : ℂ) * complexMeanField N z := by
        rw [complexMeanField_def]
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN; push_cast; field_simp [hNc]
      rw [← antisymmBracket_sum_left, hmean, antisymmBracket_smul_real_left,
        antisymmBracket_self, mul_zero]
    simp_rw [hconst] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [antisymmBracket_skew, (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hN),
      neg_zero]

/-- If `[r, w] = 0`, `‖w‖ = 1`, and `r ≠ 0`, then `w = ± r / ‖r‖`. -/
theorem unit_eq_pm_dir_of_antisymmBracket_eq_zero {r w : ℂ} (hr : r ≠ 0) (hw : ‖w‖ = 1)
    (hbr : antisymmBracket r w = 0) : w = r / (‖r‖ : ℂ) ∨ w = -(r / (‖r‖ : ℂ)) := by
  rcases (antisymmBracket_eq_zero_iff_exists_real_mul hr).mp
      (by rw [antisymmBracket_skew, hbr, neg_zero]) with ⟨c, hc⟩
  have hnorm : |c| * ‖r‖ = 1 := by
    simpa [hw, norm_mul, Complex.norm_real] using (congrArg norm hc).symm
  rcases eq_or_eq_neg_of_abs_eq (eq_inv_of_mul_eq_one_left hnorm) with rfl | rfl
  · left; rw [hc, div_eq_inv_mul]; push_cast; rfl
  · right; rw [hc, div_eq_inv_mul]; push_cast; ring

/-- Cardinality formula for `‖r‖` in Theorem 3: `‖r‖ = N⁻¹ |#{z_j = u} - #{z_j = -u}|`. -/
theorem norm_meanField_eq_card_diff {N : ℕ} {z : Fin N → ℂ} (hr : complexMeanField N z ≠ 0)
    (hpm : ∀ j, z j = complexMeanField N z / (‖complexMeanField N z‖ : ℂ) ∨
      z j = -(complexMeanField N z / (‖complexMeanField N z‖ : ℂ))) :
    let u := complexMeanField N z / (‖complexMeanField N z‖ : ℂ)
    ‖complexMeanField N z‖ =
      (N : ℝ)⁻¹ * |((Finset.univ.filter (fun j : Fin N ↦ z j = u)).card : ℝ) -
        ((Finset.univ.filter (fun j : Fin N ↦ z j = -u)).card : ℝ)| := by
  classical
  intro u
  have hu_norm : ‖u‖ = 1 := by simp [u, (norm_pos_iff.mpr hr).ne']
  have hu_ne_neg : u ≠ -u := fun h ↦ by
    have hu0 : u = 0 := (mul_eq_zero.mp
      (show (2 : ℂ) * u = 0 by linear_combination h)).resolve_left two_ne_zero
    rw [hu0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hcomp : Finset.univ.filter (fun j : Fin N ↦ ¬z j = u) =
      Finset.univ.filter (fun j : Fin N ↦ z j = -u) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ (hpm j).resolve_left hne, fun hneg hpos ↦ hu_ne_neg (hpos.symm.trans hneg)⟩
  have hsum : ∑ j : Fin N, z j =
      ((((Finset.univ.filter (fun j : Fin N ↦ z j = u)).card : ℝ) -
        ((Finset.univ.filter (fun j : Fin N ↦ z j = -u)).card : ℝ)) : ℂ) * u := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ z j = u), hcomp,
      Finset.sum_congr rfl (fun _ hj ↦ (Finset.mem_filter.mp hj).2),
      Finset.sum_congr rfl (fun _ hj ↦ (Finset.mem_filter.mp hj).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  rw [complexMeanField_def, hsum, ← mul_assoc, norm_mul, norm_mul, norm_inv,
    Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hu_norm,
    mul_one]

private theorem eq_exp_I_mul_initial_of_hasDerivAt {Ω : ℝ} {f : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (Complex.I * (Ω : ℂ) * f t) t) (t : ℝ) :
    f t = Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * f 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(Complex.I * ((Ω * s : ℝ) : ℂ))) * f s
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ((Ω * u : ℝ) : ℂ)) (Ω : ℂ) s := by
      simpa using ((hasDerivAt_id s).const_mul Ω).ofReal_comp
    convert ((h1.const_mul Complex.I).fun_neg).cexp.mul (hf s) using 1; ring
  have hconst : g t = f 0 := by
    simpa [g] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0
  calc f t = Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * g t := by
        simp only [g, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * f 0 := by rw [hconst]

/-- Theorem 3 (`Same_fq`): phase-locked identical oscillators (`ω_j = Ω`, `λ ≠ 0`) satisfy
`ṙ = i Ω r`, `d/dt |r| = 0`, and for `r(0) ≠ 0`, `r(t) = |r(0)| e^{i(Ω t + θ₀)}` and
`z_j(t) ∈ {± e^{i(Ω t + θ₀)}}`. -/
theorem thm3_identical_freq_phaseLocked {N : ℕ} {Ω lam : ℝ} {z : ℝ → Fin N → ℂ}
    (hlam : lam ≠ 0) (hz : IsComplexKuramotoSolution N (fun _ ↦ Ω) lam z)
    (hunit : ∀ t j, ‖z t j‖ = 1)
    (hlock : ∀ t j k, IsComplexPhaseLockedAt N (fun _ ↦ Ω) lam (z t) j k) :
    (∀ t, HasDerivAt (fun s ↦ complexMeanField N (z s))
        (Complex.I * (Ω : ℂ) * complexMeanField N (z t)) t) ∧
      (∀ t, complexMeanField N (z t) =
        Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * complexMeanField N (z 0)) ∧
      (∀ t, ‖complexMeanField N (z t)‖ = ‖complexMeanField N (z 0)‖) ∧
      (∀ t, HasDerivAt (fun s ↦ ‖complexMeanField N (z s)‖) 0 t) ∧
      (complexMeanField N (z 0) ≠ 0 → ∃ θ₀ : ℝ, ∀ t,
        complexMeanField N (z t) = (‖complexMeanField N (z 0)‖ : ℂ) *
          Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) ∧
        ∀ j, z t j = Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) ∨
          z t j = -Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ))) := by
  have hbr0 : ∀ t j, antisymmBracket (complexMeanField N (z t)) (z t j) = 0 :=
    fun t j ↦ antisymmBracket_meanField_eq_zero_of_all_phaseLocked hlam (hunit t) (hlock t) j
  have hz_ode : ∀ t j, HasDerivAt (fun s ↦ z s j) (Complex.I * (Ω : ℂ) * z t j) t := fun t j ↦ by
    have h := hz t j; rw [complexKuramotoRHS_eq_eq11, hbr0 t j] at h
    convert h using 1; simp [mul_comm, mul_left_comm]
  have hr_ode : ∀ t, HasDerivAt (fun s ↦ complexMeanField N (z s))
      (Complex.I * (Ω : ℂ) * complexMeanField N (z t)) t := fun t ↦ by
    convert (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hz_ode t j).const_mul ((N : ℂ)⁻¹)
      using 1
    · funext s; rfl
    · rw [complexMeanField_def, ← Finset.mul_sum]; ring
  have hr_eq := eq_exp_I_mul_initial_of_hasDerivAt hr_ode
  have hnorm_eq : ∀ t, ‖complexMeanField N (z t)‖ = ‖complexMeanField N (z 0)‖ := fun t ↦ by
    rw [hr_eq t, norm_mul, show Complex.I * ((Ω * t : ℝ) : ℂ) = ((Ω * t : ℝ) : ℂ) * Complex.I
      by ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨hr_ode, hr_eq, hnorm_eq, fun t ↦ by
      rw [show (fun s ↦ ‖complexMeanField N (z s)‖) = fun _ ↦ ‖complexMeanField N (z 0)‖ from
        funext hnorm_eq]; exact hasDerivAt_const t _,
    fun hr0 ↦ ⟨Complex.arg (complexMeanField N (z 0)), fun t ↦ ?_⟩⟩
  let θ₀ := Complex.arg (complexMeanField N (z 0))
  have hr0_polar : complexMeanField N (z 0) =
      (‖complexMeanField N (z 0)‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hexp_add :
      Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) =
        Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨by rw [hr_eq t]; nth_rw 1 [hr0_polar]; rw [← hexp_add]; ring, fun j ↦ ?_⟩
  have hzt := eq_exp_I_mul_initial_of_hasDerivAt (fun s ↦ hz_ode s j) t
  have hpm0 := unit_eq_pm_dir_of_antisymmBracket_eq_zero hr0 (hunit 0 j) (hbr0 0 j)
  have hu0 : complexMeanField N (z 0) / (‖complexMeanField N (z 0)‖ : ℂ) =
      Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    nth_rw 1 [hr0_polar]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr0))]
  rw [hu0] at hpm0
  exact hpm0.elim (fun h ↦ Or.inl (by rw [hzt, h, hexp_add]))
    (fun h ↦ Or.inr (by rw [hzt, h, mul_neg, hexp_add]))

/-- Necessity of `λ ≠ 0` in Theorem 3: at `λ = 0`, constant states are phase-locked with
`r ≠ 0` and `z_j ∉ {± r / ‖r‖}`. -/
theorem thm3_zero_coupling_counterexample :
    let z : ℝ → Fin 3 → ℂ := fun _ ↦ ![1, Complex.I, 1]
    IsComplexKuramotoSolution 3 (fun _ ↦ 0) 0 z ∧ (∀ t j, ‖z t j‖ = 1) ∧
      (∀ t j k, IsComplexPhaseLockedAt 3 (fun _ ↦ 0) 0 (z t) j k) ∧ complexMeanField 3 (z 0) ≠ 0 ∧
      z 0 1 ≠ complexMeanField 3 (z 0) / (‖complexMeanField 3 (z 0)‖ : ℂ) ∧
      z 0 1 ≠ -(complexMeanField 3 (z 0) / (‖complexMeanField 3 (z 0)‖ : ℂ)) := by
  intro z
  have hrhs0 : ∀ t j, complexKuramotoRHS 3 (fun _ ↦ 0) 0 (z t) j = 0 := fun _ _ ↦ by
    simp [complexKuramotoRHS_def]
  have hr : complexMeanField 3 (z 0) = (2 + Complex.I) / 3 := by
    rw [complexMeanField_def, Fin.sum_univ_three]; simp [z]; ring
  have hr_ne : complexMeanField 3 (z 0) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hr] at this; simp at this
  have hnot : ∀ s : ℝ, s ≠ 0 → z 0 1 ≠ (s : ℂ) * complexMeanField 3 (z 0) := fun s hs heq ↦ by
    have hre := congrArg Complex.re heq; rw [hr] at hre; exact hs (by simpa [z] using hre)
  have hrpos : 0 < ‖complexMeanField 3 (z 0)‖ := norm_pos_iff.mpr hr_ne
  refine ⟨fun t j ↦ by rw [hrhs0 t j]; exact hasDerivAt_const t (z 0 j),
    fun _ j ↦ by fin_cases j <;> simp [z],
    fun _ _ _ ↦ by simp [isComplexPhaseLockedAt_iff, hrhs0], hr_ne,
    by simpa [div_eq_inv_mul] using hnot (‖complexMeanField 3 (z 0)‖⁻¹) (inv_ne_zero hrpos.ne'),
    by simpa [div_eq_inv_mul] using
      hnot (-‖complexMeanField 3 (z 0)‖⁻¹) (neg_ne_zero.mpr (inv_ne_zero hrpos.ne'))⟩

/-- Definition 1 (unsynchronized): `|r(t)| = 0` for all `t`. -/
def IsUnsynchronized (r : ℝ → ℂ) : Prop := ∀ t : ℝ, ‖r t‖ = 0
@[simp] theorem isUnsynchronized_iff (r : ℝ → ℂ) : IsUnsynchronized r ↔ ∀ t : ℝ, ‖r t‖ = 0 := by rfl

/-- Definition 1 (partially synchronized): `|r(t)| = c` for a constant `c ∈ (0, 1)`. -/
def IsPartiallySynchronized (r : ℝ → ℂ) : Prop :=
  ∃ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ t : ℝ, ‖r t‖ = c
@[simp] theorem isPartiallySynchronized_iff (r : ℝ → ℂ) :
    IsPartiallySynchronized r ↔ ∃ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ t : ℝ, ‖r t‖ = c := by rfl

/-- Definition 1 (fully synchronized): `|r(t)| = 1` for all `t`. -/
def IsFullySynchronized (r : ℝ → ℂ) : Prop := ∀ t : ℝ, ‖r t‖ = 1
@[simp] theorem isFullySynchronized_iff (r : ℝ → ℂ) :
    IsFullySynchronized r ↔ ∀ t : ℝ, ‖r t‖ = 1 := by rfl

/-- Definition 1 (synchronized): either partially or fully synchronized. -/
def IsSynchronized (r : ℝ → ℂ) : Prop := IsPartiallySynchronized r ∨ IsFullySynchronized r

/-- Synchronization is equivalent to constant order parameter `|r(t)| = c ∈ (0, 1]`. -/
theorem isSynchronized_iff (r : ℝ → ℂ) :
    IsSynchronized r ↔ ∃ c : ℝ, c ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ t : ℝ, ‖r t‖ = c := by
  refine ⟨fun h ↦ h.elim (fun ⟨c, ⟨h0, h1⟩, hc⟩ ↦ ⟨c, ⟨h0, h1.le⟩, hc⟩)
    (fun hf ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, hf⟩), fun ⟨c, ⟨h0, h1⟩, hc⟩ ↦
    (lt_or_eq_of_le h1).elim (fun hlt ↦ Or.inl ⟨c, ⟨h0, hlt⟩, hc⟩)
      (fun heq ↦ Or.inr fun t ↦ (hc t).trans heq)⟩

theorem isSynchronized_orderParam_iff {N : ℕ} (θ : ℝ → Fin N → ℝ) :
    IsSynchronized (fun t ↦ complexOrderParam N (θ t)) ↔
      ∃ c : ℝ, c ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ t : ℝ, Dynamics.kuramotoOrderParam N (θ t) = c := by
  simp_rw [isSynchronized_iff, norm_complexOrderParam_eq_kuramotoOrderParam]

/-- Mean-field ODE for identical frequencies: `ṙ = i Ω r + (i λ / N) ∑_j z_j [r, z_j]`. -/
theorem hasDerivAt_complexMeanField_const_freq {N : ℕ} {Ω lam : ℝ} {z : ℝ → Fin N → ℂ}
    (hz : IsComplexKuramotoSolution N (fun _ ↦ Ω) lam z) (t : ℝ) :
    HasDerivAt (fun s ↦ complexMeanField N (z s))
      (Complex.I * (Ω : ℂ) * complexMeanField N (z t) + (Complex.I * (lam : ℂ) / (N : ℂ)) *
        ∑ j : Fin N, z t j * (antisymmBracket (complexMeanField N (z t)) (z t j) : ℂ)) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin N, z s j)
      (∑ j : Fin N, Complex.I * z t j *
        ((Ω : ℂ) + (lam : ℂ) * (antisymmBracket (complexMeanField N (z t)) (z t j) : ℂ))) t :=
    HasDerivAt.fun_sum fun j _ ↦ by simpa [complexKuramotoRHS_eq_eq11] using hz t j
  convert hsum.const_mul ((N : ℂ)⁻¹) using 1
  · funext s; rfl
  · simp_rw [complexMeanField_def, mul_add, Finset.sum_add_distrib]
    rw [mul_add]; simp_rw [Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Theorem 4: a synchronized Kuramoto system of identical natural frequencies `ω_j = Ω` with
positive coupling `λ > 0` on the unit circle is completely phase-locked and satisfies Theorem 3. -/
theorem thm4_identical_freq_synchronized {N : ℕ} {Ω lam : ℝ} {z : ℝ → Fin N → ℂ}
    (hlam : 0 < lam) (hz : IsComplexKuramotoSolution N (fun _ ↦ Ω) lam z)
    (hunit : ∀ t j, ‖z t j‖ = 1) (hsync : IsSynchronized (fun t ↦ complexMeanField N (z t))) :
    (∀ t j, antisymmBracket (complexMeanField N (z t)) (z t j) = 0) ∧
      (∀ t j k, IsComplexPhaseLockedAt N (fun _ ↦ Ω) lam (z t) j k) ∧
      (∀ t, HasDerivAt (fun s ↦ complexMeanField N (z s))
        (Complex.I * (Ω : ℂ) * complexMeanField N (z t)) t) ∧
      (∃ θ₀ : ℝ, ∀ t, complexMeanField N (z t) = (‖complexMeanField N (z 0)‖ : ℂ) *
          Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) ∧
        ∀ j, z t j = Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) ∨
          z t j = -Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ))) := by
  rcases (isSynchronized_iff _).mp hsync with ⟨c, ⟨hc0, _⟩, hc⟩
  have hr_ne : ∀ t, complexMeanField N (z t) ≠ 0 := fun t h0 ↦ by
    have := hc t; rw [h0, norm_zero] at this; linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by
    by_contra h0; cases Nat.eq_zero_of_not_pos h0; exact hr_ne 0 (by simp [complexMeanField_def]))
  have hbr0 : ∀ t j, antisymmBracket (complexMeanField N (z t)) (z t j) = 0 := fun t ↦ by
    let r : ℝ → ℂ := fun s ↦ complexMeanField N (z s)
    let r' : ℂ := Complex.I * (Ω : ℂ) * r t + (Complex.I * (lam : ℂ) / (N : ℂ)) *
      ∑ j : Fin N, z t j * (antisymmBracket (r t) (z t j) : ℂ)
    have hr_deriv : HasDerivAt r r' t := hasDerivAt_complexMeanField_const_freq hz t
    have hns_deriv : HasDerivAt (fun s ↦ ‖r s‖ ^ 2)
        (2 * (r t).re * r'.re + 2 * (r t).im * r'.im) t := by
      convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hr_deriv).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hr_deriv).pow 2) using 1
      · funext s; simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, Complex.reCLM_apply,
          Complex.imCLM_apply]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      · simp
    have hdot0 : (r' * starRingEnd ℂ (r t)).re = 0 := by
      have huniq := hns_deriv.unique (by
        rw [show (fun s ↦ ‖r s‖ ^ 2) = fun _ ↦ c ^ 2 from funext fun s ↦ by rw [hc s]]
        exact hasDerivAt_const t _)
      have heq : (r' * starRingEnd ℂ (r t)).re = (r t).re * r'.re + (r t).im * r'.im := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      linarith
    have hdot_calc : (r' * starRingEnd ℂ (r t)).re =
        (lam / (N : ℝ)) * ∑ j : Fin N, antisymmBracket (r t) (z t j) ^ 2 := by
      dsimp only [r']; rw [add_mul, Complex.add_re]
      have hfirst : (Complex.I * (Ω : ℂ) * r t * starRingEnd ℂ (r t)).re = 0 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      rw [hfirst, zero_add, show (Complex.I * (lam : ℂ) / (N : ℂ)) =
          ((lam / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Complex.I * (z t j * (antisymmBracket (r t) (z t j) : ℂ) * starRingEnd ℂ (r t)) =
          (antisymmBracket (r t) (z t j) : ℂ) * (Complex.I * (z t j * starRingEnd ℂ (r t))) by ring,
        Complex.re_ofReal_mul, Complex.I_mul_re, ← antisymmBracket_eq_im,
        ← antisymmBracket_skew, sq]
    rw [hdot_calc] at hdot0
    have hsum0 := (mul_eq_zero.mp hdot0).resolve_left (div_pos hlam hNreal).ne'
    exact fun j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hsum0 j (Finset.mem_univ j))
  have hz_ne : ∀ t j, z t j ≠ 0 := fun t j ↦
    norm_ne_zero_iff.mp (by rw [hunit t j]; exact one_ne_zero)
  have hlock : ∀ t j k, IsComplexPhaseLockedAt N (fun _ ↦ Ω) lam (z t) j k := fun t j k ↦ by
    rw [isComplexPhaseLockedAt_iff, complexKuramotoRHS_eq_eq11, complexKuramotoRHS_eq_eq11,
      hbr0 t j, hbr0 t k, mul_right_comm, mul_div_cancel_right₀ _ (hz_ne t j),
      mul_right_comm, mul_div_cancel_right₀ _ (hz_ne t k)]
  have h3 := thm3_identical_freq_phaseLocked hlam.ne' hz hunit hlock
  exact ⟨hbr0, hlock, h3.1, h3.2.2.2.2 (hr_ne 0)⟩

/-- Angular version of Theorem 4: a synchronized identical-frequency angular solution with `λ > 0`
has `θ̇_j(t) = Ω`, is completely phase-locked, and satisfies `sin(θ_j(t) - (Ω t + θ₀)) = 0`. -/
theorem thm4_identical_freq_synchronized_angular {N : ℕ} {Ω lam : ℝ} {θ : ℝ → Fin N → ℝ}
    (hlam : 0 < lam) (hθ : IsKuramotoSolution N (fun _ ↦ Ω) lam θ)
    (hsync : IsSynchronized (fun t ↦ complexOrderParam N (θ t))) :
    (∀ t j, HasDerivAt (fun s ↦ θ s j) Ω t) ∧
      (∀ t j k, IsPhaseLockedAt N (fun _ ↦ Ω) lam (θ t) j k) ∧
      (∃ θ₀ : ℝ, (∀ t, complexOrderParam N (θ t) = (Dynamics.kuramotoOrderParam N (θ 0) : ℂ) *
            Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ))) ∧
        (∀ t j, Real.sin (θ t j - (Ω * t + θ₀)) = 0)) := by
  let z : ℝ → Fin N → ℂ := fun t j ↦ Complex.exp (Complex.I * (θ t j : ℂ))
  have h4 := thm4_identical_freq_synchronized hlam
    (isComplexKuramotoSolution_exp_I_of_isKuramotoSolution hθ)
    (fun t j ↦ by simp [mul_comm Complex.I]) hsync
  have hvel : ∀ t j, kuramotoRHS N (fun _ ↦ Ω) lam (θ t) j = Ω := fun t j ↦ by
    have h1 := complexKuramotoRHS_exp_I N (fun _ ↦ Ω) lam (θ t) j
    have h2 := complexKuramotoRHS_eq_eq11 N (fun _ ↦ Ω) lam (z t) j
    rw [h4.1 t j] at h2; simpa [z] using h1.symm.trans h2
  refine ⟨fun t j ↦ by rw [← hvel t j]; exact hθ t j,
    fun t j k ↦ (isComplexPhaseLockedAt_exp_I_iff N (fun _ ↦ Ω) lam (θ t) j k).mp (h4.2.1 t j k),
    ?_⟩
  rcases h4.2.2.2 with ⟨θ₀, hθ₀⟩
  refine ⟨θ₀, fun t ↦ by
      rw [complexOrderParam_eq_complexMeanField, ← norm_complexOrderParam_eq_kuramotoOrderParam,
        complexOrderParam_eq_complexMeanField]; exact (hθ₀ t).1,
    fun t j ↦ ?_⟩
  rw [← antisymmBracket_exp_I]
  rcases (hθ₀ t).2 j with hpos | hneg
  · rw [show Complex.exp (Complex.I * (θ t j : ℂ)) = _ from hpos, antisymmBracket_self]
  · rw [show Complex.exp (Complex.I * (θ t j : ℂ)) = _ from hneg,
      show -Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) =
        ((-1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ₀ : ℝ) : ℂ)) by simp,
      antisymmBracket_smul_real_left, antisymmBracket_self, mul_zero]

end IdenticalOscillators

end Papers.arxiv_2601_00113
