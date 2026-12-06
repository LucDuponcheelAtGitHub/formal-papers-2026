module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Left-Bent Hankel Mellin–Barnes Contour Infrastructure for Meijer-$G$ Densities

Unconditional left-bent Hankel contour infrastructure $z(\tau) = 1 - |\tau| + i\tau$ for the
Meijer-$G$ density $\rho_{\mathbf{a},\mathbf{b}}(s) = G^{q,0}_{q,q}(s \mid \mathbf{b}; \mathbf{a})$
on $(0, 1)$ from Subsection 3.2 of `arXiv:2607.02511`
in Lean under standard Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2607_02511`:

* `meijerGMellinKernel`, `bentMellinInv`, `meijerGDensity`:
  Gamma-ratio Mellin kernel, convergent left-bent Mellin–Barnes inverse integral, and
  Meijer-$G$ density on $(0, 1)$.
* `meijerGMellinKernel_continuous_bent`, `meijerGMellinKernel_bent_poly_bound`,
  `integrableOn_bentMellinInv_Iic`, `integrableOn_bentMellinInv_Ici`, `hasDerivAt_bentMellinInv`,
  `bentMellinInv_add_id_mul`, `HasDerivAt.bentMellinInv_mul_shift`,
  `bentMellinInv_shift_step`, `bentMellinInv_shift_const`:
  polynomial contour growth bounds, unconditional $L^1$ convergence for all $a_i, b_i > 0$,
  differentiability in $s \in (0, 1)$, and shift-step identities on the bent contour.
* `bentMellinInv_eq_bromwichHalfPlaneReal_of_decay`:
  general Cauchy contour equivalence between `bentMellinInv F` and `bromwichHalfPlaneReal 1 F` for
  any slit-plane analytic kernel with $O(\|z\|^{-2})$ sectorial decay and `HasHalfPlaneDecay`.
* `meijerGDensity_continuousOn_Ioo`, `measurable_meijerGDensity`:
  continuity on $(0, 1)$ and Borel measurability for all $a_i, b_i > 0$.

## Source correspondence

* Subsection 3.2, Corollary:
  `meijerGMellinKernel`, `bentMellinInv`, `meijerGDensity`,
  `bentMellinInv_eq_bromwichHalfPlaneReal_of_decay`, `bentMellinInv_shift_step`.

## Formalization Notes

None in this module (see `Papers/arxiv_2607_02511/MeijerGStieltjes.lean` and
`README.md#formalization-notes`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

private theorem finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Slit-Plane and Bent-Contour Sectorial Geometry Helpers -/

section ContourGeometryHelpers

/-- Shifting a point in `Complex.slitPlane` by a positive real number stays in
`Complex.slitPlane`. -/
theorem slitPlane_add_of_pos {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (c : ℂ) + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · exact Or.inl (by simpa using add_pos hc hre)
  · exact Or.inr (by simpa using him)

/-- Sectorial argument bound $|z.\mathrm{arg}| \le 3\pi/4$ when $z.\mathrm{re} < 0$ and
$|z.\mathrm{re}| \le |z.\mathrm{im}|$. -/
theorem abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im {z : ℂ} (hre : z.re < 0)
    (hle : |z.re| ≤ |z.im|) : |z.arg| ≤ 3 * Real.pi / 4 := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
  have hnsq : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
    rw [sq_abs, sq_abs]
    simpa [sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq z).symm
  have h2 : |z.re| * 2 ≤ Real.sqrt 2 * ‖z‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [abs_nonneg z.re, abs_nonneg z.im]
  have hcos : Real.cos (3 * Real.pi / 4) ≤ Real.cos |z.arg| := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four, Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.mp hnorm_pos.ne'),
      show z.re = -|z.re| by linarith [abs_of_neg hre], neg_div, neg_le_neg_iff,
      div_le_div_iff₀ hnorm_pos two_pos]; exact h2
  by_contra hgt; push Not at hgt
  linarith [Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hgt]

/-- Sectorial argument bound $|\mathrm{arg}(x + i y)| \le \pi - \pi / 4$ whenever
$1 - |y| \le x$. -/
theorem abs_arg_le_three_pi_div_four_of_one_sub_abs_le {x y : ℝ}
    (hlo : 1 - |y| ≤ x) : |((x : ℂ) + (y : ℂ) * Complex.I).arg| ≤ Real.pi - Real.pi / 4 := by
  rw [show Real.pi - Real.pi / 4 = 3 * Real.pi / 4 by ring]
  rcases le_or_gt 0 x with hx | hx
  · exact ((Complex.abs_arg_le_pi_div_two_iff (z := (x : ℂ) + (y : ℂ) * Complex.I)).mpr
      (by simpa using hx)).trans (by linarith [Real.pi_pos])
  · exact abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im (by simpa using hx)
      (by have him : |y| = |((x : ℂ) + (y : ℂ) * Complex.I).im| := by simp
          have hre : |((x : ℂ) + (y : ℂ) * Complex.I).re| = -x := by simpa using abs_of_neg hx
          rw [hre, ← him]; linarith [hlo])

/-- Nonvanishing of `(c : ℂ) + z(τ)` along the bent contour for $c > 0$. -/
theorem add_bentContour_ne_zero {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    (c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
  intro h0; by_cases hτ : τ = 0
  · have hre := congrArg Complex.re h0; simp [hτ] at hre; linarith
  · have him := congrArg Complex.im h0; simp [hτ] at him

/-- Nonvanishing of `Complex.Gamma ((c : ℂ) + z(τ))` along the bent contour for $c > 0$. -/
theorem gamma_add_bentContour_ne_zero {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    Complex.Gamma ((c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ by
    have him := congrArg Complex.im hm; simp at him
    have hre := congrArg Complex.re hm; simp [him] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]

end ContourGeometryHelpers

/-! ### 2. Meijer-$G$ Mellin Kernel and Left-Bent Mellin–Barnes Contour -/

section BentMellinContour

/-- Mellin–Barnes Gamma-ratio kernel
$z \mapsto \prod_{i=1}^q \Gamma(a_i + z) / \prod_{i=1}^q \Gamma(b_i + z)$
defining $G^{q,0}_{q,q}(s \mid \mathbf{b}; \mathbf{a})$. -/
@[nolint defsWithUnderscore]
noncomputable def meijerGMellinKernel (q : ℕ) (a b : Fin q → ℝ) (z : ℂ) : ℂ :=
  (∏ i : Fin q, Complex.Gamma (a i + z)) / (∏ i : Fin q, Complex.Gamma (b i + z))

/-- Unfolding identity for `meijerGMellinKernel`. -/
theorem meijerGMellinKernel_def (q : ℕ) (a b : Fin q → ℝ) (z : ℂ) :
    meijerGMellinKernel q a b z =
      (∏ i : Fin q, Complex.Gamma (a i + z)) / (∏ i : Fin q, Complex.Gamma (b i + z)) := by
  unfold meijerGMellinKernel; rfl

/-- Evaluation simp lemma for `meijerGMellinKernel`. -/
@[simp, grind =]
theorem meijerGMellinKernel_apply (q : ℕ) (a b : Fin q → ℝ) (z : ℂ) :
    meijerGMellinKernel q a b z =
      (∏ i : Fin q, Complex.Gamma (a i + z)) / (∏ i : Fin q, Complex.Gamma (b i + z)) :=
  meijerGMellinKernel_def q a b z

/-- Left-bent Hankel-type Mellin–Barnes inverse transform $\mathcal{M}^{-1}_{\mathrm{bent}}[F](s)$
for $s \in (0, 1)$, integrated along the contour $z(\tau) = 1 - |\tau| + i\tau$ ($\tau \in
\mathbb{R}$). -/
@[nolint defsWithUnderscore]
noncomputable def bentMellinInv (F : ℂ → ℂ) (s : ℝ) : ℝ :=
  ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ((∫ τ in Set.Iic (0 : ℝ),
        Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
          F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) +
     (∫ τ in Set.Ici (0 : ℝ),
        Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
          F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)))).re

/-- Unfolding identity for `bentMellinInv`. -/
theorem bentMellinInv_def (F : ℂ → ℂ) (s : ℝ) :
    bentMellinInv F s =
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ τ in Set.Iic (0 : ℝ),
            Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
              F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) +
         (∫ τ in Set.Ici (0 : ℝ),
            Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
              F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)))).re := by
  unfold bentMellinInv; rfl

/-- Evaluation simp lemma for `bentMellinInv`. -/
@[simp, grind =]
theorem bentMellinInv_apply (F : ℂ → ℂ) (s : ℝ) :
    bentMellinInv F s =
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ τ in Set.Iic (0 : ℝ),
            Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
              F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) +
         (∫ τ in Set.Ici (0 : ℝ),
            Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
              F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)))).re :=
  bentMellinInv_def F s

/-- Congruence of `bentMellinInv` for functions agreeing along the bent contour
$z(\tau) = 1 - |\tau| + i\tau$. -/
theorem bentMellinInv_congr {F G : ℂ → ℂ} (s : ℝ)
    (h : ∀ τ : ℝ, F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
      G (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) :
    bentMellinInv F s = bentMellinInv G s := by
  rw [bentMellinInv_apply, bentMellinInv_apply]; congr 3
  · refine setIntegral_congr_fun measurableSet_Iic fun τ (hτ : τ ≤ 0) ↦ ?_
    rw [show ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) =
      (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) by rw [abs_of_nonpos hτ]; push_cast; ring, h τ]
  · refine setIntegral_congr_fun measurableSet_Ici fun τ (hτ : 0 ≤ τ) ↦ ?_
    rw [show ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) =
      (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) by rw [abs_of_nonneg hτ]; push_cast; ring, h τ]

/-- Real scalar homogeneity of `bentMellinInv`. -/
theorem bentMellinInv_ofReal_mul (c : ℝ) (F : ℂ → ℂ) (s : ℝ) :
    bentMellinInv (fun z ↦ (c : ℂ) * F z) s = c * bentMellinInv F s := by
  rw [bentMellinInv_apply, bentMellinInv_apply]
  simp_rw [mul_left_comm (Complex.exp _) (c : ℂ) _, mul_assoc (c : ℂ) _ _, integral_const_mul,
    ← mul_add, mul_left_comm (1 / (2 * (Real.pi : ℂ) * Complex.I)) (c : ℂ) _,
    Complex.re_ofReal_mul]

/-- Additivity of `bentMellinInv` when both contour branches are integrable. -/
theorem bentMellinInv_add {F G : ℂ → ℂ} {s : ℝ}
    (hF₁ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) (Set.Iic 0))
    (hF₂ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) (Set.Ici 0))
    (hG₁ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        G ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) (Set.Iic 0))
    (hG₂ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        G ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) (Set.Ici 0)) :
    bentMellinInv (fun z ↦ F z + G z) s = bentMellinInv F s + bentMellinInv G s := by
  rw [bentMellinInv_apply, bentMellinInv_apply, bentMellinInv_apply]
  have hdist : ∀ a b c d : ℂ, a * (b + c) * d = a * b * d + a * c * d := fun _ _ _ _ ↦ by ring
  simp_rw [hdist]
  rw [integral_add hF₁ hG₁, integral_add hF₂ hG₂, add_add_add_comm, mul_add, Complex.add_re]

/-- Subtraction of `bentMellinInv` when both contour branches are integrable. -/
theorem bentMellinInv_sub {F G : ℂ → ℂ} {s : ℝ}
    (hF₁ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) (Set.Iic 0))
    (hF₂ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) (Set.Ici 0))
    (hG₁ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        G ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) (Set.Iic 0))
    (hG₂ : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        G ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) (Set.Ici 0)) :
    bentMellinInv (fun z ↦ F z - G z) s = bentMellinInv F s - bentMellinInv G s := by
  have hG₁' : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        (((-1 : ℝ) : ℂ) * G ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        ((1 : ℂ) + Complex.I)) (Set.Iic 0) :=
    IntegrableOn.congr_fun (hG₁.const_mul (-1 : ℂ))
      (fun τ _ ↦ by push_cast; ring) measurableSet_Iic
  have hG₂' : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        (((-1 : ℝ) : ℂ) * G ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        ((-1 : ℂ) + Complex.I)) (Set.Ici 0) :=
    IntegrableOn.congr_fun (hG₂.const_mul (-1 : ℂ))
      (fun τ _ ↦ by push_cast; ring) measurableSet_Ici
  have hadd := bentMellinInv_add (G := fun z ↦ ((-1 : ℝ) : ℂ) * G z) hF₁ hF₂ hG₁' hG₂'
  rw [bentMellinInv_ofReal_mul (-1) G s] at hadd
  calc bentMellinInv (fun z ↦ F z - G z) s
      = bentMellinInv (fun z ↦ F z + ((-1 : ℝ) : ℂ) * G z) s :=
          bentMellinInv_congr s fun τ ↦ by push_cast; ring
    _ = bentMellinInv F s + (-1) * bentMellinInv G s := hadd
    _ = bentMellinInv F s - bentMellinInv G s := by ring

/-- Meijer-$G$ density $\rho_{\mathbf{a},\mathbf{b}}(s) =
G^{q,0}_{q,q}(s \mid \mathbf{b}; \mathbf{a})$ on $(0, 1)$, defined via the left-bent
Mellin–Barnes contour `bentMellinInv`, and extended by $0$ outside $(0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def meijerGDensity (q : ℕ) (a b : Fin q → ℝ) (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then bentMellinInv (meijerGMellinKernel q a b) s else 0

/-- Unfolding identity for `meijerGDensity`. -/
theorem meijerGDensity_def (q : ℕ) (a b : Fin q → ℝ) (s : ℝ) :
    meijerGDensity q a b s =
      if 0 < s ∧ s < 1 then bentMellinInv (meijerGMellinKernel q a b) s else 0 := by
  unfold meijerGDensity; rfl

/-- Evaluation simp lemma for `meijerGDensity`. -/
@[simp, grind =]
theorem meijerGDensity_apply (q : ℕ) (a b : Fin q → ℝ) (s : ℝ) :
    meijerGDensity q a b s =
      if 0 < s ∧ s < 1 then bentMellinInv (meijerGMellinKernel q a b) s else 0 :=
  meijerGDensity_def q a b s

/-- Evaluation of `meijerGDensity` on $(0, 1)$. -/
theorem meijerGDensity_eq_of_mem_Ioo {q : ℕ} {a b : Fin q → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    meijerGDensity q a b s = bentMellinInv (meijerGMellinKernel q a b) s := by
  rw [meijerGDensity_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Vanishing of `meijerGDensity` outside $(0, 1)$. -/
theorem meijerGDensity_eq_zero_of_not_mem_Ioo {q : ℕ} {a b : Fin q → ℝ} {s : ℝ}
    (hs : s ∉ Set.Ioo (0 : ℝ) 1) : meijerGDensity q a b s = 0 := by
  rw [meijerGDensity_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

end BentMellinContour

/-! ### 3. Contour Convergence, Differentiability, and Differential Shift Identity -/

section ContourConvergenceAndShift

/-- Complex differentiability of `meijerGMellinKernel q a b` on `Complex.slitPlane` for all
$a_i, b_i > 0$. -/
theorem meijerGMellinKernel_differentiableAt_slitPlane {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (meijerGMellinKernel q a b) z := by
  have hdiff_prod : ∀ c : Fin q → ℝ, (∀ i : Fin q, 0 < c i) →
      DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i : Fin q, Complex.Gamma ((c i : ℂ) + w)) z :=
    fun c hc ↦ differentiableAt_finset_prod Finset.univ _ z fun i _ ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hmem := slitPlane_add_of_pos (hc i) hz
        rw [hm, Complex.mem_slitPlane_iff] at hmem; simp at hmem
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp z (differentiableAt_id.const_add (c i : ℂ))
  have hden_ne : (∏ i : Fin q, Complex.Gamma ((b i : ℂ) + z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero fun m hm ↦ by
      have hmem := slitPlane_add_of_pos (hb i) hz
      rw [hm, Complex.mem_slitPlane_iff] at hmem; simp at hmem
      linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (hdiff_prod a ha).div (hdiff_prod b hb) hden_ne

private theorem bentContour_mem_slitPlane (τ : ℝ) :
    (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases hτ : τ = 0 <;> [left; right] <;> simp [hτ]

private theorem norm_bentContour_le (τ : ℝ) :
    ‖(((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 2 * (1 + |τ|) := by
  have h1 : ‖((1 - |τ| : ℝ) : ℂ)‖ ≤ 1 + |τ| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans_eq (by rw [abs_one, abs_abs])
  have h2 : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  exact (norm_add_le _ _).trans (by linarith [abs_nonneg τ])

/-- Continuity of `meijerGMellinKernel q a b` along the bent contour $z(\tau) = 1 - |\tau| + i\tau$
for arbitrary positive parameters $a_i, b_i > 0$. -/
theorem meijerGMellinKernel_continuous_bent {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i) :
    Continuous (fun τ : ℝ ↦
      meijerGMellinKernel q a b (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hdiff : DifferentiableOn ℂ (meijerGMellinKernel q a b) Complex.slitPlane := fun _ hz ↦
    (meijerGMellinKernel_differentiableAt_slitPlane ha hb hz).differentiableWithinAt
  exact hdiff.continuousOn.comp_continuous (by fun_prop) bentContour_mem_slitPlane

/-- Unconditional polynomial growth bound along the bent contour $z(\tau) = 1 - |\tau| + i\tau$
for any positive parameters $a_i, b_i > 0$ (with no balance restriction on $\sum (b_i - a_i)$). -/
theorem meijerGMellinKernel_bent_poly_bound {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖meijerGMellinKernel q a b (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C * (1 + |τ|) ^ M := by
  let M : ℕ := ∑ i : Fin q, Nat.ceil (max 0 (a i - b i))
  choose R_i hR_i C_i hC_i hbound_i using fun i : Fin q ↦
    Complex.exists_norm_Gamma_add_div_Gamma_add_le (by positivity)
      (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi) (a i : ℂ) (b i : ℂ)
  let R : ℝ := max 1 (∑ i : Fin q, R_i i)
  let C_prod : ℝ := ∏ i : Fin q, C_i i
  have hC_prod : 0 < C_prod := Finset.prod_pos fun i _ ↦ hC_i i
  let φ : ℝ → ℝ := fun τ ↦
    ‖meijerGMellinKernel q a b (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
  obtain ⟨τ₀, _, hτ₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
    ⟨(0 : ℝ), ⟨by dsimp [R]; linarith [le_max_left 1 (∑ i : Fin q, R_i i)],
      by dsimp [R]; linarith [le_max_left 1 (∑ i : Fin q, R_i i)]⟩⟩
    (meijerGMellinKernel_continuous_bent ha hb).norm.continuousOn
  refine ⟨max (C_prod * 2 ^ M) (max 1 (φ τ₀)),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), M, fun τ ↦ ?_⟩
  by_cases hτ : R ≤ |τ|
  · set z : ℂ := ((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I
    have hz_norm_ge : |τ| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
    have hprod_le : ‖meijerGMellinKernel q a b z‖ ≤
        ∏ i : Fin q, (C_i i * ‖z‖ ^ (a i - b i)) := by
      rw [meijerGMellinKernel_apply, norm_div, Complex.norm_prod, Complex.norm_prod,
        ← Finset.prod_div_distrib]
      gcongr with i _; rw [← norm_div, add_comm (a i : ℂ) z, add_comm (b i : ℂ) z]
      simpa using hbound_i i z (abs_arg_le_three_pi_div_four_of_one_sub_abs_le le_rfl)
        (((Finset.single_le_sum (fun j _ ↦ (hR_i j).le) (Finset.mem_univ i)).trans
          (le_max_right 1 _)).trans (hτ.trans hz_norm_ge))
    have hterm_le : ∀ i : Fin q, C_i i * ‖z‖ ^ (a i - b i) ≤
        C_i i * (2 * (1 + |τ|)) ^ Nat.ceil (max 0 (a i - b i)) := fun i ↦
      mul_le_mul_of_nonneg_left
        (((Real.rpow_le_rpow_of_exponent_le ((le_max_left 1 _).trans hτ |>.trans hz_norm_ge)
          ((le_max_right 0 _).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast ‖z‖ _)).trans
          (pow_le_pow_left₀ (by positivity) (norm_bentContour_le τ) _)) (hC_i i).le
    calc ‖meijerGMellinKernel q a b z‖
        ≤ ∏ i : Fin q, (C_i i * (2 * (1 + |τ|)) ^ Nat.ceil (max 0 (a i - b i))) :=
          hprod_le.trans (finset_prod_le_prod_of_nonneg Finset.univ
            (fun i _ ↦ mul_nonneg (hC_i i).le (Real.rpow_nonneg (norm_nonneg z) _))
            (fun i _ ↦ hterm_le i))
      _ = (C_prod * 2 ^ M) * (1 + |τ|) ^ M := by
          simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]; ring
      _ ≤ max (C_prod * 2 ^ M) (max 1 (φ τ₀)) * (1 + |τ|) ^ M := by
          gcongr; exact le_max_left _ _
  · push Not at hτ
    have h1 : (1 : ℝ) ≤ (1 + |τ|) ^ M := one_le_pow₀ (by linarith [abs_nonneg τ])
    calc φ τ ≤ max 1 (φ τ₀) := (hτ₀ (abs_le.mp hτ.le)).trans (le_max_right _ _)
      _ ≤ max (C_prod * 2 ^ M) (max 1 (φ τ₀)) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max (C_prod * 2 ^ M) (max 1 (φ τ₀)) * (1 + |τ|) ^ M :=
          mul_le_mul_of_nonneg_left h1 (le_trans (by positivity) (le_max_left _ _))

/-- Multiplying by `((c : ℂ) + z)` preserves continuity along the bent contour. -/
theorem continuous_bent_add_id_mul {F : ℂ → ℂ} (c : ℝ)
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))) :
    Continuous (fun τ : ℝ ↦
      ((c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) :=
  (by fun_prop : Continuous fun τ : ℝ ↦
    (c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).mul hcont

/-- Multiplying by `((c : ℂ) + z)` preserves polynomial growth along the bent contour. -/
theorem bent_poly_bound_add_id_mul {F : ℂ → ℂ} (c : ℝ)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖((c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M := by
  obtain ⟨C, hC, M, hb⟩ := hbound
  refine ⟨(|c| + 2) * C, by positivity, M + 1, fun τ ↦ ?_⟩
  have hlin : ‖(c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      (|c| + 2) * (1 + |τ|) := by
    calc ‖(c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ ‖(c : ℂ)‖ + ‖(((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ ≤ |c| + 2 * (1 + |τ|) := by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith [norm_bentContour_le τ]
      _ ≤ (|c| + 2) * (1 + |τ|) := by nlinarith [abs_nonneg c, abs_nonneg τ]
  rw [norm_mul, pow_succ']
  exact (mul_le_mul hlin (hb τ) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem integrable_poly_exp_neg_abs {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (M : ℕ) :
    Integrable (fun τ : ℝ ↦ C * (1 + |τ|) ^ M * Real.exp (-κ * |τ|)) volume := by
  let K : ℝ := C * (Nat.factorial M : ℝ) * (κ / 2)⁻¹ ^ M * Real.exp (κ / 2)
  have hexp_int : Integrable (fun τ : ℝ ↦ Real.exp (-(κ / 2) * |τ|)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact IntegrableOn.union
      ((integrableOn_exp_mul_Iic (half_pos hκ) 0).congr_fun
        (fun τ (hτ : τ ≤ 0) ↦ by rw [abs_of_nonpos hτ]; ring_nf) measurableSet_Iic)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hκ)) 0).congr_fun
        (fun τ (hτ : 0 < τ) ↦ by rw [abs_of_pos hτ]) measurableSet_Ioi)
  refine (hexp_int.const_mul K).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow := Real.pow_div_factorial_le_exp ((κ / 2) * (1 + |τ|)) (by positivity) M
  have h1 : (1 + |τ|) ^ M ≤ (Nat.factorial M : ℝ) * (κ / 2)⁻¹ ^ M *
      Real.exp ((κ / 2) * (1 + |τ|)) := by
    rw [mul_pow] at hpow
    have hinv : (κ / 2)⁻¹ ^ M * (κ / 2) ^ M = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (half_pos hκ).ne', one_pow]
    calc (1 + |τ|) ^ M = ((Nat.factorial M : ℝ) * (κ / 2)⁻¹ ^ M) *
          ((κ / 2) ^ M * (1 + |τ|) ^ M / (Nat.factorial M : ℝ)) := by
          rw [mul_div_assoc', ← mul_assoc, mul_assoc _ ((κ / 2)⁻¹ ^ M), hinv, mul_one,
            mul_comm (Nat.factorial M : ℝ), mul_div_cancel_right₀ _
              (Nat.cast_pos.mpr M.factorial_pos).ne']
      _ ≤ ((Nat.factorial M : ℝ) * (κ / 2)⁻¹ ^ M) * Real.exp ((κ / 2) * (1 + |τ|)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hexp_eq : Real.exp ((κ / 2) * (1 + |τ|)) * Real.exp (-κ * |τ|) =
      Real.exp (κ / 2) * Real.exp (-(κ / 2) * |τ|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc C * (1 + |τ|) ^ M * Real.exp (-κ * |τ|)
      ≤ C * ((Nat.factorial M : ℝ) * (κ / 2)⁻¹ ^ M * Real.exp ((κ / 2) * (1 + |τ|))) *
          Real.exp (-κ * |τ|) := by gcongr
    _ = C * (Nat.factorial M : ℝ) * (κ / 2)⁻¹ ^ M *
          (Real.exp ((κ / 2) * (1 + |τ|)) * Real.exp (-κ * |τ|)) := by ring
    _ = K * Real.exp (-(κ / 2) * |τ|) := by rw [hexp_eq]; dsimp only [K]; ring

private theorem norm_cexp_bent_le {s₁ s₂ s : ℝ} (hs₁ : 0 < s₁) (hs₁s : s₁ ≤ s)
    (hs₂s : s ≤ s₂) (hs₂ : s₂ < 1) (τ : ℝ) :
    ‖Complex.exp (-(Real.log s : ℂ) * (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
      s₁⁻¹ * Real.exp (-(-Real.log s₂) * |τ|) := by
  have hs_pos : 0 < s := hs₁.trans_le hs₁s
  rw [Complex.norm_exp, show (-(Real.log s : ℂ) * (((1 - |τ| : ℝ) : ℂ) +
    (τ : ℂ) * Complex.I)).re = (-Real.log s) - (-Real.log s) * |τ| by simp; ring]
  have hlog1 : -Real.log s ≤ -Real.log s₁ := neg_le_neg (Real.log_le_log hs₁ hs₁s)
  have hlog2 : -Real.log s₂ ≤ -Real.log s := neg_le_neg (Real.log_le_log hs_pos hs₂s)
  calc Real.exp ((-Real.log s) - (-Real.log s) * |τ|)
      ≤ Real.exp ((-Real.log s₁) + -(-Real.log s₂) * |τ|) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg τ])
    _ = s₁⁻¹ * Real.exp (-(-Real.log s₂) * |τ|) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log hs₁]

private noncomputable def bentBranchIntegrand (F : ℂ → ℂ) (dirRe : ℝ) (s τ : ℝ) : ℂ :=
  Complex.exp (-(Real.log s : ℂ) * (((1 + dirRe * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
    F (((1 + dirRe * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * ((dirRe : ℂ) + Complex.I)

private theorem integrableOn_bentBranch {F : ℂ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (dirRe : ℝ) (hdirRe : ∀ τ ∈ S, dirRe * τ = -|τ|) (hdir_le : |dirRe| ≤ 1)
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (bentBranchIntegrand F dirRe s) S := by
  obtain ⟨C, hC, M, hb⟩ := hbound; have hs0 : 0 < s := hs.1
  have hκ : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  have hcont_S : ContinuousOn (bentBranchIntegrand F dirRe s) S := by
    have hF_S : ContinuousOn
        (fun τ : ℝ ↦ F (((1 + dirRe * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) S :=
      hcont.continuousOn.congr fun τ hτ ↦ by
        congr 1; rw [show 1 + dirRe * τ = 1 - |τ| by linarith [hdirRe τ hτ]]
    exact (((by fun_prop : Continuous fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) *
        (((1 + dirRe * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).continuousOn).mul hF_S).mul
      continuousOn_const
  refine ((integrable_poly_exp_neg_abs (C := s⁻¹ * C * 2) (by positivity) hκ M).integrableOn).mono'
    (hcont_S.aestronglyMeasurable hS) ?_
  filter_upwards [ae_restrict_mem hS] with τ hτ
  have hdir : ‖(dirRe : ℂ) + Complex.I‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]; linarith)
  dsimp only [bentBranchIntegrand]
  rw [show 1 + dirRe * τ = 1 - |τ| by linarith [hdirRe τ hτ], norm_mul, norm_mul]
  calc ‖Complex.exp (-(Real.log s : ℂ) * (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ *
        ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ * ‖(dirRe : ℂ) + Complex.I‖
      ≤ (s⁻¹ * Real.exp (-(-Real.log s) * |τ|)) * (C * (1 + |τ|) ^ M) * 2 :=
        mul_le_mul (mul_le_mul (norm_cexp_bent_le hs.1 le_rfl le_rfl hs.2 τ) (hb τ)
          (norm_nonneg _) (by positivity)) hdir (norm_nonneg _) (by positivity)
    _ = s⁻¹ * C * 2 * (1 + |τ|) ^ M * Real.exp (-(-Real.log s) * |τ|) := by ring

/-- Left-branch $L^1$ integrability of `bentMellinInv` on $(-\infty, 0]$ for any $s \in (0, 1)$
and any `F` continuous and polynomially bounded along $1 - |\tau| + i\tau$. -/
theorem integrableOn_bentMellinInv_Iic {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) (Set.Iic 0) :=
  (integrableOn_bentBranch measurableSet_Iic 1
    (fun τ (hτ : τ ≤ 0) ↦ by rw [abs_of_nonpos hτ]; ring)
    (by norm_num) hcont hbound hs).congr_fun
    (fun τ _ ↦ by
      have hz : (((1 + 1 * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
          (1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I := by push_cast; ring
      dsimp only [bentBranchIntegrand]; rw [hz, show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one])
    measurableSet_Iic

/-- Right-branch $L^1$ integrability of `bentMellinInv` on $[0, \infty)$ for any $s \in (0, 1)$
and any `F` continuous and polynomially bounded along $1 - |\tau| + i\tau$. -/
theorem integrableOn_bentMellinInv_Ici {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) (Set.Ici 0) :=
  (integrableOn_bentBranch measurableSet_Ici (-1)
    (fun τ (hτ : 0 ≤ τ) ↦ by rw [abs_of_nonneg hτ]; ring)
    (by norm_num) hcont hbound hs).congr_fun
    (fun τ _ ↦ by
      have hz : (((1 + (-1) * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
          (1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I := by push_cast; ring
      dsimp only [bentBranchIntegrand]; rw [hz]; norm_num)
    measurableSet_Ici

private theorem hasDerivAt_bent_kernel {s : ℝ} (hs : 0 < s) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (-(Real.log r : ℂ) * z))
      (Complex.exp (-(Real.log s : ℂ) * z) * (-(s : ℂ)⁻¹ * z)) s :=
  (by simpa [Complex.ofReal_inv] using
    ((Real.hasDerivAt_log hs.ne').ofReal_comp.neg.mul_const z) :
    HasDerivAt (fun r : ℝ ↦ -(Real.log r : ℂ) * z) (-(s : ℂ)⁻¹ * z) s).cexp

private theorem hasDerivAt_bentBranch {F : ℂ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (dirRe : ℝ) (hdirRe : ∀ τ ∈ S, dirRe * τ = -|τ|) (hdir_le : |dirRe| ≤ 1)
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ τ in S, bentBranchIntegrand F dirRe s τ)
      (∫ τ in S, bentBranchIntegrand (fun z ↦ (-z / (s₀ : ℂ)) * F z) dirRe s₀ τ) s₀ := by
  obtain ⟨C, hC, M, hb⟩ := hbound; have hs₀_pos : 0 < s₀ := hs₀.1
  let s₁ : ℝ := s₀ / 2; let s₂ : ℝ := (s₀ + 1) / 2
  let δ : ℝ := min (s₀ / 2) ((1 - s₀) / 2)
  have hs₁_pos : 0 < s₁ := half_pos hs₀.1
  have hs₂_lt : s₂ < 1 := by dsimp [s₂]; linarith [hs₀.2]
  have hδ_pos : 0 < δ := lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2))
  have hκ : 0 < -Real.log s₂ := neg_pos.mpr (Real.log_neg (by dsimp [s₂]; linarith [hs₀.1]) hs₂_lt)
  have hball_sub : ∀ s ∈ Metric.ball s₀ δ, s₁ ≤ s ∧ s ≤ s₂ ∧ s ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s hs; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 : s₁ ≤ s := by dsimp [s₁]; linarith [hs.1, min_le_left (s₀ / 2) ((1 - s₀) / 2)]
    have h2 : s ≤ s₂ := by dsimp [s₂]; linarith [hs.2, min_le_right (s₀ / 2) ((1 - s₀) / 2)]
    exact ⟨h1, h2, hs₁_pos.trans_le h1, h2.trans_lt hs₂_lt⟩
  let zB : ℝ → ℂ := fun τ ↦ (((1 + dirRe * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
  let bound : ℝ → ℝ := fun τ ↦
    (s₁⁻¹ * s₁⁻¹ * 4 * C) * (1 + |τ|) ^ (M + 1) * Real.exp (-(-Real.log s₂) * |τ|)
  have hcont_zF : Continuous (fun τ : ℝ ↦
      ((-((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s₀ : ℂ)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))) :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      -((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s₀ : ℂ)).mul hcont
  have hbound_zF : ∃ C' : ℝ, 0 < C' ∧ ∃ M' : ℕ, ∀ τ : ℝ,
      ‖(-((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s₀ : ℂ)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C' * (1 + |τ|) ^ M' := by
    refine ⟨(2 * s₀⁻¹) * C, by positivity, M + 1, fun τ ↦ ?_⟩
    rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le, pow_succ']
    calc (‖(((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ / s₀) *
          ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ ((2 * (1 + |τ|)) / s₀) * (C * (1 + |τ|) ^ M) :=
          mul_le_mul (div_le_div_of_nonneg_right (norm_bentContour_le τ) hs₀_pos.le) (hb τ)
            (norm_nonneg _) (by positivity)
      _ = (2 * s₀⁻¹) * C * ((1 + |τ|) * (1 + |τ|) ^ M) := by rw [div_eq_mul_inv]; ring
  have hmeas_F : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (bentBranchIntegrand F dirRe s)
      (volume.restrict S) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ_pos] with s hs
    exact (integrableOn_bentBranch hS dirRe hdirRe hdir_le hcont ⟨C, hC, M, hb⟩
      (hball_sub s hs).2.2).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume.restrict S)
    (F := bentBranchIntegrand F dirRe)
    (F' := fun s τ ↦ bentBranchIntegrand (fun z ↦ (-z / (s : ℂ)) * F z) dirRe s τ)
    (bound := bound) (Metric.ball_mem_nhds s₀ hδ_pos) hmeas_F
    (integrableOn_bentBranch hS dirRe hdirRe hdir_le hcont ⟨C, hC, M, hb⟩ hs₀)
    (integrableOn_bentBranch (F := fun z ↦ (-z / (s₀ : ℂ)) * F z)
      hS dirRe hdirRe hdir_le hcont_zF hbound_zF hs₀).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hS] with τ hτ s hs
      obtain ⟨hs1, hs2, hsoo⟩ := hball_sub s hs; have hs_pos : 0 < s := hsoo.1
      have hz : zB τ = (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
        dsimp [zB]; rw [show 1 + dirRe * τ = 1 - |τ| by linarith [hdirRe τ hτ]]
      have hs_inv : ‖-zB τ / (s : ℂ)‖ ≤ s₁⁻¹ * (2 * (1 + |τ|)) := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          div_eq_inv_mul, hz]
        exact mul_le_mul (inv_anti₀ hs₁_pos hs1) (norm_bentContour_le τ)
          (norm_nonneg _) (by positivity)
      have hdir : ‖(dirRe : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans
        (by rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]; linarith)
      change ‖Complex.exp (-(Real.log s : ℂ) * zB τ) * ((-zB τ / (s : ℂ)) * F (zB τ)) *
          ((dirRe : ℂ) + Complex.I)‖ ≤ bound τ
      rw [hz, norm_mul, norm_mul, norm_mul]
      have h_in : ‖-(((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) / (s : ℂ)‖ *
            ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
          (s₁⁻¹ * (2 * (1 + |τ|))) * (C * (1 + |τ|) ^ M) :=
        mul_le_mul (hz ▸ hs_inv) (hb τ) (norm_nonneg _) (by positivity)
      calc ‖Complex.exp (-(Real.log s : ℂ) * (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ *
            (‖-(((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) / (s : ℂ)‖ *
              ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖) * ‖(dirRe : ℂ) + Complex.I‖
          ≤ (s₁⁻¹ * Real.exp (-(-Real.log s₂) * |τ|)) *
              ((s₁⁻¹ * (2 * (1 + |τ|))) * (C * (1 + |τ|) ^ M)) * 2 :=
            mul_le_mul (mul_le_mul (norm_cexp_bent_le hs₁_pos hs1 hs2 hs₂_lt τ) h_in
              (by positivity) (by positivity)) hdir (norm_nonneg _) (by positivity)
        _ = bound τ := by dsimp [bound]; rw [pow_succ']; ring)
    (integrable_poly_exp_neg_abs (by positivity) hκ (M + 1)).integrableOn
    (by
      filter_upwards [ae_restrict_mem hS] with τ _ s hs
      have hsoo := (hball_sub s hs).2.2
      exact (((hasDerivAt_bent_kernel hsoo.1 (zB τ)).mul_const (F (zB τ))).mul_const
        ((dirRe : ℂ) + Complex.I)).congr_deriv (by dsimp [bentBranchIntegrand, zB]; ring))).2

/-- Differentiability of `bentMellinInv F` on $(0, 1)$ under continuity and polynomial growth
along $1 - |\tau| + i\tau$. -/
theorem hasDerivAt_bentMellinInv {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bentMellinInv F) (bentMellinInv (fun z ↦ (-z / (s₀ : ℂ)) * F z) s₀) s₀ := by
  have hL := hasDerivAt_bentBranch measurableSet_Iic 1
    (fun τ (hτ : τ ≤ 0) ↦ by rw [abs_of_nonpos hτ]; ring) (by norm_num) hcont hbound hs₀
  have hR := hasDerivAt_bentBranch measurableSet_Ici (-1)
    (fun τ (hτ : 0 ≤ τ) ↦ by rw [abs_of_nonneg hτ]; ring) (by norm_num) hcont hbound hs₀
  have hre_deriv := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀
    ((hL.fun_add hR).const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I)))
  have hL_eq : ∀ G : ℂ → ℂ, ∀ s : ℝ, ∫ τ in Set.Iic (0 : ℝ), bentBranchIntegrand G 1 s τ =
      ∫ τ in Set.Iic (0 : ℝ),
        Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
          G ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I) :=
    fun G s ↦ setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ by
      have hz : (((1 + 1 * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
          (1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I := by push_cast; ring
      dsimp only [bentBranchIntegrand]; rw [hz, show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one]
  have hR_eq : ∀ G : ℂ → ℂ, ∀ s : ℝ, ∫ τ in Set.Ici (0 : ℝ), bentBranchIntegrand G (-1) s τ =
      ∫ τ in Set.Ici (0 : ℝ),
        Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
          G ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I) :=
    fun G s ↦ setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ by
      have hz : (((1 + (-1) * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
          (1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I := by push_cast; ring
      dsimp only [bentBranchIntegrand]; rw [hz]; norm_num
  have hfun : (fun s : ℝ ↦ Complex.reCLM ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ τ in Set.Iic (0 : ℝ), bentBranchIntegrand F 1 s τ) +
       ∫ τ in Set.Ici (0 : ℝ), bentBranchIntegrand F (-1) s τ))) = bentMellinInv F := by
    ext s; simp only [Complex.reCLM_apply, bentMellinInv_def, hL_eq, hR_eq]
  have hd_eq : Complex.reCLM ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ τ in Set.Iic (0 : ℝ),
          bentBranchIntegrand (fun z ↦ -z / (s₀ : ℂ) * F z) 1 s₀ τ) +
       ∫ τ in Set.Ici (0 : ℝ),
          bentBranchIntegrand (fun z ↦ -z / (s₀ : ℂ) * F z) (-1) s₀ τ)) =
      bentMellinInv (fun z ↦ (-z / (s₀ : ℂ)) * F z) s₀ := by
    simp only [Complex.reCLM_apply, bentMellinInv_def, hL_eq, hR_eq]
  exact (hre_deriv.congr_deriv hd_eq).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ congrFun hfun.symm s)

/-- Continuity of `bentMellinInv F` on $(0, 1)$ under continuity and polynomial growth along
$1 - |\tau| + i\tau$. -/
theorem continuousOn_bentMellinInv_Ioo {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M) :
    ContinuousOn (bentMellinInv F) (Set.Ioo (0 : ℝ) 1) := fun _ hs ↦
  (hasDerivAt_bentMellinInv hcont hbound hs).continuousAt.continuousWithinAt

/-- **Differential shift identity on the bent Mellin–Barnes contour**: for any $c \in \mathbb{R}$,
$s \in (0, 1)$, and $F$ continuous and polynomially bounded along $1 - |\tau| + i\tau$,
$$c\,\mathcal{M}^{-1}_{\mathrm{bent}}[F](s) - s\,\frac{\mathrm{d}}{\mathrm{d}s}
  \mathcal{M}^{-1}_{\mathrm{bent}}[F](s) = \mathcal{M}^{-1}_{\mathrm{bent}}[(c + z) F(z)](s).$$ -/
theorem bentMellinInv_add_id_mul {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    (c : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    c * bentMellinInv F s - s * deriv (bentMellinInv F) s =
      bentMellinInv (fun z ↦ ((c : ℂ) + z) * F z) s := by
  have hd := hasDerivAt_bentMellinInv hcont hbound hs
  rw [hd.deriv, ← bentMellinInv_ofReal_mul c F s, sub_eq_add_neg, ← neg_mul,
    ← bentMellinInv_ofReal_mul (-s) (fun z ↦ (-z / (s : ℂ)) * F z) s]
  obtain ⟨C, hC, M, hb⟩ := hbound
  have hcont_c : Continuous (fun τ : ℝ ↦
      (c : ℂ) * F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) := continuous_const.mul hcont
  have hbound_c : ∃ C' : ℝ, 0 < C' ∧ ∃ M' : ℕ, ∀ τ : ℝ,
      ‖(c : ℂ) * F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C' * (1 + |τ|) ^ M' :=
    ⟨(|c| + 1) * C, by positivity, M, fun τ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb τ)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩
  have hcont_z : Continuous (fun τ : ℝ ↦
      ((-s : ℝ) : ℂ) * ((-((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s : ℂ)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))) :=
    continuous_const.mul ((by fun_prop : Continuous fun τ : ℝ ↦
      -((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s : ℂ)).mul hcont)
  have hbound_z : ∃ C' : ℝ, 0 < C' ∧ ∃ M' : ℕ, ∀ τ : ℝ,
      ‖((-s : ℝ) : ℂ) * ((-((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s : ℂ)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ C' * (1 + |τ|) ^ M' := by
    refine ⟨2 * C, by positivity, M + 1, fun τ ↦ ?_⟩
    have heq : ((-s : ℝ) : ℂ) * (-((((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) / (s : ℂ)) =
        (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by push_cast; field_simp [hs.1.ne']
    rw [← mul_assoc, heq, norm_mul, pow_succ']
    exact (mul_le_mul (norm_bentContour_le τ) (hb τ) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [← bentMellinInv_add
    (integrableOn_bentMellinInv_Iic hcont_c hbound_c hs)
    (integrableOn_bentMellinInv_Ici hcont_c hbound_c hs)
    (integrableOn_bentMellinInv_Iic hcont_z hbound_z hs)
    (integrableOn_bentMellinInv_Ici hcont_z hbound_z hs)]
  refine bentMellinInv_congr s fun τ ↦ ?_; push_cast; field_simp [hs.1.ne']

/-- Derivative transfer form of `bentMellinInv_add_id_mul` for any function `f` agreeing with
`bentMellinInv F` on $(0, 1)$. -/
theorem HasDerivAt.bentMellinInv_mul_shift {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {f : ℝ → ℝ} {f' c s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (heq : Set.EqOn f (bentMellinInv F) (Set.Ioo (0 : ℝ) 1))
    (hf : HasDerivAt f f' s) :
    c * f s - s * f' = bentMellinInv (fun z ↦ ((c : ℂ) + z) * F z) s := by
  have hev : f =ᶠ[𝓝 s] bentMellinInv F :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) heq
  rw [heq hs, ← hf.deriv, hev.deriv_eq]
  exact bentMellinInv_add_id_mul hcont hbound c hs

/-- Differential shift step preserving polynomial contour bounds for functions of the form
$t^\alpha (1 - t)^p Q(t)$ on $(0, 1)$. -/
theorem bentMellinInv_shift_step {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {α p c : ℝ} {Q Q' R : ℝ → ℝ}
    (hQ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Q' s) s)
    (heq : Set.EqOn (fun t ↦ t ^ α * (1 - t) ^ p * Q t) (bentMellinInv F) (Set.Ioo (0 : ℝ) 1))
    (halg : ∀ s : ℝ, ((c - α) * (1 - s) + p * s) * Q s - s * (1 - s) * Q' s = R s) :
    Continuous (fun τ : ℝ ↦
      ((c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖((c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M) ∧
    Set.EqOn (fun t ↦ t ^ α * (1 - t) ^ (p - 1) * R t)
      (bentMellinInv (fun z ↦ ((c : ℂ) + z) * F z)) (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨continuous_bent_add_id_mul c hcont, bent_poly_bound_add_id_mul c hbound, fun s hs ↦ ?_⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * s ^ (α - 1)) s := by
    simpa using (hasDerivAt_id' s).rpow_const (Or.inl hs.1.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (p * (1 - s) ^ (p - 1) * (-1)) s :=
    (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).rpow_const
      (Or.inl (sub_pos.mpr hs.2).ne')).congr_deriv (by ring)
  have hshift := HasDerivAt.bentMellinInv_mul_shift hcont hbound (c := c) hs heq
    ((h1.fun_mul h2).fun_mul (hQ s hs))
  have hs_pow : s * s ^ (α - 1) = s ^ α := by
    rw [show s * s ^ (α - 1) = s ^ (1 : ℝ) * s ^ (α - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hs.1, show 1 + (α - 1) = α by ring]
  have h1s_pow : (1 - s) ^ p = (1 - s) * (1 - s) ^ (p - 1) := by
    nth_rw 1 [show p = (1 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add (sub_pos.mpr hs.2), Real.rpow_one]
  dsimp only; rw [← hshift, ← halg s]; symm
  calc c * (s ^ α * (1 - s) ^ p * Q s) -
        s * ((α * s ^ (α - 1) * (1 - s) ^ p +
          s ^ α * (p * (1 - s) ^ (p - 1) * (-1))) * Q s + s ^ α * (1 - s) ^ p * Q' s)
      = c * (s ^ α * ((1 - s) * (1 - s) ^ (p - 1)) * Q s) -
          (α * (s * s ^ (α - 1)) * ((1 - s) * (1 - s) ^ (p - 1)) -
            p * s * s ^ α * (1 - s) ^ (p - 1)) * Q s -
          s * s ^ α * ((1 - s) * (1 - s) ^ (p - 1)) * Q' s := by rw [h1s_pow]; ring
    _ = s ^ α * (1 - s) ^ (p - 1) * (((c - α) * (1 - s) + p * s) * Q s - s * (1 - s) * Q' s) := by
        rw [hs_pow]; ring

/-- Constant-polynomial specialization of `bentMellinInv_shift_step` stepping $p \mapsto p - 1$
with $c = \alpha + p$. -/
theorem bentMellinInv_shift_const {F : ℂ → ℂ}
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    {α p K : ℝ}
    (heq : Set.EqOn (fun t ↦ t ^ α * (1 - t) ^ p * K) (bentMellinInv F) (Set.Ioo (0 : ℝ) 1)) :
    Continuous (fun τ : ℝ ↦
      (((α + p : ℝ) : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖(((α + p : ℝ) : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M) ∧
    Set.EqOn (fun t ↦ t ^ α * (1 - t) ^ (p - 1) * (p * K))
      (bentMellinInv (fun z ↦ (((α + p : ℝ) : ℂ) + z) * F z)) (Set.Ioo (0 : ℝ) 1) :=
  bentMellinInv_shift_step hcont hbound (fun s _ ↦ hasDerivAt_const s _) heq fun _ ↦ by ring

end ContourConvergenceAndShift

/-! ### 4. General Cauchy Contour Equivalence and Basic Regularity of `meijerGDensity` -/

section CauchyContourEquivalence

private theorem hasDerivAt_slitPlane_bentRect {g : ℂ → ℂ}
    (hg_ana : AnalyticOnNhd ℂ g Complex.slitPlane) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    let H : ℝ → ℂ := fun y ↦ ∫ x in (1 - |y|)..1, g ((x : ℂ) + (y : ℂ) * Complex.I)
    (∀ {R : ℝ}, 0 ≤ R → ContinuousOn H {y : ℝ | 0 ≤ σ * y ∧ σ * y ≤ R}) ∧
    (∀ {y₀ : ℝ}, 0 < σ * y₀ →
      HasDerivAt H (Complex.I * g ((1 : ℂ) + (y₀ : ℂ) * Complex.I) -
        ((-σ : ℂ) + Complex.I) * g (((1 - σ * y₀ : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I)) y₀) := by
  intro H; have hg_cont := hg_ana.continuousOn; have hg'_cont := hg_ana.deriv.continuousOn
  have hg_deriv : ∀ z ∈ Complex.slitPlane, HasDerivAt g (deriv g z) z :=
    fun z hz ↦ (hg_ana z hz).differentiableAt.hasDerivAt
  have hσ_abs : |σ| = 1 := abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp hσ)
  have habs_eq : ∀ {y : ℝ}, 0 ≤ σ * y → |y| = σ * y := fun {y} hy ↦ by
    calc |y| = |σ| * |y| := by rw [hσ_abs, one_mul]
      _ = |σ * y| := (abs_mul σ y).symm
      _ = σ * y := abs_of_nonneg hy
  let zσ : ℝ → ℝ → ℂ := fun u y ↦ (((σ * y) * u + (1 - σ * y) : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hzσ_slit : ∀ u : ℝ, ∀ {y : ℝ}, 0 ≤ σ * y → zσ u y ∈ Complex.slitPlane := fun u y hy ↦ by
    rw [Complex.mem_slitPlane_iff]
    rcases hy.eq_or_lt with hy0 | hy_pos
    · left; have hyz : y = 0 := (mul_eq_zero.mp hy0.symm).resolve_left fun h ↦ by simp [h] at hσ
      subst hyz; simp [zσ]
    · right; have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy_pos
      simp [zσ, hy_ne]
  have hH_eq : ∀ {y : ℝ}, 0 ≤ σ * y → H y = ((σ * y : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, g (zσ u y) :=
    fun {y} hy ↦ by
      have heq := intervalIntegral.smul_integral_comp_mul_add
        (a := (0 : ℝ)) (b := 1) (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * Complex.I)) (σ * y) (1 - σ * y)
      simp only [mul_zero, zero_add, mul_one, Complex.real_smul, add_sub_cancel] at heq
      dsimp [H]; rw [habs_eq hy, ← heq]
  refine ⟨?_, ?_⟩
  · intro R hR; let S : Set ℝ := {y : ℝ | 0 ≤ σ * y ∧ σ * y ≤ R}
    have hS_comp : IsCompact S := by
      rcases sq_eq_one_iff.mp hσ with rfl | rfl
      · exact (show S = Icc 0 R by ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩) ▸ isCompact_Icc
      · exact (show S = Icc (-R) 0 by ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩) ▸ isCompact_Icc
    have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g (zσ p.1 p.2)) (Icc 0 1 ×ˢ S) :=
      hg_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ zσ p.1 p.2).continuousOn
        fun p hp ↦ hzσ_slit p.1 hp.2.1
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod hS_comp).exists_isMaxOn
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨by simp, by simpa using hR⟩⟩ hcomp_cont.norm
    have hint : ContinuousOn (fun y : ℝ ↦ ∫ u in (0 : ℝ)..1, g (zσ u y)) S := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      refine continuousOn_of_dominated (bound := fun _ ↦ ‖g (zσ p₀.1 p₀.2)‖)
        (fun y hy ↦ (hg_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ zσ u y).continuousOn
          fun u _ ↦ hzσ_slit u hy.1).mono Ioc_subset_Icc_self |>.aestronglyMeasurable
            measurableSet_Ioc)
        (fun y hy ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                       exact hp₀ (⟨Ioc_subset_Icc_self hu, hy⟩ : (u, y) ∈ Icc 0 1 ×ˢ S))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      exact hg_cont.comp (by fun_prop : Continuous fun y : ℝ ↦ zσ u y).continuousOn
        fun y hy ↦ hzσ_slit u hy.1
    exact ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hint).congr fun y hy ↦ hH_eq hy.1
  · intro y₀ hy₀; let r : ℝ := (σ * y₀) / 2; have hr : 0 < r := half_pos hy₀
    have hball_pos : ∀ y ∈ Metric.closedBall y₀ r, 0 < σ * y := fun y hy ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
      have h1 : |σ * (y - y₀)| ≤ r := by rw [abs_mul, hσ_abs, one_mul]; exact abs_le.mpr hy
      dsimp [r] at h1; linarith [(abs_le.mp h1).1]
    have hz_ball_slit : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ r,
        zσ p.1 p.2 ∈ Complex.slitPlane := fun p hp ↦ hzσ_slit p.1 (hball_pos p.2 hp.2).le
    have hK_ne : (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ r).Nonempty :=
      ⟨(0, y₀), ⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self hr.le⟩
    obtain ⟨p₁, _, hp₁⟩ := (isCompact_Icc.prod (isCompact_closedBall y₀ r)).exists_isMaxOn hK_ne
      (hg_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ zσ p.1 p.2).continuousOn
        hz_ball_slit).norm
    obtain ⟨p₂, _, hp₂⟩ := (isCompact_Icc.prod (isCompact_closedBall y₀ r)).exists_isMaxOn hK_ne
      (hg'_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ zσ p.1 p.2).continuousOn
        hz_ball_slit).norm
    let M : ℝ := ‖g (zσ p₁.1 p₁.2)‖ + (σ * y₀ + r) * ‖deriv g (zσ p₂.1 p₂.2)‖ * 2
    let φ : ℝ → ℝ → ℂ := fun y u ↦ ((σ * y : ℝ) : ℂ) * g (zσ u y)
    let φ' : ℝ → ℝ → ℂ := fun y u ↦ (σ : ℂ) * g (zσ u y) + ((σ * y : ℝ) : ℂ) *
      (deriv g (zσ u y) * (((σ * (u - 1) : ℝ) : ℂ) + Complex.I))
    have hcont_φ : ∀ y : ℝ, 0 < σ * y → Continuous (φ y) := fun y hy ↦
      continuous_const.mul (hg_cont.comp_continuous
        (by fun_prop : Continuous fun u : ℝ ↦ zσ u y) fun u ↦ hzσ_slit u hy.le)
    have hmeas_φ : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (φ y) (volume.restrict (Ioc 0 1)) := by
      filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
      exact (hcont_φ y (hball_pos y (Metric.ball_subset_closedBall hy))).aestronglyMeasurable
    have hcont_φ' : Continuous (φ' y₀) :=
      (continuous_const.mul (hg_cont.comp_continuous
        (by fun_prop : Continuous fun u : ℝ ↦ zσ u y₀) fun u ↦ hzσ_slit u hy₀.le)).add
        (continuous_const.mul ((hg'_cont.comp_continuous
          (by fun_prop : Continuous fun u : ℝ ↦ zσ u y₀)
          fun u ↦ hzσ_slit u hy₀.le).mul (by fun_prop)))
    have hint_φ0 : Integrable (φ y₀) (volume.restrict (Ioc 0 1)) :=
      ((hcont_φ y₀ hy₀).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := φ) (F' := φ') (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds y₀ hr) hmeas_φ hint_φ0 hcont_φ'.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu y hy
        have hyc : y ∈ Metric.closedBall y₀ r := Metric.ball_subset_closedBall hy
        have hy_abs : |σ * y| ≤ σ * y₀ + r := by
          have hyc' := hyc; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hyc'
          have h1 : |σ * (y - y₀)| ≤ r := by rw [abs_mul, hσ_abs, one_mul]; exact abs_le.mpr hyc'
          rw [abs_of_pos (hball_pos y hyc)]; linarith [(abs_le.mp h1).2]
        have hdir : ‖((σ * (u - 1) : ℝ) : ℂ) + Complex.I‖ ≤ 2 := by
          have hu_sub : |σ * (u - 1)| ≤ 1 := by
            rw [abs_mul, hσ_abs, one_mul, abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact (norm_add_le _ _).trans (by
            rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]; linarith)
        have hg1 : ‖(σ : ℂ) * g (zσ u y)‖ ≤ ‖g (zσ p₁.1 p₁.2)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ_abs, one_mul]
          exact hp₁ (⟨Ioc_subset_Icc_self hu, hyc⟩ : (u, y) ∈ Icc 0 1 ×ˢ Metric.closedBall y₀ r)
        have hg2 := hp₂ (⟨Ioc_subset_Icc_self hu, hyc⟩ :
          (u, y) ∈ Icc 0 1 ×ˢ Metric.closedBall y₀ r)
        dsimp only [φ']
        refine (norm_add_le _ _).trans (add_le_add hg1 ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul (mul_le_mul hy_abs hg2 (norm_nonneg _) (by positivity)) hdir
          (norm_nonneg _) (by positivity))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _ y hy
        have hr1 : HasDerivAt (fun v : ℝ ↦ (σ * v) * u + (1 - σ * v)) (σ * (u - 1)) y :=
          ((((hasDerivAt_id' y).const_mul σ).mul_const u).fun_add
            ((hasDerivAt_const y (1 : ℝ)).fun_sub
              ((hasDerivAt_id' y).const_mul σ))).congr_deriv (by ring)
        have hz_deriv : HasDerivAt (fun v : ℝ ↦ zσ u v)
            (((σ * (u - 1) : ℝ) : ℂ) + Complex.I) y :=
          hr1.ofReal_comp.fun_add
            (by simpa using (hasDerivAt_id' y).ofReal_comp.mul_const Complex.I)
        have hg_d := (hg_deriv (zσ u y)
          (hzσ_slit u (hball_pos y (Metric.ball_subset_closedBall hy)).le)).comp y hz_deriv
        have hsy : HasDerivAt (fun v : ℝ ↦ ((σ * v : ℝ) : ℂ)) (σ : ℂ) y := by
          simpa using ((hasDerivAt_id' y).const_mul σ).ofReal_comp
        exact (hsy.fun_mul hg_d).congr_deriv (by dsimp [φ']))
    have hev_H : H =ᶠ[𝓝 y₀] fun y : ℝ ↦ ∫ u in Ioc (0 : ℝ) 1, φ y u := by
      filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
      rw [hH_eq (hball_pos y (Metric.ball_subset_closedBall hy)).le,
        intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    have h_ibp : ∫ u in Ioc (0 : ℝ) 1, φ' y₀ u =
        Complex.I * g ((1 : ℂ) + (y₀ : ℂ) * Complex.I) -
          ((-σ : ℂ) + Complex.I) * g (((1 - σ * y₀ : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      let Φ : ℝ → ℂ := fun u ↦ (((σ * (u - 1) : ℝ) : ℂ) + Complex.I) * g (zσ u y₀)
      have hΦ_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ (φ' y₀ u) u := fun u _ ↦ by
        have hr1 : HasDerivAt (fun w : ℝ ↦ (σ * y₀) * w + (1 - σ * y₀)) (σ * y₀) u := by
          simpa using ((hasDerivAt_id' u).const_mul (σ * y₀)).add_const (1 - σ * y₀)
        have hg_du := (hg_deriv (zσ u y₀) (hzσ_slit u hy₀.le)).comp u
          (hr1.ofReal_comp.add_const ((y₀ : ℂ) * Complex.I))
        have hlin : HasDerivAt (fun w : ℝ ↦ ((σ * (w - 1) : ℝ) : ℂ) + Complex.I) (σ : ℂ) u :=
          (by simpa using ((hasDerivAt_id' u).sub_const 1).const_mul σ :
            HasDerivAt (fun w : ℝ ↦ σ * (w - 1)) σ u).ofReal_comp.add_const Complex.I
        exact (hlin.fun_mul hg_du).congr_deriv (by dsimp [φ']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hcont_φ'.intervalIntegrable 0 1)]
      dsimp only [Φ, zσ]
      simp only [sub_self, mul_zero, Complex.ofReal_zero, zero_add, mul_one, add_sub_cancel,
        Complex.ofReal_one, zero_sub, mul_neg, Complex.ofReal_neg]
    exact (hdiff_int.2.congr_of_eventuallyEq hev_H).congr_deriv h_ibp

/-- **General Cauchy contour equivalence**: for any function $F : \mathbb{C} \to \mathbb{C}$
differentiable on `Complex.slitPlane`, continuous and polynomially bounded along the bent contour
$1 - |\tau| + i\tau$, admitting sectorial $O(\|z\|^{-2})$ decay for $|\arg z| \le 3\pi/4$, and
satisfying `HasHalfPlaneDecay σ₀ 0 F` for some $\sigma_0 < 1$, the bent inverse transform equals
`bromwichHalfPlaneReal 1 F (-Real.log s)` for all $s \in (0, 1)$. -/
theorem bentMellinInv_eq_bromwichHalfPlaneReal_of_decay {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F Complex.slitPlane)
    (hcont : Continuous (fun τ : ℝ ↦ F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖F (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M)
    (hdecay : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ z : ℂ, R₀ ≤ ‖z‖ → |z.arg| ≤ 3 * Real.pi / 4 → ‖F z‖ ≤ C₀ / (1 + ‖z‖) ^ 2)
    (hvert : ∃ σ₀ : ℝ, σ₀ < 1 ∧ HasHalfPlaneDecay σ₀ 0 F)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    bentMellinInv F s = bromwichHalfPlaneReal 1 F (-Real.log s) := by
  let t : ℝ := -Real.log s; have ht : 0 < t := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z * (t : ℂ)) * F z
  have hg_ana : AnalyticOnNhd ℂ g Complex.slitPlane :=
    (((differentiable_id.mul_const (t : ℂ)).cexp.differentiableOn).mul hF_diff).analyticOnNhd
      Complex.isOpen_slitPlane
  have hg_cont : ContinuousOn g Complex.slitPlane := hg_ana.continuousOn
  let H : ℝ → ℂ := fun y ↦ ∫ x in (1 - |y|)..1, g ((x : ℂ) + (y : ℂ) * Complex.I)
  have hH_zero : H 0 = 0 := by simp [H]
  obtain ⟨hH_cont_pos, hH_deriv_pos⟩ := hasDerivAt_slitPlane_bentRect hg_ana 1 (by norm_num)
  obtain ⟨hH_cont_neg, hH_deriv_neg⟩ := hasDerivAt_slitPlane_bentRect hg_ana (-1) (by norm_num)
  have hdiff_H_all : ∀ R : ℝ, 0 ≤ R →
      H R - H (-R) =
        Complex.I * (∫ y in (-R)..R, g ((1 : ℂ) + (y : ℂ) * Complex.I)) -
        ((∫ τ in (-R)..0, g ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) +
         (∫ τ in (0 : ℝ)..R, g ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) *
           ((-1 : ℂ) + Complex.I))) := by
    intro R hR
    have hc1 : Continuous (fun y : ℝ ↦ g ((1 : ℂ) + (y : ℂ) * Complex.I)) :=
      hg_cont.comp_continuous (by fun_prop) fun _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hc_pos : Continuous (fun y : ℝ ↦ g (((1 - y : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
      hg_cont.comp_continuous (by fun_prop) fun y ↦ by
        rw [Complex.mem_slitPlane_iff]; by_cases hy : y = 0 <;> simp [hy]
    have hc_neg : Continuous (fun y : ℝ ↦ g (((1 + y : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
      hg_cont.comp_continuous (by fun_prop) fun y ↦ by
        rw [Complex.mem_slitPlane_iff]; by_cases hy : y = 0 <;> simp [hy]
    have hi1 : H R =
        (∫ y in (0 : ℝ)..R, Complex.I * g ((1 : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ τ in (0 : ℝ)..R, g ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) *
            ((-1 : ℂ) + Complex.I) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
        ((hH_cont_pos hR).mono fun y hy ↦ by simpa using hy)
        (fun y hy ↦ by simpa using hH_deriv_pos (show 0 < 1 * y by linarith [hy.1]))
        (((hc1.const_mul Complex.I).sub (hc_pos.const_mul _)).intervalIntegrable 0 R)
      change _ = H R - H 0 at hftc; simp only [Pi.sub_apply] at hftc
      rw [hH_zero, sub_zero, intervalIntegral.integral_sub
        ((hc1.const_mul Complex.I).intervalIntegrable 0 R)
        ((hc_pos.const_mul _).intervalIntegrable 0 R)] at hftc
      rw [← hftc]; congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; push_cast; ring
    have hi2 : -H (-R) =
        (∫ y in (-R)..0, Complex.I * g ((1 : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ τ in (-R)..0, g ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) *
            ((1 : ℂ) + Complex.I) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_nonpos.mpr hR)
        ((hH_cont_neg hR).mono fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
        (fun y hy ↦ by
          have hd := hH_deriv_neg (show 0 < (-1) * y by linarith [hy.2])
          simpa [show 1 - (-1) * y = 1 + y by ring] using hd)
        (((hc1.const_mul Complex.I).sub (hc_neg.const_mul _)).intervalIntegrable (-R) 0)
      change _ = H 0 - H (-R) at hftc; simp only [Pi.sub_apply] at hftc
      rw [hH_zero, zero_sub, intervalIntegral.integral_sub
        ((hc1.const_mul Complex.I).intervalIntegrable (-R) 0)
        ((hc_neg.const_mul _).intervalIntegrable (-R) 0)] at hftc
      rw [← hftc]; congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; push_cast; ring
    have hsplit : (∫ y in (-R)..0, g ((1 : ℂ) + (y : ℂ) * Complex.I)) +
        ∫ y in (0 : ℝ)..R, g ((1 : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y in (-R)..R, g ((1 : ℂ) + (y : ℂ) * Complex.I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable (-R) 0) (hc1.intervalIntegrable 0 R)
    rw [sub_eq_add_neg, hi1, hi2, ← hsplit]; simp_rw [intervalIntegral.integral_const_mul]; ring
  obtain ⟨σ₀, hσ₀, hF⟩ := hvert
  have hH_tend : Tendsto (fun R : ℝ ↦ H R - H (-R)) atTop (𝓝 0) := by
    obtain ⟨R₀, hR₀1, C₀, hC₀, hdecay⟩ := hdecay
    have hH_abs : ∀ y : ℝ, R₀ ≤ |y| → ‖H y‖ ≤ Real.exp t * C₀ / (1 + |y|) := by
      intro y hy
      have h_le : ∀ x ∈ uIoc (1 - |y|) 1,
          ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp t * C₀ / (1 + |y|) ^ 2 := by
        intro x hx; rw [uIoc_of_le (by linarith [abs_nonneg y])] at hx
        set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
        have hz_im : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
        have hker : ‖F z‖ ≤ C₀ / (1 + |y|) ^ 2 :=
          (hdecay z (hy.trans hz_im)
            (by linarith [abs_arg_le_three_pi_div_four_of_one_sub_abs_le hx.1.le])).trans
            (div_le_div_of_nonneg_left hC₀.le (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith [hz_im]) 2))
        have hexp_le : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp t := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal, show z.re = x by simp [z]]
          exact Real.exp_le_exp.mpr (by nlinarith [hx.2, ht])
        rw [show ‖g z‖ = ‖Complex.exp (z * (t : ℂ))‖ * ‖F z‖ from norm_mul _ _]
        exact (mul_le_mul hexp_le hker (norm_nonneg _) (Real.exp_pos t).le).trans_eq (by ring)
      have hconst := (intervalIntegral.norm_integral_le_of_norm_le_const h_le).trans_eq
        (mul_comm _ _)
      rw [show |1 - (1 - |y|)| = |y| by rw [show 1 - (1 - |y|) = |y| by ring, abs_abs]] at hconst
      calc ‖H y‖ ≤ |y| * (Real.exp t * C₀ / (1 + |y|) ^ 2) := hconst
        _ ≤ (1 + |y|) * (Real.exp t * C₀ / (1 + |y|) ^ 2) := by gcongr; linarith
        _ = Real.exp t * C₀ / (1 + |y|) := by
            have h1y : (0 : ℝ) < 1 + |y| := by positivity
            field_simp [h1y.ne']
    have htend_bound : Tendsto (fun R : ℝ ↦ 2 * (Real.exp t * C₀) * (1 + R)⁻¹) atTop (𝓝 0) := by
      simpa using (Tendsto.inv_tendsto_atTop
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul (2 * (Real.exp t * C₀))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_bound
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR0 : 0 ≤ R := (zero_le_one.trans hR₀1).trans hR
    have hpos := hH_abs R (by rwa [abs_of_nonneg hR0])
    have hneg := hH_abs (-R) (by rwa [abs_neg, abs_of_nonneg hR0])
    rw [abs_of_nonneg hR0] at hpos; rw [abs_neg, abs_of_nonneg hR0] at hneg; rw [sub_zero]
    exact ((norm_sub_le _ _).trans (add_le_add hpos hneg)).trans_eq (by ring)
  have hint_vert : Integrable (fun y : ℝ ↦ g ((1 : ℂ) + (y : ℂ) * Complex.I)) volume :=
    hF.verticalIntegrable_cexp_mul hσ₀ t
  have hint_Iic : IntegrableOn (fun τ : ℝ ↦
      g ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) (Set.Iic 0) :=
    (integrableOn_bentMellinInv_Iic hcont hbound hs).congr_fun
      (fun τ _ ↦ by dsimp only [g, t]; congr 3; rw [Complex.ofReal_neg]; ring) measurableSet_Iic
  have hint_Ici : IntegrableOn (fun τ : ℝ ↦
      g ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) (Set.Ici 0) :=
    (integrableOn_bentMellinInv_Ici hcont hbound hs).congr_fun
      (fun τ _ ↦ by dsimp only [g, t]; congr 3; rw [Complex.ofReal_neg]; ring) measurableSet_Ici
  have ht_rhs : Tendsto (fun R : ℝ ↦ H R - H (-R)) atTop
      (𝓝 (Complex.I * (∫ y : ℝ, g ((1 : ℂ) + (y : ℂ) * Complex.I)) -
        ((∫ τ in Set.Iic (0 : ℝ),
            g ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) +
         (∫ τ in Set.Ici (0 : ℝ),
            g ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I))))) :=
    (((intervalIntegral_tendsto_integral hint_vert tendsto_neg_atTop_atBot tendsto_id).const_mul
        _).sub
      ((intervalIntegral_tendsto_integral_Iic 0 hint_Iic tendsto_neg_atTop_atBot).add
        (by rw [integral_Ici_eq_integral_Ioi]
            exact intervalIntegral_tendsto_integral_Ioi 0
              (hint_Ici.mono_set Ioi_subset_Ici_self) tendsto_id))).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact (hdiff_H_all R hR).symm)
  have hlim_eq :
      Complex.I * (∫ y : ℝ, g ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ τ in Set.Iic (0 : ℝ),
          g ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I)) +
        (∫ τ in Set.Ici (0 : ℝ),
          g ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I)) :=
    sub_eq_zero.mp (tendsto_nhds_unique ht_rhs hH_tend)
  rw [bentMellinInv_apply, bromwichHalfPlaneReal_def, bromwichHalfPlane_def,
    verticalLineIntegral_def]
  have hL : ∫ τ in Set.Iic (0 : ℝ),
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I) =
      ∫ τ in Set.Iic (0 : ℝ),
        g ((1 : ℂ) + (τ : ℂ) + (τ : ℂ) * Complex.I) * ((1 : ℂ) + Complex.I) :=
    setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ by
      dsimp only [g, t]; congr 3; rw [Complex.ofReal_neg]; ring
  have hR : ∫ τ in Set.Ici (0 : ℝ),
      Complex.exp (-(Real.log s : ℂ) * ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I)) *
        F ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I) =
      ∫ τ in Set.Ici (0 : ℝ),
        g ((1 : ℂ) - (τ : ℂ) + (τ : ℂ) * Complex.I) * ((-1 : ℂ) + Complex.I) :=
    setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ by
      dsimp only [g, t]; congr 3; rw [Complex.ofReal_neg]; ring
  rw [hL, hR, ← hlim_eq, show (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (Complex.I * ∫ y : ℝ, g ((1 : ℂ) + (y : ℂ) * Complex.I)) =
    (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, g ((1 : ℂ) + (y : ℂ) * Complex.I) by
      field_simp [Complex.I_ne_zero]]; rfl

/-- Continuity of `meijerGDensity q a b` on $(0, 1)$ for all positive parameters $a_i, b_i > 0$. -/
theorem meijerGDensity_continuousOn_Ioo {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i) :
    ContinuousOn (meijerGDensity q a b) (Set.Ioo (0 : ℝ) 1) :=
  (continuousOn_bentMellinInv_Ioo (meijerGMellinKernel_continuous_bent ha hb)
    (meijerGMellinKernel_bent_poly_bound ha hb)).congr
    fun _ hs ↦ meijerGDensity_eq_of_mem_Ioo hs

/-- Borel measurability of `meijerGDensity q a b` on $\mathbb{R}$ for all $a_i, b_i > 0$. -/
theorem measurable_meijerGDensity {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i) :
    Measurable (meijerGDensity q a b) := by
  intro U hU
  have hcont := continuousOn_iff_continuous_domRestrict.mp (meijerGDensity_continuousOn_Ioo ha hb)
  have hmem : MeasurableSet (((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) ''
      ((Set.Ioo (0 : ℝ) 1).domRestrict (meijerGDensity q a b) ⁻¹' U)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr
      (hcont.measurable hU)
  have h1_eq : (Ioo (0 : ℝ) 1 ∩ meijerGDensity q a b ⁻¹' U) =
      (((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) ''
        ((Set.Ioo (0 : ℝ) 1).domRestrict (meijerGDensity q a b) ⁻¹' U)) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_image, Set.domRestrict_apply]
    constructor
    · rintro ⟨hx, hUx⟩; exact ⟨⟨x, hx⟩, hUx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hUy, rfl⟩; exact ⟨hy, hUy⟩
  have h2 : MeasurableSet ((Ioo (0 : ℝ) 1)ᶜ ∩ meijerGDensity q a b ⁻¹' U) := by
    by_cases h0 : (0 : ℝ) ∈ U
    · rw [show (Ioo (0 : ℝ) 1)ᶜ ∩ meijerGDensity q a b ⁻¹' U = (Ioo (0 : ℝ) 1)ᶜ from by
        ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by
          have hz := meijerGDensity_eq_zero_of_not_mem_Ioo (q := q) (a := a) (b := b) hx
          rw [mem_preimage, hz]; exact h0⟩⟩]
      exact measurableSet_Ioo.compl
    · rw [show (Ioo (0 : ℝ) 1)ᶜ ∩ meijerGDensity q a b ⁻¹' U = ∅ from by
        ext x; exact ⟨fun h ↦ by
          have hz := meijerGDensity_eq_zero_of_not_mem_Ioo (q := q) (a := a) (b := b) h.1
          have hmem := h.2; rw [mem_preimage, hz] at hmem; exact h0 hmem, False.elim⟩]
      exact MeasurableSet.empty
  rw [show meijerGDensity q a b ⁻¹' U = (Ioo (0 : ℝ) 1 ∩ meijerGDensity q a b ⁻¹' U) ∪
      ((Ioo (0 : ℝ) 1)ᶜ ∩ meijerGDensity q a b ⁻¹' U) by
    ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [hx]]
  exact (h1_eq ▸ hmem).union h2

end CauchyContourEquivalence

end Papers.arxiv_2607_02511
