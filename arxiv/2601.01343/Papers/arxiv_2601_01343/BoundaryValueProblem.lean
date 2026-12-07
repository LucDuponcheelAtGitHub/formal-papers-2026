module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Papers.arxiv_2601_01343.PrimalWellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-Order Euler–Poisson BVP, Erratum 1 Counterexample, and Theorem 1

Formalizes the optimality ODE `(\ref{EP})`–`(\ref{con})` and Theorem 1
of `arXiv:2601.01343v3` (with the inhomogeneous Green BVP solver and weak–classical bridge in
`GreenSolverAndRegularity`):

- **Euler–Poisson operator & product rule (`(\ref{F2g})`, `(\ref{final})`)**:
  `eulerPoissonLHS`, `eulerPoissonLHS_eq_deriv_twice`, and `IsDivergenceEulerPoissonOn`.
- **Erratum 1 counterexample (`main.tex:193, 254–258`)**: `literalFinal_homog_counterexample`
  constructs a concrete solution `g(x) = x ^ 2 * (1 - x) ^ 2 / 48` for constant weights
  `α ≡ 1, β ≡ 1` and multipliers `λ = 0, μ = 0` on `(0, 1)`: `g` satisfies `0 ≤ g ≤ 1`,
  all four homogeneous clamped boundary conditions, and literal `(\ref{final})` everywhere on
  `ℝ`, yet `g(1 / 2) = 1 / 768 ≠ 0`.
- **Repaired Theorem 1 (`homog_eulerPoisson_eq_zero`, `homog_eulerPoisson_classical_eq_zero`)**:
  follows the paper's affine-root dichotomy (`main.tex:259–274`) for `(2 α g'')'' = 0` under
  `α > 0` continuous on `[a, b]` and zero clamped data `g(a) = g(b) = g'(a) = g'(b) = 0`, plus
  uniqueness `eqOn_of_isDivergenceEulerPoissonOn`.

## Main declarations

* `Papers.arxiv_2601_01343.eulerPoissonLHS`,
  `Papers.arxiv_2601_01343.IsDivergenceEulerPoissonOn`: classical and divergence-form
  Euler–Poisson operators `(\ref{F2g})`–`(\ref{final})`.
* `Papers.arxiv_2601_01343.literalFinal_homog_counterexample`: Erratum 1 counterexample on
  `[0, 1]`.
* `Papers.arxiv_2601_01343.homog_eulerPoisson_eq_zero`,
  `Papers.arxiv_2601_01343.homog_eulerPoisson_classical_eq_zero`,
  `Papers.arxiv_2601_01343.eqOn_of_isDivergenceEulerPoissonOn`: repaired Theorem 1 and
  solution uniqueness.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eqs. `(\ref{EP})`–`(\ref{con})` (lines 174–200): `eulerPoissonLHS`,
    `IsDivergenceEulerPoissonOn`, `eulerPoissonLHS_eq_deriv_twice`.
  * Theorem 1 (`\label{exist_unique}`, lines 254–274): `homog_eulerPoisson_eq_zero`,
    `homog_eulerPoisson_classical_eq_zero`, `literalFinal_homog_counterexample`.

## Formalization Notes

Documents and repairs the literal inhomogeneous cross-reference in Theorem 1 (`main.tex:255`)
referencing `(\ref{final})` (whose RHS is `β - λ + μ`) instead of the homogeneous ODE with zero RHS
(`literalFinal_homog_counterexample` vs `homog_eulerPoisson_eq_zero`), and proves `(\ref{F2g})`–
`(\ref{final})` in divergence form requiring only `α ∈ C([a, b])` rather than `α ∈ C²([a, b])`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

/-! ### Euler–Poisson differential operator `(\ref{F2g})`–`(\ref{final})` and product rule -/

section EulerPoissonDef

/-- Classical 4th-order Euler–Poisson differential operator `(\ref{F2g})`–`(\ref{final})`:
`2 α'' g'' + 4 α' g⁽³⁾ + 2 α g⁽⁴⁾`. -/
def eulerPoissonLHS (α g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * iteratedDeriv 2 α x * iteratedDeriv 2 g x +
    4 * deriv α x * iteratedDeriv 3 g x + 2 * α x * iteratedDeriv 4 g x

/-- Divergence-form classical Euler–Poisson chain `(2 α g'')'' = rhs` on `Icc a b` with clamped
boundary data `bc = ((g(a), g(b)), (g'(a), g'(b)))`. -/
structure IsDivergenceEulerPoissonOn (a b : ℝ) (α rhs : ℝ → ℝ)
    (bc : (ℝ × ℝ) × (ℝ × ℝ)) (g g1 g2 q1 : ℝ → ℝ) : Prop where
  /-- Classical differentiability `g' = g1` on `[a, b]`. -/
  hg0 : ∀ x ∈ Icc a b, HasDerivWithinAt g (g1 x) (Icc a b) x
  /-- Classical differentiability `g1' = g2` on `[a, b]`. -/
  hg1 : ∀ x ∈ Icc a b, HasDerivWithinAt g1 (g2 x) (Icc a b) x
  /-- Classical differentiability `(2 α g2)' = q1` on `[a, b]`. -/
  hq0 : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t ↦ 2 * α t * g2 t) (q1 x) (Icc a b) x
  /-- Classical differentiability `q1' = rhs` on `[a, b]`. -/
  hq1 : ∀ x ∈ Icc a b, HasDerivWithinAt q1 (rhs x) (Icc a b) x
  /-- Boundary value at `a`. -/
  hga : g a = bc.1.1
  /-- Boundary value at `b`. -/
  hgb : g b = bc.1.2
  /-- Boundary derivative at `a`. -/
  hg1a : g1 a = bc.2.1
  /-- Boundary derivative at `b`. -/
  hg1b : g1 b = bc.2.2

/-- Product-rule expansion `(\ref{F2g})` on `(a, b)`: for `C²` weight `α` and `C⁴` curve `g`
on `(a, b)`, `(d/dx)² (2 α g'') = eulerPoissonLHS α g`. -/
theorem eulerPoissonLHS_eq_deriv_twice {a b : ℝ} {α g : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hg : ContDiffOn ℝ 4 g (Ioo a b))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t ↦ 2 * deriv α t * iteratedDeriv 2 g t + 2 * α t * iteratedDeriv 3 g t)
      (eulerPoissonLHS α g x) x ∧
    HasDerivAt (fun t ↦ 2 * α t * iteratedDeriv 2 g t)
      (2 * deriv α x * iteratedDeriv 2 g x + 2 * α x * iteratedDeriv 3 g x) x := by
  have hxN : Ioo a b ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hα0 : HasDerivAt α (deriv α x) x :=
    (((hα x hx).contDiffAt hxN).differentiableAt (by norm_num)).hasDerivAt
  have hα1_cd : ContDiffOn ℝ 1 (deriv α) (Ioo a b) :=
    hα.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hα1 : HasDerivAt (deriv α) (iteratedDeriv 2 α x) x := by
    have hda : DifferentiableAt ℝ (deriv α) x :=
      ((hα1_cd x hx).contDiffAt hxN).differentiableAt one_ne_zero
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hda.hasDerivAt
  have hg1_cd : ContDiffOn ℝ 3 (deriv g) (Ioo a b) :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg2_cd : ContDiffOn ℝ 2 (iteratedDeriv 2 g) (Ioo a b) := by
    have hcd := hg1_cd.deriv_of_isOpen isOpen_Ioo (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
    exact hcd.congr fun t _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hg3_cd : ContDiffOn ℝ 1 (iteratedDeriv 3 g) (Ioo a b) := by
    have hcd := hg2_cd.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact hcd.congr fun t _ ↦ by rw [iteratedDeriv_succ]
  have hg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    have hdg : DifferentiableAt ℝ (iteratedDeriv 2 g) x :=
      ((hg2_cd x hx).contDiffAt hxN).differentiableAt (by norm_num)
    simpa only [iteratedDeriv_succ] using hdg.hasDerivAt
  have hg3 : HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g x) x := by
    have hdg : DifferentiableAt ℝ (iteratedDeriv 3 g) x :=
      ((hg3_cd x hx).contDiffAt hxN).differentiableAt one_ne_zero
    simpa only [iteratedDeriv_succ] using hdg.hasDerivAt
  have hd1 : HasDerivAt (fun t ↦ 2 * α t * iteratedDeriv 2 g t)
      (2 * deriv α x * iteratedDeriv 2 g x + 2 * α x * iteratedDeriv 3 g x) x := by
    have hm := (hα0.const_mul 2).mul hg2
    exact hm.congr_deriv (by ring)
  have hd2 : HasDerivAt
      (fun t ↦ 2 * deriv α t * iteratedDeriv 2 g t + 2 * α t * iteratedDeriv 3 g t)
      (eulerPoissonLHS α g x) x := by
    have hm1 := (hα1.const_mul 2).mul hg2
    have hm2 := (hα0.const_mul 2).mul hg3
    refine (hm1.add hm2).congr_deriv ?_
    simp only [eulerPoissonLHS]
    ring
  exact ⟨hd2, hd1⟩

end EulerPoissonDef

/-! ### Erratum 1: Literal inhomogeneous `(\ref{final})` in Theorem 1 -/

section Erratum1Counterexample

/-- **Erratum 1 counterexample (`main.tex:193, 254–258`)**: Theorem 1
states that for `α > 0`, every solution of `(\ref{final})` (`2 α'' g'' + 4 α' g⁽³⁾ + 2 α g⁽⁴⁾
= β - λ + μ`) with zero clamped boundary conditions `g(0) = g(1) = g'(0) = g'(1) = 0` is
identically zero. For constant weights `α ≡ 1, β ≡ 1` and multipliers `λ = 0, μ = 0` on
`(0, 1)`, the smooth function `g(x) = x ^ 2 * (1 - x) ^ 2 / 48` satisfies `0 ≤ g ≤ 1`, all four
homogeneous clamped boundary conditions, and literal `(\ref{final})` everywhere on `ℝ`, yet
`g(1 / 2) = 1 / 768 ≠ 0`. -/
theorem literalFinal_homog_counterexample :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ 4 g ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ 1) ∧
      g 0 = 0 ∧ g 1 = 0 ∧ deriv g 0 = 0 ∧ deriv g 1 = 0 ∧
      (∀ x : ℝ, eulerPoissonLHS (fun _ ↦ 1) g x = 1 - 0 + 0) ∧
      g (1 / 2) ≠ 0 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2 / 48
  have hsmooth : ContDiff ℝ 4 g := by
    dsimp only [g]
    fun_prop
  have hpoly : g = fun x ↦ (x ^ 4 - 2 * x ^ 3 + x ^ 2) / 48 := by
    ext x
    dsimp only [g]
    ring
  have hd1 : deriv g = fun x ↦ (4 * x ^ 3 - 6 * x ^ 2 + 2 * x) / 48 := by
    ext x
    rw [hpoly]
    have h1 := ((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
      (hasDerivAt_pow 2 x)
    exact ((h1.div_const 48).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun x ↦ (12 * x ^ 2 - 12 * x + 2) / 48 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h1 := (((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
      ((hasDerivAt_id x).const_mul 2)
    exact ((h1.div_const 48).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 g = fun x ↦ (24 * x - 12) / 48 := by
    ext x
    rw [iteratedDeriv_succ, hd2]
    have h1 := (((hasDerivAt_pow 2 x).const_mul 12).sub ((hasDerivAt_id x).const_mul 12)).add
      (hasDerivAt_const x (2 : ℝ))
    exact ((h1.div_const 48).congr_deriv (by ring)).deriv
  have hd4 : iteratedDeriv 4 g = fun _ ↦ (1 / 2 : ℝ) := by
    ext x
    rw [iteratedDeriv_succ, hd3]
    have h1 := ((hasDerivAt_id x).const_mul 24).sub (hasDerivAt_const x (12 : ℝ))
    exact ((h1.div_const 48).congr_deriv (by ring)).deriv
  refine ⟨g, hsmooth, fun x hx ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun x ↦ ?_, ?_⟩
  · dsimp only [g]
    positivity
  · dsimp only [g]
    have h0 : 0 ≤ x := hx.1
    have h1 : x ≤ 1 := hx.2
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have h1x2 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [g]
  · simp [g]
  · rw [hd1]; norm_num
  · rw [hd1]; norm_num
  · simp only [eulerPoissonLHS, hd4]
    have ha1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := deriv_const x 1
    have ha2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simp
    rw [ha1, ha2]
    ring
  · norm_num [g]

end Erratum1Counterexample

/-! ### Repaired Theorem 1 and solution uniqueness -/

section HomogTheorem1

private lemma eq_const_of_hasDerivWithinAt_Icc_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · have hcont : ContinuousOn f (Icc a x) :=
      ContinuousOn.mono (fun t ht ↦ (hf t ht).continuousWithinAt) (Icc_subset_Icc_right hx.2)
    have hder : ∀ t ∈ Ioo a x, HasDerivAt f 0 t := by
      intro t ht
      have hmem : Icc a b ∈ 𝓝 t :=
        Filter.mem_of_superset (Ioo_mem_nhds ht.1 (ht.2.trans_le hx.2)) Ioo_subset_Icc_self
      exact (hf t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivAt hmem
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hax hcont hder
    have hdiv : (f x - f a) / (x - a) = 0 := by simpa using hc.symm
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 hdiv).resolve_right (sub_pos.2 hax).ne')

private lemma eq_integral_of_hasDerivWithinAt_Icc {a b : ℝ} {f φ : ℝ → ℝ}
    (hcontφ : Continuous φ) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (φ x) (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a + ∫ t in a..x, φ t := by
  intro x hx
  let F : ℝ → ℝ := fun s ↦ f s - ∫ t in a..s, φ t
  have hF : ∀ s ∈ Icc a b, HasDerivWithinAt F 0 (Icc a b) s := by
    intro s hs
    have hi : HasDerivAt (fun u ↦ ∫ t in a..u, φ t) (φ s) s :=
      intervalIntegral.integral_hasDerivAt_right (hcontφ.intervalIntegrable a s)
        (hcontφ.stronglyMeasurableAtFilter volume (𝓝 s)) hcontφ.continuousAt
    exact ((hf s hs).sub hi.hasDerivWithinAt).congr_deriv (sub_self _)
  have hconst := eq_const_of_hasDerivWithinAt_Icc_zero hF x hx
  have hFa : F a = f a := by simp [F]
  rw [hFa] at hconst
  dsimp only [F] at hconst
  linarith

private lemma integral_pos_of_pos_on_Ioo {c d : ℝ} (hcd : c < d) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc c d)) (hu_pos : ∀ t ∈ Ioo c d, 0 < u t) :
    0 < ∫ t in c..d, u t := by
  have hnn : ∀ t ∈ Ioc c d, 0 ≤ u t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with htd_eq | htd
    · rw [htd_eq]
      have hIcc : Icc c d ∈ 𝓝[<] d :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hcd) Ioo_subset_Icc_self
      have htend : Tendsto u (𝓝[<] d) (𝓝 (u d)) :=
        (hu_cont d ⟨hcd.le, le_rfl⟩).mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hIcc))
      have hev : ∀ᶠ s in 𝓝[<] d, 0 ≤ u s := by
        filter_upwards [Ioo_mem_nhdsLT hcd] with s hs
        exact (hu_pos s hs).le
      exact ge_of_tendsto htend hev
    · exact (hu_pos t ⟨ht.1, htd⟩).le
  have hmid : (c + d) / 2 ∈ Icc c d := ⟨by linarith, by linarith⟩
  have hmid_oo : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
  exact intervalIntegral.integral_pos hcd hu_cont hnn ⟨(c + d) / 2, hmid, hu_pos _ hmid_oo⟩

private lemma integral_neg_of_neg_on_Ioo {c d : ℝ} (hcd : c < d) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc c d)) (hu_neg : ∀ t ∈ Ioo c d, u t < 0) :
    ∫ t in c..d, u t < 0 := by
  have hpos := integral_pos_of_pos_on_Ioo hcd hu_cont.neg fun t ht ↦ neg_pos.2 (hu_neg t ht)
  change 0 < ∫ t in c..d, -u t at hpos
  rw [intervalIntegral.integral_neg] at hpos
  linarith

/-- **Repaired Theorem 1 (`\label{exist_unique}`, `main.tex:254–274`)**:
assume `α` is continuous and strictly positive on `[a, b]` (`a < b`). If `(2 α g'')'' = 0` on
`[a, b]` with homogeneous clamped boundary conditions `g(a) = g(b) = g'(a) = g'(b) = 0`, then
`g ≡ 0` on `[a, b]` (proved via the affine-root dichotomy on `(C₁ t + C₂) / (2 α(t))`). -/
theorem homog_eulerPoisson_eq_zero {a b : ℝ} (hab : a < b) {α g g1 g2 q1 : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < α x)
    (hsol : IsDivergenceEulerPoissonOn a b α 0 ((0, 0), (0, 0)) g g1 g2 q1) :
    ∀ x ∈ Icc a b, g x = 0 ∧ g1 x = 0 ∧ g2 x = 0 := by
  have hq1_const : ∀ x ∈ Icc a b, q1 x = q1 a :=
    eq_const_of_hasDerivWithinAt_Icc_zero hsol.hq1
  let C₁ : ℝ := q1 a
  have hm_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t ↦ 2 * α t * g2 t - C₁ * t) 0
      (Icc a b) x := by
    intro x hx
    have hc1 : HasDerivWithinAt (fun t ↦ C₁ * t) C₁ (Icc a b) x := by
      simpa using ((hasDerivWithinAt_id x (Icc a b)).const_mul C₁)
    have hsub := (hsol.hq0 x hx).sub hc1
    rwa [hq1_const x hx, sub_self] at hsub
  have hm_const : ∀ x ∈ Icc a b, 2 * α x * g2 x - C₁ * x = 2 * α a * g2 a - C₁ * a :=
    eq_const_of_hasDerivWithinAt_Icc_zero hm_deriv
  let C₂ : ℝ := 2 * α a * g2 a - C₁ * a
  let p : ℝ → ℝ := fun t ↦ (projIcc a b hab.le t : ℝ)
  have hp_cont : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hp_mem : ∀ t : ℝ, p t ∈ Icc a b := fun t ↦ (projIcc a b hab.le t).2
  have hp_eq : ∀ {t : ℝ}, t ∈ Icc a b → p t = t :=
    fun ht ↦ congrArg Subtype.val (projIcc_of_mem hab.le ht)
  let ψ : ℝ → ℝ := fun t ↦ (C₁ * p t + C₂) / (2 * α (p t))
  have hα_ext_pos : ∀ t : ℝ, 0 < 2 * α (p t) :=
    fun t ↦ mul_pos two_pos (hα_pos _ (hp_mem t))
  have hψ_cont : Continuous ψ := by
    refine Continuous.div (Continuous.add (continuous_const.mul hp_cont)
      continuous_const) (continuous_const.mul (hα_cont.comp_continuous hp_cont hp_mem))
      fun t ↦ (hα_ext_pos t).ne'
  have hψ_eq : ∀ x ∈ Icc a b, g2 x = ψ x := by
    intro x hx
    have h2 : 2 * α x * g2 x = C₁ * x + C₂ := by linarith [hm_const x hx]
    dsimp only [ψ]
    rw [hp_eq hx, eq_div_iff (mul_ne_zero two_ne_zero (hα_pos x hx).ne'), mul_comm]
    exact h2
  let Φ : ℝ → ℝ := fun x ↦ ∫ t in a..x, ψ t
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hψ_cont.intervalIntegrable x y) a
  have hΦ_eq_g1 : ∀ x ∈ Icc a b, g1 x = Φ x := by
    intro x hx
    have hg1_der : ∀ s ∈ Icc a b, HasDerivWithinAt g1 (ψ s) (Icc a b) s :=
      fun s hs ↦ (hψ_eq s hs) ▸ hsol.hg1 s hs
    have h := eq_integral_of_hasDerivWithinAt_Icc hψ_cont hg1_der x hx
    rw [hsol.hg1a, zero_add] at h
    exact h
  have hΦb : Φ b = 0 := by
    rw [← hΦ_eq_g1 b (right_mem_Icc.2 hab.le), hsol.hg1b]
  have hg_eq : ∀ x ∈ Icc a b, g x = ∫ s in a..x, Φ s := by
    intro x hx
    have hg_der : ∀ s ∈ Icc a b, HasDerivWithinAt g (Φ s) (Icc a b) s :=
      fun s hs ↦ (hΦ_eq_g1 s hs) ▸ hsol.hg0 s hs
    have h := eq_integral_of_hasDerivWithinAt_Icc hΦ_cont hg_der x hx
    rw [hsol.hga, zero_add] at h
    exact h
  have hGb : ∫ s in a..b, Φ s = 0 := by
    rw [← hg_eq b (right_mem_Icc.2 hab.le), hsol.hgb]
  have hC12 : C₁ = 0 ∧ C₂ = 0 := by
    by_contra hne
    have hlin_pos : ∀ c d : ℝ, c < d → (∀ t ∈ Ioo c d, 0 < C₁ * t + C₂) →
        Icc c d ⊆ Icc a b → 0 < ∫ t in c..d, ψ t := by
      intro c d hcd hpos hsub
      refine integral_pos_of_pos_on_Ioo hcd hψ_cont.continuousOn fun t ht ↦ ?_
      dsimp only [ψ]
      rw [hp_eq (hsub (Ioo_subset_Icc_self ht))]
      exact div_pos (hpos t ht) (mul_pos two_pos (hα_pos t (hsub (Ioo_subset_Icc_self ht))))
    have hlin_neg : ∀ c d : ℝ, c < d → (∀ t ∈ Ioo c d, C₁ * t + C₂ < 0) →
        Icc c d ⊆ Icc a b → ∫ t in c..d, ψ t < 0 := by
      intro c d hcd hneg hsub
      refine integral_neg_of_neg_on_Ioo hcd hψ_cont.continuousOn fun t ht ↦ ?_
      dsimp only [ψ]
      rw [hp_eq (hsub (Ioo_subset_Icc_self ht))]
      exact div_neg_of_neg_of_pos (hneg t ht)
        (mul_pos two_pos (hα_pos t (hsub (Ioo_subset_Icc_self ht))))
    by_cases hC1 : C₁ = 0
    · have hC2 : C₂ ≠ 0 := fun h ↦ hne ⟨hC1, h⟩
      rcases lt_or_gt_of_ne hC2 with hC2neg | hC2pos
      · have hlt := hlin_neg a b hab (fun t _ ↦ by rw [hC1, zero_mul, zero_add]; exact hC2neg)
          Subset.rfl
        exact absurd hlt (by linarith [hΦb])
      · have hgt := hlin_pos a b hab (fun t _ ↦ by rw [hC1, zero_mul, zero_add]; exact hC2pos)
          Subset.rfl
        exact absurd hgt (by linarith [hΦb])
    · let r₀ : ℝ := -C₂ / C₁
      have hfac : ∀ t : ℝ, C₁ * t + C₂ = C₁ * (t - r₀) := fun t ↦ by
        dsimp only [r₀]; field_simp [hC1]; ring
      rcases le_or_gt r₀ a with hra | har
      · rcases lt_or_gt_of_ne hC1 with hC1neg | hC1pos
        · have hlt := hlin_neg a b hab (fun t ht ↦ by
            rw [hfac]; exact mul_neg_of_neg_of_pos hC1neg (by linarith [ht.1])) Subset.rfl
          exact absurd hlt (by linarith [hΦb])
        · have hgt := hlin_pos a b hab (fun t ht ↦ by
            rw [hfac]; exact mul_pos hC1pos (by linarith [ht.1])) Subset.rfl
          exact absurd hgt (by linarith [hΦb])
      · rcases le_or_gt b r₀ with hbr | hrb
        · rcases lt_or_gt_of_ne hC1 with hC1neg | hC1pos
          · have hgt := hlin_pos a b hab (fun t ht ↦ by
              rw [hfac]; exact mul_pos_of_neg_of_neg hC1neg (by linarith [ht.2])) Subset.rfl
            exact absurd hgt (by linarith [hΦb])
          · have hlt := hlin_neg a b hab (fun t ht ↦ by
              rw [hfac]; exact mul_neg_of_pos_of_neg hC1pos (by linarith [ht.2])) Subset.rfl
            exact absurd hlt (by linarith [hΦb])
        · have hΦ_split : ∀ x ∈ Ioo a b, Φ x = -(∫ t in x..b, ψ t) := by
            intro x hx
            have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hψ_cont.intervalIntegrable a x) (hψ_cont.intervalIntegrable x b)
            have hΦbx : (∫ t in a..x, ψ t) + ∫ t in x..b, ψ t = Φ b := hadd
            dsimp only [Φ] at hΦbx ⊢
            linarith [hΦb]
          rcases lt_or_gt_of_ne hC1 with hC1neg | hC1pos
          · have hΦ_pos : ∀ x ∈ Ioo a b, 0 < Φ x := by
              intro x hx
              rcases le_or_gt x r₀ with hxr | hrx
              · exact hlin_pos a x hx.1 (fun t ht ↦ by
                  rw [hfac]; exact mul_pos_of_neg_of_neg hC1neg (by linarith [ht.2]))
                  (Icc_subset_Icc_right (hx.2.le))
              · rw [hΦ_split x hx]
                have hneg := hlin_neg x b hx.2 (fun t ht ↦ by
                  rw [hfac]; exact mul_neg_of_neg_of_pos hC1neg (by linarith [ht.1]))
                  (Icc_subset_Icc_left hx.1.le)
                linarith
            have hGpos := integral_pos_of_pos_on_Ioo hab hΦ_cont.continuousOn hΦ_pos
            linarith [hGb]
          · have hΦ_neg : ∀ x ∈ Ioo a b, Φ x < 0 := by
              intro x hx
              rcases le_or_gt x r₀ with hxr | hrx
              · exact hlin_neg a x hx.1 (fun t ht ↦ by
                  rw [hfac]; exact mul_neg_of_pos_of_neg hC1pos (by linarith [ht.2]))
                  (Icc_subset_Icc_right (hx.2.le))
              · rw [hΦ_split x hx]
                have hpos := hlin_pos x b hx.2 (fun t ht ↦ by
                  rw [hfac]; exact mul_pos hC1pos (by linarith [ht.1]))
                  (Icc_subset_Icc_left hx.1.le)
                linarith
            have hGneg := integral_neg_of_neg_on_Ioo hab hΦ_cont.continuousOn hΦ_neg
            linarith [hGb]
  have hψ0 : ∀ t : ℝ, ψ t = 0 := fun t ↦ by simp [ψ, hC12.1, hC12.2]
  have hΦ0 : ∀ x : ℝ, Φ x = 0 := fun x ↦ by simp [Φ, hψ0]
  intro x hx
  have hg2x : g2 x = 0 := by rw [hψ_eq x hx, hψ0]
  have hg1x : g1 x = 0 := by rw [hΦ_eq_g1 x hx, hΦ0]
  have hgx : g x = 0 := by rw [hg_eq x hx]; simp [hΦ0]
  exact ⟨hgx, hg1x, hg2x⟩

/-- Repaired Theorem 1 for `C²` weights `α > 0` and classical `C⁴` functions `g` on `[a, b]`
satisfying `eulerPoissonLHS α g = 0` on `(a, b)` and `g(a) = g(b) = g'(a) = g'(b) = 0`. -/
theorem homog_eulerPoisson_classical_eq_zero {a b : ℝ} (hab : a < b) {α g : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < α x)
    (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hode : ∀ x ∈ Ioo a b, eulerPoissonLHS α g x = 0)
    (hga : g a = 0) (hgb : g b = 0)
    (hg1a : derivWithin g (Icc a b) a = 0) (hg1b : derivWithin g (Icc a b) b = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let g1 : ℝ → ℝ := iteratedDerivWithin 1 g (Icc a b)
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 g (Icc a b)
  let g3 : ℝ → ℝ := iteratedDerivWithin 3 g (Icc a b)
  let g4 : ℝ → ℝ := iteratedDerivWithin 4 g (Icc a b)
  let α1 : ℝ → ℝ := iteratedDerivWithin 1 α (Icc a b)
  let α2 : ℝ → ℝ := iteratedDerivWithin 2 α (Icc a b)
  let q1 : ℝ → ℝ := fun x ↦ 2 * α1 x * g2 x + 2 * α x * g3 x
  have hg_der : ∀ m : ℕ, m < 4 → ∀ x ∈ Icc a b,
      HasDerivWithinAt (iteratedDerivWithin m g (Icc a b))
        (iteratedDerivWithin (m + 1) g (Icc a b) x) (Icc a b) x := by
    intro m hm x hx
    rw [iteratedDerivWithin_succ]
    exact (hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hu x hx).hasDerivWithinAt
  have hα_der : ∀ m : ℕ, m < 2 → ∀ x ∈ Icc a b,
      HasDerivWithinAt (iteratedDerivWithin m α (Icc a b))
        (iteratedDerivWithin (m + 1) α (Icc a b) x) (Icc a b) x := by
    intro m hm x hx
    rw [iteratedDerivWithin_succ]
    exact (hα.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hu x hx).hasDerivWithinAt
  have hg0' : ∀ x ∈ Icc a b, HasDerivWithinAt g (g1 x) (Icc a b) x := by
    simpa only [iteratedDerivWithin_zero] using hg_der 0 (by omega)
  have hg1' : ∀ x ∈ Icc a b, HasDerivWithinAt g1 (g2 x) (Icc a b) x := hg_der 1 (by omega)
  have hg2' : ∀ x ∈ Icc a b, HasDerivWithinAt g2 (g3 x) (Icc a b) x := hg_der 2 (by omega)
  have hg3' : ∀ x ∈ Icc a b, HasDerivWithinAt g3 (g4 x) (Icc a b) x := hg_der 3 (by omega)
  have hα0' : ∀ x ∈ Icc a b, HasDerivWithinAt α (α1 x) (Icc a b) x := by
    simpa only [iteratedDerivWithin_zero] using hα_der 0 (by omega)
  have hα1' : ∀ x ∈ Icc a b, HasDerivWithinAt α1 (α2 x) (Icc a b) x := hα_der 1 (by omega)
  have hq0' : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t ↦ 2 * α t * g2 t) (q1 x) (Icc a b) x :=
    fun x hx ↦ ((hα0' x hx).const_mul 2).mul (hg2' x hx)
  have hq1_lhs : ∀ x ∈ Icc a b,
      HasDerivWithinAt q1 (2 * α2 x * g2 x + 4 * α1 x * g3 x + 2 * α x * g4 x) (Icc a b) x :=
    fun x hx ↦ by
      have hm1 := ((hα1' x hx).const_mul 2).mul (hg2' x hx)
      have hm2 := ((hα0' x hx).const_mul 2).mul (hg3' x hx)
      exact (hm1.add hm2).congr_deriv (by ring)
  have hq1_eq_zero : ∀ x ∈ Icc a b, 2 * α2 x * g2 x + 4 * α1 x * g3 x + 2 * α x * g4 x = 0 := by
    let F : ℝ → ℝ := fun x ↦ 2 * α2 x * g2 x + 4 * α1 x * g3 x + 2 * α x * g4 x
    have hcont_rhs : ContinuousOn F (Icc a b) := by
      have hcα1 : ContinuousOn α1 (Icc a b) :=
        hα.continuousOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) ≤ 2) hu
      have hcα2 : ContinuousOn α2 (Icc a b) :=
        hα.continuousOn_iteratedDerivWithin (by norm_num : (2 : ℕ∞ω) ≤ 2) hu
      have hcg2 : ContinuousOn g2 (Icc a b) :=
        hg.continuousOn_iteratedDerivWithin (by norm_num : (2 : ℕ∞ω) ≤ 4) hu
      have hcg3 : ContinuousOn g3 (Icc a b) :=
        hg.continuousOn_iteratedDerivWithin (by norm_num : (3 : ℕ∞ω) ≤ 4) hu
      have hcg4 : ContinuousOn g4 (Icc a b) :=
        hg.continuousOn_iteratedDerivWithin (by norm_num : (4 : ℕ∞ω) ≤ 4) hu
      exact (((continuousOn_const.mul hcα2).mul hcg2).add
        ((continuousOn_const.mul hcα1).mul hcg3)).add
        ((continuousOn_const.mul hα.continuousOn).mul hcg4)
    let p : ℝ → ℝ := fun t ↦ (projIcc a b hab.le t : ℝ)
    have hp_cont : Continuous p := continuous_subtype_val.comp continuous_projIcc
    have hp_mem : ∀ t : ℝ, p t ∈ Icc a b := fun t ↦ (projIcc a b hab.le t).2
    have hp_eq : ∀ {t : ℝ}, t ∈ Icc a b → p t = t :=
      fun ht ↦ congrArg Subtype.val (projIcc_of_mem hab.le ht)
    have hIoo_zero : EqOn (fun x ↦ F (p x)) (fun _ ↦ 0) (Ioo a b) := by
      intro x hx
      have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
      dsimp only
      rw [hp_eq hxI]
      have hN : Icc a b ∈ 𝓝 x :=
        Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
      have hg_at : ContDiffAt ℝ 4 g x := (hg x hxI).contDiffAt hN
      have hα_at : ContDiffAt ℝ 2 α x := (hα x hxI).contDiffAt hN
      have heq_g2 : g2 x = iteratedDeriv 2 g x :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hg_at.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)) hxI
      have heq_g3 : g3 x = iteratedDeriv 3 g x :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hg_at.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)) hxI
      have heq_g4 : g4 x = iteratedDeriv 4 g x :=
        iteratedDerivWithin_eq_iteratedDeriv hu hg_at hxI
      have heq_α1 : α1 x = deriv α x := by
        simpa only [iteratedDeriv_one] using
          iteratedDerivWithin_eq_iteratedDeriv hu (hα_at.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hxI
      have heq_α2 : α2 x = iteratedDeriv 2 α x :=
        iteratedDerivWithin_eq_iteratedDeriv hu hα_at hxI
      dsimp only [F]
      rw [heq_g2, heq_g3, heq_g4, heq_α1, heq_α2]
      exact hode x hx
    have hclo := hIoo_zero.closure (hcont_rhs.comp_continuous hp_cont hp_mem) continuous_const
    rw [closure_Ioo hab.ne] at hclo
    intro x hx
    have hFx := hclo hx
    simpa only [hp_eq hx] using hFx
  have hsol : IsDivergenceEulerPoissonOn a b α 0 ((0, 0), (0, 0)) g g1 g2 q1 :=
    { hg0 := hg0'
      hg1 := hg1'
      hq0 := hq0'
      hq1 := fun x hx ↦ by
        simpa only [Pi.zero_apply, hq1_eq_zero x hx] using hq1_lhs x hx
      hga := hga
      hgb := hgb
      hg1a := by simpa only [g1, iteratedDerivWithin_one] using hg1a
      hg1b := by simpa only [g1, iteratedDerivWithin_one] using hg1b }
  exact fun x hx ↦ (homog_eulerPoisson_eq_zero hab hα.continuousOn hα_pos hsol x hx).1

/-- Global `ContDiff ℝ 4` specialization of `homog_eulerPoisson_classical_eq_zero`. -/
theorem homog_eulerPoisson_classical_eq_zero_of_contDiff {a b : ℝ} (hab : a < b) {α g : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < α x)
    (hg : ContDiff ℝ 4 g) (hode : ∀ x ∈ Ioo a b, eulerPoissonLHS α g x = 0)
    (hga : g a = 0) (hgb : g b = 0) (hg1a : deriv g a = 0) (hg1b : deriv g b = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  have hu := uniqueDiffOn_Icc hab
  have hda : derivWithin g (Icc a b) a = 0 := by
    have hd : HasDerivAt g (deriv g a) a :=
      (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt
    rw [hd.hasDerivWithinAt.derivWithin (hu.uniqueDiffWithinAt (left_mem_Icc.2 hab.le)), hg1a]
  have hdb : derivWithin g (Icc a b) b = 0 := by
    have hd : HasDerivAt g (deriv g b) b :=
      (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt
    rw [hd.hasDerivWithinAt.derivWithin (hu.uniqueDiffWithinAt (right_mem_Icc.2 hab.le)), hg1b]
  exact homog_eulerPoisson_classical_eq_zero hab hα hα_pos hg.contDiffOn hode hga hgb hda hdb

/-- Uniqueness of divergence-form Euler–Poisson boundary-value solutions on `[a, b]`. -/
theorem eqOn_of_isDivergenceEulerPoissonOn {a b : ℝ} (hab : a < b) {α rhs : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < α x)
    {bc : (ℝ × ℝ) × (ℝ × ℝ)} {g g1 g2 q1 g' g1' g2' q1' : ℝ → ℝ}
    (h1 : IsDivergenceEulerPoissonOn a b α rhs bc g g1 g2 q1)
    (h2 : IsDivergenceEulerPoissonOn a b α rhs bc g' g1' g2' q1') :
    ∀ x ∈ Icc a b, g x = g' x ∧ g1 x = g1' x ∧ g2 x = g2' x := by
  have hdiff : IsDivergenceEulerPoissonOn a b α 0 ((0, 0), (0, 0))
      (g - g') (g1 - g1') (g2 - g2') (q1 - q1') :=
    { hg0 := fun x hx ↦ (h1.hg0 x hx).sub (h2.hg0 x hx)
      hg1 := fun x hx ↦ (h1.hg1 x hx).sub (h2.hg1 x hx)
      hq0 := fun x hx ↦ ((h1.hq0 x hx).sub (h2.hq0 x hx)).congr
        (fun t _ ↦ by dsimp; ring) (by dsimp; ring)
      hq1 := fun x hx ↦ by
        simpa only [Pi.zero_apply, sub_self] using (h1.hq1 x hx).sub (h2.hq1 x hx)
      hga := by simp [h1.hga, h2.hga]
      hgb := by simp [h1.hgb, h2.hgb]
      hg1a := by simp [h1.hg1a, h2.hg1a]
      hg1b := by simp [h1.hg1b, h2.hg1b] }
  have hz := homog_eulerPoisson_eq_zero hab hα_cont hα_pos hdiff
  intro x hx
  have ⟨hx0, hx1, hx2⟩ := hz x hx
  exact ⟨sub_eq_zero.1 hx0, sub_eq_zero.1 hx1, sub_eq_zero.1 hx2⟩

end HomogTheorem1

end Papers.arxiv_2601_01343
