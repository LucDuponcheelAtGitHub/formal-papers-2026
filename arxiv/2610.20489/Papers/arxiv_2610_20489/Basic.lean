module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Preliminaries: Bilinear Pairing, Weak Principal-Value Lemma, and Calderón Commutators

This module formalizes Section 2.1 and Section 2.2 of Hernández, Mateu, and Prat
(`arXiv:2610.20489v3`):

* The bilinear pairing $\langle f, g \rangle = \int_{\mathbb{R}} f(x) g(x)\,dx$ without complex
  conjugation, its $L^2$ Cauchy–Schwarz bound, and operator norm characterization on
  $L^2(\mathbb{R})$.
* The antisymmetric difference bound $|f(y) g(x) - f(x) g(y)| \le c_{f,g} |x - y|$ (Eq. 2.1) and
  **Lemma 2** (`lem:weak`) identifying the $\varepsilon \to 0^+$ limit of truncated bilinear forms
  for antisymmetric kernels with $|K(x, y)| \le B / |x - y|$ and general gauges $\rho(x, y)$.
* The secant slope $q(x, y) = (A(x) - A(y)) / (x - y)$, the $n$-th Calderón commutator kernel
  $K_n(x, y) = q(x, y)^n / (x - y)$, the symmetric truncations $T_{A,n,\varepsilon}$, the
  associated bilinear form $t_n(f, g)$ (Eq. 2.2), and scaling/zero properties.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-! ### 1. Bilinear Pairing and Smooth Compactly Supported Test Functions -/

/-- Smooth compactly supported complex-valued test functions $C_c^\infty(\mathbb{R})$. -/
@[expose] def IsTestFunction (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

/-- Bilinear pairing $\langle f, g \rangle = \int_{\mathbb{R}} f(x) g(x)\,dx$ without complex
conjugation (Section 2.1). -/
@[expose] noncomputable def pairing (f g : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, f x * g x

theorem pairing_def (f g : ℝ → ℂ) :
    pairing f g = ∫ x : ℝ, f x * g x := rfl

/-- Bilinear pairing on $L^2(\mathbb{R})$ without complex conjugation. -/
@[expose] noncomputable def pairingLp (f g : Lp ℂ 2 (volume : Measure ℝ)) : ℂ :=
  ∫ x : ℝ, (f : ℝ → ℂ) x * (g : ℝ → ℂ) x

theorem pairingLp_def (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    pairingLp f g = ∫ x : ℝ, (f : ℝ → ℂ) x * (g : ℝ → ℂ) x := rfl

/-- Every $f \in C_c^\infty(\mathbb{R})$ belongs to $L^2(\mathbb{R})$. -/
theorem IsTestFunction.memLp_two {f : ℝ → ℂ} (hf : IsTestFunction f) :
    MemLp f 2 (volume : Measure ℝ) :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

/-- Every $f \in C_c^\infty(\mathbb{R})$ is integrable on $\mathbb{R}$. -/
theorem IsTestFunction.integrable {f : ℝ → ℂ} (hf : IsTestFunction f) :
    Integrable f (volume : Measure ℝ) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

/-- Canonical embedding of $C_c^\infty(\mathbb{R})$ into $L^2(\mathbb{R})$. -/
noncomputable def IsTestFunction.toLp {f : ℝ → ℂ} (hf : IsTestFunction f) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  hf.memLp_two.toLp f

/-- Almost everywhere agreement of `hf.toLp` with `f`. -/
theorem IsTestFunction.coeFn_toLp {f : ℝ → ℂ} (hf : IsTestFunction f) :
    (hf.toLp : ℝ → ℂ) =ᵐ[volume] f :=
  hf.memLp_two.coeFn_toLp

/-- The pairing on `Lp` agrees with the function pairing on $C_c^\infty(\mathbb{R})$. -/
theorem pairingLp_toLp {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    pairingLp hf.toLp hg.toLp = pairing f g := by
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private lemma memLp_conj_lp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ starRingEnd ℂ ((f : ℝ → ℂ) x)) 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp f

/-- Cauchy–Schwarz inequality for the unconjugated pairing on $L^2(\mathbb{R})$:
$\|\langle f, g \rangle\| \le \|f\|_2 \|g\|_2$. -/
theorem norm_pairingLp_le (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖pairingLp f g‖ ≤ ‖f‖ * ‖g‖ := by
  let fbar : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_conj_lp f).toLp (fun x ↦ starRingEnd ℂ ((f : ℝ → ℂ) x))
  have hfbar_ae : (fbar : ℝ → ℂ) =ᵐ[volume] fun x ↦ starRingEnd ℂ ((f : ℝ → ℂ) x) :=
    (memLp_conj_lp f).coeFn_toLp
  have hinner : inner ℂ fbar g = pairingLp f g := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfbar_ae] with x hx
    simp [hx, RCLike.inner_apply, mul_comm]
  have hnorm_fbar : ‖fbar‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfbar_ae]
    congr 1
    exact eLpNorm_congr_norm_ae (memLp_conj_lp f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (Filter.Eventually.of_forall fun x ↦ Complex.norm_conj _)
  rw [← hinner, ← hnorm_fbar]
  exact norm_inner_le_norm fbar g

/-- Operator norm bound from the unconjugated pairing on $L^2(\mathbb{R})$:
if $\|\langle T f, g \rangle\| \le B \|f\|_2 \|g\|_2$ for all $f, g \in L^2(\mathbb{R})$, then
$\|T\| \le B$. -/
theorem opNorm_le_of_pairingLp_bound
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ f g : Lp ℂ 2 (volume : Measure ℝ), ‖pairingLp (T f) g‖ ≤ B * ‖f‖ * ‖g‖) :
    ‖T‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound T hB fun f ↦ ?_
  by_cases hTf : T f = 0
  · rw [hTf, norm_zero]
    exact mul_nonneg hB (norm_nonneg f)
  · let g : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_conj_lp (T f)).toLp (fun x ↦ starRingEnd ℂ (((T f : ℝ → ℂ)) x))
    have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun x ↦ starRingEnd ℂ (((T f : ℝ → ℂ)) x) :=
      (memLp_conj_lp (T f)).coeFn_toLp
    have hnorm_g : ‖g‖ = ‖T f‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_ae]
      congr 1
      exact eLpNorm_congr_norm_ae (memLp_conj_lp (T f)).aestronglyMeasurable
        (Lp.aestronglyMeasurable (T f))
        (Filter.Eventually.of_forall fun x ↦ Complex.norm_conj _)
    have hpair : pairingLp (T f) g = ((‖T f‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : inner ℂ (T f) (T f) = pairingLp (T f) g := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
      rw [← h1, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have hsq : ‖T f‖ ^ 2 ≤ B * ‖f‖ * ‖T f‖ := by
      have h := hbound f g
      rw [hpair, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hnorm_g] at h
      exact h
    have hpos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
    nlinarith

/-! ### 2. Antisymmetric Difference Bound (Eq. 2.1) and Lemma 2 (`lem:weak`) -/

/-- Support radius for a compactly supported function on $\mathbb{R}$: a positive bound $R > 0$
such that $f(x) = 0$ whenever $|x| > R$. -/
theorem IsTestFunction.exists_support_radius {f : ℝ → ℂ} (hf : IsTestFunction f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R < |x| → f x = 0 := by
  obtain ⟨R, hRpos, hR⟩ := hf.2.exists_pos_le_norm
  exact ⟨R, hRpos, fun x hx ↦ hR x (by simpa [Real.norm_eq_abs] using hx.le)⟩

/-- Uniform Lipschitz bound on a smooth compactly supported function
$f : \mathbb{R} \to \mathbb{C}$: there exists $M \ge 0$ such that $\|f(x) - f(y)\| \le M |x - y|$
for all $x, y \in \mathbb{R}$. -/
theorem IsTestFunction.exists_lipschitz_const {f : ℝ → ℂ} (hf : IsTestFunction f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, ‖f x - f y‖ ≤ M * |x - y| := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hcont_fderiv : Continuous (fun x : ℝ ↦ ‖fderiv ℝ f x‖) :=
    (hf1.continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ := hcont_fderiv.bounded_above_of_compact_support (hf.2.fderiv (𝕜 := ℝ)).norm
  refine ⟨max M 0, le_max_right _ _, fun x y ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.1.differentiable (by simp)) z)
    (fun z _ ↦ (by simpa using hM z : ‖fderiv ℝ f z‖ ≤ M).trans (le_max_left _ _))
    convex_univ (mem_univ y) (mem_univ x)

/-- Uniform sup-norm bound for a smooth compactly supported function on $\mathbb{R}$. -/
theorem IsTestFunction.exists_sup_const {f : ℝ → ℂ} (hf : IsTestFunction f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
  exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩

/-- Equation (2.1) (`eq:D`): for $f, g \in C_c^\infty(\mathbb{R})$, there exist $c_{f,g} \ge 0$ and
$R > 0$ such that $f(y) g(x) - f(x) g(y) = 0$ outside $[-R, R] \times [-R, R]$ and
$\|f(y) g(x) - f(x) g(y)\| \le c_{f,g} |x - y|$ for all $x, y \in \mathbb{R}$. -/
theorem exists_antisymm_diff_bound {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    ∃ (c R : ℝ), 0 ≤ c ∧ 0 < R ∧
      (∀ x y : ℝ, (R < |x| ∨ R < |y|) → f y * g x - f x * g y = 0) ∧
      (∀ x y : ℝ, ‖f y * g x - f x * g y‖ ≤ c * |x - y|) := by
  obtain ⟨Rf, hRf0, hRf⟩ := hf.exists_support_radius
  obtain ⟨Rg, hRg0, hRg⟩ := hg.exists_support_radius
  obtain ⟨Mf, hMf0, hMf⟩ := hf.exists_sup_const
  obtain ⟨Mg, hMg0, hMg⟩ := hg.exists_sup_const
  obtain ⟨Lf, hLf0, hLf⟩ := hf.exists_lipschitz_const
  obtain ⟨Lg, hLg0, hLg⟩ := hg.exists_lipschitz_const
  refine ⟨Mf * Lg + Mg * Lf, max Rf Rg, by positivity, lt_max_of_lt_left hRf0, ?_, ?_⟩
  · intro x y hxy
    rcases hxy with hx | hy
    · rw [hRf x (lt_of_le_of_lt (le_max_left _ _) hx),
        hRg x (lt_of_le_of_lt (le_max_right _ _) hx)]
      ring
    · rw [hRf y (lt_of_le_of_lt (le_max_left _ _) hy),
        hRg y (lt_of_le_of_lt (le_max_right _ _) hy)]
      ring
  · intro x y
    have hid : f y * g x - f x * g y = f y * (g x - g y) - g y * (f x - f y) := by ring
    rw [hid]
    calc ‖f y * (g x - g y) - g y * (f x - f y)‖
        ≤ ‖f y * (g x - g y)‖ + ‖g y * (f x - f y)‖ := norm_sub_le _ _
      _ = ‖f y‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by rw [norm_mul, norm_mul]
      _ ≤ Mf * (Lg * |x - y|) + Mg * (Lf * |x - y|) :=
          add_le_add (mul_le_mul (hMf y) (hLg x y) (norm_nonneg _) hMf0)
            (mul_le_mul (hMg y) (hLf x y) (norm_nonneg _) hMg0)
      _ = (Mf * Lg + Mg * Lf) * |x - y| := by ring

/-- Hypothesis bundle for an antisymmetric size-controlled kernel $K$ and symmetric gauge $\rho$
as in Lemma 2 (`lem:weak`). -/
structure WeakKernelData (K : ℝ → ℝ → ℂ) (ρ : ℝ → ℝ → ℝ) where
  /-- Size constant $B \ge 0$ in $|K(x, y)| \le B / |x - y|$. -/
  B : ℝ
  /-- Lipschitz gauge constant $L > 0$ in $\rho(x, y) \le L |x - y|$. -/
  L : ℝ
  hB : 0 ≤ B
  hL : 0 < L
  K_meas : Measurable (Function.uncurry K)
  K_antisymm : ∀ x y : ℝ, x ≠ y → K y x = -K x y
  K_bound : ∀ x y : ℝ, x ≠ y → ‖K x y‖ ≤ B / |x - y|
  ρ_meas : Measurable (Function.uncurry ρ)
  ρ_symm : ∀ x y : ℝ, ρ y x = ρ x y
  ρ_diag : ∀ x : ℝ, ρ x x = 0
  ρ_pos : ∀ x y : ℝ, x ≠ y → 0 < ρ x y
  ρ_le : ∀ x y : ℝ, x ≠ y → ρ x y ≤ L * |x - y|

private lemma ae_prod_ne_volume :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ p.2 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  exact Filter.Eventually.of_forall fun x ↦ (Measure.ae_ne volume x).mono fun _ hy ↦ hy.symm

/-- Absolute integrability of the symmetrized kernel pairing
$(x, y) \mapsto K(x, y) (f(y) g(x) - f(x) g(y))$ on $\mathbb{R}^2$ (Lemma 2, second assertion). -/
theorem WeakKernelData.integrable_symm_diff {K : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ → ℝ}
    (h : WeakKernelData K ρ) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2))
      (volume.prod volume) := by
  obtain ⟨c, R, hc0, hR0, hsupp, hdiff⟩ := exists_antisymm_diff_bound hf hg
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_fin : (volume.prod volume) S < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hdom : Integrable (S.indicator fun _ : ℝ × ℝ ↦ h.B * c) (volume.prod volume) :=
    (integrableOn_const (C := h.B * c) hS_fin.ne).integrable_indicator hS_meas
  have hmeas_fn : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ K p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2)) (volume.prod volume) := by
    refine h.K_meas.aestronglyMeasurable.mul ?_
    exact (((hf.1.continuous.comp continuous_snd).mul (hg.1.continuous.comp continuous_fst)).sub
      ((hf.1.continuous.comp continuous_fst).mul (hg.1.continuous.comp continuous_snd)))
      |>.aestronglyMeasurable
  refine hdom.mono' hmeas_fn ?_
  filter_upwards [ae_prod_ne_volume] with ⟨x, y⟩ hxy
  dsimp only
  by_cases hp : (x, y) ∈ S
  · rw [indicator_of_mem hp, norm_mul]
    have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    calc ‖K x y‖ * ‖f y * g x - f x * g y‖
        ≤ (h.B / |x - y|) * (c * |x - y|) :=
          mul_le_mul (h.K_bound x y hxy) (hdiff x y) (norm_nonneg _) (div_nonneg h.hB habs.le)
      _ = h.B * c := by field_simp [habs.ne']
  · rw [indicator_of_notMem hp]
    have hout : R < |x| ∨ R < |y| := by
      simp only [S, mem_prod, mem_Icc] at hp
      by_contra hnot
      push Not at hnot
      exact hp ⟨⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩⟩
    rw [hsupp x y hout, mul_zero, norm_zero]

/-- Absolute integrability of the $\varepsilon$-truncated kernel pairing
$(x, y) \mapsto \mathbf{1}_{\{\rho(x, y) > \varepsilon\}} K(x, y) f(y) g(x)$ on $\mathbb{R}^2$. -/
theorem WeakKernelData.integrable_truncated {K : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ → ℝ}
    (h : WeakKernelData K ρ) {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ}
    (hf : IsTestFunction f) (hg : IsTestFunction g) :
    Integrable
      ({p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1)
      (volume.prod volume) := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ε < ρ p.1 p.2}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const h.ρ_meas
  have hfg_int : Integrable (fun p : ℝ × ℝ ↦ (h.B * h.L / ε) * (‖g p.1‖ * ‖f p.2‖))
      (volume.prod volume) :=
    (hg.integrable.norm.mul_prod hf.integrable.norm).const_mul (h.B * h.L / ε)
  have hmeas_fn : AEStronglyMeasurable
      (E.indicator fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1)
        (volume.prod volume) :=
      (h.K_meas.aestronglyMeasurable.mul
        (hf.1.continuous.comp continuous_snd).aestronglyMeasurable).mul
        (hg.1.continuous.comp continuous_fst).aestronglyMeasurable
    exact hm.indicator hE_meas
  refine hfg_int.mono' hmeas_fn (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only
  by_cases hp : (x, y) ∈ E
  · rw [indicator_of_mem hp]
    have hxy : x ≠ y := by
      intro hEq; subst hEq; rw [mem_ofPred_eq, h.ρ_diag] at hp; linarith
    have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hρ_gt : ε < ρ x y := hp
    have hρ_le : ρ x y ≤ h.L * |x - y| := h.ρ_le x y hxy
    have hinv : 1 / |x - y| ≤ h.L / ε := by
      rw [div_le_div_iff₀ habs hε]
      linarith
    calc ‖K x y * f y * g x‖
        = ‖K x y‖ * (‖g x‖ * ‖f y‖) := by
          rw [norm_mul, norm_mul]; ring
      _ ≤ (h.B / |x - y|) * (‖g x‖ * ‖f y‖) :=
          mul_le_mul_of_nonneg_right (h.K_bound x y hxy) (by positivity)
      _ = (h.B * (1 / |x - y|)) * (‖g x‖ * ‖f y‖) := by ring
      _ ≤ (h.B * (h.L / ε)) * (‖g x‖ * ‖f y‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv h.hB) (by positivity)
      _ = (h.B * h.L / ε) * (‖g x‖ * ‖f y‖) := by ring
  · rw [indicator_of_notMem hp, norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg h.hB h.hL.le) hε.le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Symmetrization identity for $\varepsilon$-truncated integrals (Lemma 2, display 2):
for every $\varepsilon > 0$,
$\iint_{\rho(x,y) > \varepsilon} K(x,y) f(y) g(x)\,dx\,dy =
\frac{1}{2} \iint_{\rho(x,y) > \varepsilon} K(x,y)(f(y) g(x) - f(x) g(y))\,dx\,dy$. -/
theorem WeakKernelData.truncated_integral_eq_half_symm {K : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ → ℝ}
    (h : WeakKernelData K ρ) {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ}
    (hf : IsTestFunction f) (hg : IsTestFunction g) :
    (∫ p : ℝ × ℝ, {p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator
        (fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1) p ∂(volume.prod volume)) =
      (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, {p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator
        (fun p : ℝ × ℝ ↦ K p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2)) p
        ∂(volume.prod volume) := by
  let H : ℝ × ℝ → ℂ :=
    {p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1
  let Hswap : ℝ × ℝ → ℂ := fun p : ℝ × ℝ ↦ H p.swap
  have hH_int : Integrable H (volume.prod volume) := h.integrable_truncated hε hf hg
  have hswap_int : Integrable Hswap (volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_of_integrable
      hH_int
  have hswap_eq : (∫ p : ℝ × ℝ, Hswap p ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
      (Homeomorph.prodComm ℝ ℝ).measurableEmbedding H
  have hsum : ∀ p : ℝ × ℝ, H p + Hswap p =
      {p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator
        (fun p : ℝ × ℝ ↦ K p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2)) p := by
    rintro ⟨x, y⟩
    by_cases hp : ε < ρ x y
    · have hxy : x ≠ y := by
        intro hEq; subst hEq; rw [h.ρ_diag] at hp; linarith
      have hp' : ε < ρ y x := by rwa [h.ρ_symm]
      simp only [H, Hswap, Prod.swap_prod_mk,
        indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | ε < ρ p.1 p.2} from hp),
        indicator_of_mem (show (y, x) ∈ {p : ℝ × ℝ | ε < ρ p.1 p.2} from hp'),
        h.K_antisymm x y hxy]
      ring
    · have hp' : ¬ ε < ρ y x := by rwa [h.ρ_symm]
      simp only [H, Hswap, Prod.swap_prod_mk,
        indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | ε < ρ p.1 p.2} from hp),
        indicator_of_notMem (show (y, x) ∉ {p : ℝ × ℝ | ε < ρ p.1 p.2} from hp'),
        add_zero]
  have hadd : (∫ p : ℝ × ℝ, H p ∂(volume.prod volume)) +
      ∫ p : ℝ × ℝ, Hswap p ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, (H p + Hswap p) ∂(volume.prod volume) :=
    (integral_add hH_int hswap_int).symm
  rw [hswap_eq] at hadd
  simp_rw [hsum] at hadd
  linear_combination (1 / 2 : ℂ) * hadd

/-- **Lemma 2 (`lem:weak`)**: Under the hypotheses of `WeakKernelData K ρ`, for every
$f, g \in C_c^\infty(\mathbb{R})$,
$$
\lim_{\varepsilon \to 0^+}
  \iint_{\rho(x, y) > \varepsilon} K(x, y) f(y) g(x)\,dx\,dy
  = \frac{1}{2} \iint_{\mathbb{R}^2} K(x, y) \bigl(f(y) g(x) - f(x) g(y)\bigr)\,dx\,dy.
$$ -/
theorem WeakKernelData.tendsto_truncated_bilinear {K : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ → ℝ}
    (h : WeakKernelData K ρ) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    Tendsto
      (fun ε : ℝ ↦ ∫ p : ℝ × ℝ, {p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator
        (fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1) p ∂(volume.prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℂ) * ∫ p : ℝ × ℝ,
        K p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume))) := by
  let G : ℝ × ℝ → ℂ := fun p : ℝ × ℝ ↦ K p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2)
  have hG_int : Integrable G (volume.prod volume) := h.integrable_symm_diff hf hg
  have hE_meas : ∀ ε : ℝ, MeasurableSet {p : ℝ × ℝ | ε < ρ p.1 p.2} :=
    fun ε ↦ measurableSet_lt measurable_const h.ρ_meas
  have hdom_conv : Tendsto
      (fun ε : ℝ ↦ ∫ p : ℝ × ℝ, {p : ℝ × ℝ | ε < ρ p.1 p.2}.indicator G p
        ∂(volume.prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, G p ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ ↦ ‖G p‖)
      (Filter.Eventually.of_forall fun ε ↦ hG_int.aestronglyMeasurable.indicator (hE_meas ε))
      (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun p ↦
        norm_indicator_le_norm_self _ _)
      hG_int.norm ?_
    filter_upwards [ae_prod_ne_volume] with ⟨x, y⟩ hxy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (h.ρ_pos x y hxy)] with ε hε
    exact (indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | ε < ρ p.1 p.2} from hε.2) G).symm
  refine (hdom_conv.const_mul (1 / 2 : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (h.truncated_integral_eq_half_symm hε hf hg).symm

/-! ### 3. Calderón Commutator Kernels, Truncations, and Bilinear Form (Section 2.2) -/

/-- Secant slope $q(x, y) = \frac{A(x) - A(y)}{x - y}$
(totalized to $0$ on the diagonal $x = y$). -/
@[expose] noncomputable def secantSlope (A : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (A x - A y) / (x - y)

theorem secantSlope_def (A : ℝ → ℝ) (x y : ℝ) :
    secantSlope A x y = (A x - A y) / (x - y) := rfl

/-- The secant slope is symmetric: $q(y, x) = q(x, y)$. -/
theorem secantSlope_symm (A : ℝ → ℝ) (x y : ℝ) :
    secantSlope A y x = secantSlope A x y := by
  simp only [secantSlope]
  rw [← neg_sub (A x) (A y), ← neg_sub x y, neg_div_neg_eq]

/-- For an $L$-Lipschitz function $A : \mathbb{R} \to \mathbb{R}$, $|q(x, y)| \le L$ everywhere. -/
theorem abs_secantSlope_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) (x y : ℝ) :
    |secantSlope A x y| ≤ L := by
  by_cases hxy : x = y
  · subst hxy; simp [secantSlope]
  · simp only [secantSlope, abs_div]
    rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
    simpa [Real.dist_eq] using hA.dist_le_mul x y

/-- Kernel of the $n$-th Calderón commutator (Section 2.2):
$K_n(x, y) = \frac{q(x, y)^n}{x - y}$ (totalized to $0$ on $x = y$). -/
@[expose] noncomputable def calderonKernel (A : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℂ :=
  ((secantSlope A x y : ℂ) ^ n) / ((x - y : ℝ) : ℂ)

theorem calderonKernel_def (A : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    calderonKernel A n x y = ((secantSlope A x y : ℂ) ^ n) / ((x - y : ℝ) : ℂ) := rfl

/-- Antisymmetry of the Calderón commutator kernel: $K_n(y, x) = -K_n(x, y)$. -/
theorem calderonKernel_antisymm (A : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    calderonKernel A n y x = -calderonKernel A n x y := by
  simp only [calderonKernel, secantSlope_symm]
  rw [← neg_sub x y, Complex.ofReal_neg, div_neg]

/-- Size bound on the $n$-th Calderón commutator kernel for $L$-Lipschitz $A$:
$\|K_n(x, y)\| \le L^n / |x - y|$ for $x \ne y$. -/
theorem norm_calderonKernel_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) (n : ℕ)
    {x y : ℝ} (hxy : x ≠ y) :
    ‖calderonKernel A n x y‖ ≤ (L : ℝ) ^ n / |x - y| := by
  simp only [calderonKernel, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact abs_secantSlope_le hA x y

/-- Measurability of the Calderón commutator kernel $K_n$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_calderonKernel {A : ℝ → ℝ} (hA : Continuous A) (n : ℕ) :
    Measurable (Function.uncurry (calderonKernel A n)) := by
  have hq : Measurable (fun p : ℝ × ℝ ↦ secantSlope A p.1 p.2) :=
    ((hA.comp continuous_fst).sub (hA.comp continuous_snd)).measurable.div
      (continuous_fst.sub continuous_snd).measurable
  exact ((Complex.continuous_ofReal.measurable.comp hq).pow_const n).div
    (Complex.continuous_ofReal.measurable.comp (continuous_fst.sub continuous_snd).measurable)

/-- `WeakKernelData` instance for $K_n$ and Euclidean distance $\rho(x, y) = |x - y|$. -/
noncomputable def calderonWeakKernelData {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) (n : ℕ) :
    WeakKernelData (calderonKernel A n) (fun x y : ℝ ↦ |x - y|) where
  B := (L : ℝ) ^ n
  L := 1
  hB := by positivity
  hL := zero_lt_one
  K_meas := measurable_calderonKernel hA.continuous n
  K_antisymm := fun x y _ ↦ calderonKernel_antisymm A n x y
  K_bound := fun x y hxy ↦ norm_calderonKernel_le hA n hxy
  ρ_meas := (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  ρ_symm := fun x y ↦ abs_sub_comm y x
  ρ_diag := fun x ↦ by simp
  ρ_pos := fun x y hxy ↦ abs_pos.mpr (sub_ne_zero.mpr hxy)
  ρ_le := fun x y _ ↦ by simp

/-- Symmetrically truncated $n$-th Calderón commutator operator (Section 2.2):
$T_{A, n, \varepsilon} f(x) = \int_{|x - y| > \varepsilon} K_n(x, y) f(y)\,dy$. -/
noncomputable def truncatedCalderonOp (A : ℝ → ℝ) (n : ℕ) (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in {y : ℝ | ε < |x - y|}, calderonKernel A n x y * f y

/-- Bilinear form $t_n(f, g)$ associated with the $n$-th Calderón commutator (Eq. 2.2):
$t_n(f, g) = \frac{1}{2} \iint_{\mathbb{R}^2} K_n(x, y) (f(y) g(x) - f(x) g(y))\,dx\,dy$. -/
@[expose] noncomputable def calderonBilinearForm (A : ℝ → ℝ) (n : ℕ) (f g : ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ p : ℝ × ℝ,
    calderonKernel A n p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume)

theorem calderonBilinearForm_def (A : ℝ → ℝ) (n : ℕ) (f g : ℝ → ℂ) :
    calderonBilinearForm A n f g =
      (1 / 2 : ℂ) * ∫ p : ℝ × ℝ,
        calderonKernel A n p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume) := rfl

/-- Absolute integrability of the integrand defining $t_n(f, g)$
for $f, g \in C_c^\infty(\mathbb{R})$. -/
theorem integrable_calderonBilinearForm {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) (n : ℕ)
    {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    Integrable (fun p : ℝ × ℝ ↦ calderonKernel A n p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2))
      (volume.prod volume) :=
  (calderonWeakKernelData hA n).integrable_symm_diff hf hg

/-- Truncated pairing $\langle T_{A, n, \varepsilon} f, g \rangle$ expressed as a product integral
over $\{|x - y| > \varepsilon\}$. -/
theorem pairing_truncatedCalderonOp_eq {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    pairing (truncatedCalderonOp A n ε f) g =
      ∫ p : ℝ × ℝ, {p : ℝ × ℝ | ε < |p.1 - p.2|}.indicator
        (fun p : ℝ × ℝ ↦ calderonKernel A n p.1 p.2 * f p.2 * g p.1) p
        ∂(volume.prod volume) := by
  let H : ℝ × ℝ → ℂ := {p : ℝ × ℝ | ε < |p.1 - p.2|}.indicator
    fun p : ℝ × ℝ ↦ calderonKernel A n p.1 p.2 * f p.2 * g p.1
  have hH_int : Integrable H (volume.prod volume) :=
    (calderonWeakKernelData hA n).integrable_truncated hε hf hg
  rw [integral_prod H hH_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsec : ∀ y : ℝ, H (x, y) = ({y : ℝ | ε < |x - y|}.indicator
      (fun y : ℝ ↦ calderonKernel A n x y * f y) y) * g x := by
    intro y
    by_cases hy : ε < |x - y|
    · simp [H, hy]
    · simp [H, hy]
  simp_rw [hsec]
  rw [integral_mul_const, truncatedCalderonOp]
  congr 1
  have hmeas_set : MeasurableSet {y : ℝ | ε < |x - y|} :=
    (isOpen_lt continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  exact (integral_indicator (E := ℂ) (μ := volume) hmeas_set).symm

/-- Convergence of the truncated commutator pairings $\langle T_{A, n, \varepsilon} f, g \rangle$ to
$t_n(f, g)$ as $\varepsilon \to 0^+$ (Section 2.2, display 3). -/
theorem tendsto_pairing_truncatedCalderonOp {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) (n : ℕ)
    {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    Tendsto (fun ε : ℝ ↦ pairing (truncatedCalderonOp A n ε f) g)
      (𝓝[>] (0 : ℝ)) (𝓝 (calderonBilinearForm A n f g)) := by
  refine ((calderonWeakKernelData hA n).tendsto_truncated_bilinear hf hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (pairing_truncatedCalderonOp_eq hA n hε hf hg).symm

/-- Vanishing for $0$-Lipschitz (constant) $A$ when $n \ge 1$ (Section 1, line 173). -/
theorem calderonBilinearForm_of_lipschitzZero {A : ℝ → ℝ} (hA : LipschitzWith 0 A)
    {n : ℕ} (hn : 1 ≤ n) (f g : ℝ → ℂ) :
    calderonBilinearForm A n f g = 0 := by
  have hq0 : ∀ x y : ℝ, secantSlope A x y = 0 := fun x y ↦ by
    have h := abs_secantSlope_le hA x y
    simpa using h
  have hK0 : ∀ x y : ℝ, calderonKernel A n x y = 0 := fun x y ↦ by
    simp [calderonKernel, hq0 x y, Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn)]
  simp [calderonBilinearForm, hK0]

/-- Homogeneity under scalar multiplication $A \mapsto c \cdot A$ (Section 1, line 173):
$t_{c A, n}(f, g) = c^n t_{A, n}(f, g)$. -/
theorem calderonBilinearForm_const_mul (A : ℝ → ℝ) (c : ℝ) (n : ℕ) (f g : ℝ → ℂ) :
    calderonBilinearForm (fun x ↦ c * A x) n f g =
      (c : ℂ) ^ n * calderonBilinearForm A n f g := by
  have hq : ∀ x y : ℝ, secantSlope (fun t ↦ c * A t) x y = c * secantSlope A x y := fun x y ↦ by
    simp only [secantSlope]
    ring
  have hK : ∀ x y : ℝ, calderonKernel (fun t ↦ c * A t) n x y =
      (c : ℂ) ^ n * calderonKernel A n x y := fun x y ↦ by
    simp only [calderonKernel, hq, Complex.ofReal_mul, mul_pow]
    ring
  simp only [calderonBilinearForm, hK]
  have hpull : (∫ p : ℝ × ℝ,
      ((c : ℂ) ^ n * calderonKernel A n p.1 p.2) * (f p.2 * g p.1 - f p.1 * g p.2)
      ∂(volume.prod volume)) =
      (c : ℂ) ^ n * ∫ p : ℝ × ℝ,
        calderonKernel A n p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    congr 1; ext p; ring
  rw [hpull]
  ring

end Papers.arxiv_2610_20489
