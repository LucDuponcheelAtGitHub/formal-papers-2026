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

public import Papers.arxiv_2603_23424.StieltjesMeasureUnique
public import Papers.arxiv_2603_23424.WeightedL2
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Algebra.Polynomial

/-!
# Jacobi Operator Realization and Weyl Function Identity for $\mathcal G_p$

Formalizes the monic orthogonal polynomials $\{P_n^{(p)}\}_{n \ge 0}$, three-term recurrence
`\eqref{eq:three-term}`, bounded self-adjoint half-line Jacobi operator $J_p$
(`\label{def:jacobi}`), exact spectral support $\sigma(J_p) = [0, \zeta_c^{-2}]$, and the Weyl
$m$-function resolvent identity `\eqref{eq:weyl}` (`\label{thm:weyl}`) in Section
`\ref{sec:regime-2}` of `arXiv:2603.23424v2`.

## Main declarations

* Monic orthogonal polynomials and recurrence (`\label{def:jacobi}`, `\eqref{eq:three-term}`):
  `gpMonicOrthPoly`, `gpOrthNormSq`, `isMonicOrthogonalOn_gp`,
  `integral_gpMonicOrthPoly_mul_gpProbMeasure`, `gpJacobiDiag`, `gpJacobiOffDiag`,
  `gpMonicOrthPoly_three_term`, `gpMonicOrthPoly_three_term_eval`,
  `gpJacobiDiag_mem_Icc`, `gpJacobiOffDiag_mem_Icc`.
* Canonical Jacobi operator on `L2Nat` (`\label{def:jacobi}`):
  `gpJacobiOffDiagLp`, `gpJacobiDiagLp`, `gpJacobiOp`, `isSelfAdjoint_gpJacobiOp`,
  `gpJacobiOp_l2Basis`, `inner_l2Basis_gpJacobiOp`.
* Spectral multiplication model, exact spectrum, and Weyl identity (`\label{thm:weyl}`,
  `\eqref{eq:weyl}`): `gpOrthPolyL2`, `orthonormal_gpOrthPolyL2`, `gpSpectralIsometry`, `gpMulOp`,
  `gpSpectralIsometry_comp_gpJacobiOp`, `spectrum_real_gpJacobiOp_subset_Icc`,
  `spectrum_real_gpJacobiOp_eq_Icc`, `gpCont_eq_weyl_resolvent`,
  `inv_mem_resolventSet_gpJacobiOp_iff`, `gpCont_eq_weyl_resolvent_of_inv_mem_resolventSet`.

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`):
  `\label{def:jacobi}` (`\eqref{eq:three-term}`), `\label{thm:weyl}` (`\eqref{eq:weyl}`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology InnerProductSpace Polynomial

namespace Papers.arxiv_2603_23424

/-! ### 1. Monic Orthogonal Polynomials and Three-Term Recurrence (`\label{def:jacobi}`) -/

section MonicOrthogonalPolynomials

/-- Monic orthogonal polynomial sequence $P_n^{(p)}$ on $(0, \tau_s^2)$ with respect to
`gpSpectralDensity s p` constructed via Gram--Schmidt orthogonalization (`\label{def:jacobi}`). -/
noncomputable def gpMonicOrthPoly (s p : ℕ) : ℕ → Polynomial ℝ :=
  Polynomial.gramSchmidtMonicPoly (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p)

theorem gpMonicOrthPoly_def (s p : ℕ) :
    gpMonicOrthPoly s p =
      Polynomial.gramSchmidtMonicPoly (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p) := by
  rfl

/-- Squared $L^2(\nu_p)$-norms $h_n^{(p)} = \int_0^{\tau_s^2} P_n^{(p)}(t)^2 \varrho_p(t)\,dt$ of
`gpMonicOrthPoly s p` (`\label{def:jacobi}`). -/
noncomputable def gpOrthNormSq (s p : ℕ) : ℕ → ℝ :=
  Polynomial.gramSchmidtNormSq (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p)

theorem gpOrthNormSq_def (s p : ℕ) :
    gpOrthNormSq s p =
      Polynomial.gramSchmidtNormSq (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p) := by
  rfl

/-- Each `gpMonicOrthPoly s p n` is monic. -/
theorem gpMonicOrthPoly_monic (s p n : ℕ) : (gpMonicOrthPoly s p n).Monic :=
  Polynomial.gramSchmidtMonicPoly_monic _ _ n

/-- Each `gpMonicOrthPoly s p n` has degree `n`. -/
theorem gpMonicOrthPoly_natDegree (s p n : ℕ) : (gpMonicOrthPoly s p n).natDegree = n :=
  Polynomial.gramSchmidtMonicPoly_natDegree _ _ n

@[simp]
theorem gpMonicOrthPoly_zero (s p : ℕ) : gpMonicOrthPoly s p 0 = 1 :=
  Polynomial.gramSchmidtMonicPoly_zero _ _

private lemma integrableOn_pow_mul_gpSpectralDensity {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * gpSpectralDensity s p x) (Set.Ioo 0 (tauS s ^ 2)) := by
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k * gpSpectralDensity s p x)
      (volume.restrict (Set.Ioo 0 (tauS s ^ 2))) :=
    (((continuous_pow k).measurable.mul
      (measurable_gpSpectralDensity hs hp1)).aestronglyMeasurable).restrict
  refine Integrable.mono'
    (((integrable_gpSpectralDensity hs hp1).norm.const_mul ((tauS s ^ 2) ^ k)).integrableOn)
    haesm ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hx.1.le]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le k) (norm_nonneg _)

private lemma exists_eval_ne_zero_in_Ioo {R : ℝ} (hR : 0 < R) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    ∃ t₀ ∈ Set.Ioo 0 R, Q.eval t₀ ≠ 0 := by
  classical
  have hinf : (Set.Ioo 0 R).Infinite := Set.Ioo_infinite hR
  obtain ⟨t₀, ht₀, hnot⟩ := hinf.exists_notMem_finset Q.roots.toFinset
  refine ⟨t₀, ht₀, fun heval ↦ hnot ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
  exact heval

/-- **Monic orthogonality of `gpMonicOrthPoly` (`\label{def:jacobi}`):**
for $2 \le s$ and $1 \le p \le s$, `gpMonicOrthPoly s p` is the monic orthogonal polynomial
sequence on $(0, \tau_s^2)$ with respect to `gpSpectralDensity s p` and positive squared norms
`gpOrthNormSq s p`. -/
theorem isMonicOrthogonalOn_gp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p)
      (gpMonicOrthPoly s p) (gpOrthNormSq s p) := by
  refine Polynomial.isMonicOrthogonalOn_gramSchmidt _ _
    (integrableOn_pow_mul_gpSpectralDensity hs hp1) fun Q hQ ↦ ?_
  have hR : 0 < tauS s ^ 2 := pow_pos (tauS_pos hs) 2
  obtain ⟨t₀, ht₀, hQt₀⟩ := exists_eval_ne_zero_in_Ioo hR hQ
  let f : ℝ → ℝ := fun x ↦ (Q.eval x) ^ 2 * gpSpectralDensity s p x
  have hf_int : IntegrableOn f (Set.Ioo 0 (tauS s ^ 2)) := by
    have hrew : f = fun x ↦ ∑ k ∈ Finset.range ((Q ^ 2).natDegree + 1),
        (Q ^ 2).coeff k * (x ^ k * gpSpectralDensity s p x) := by
      ext x
      simp only [f, ← Polynomial.eval_pow]
      rw [(Q ^ 2).eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum _ fun k _ ↦
      (integrableOn_pow_mul_gpSpectralDensity hs hp1 k).const_mul _
  have hf_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 (tauS s ^ 2))), 0 ≤ f x :=
    ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (gpSpectralDensity_nonneg hs hp1 hps x)
  change 0 < ∫ x in Set.Ioo 0 (tauS s ^ 2), f x
  rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
  have hf_cont : ContinuousAt f t₀ :=
    ((Q.continuous.pow 2).continuousAt).mul
      ((continuousOn_gpSpectralDensity hs hp1).continuousAt (isOpen_Ioo.mem_nhds ht₀))
  have hf_pos : 0 < f t₀ :=
    mul_pos (sq_pos_of_ne_zero hQt₀) (gpSpectralDensity_pos_on_Ioo hs hp1 hps ht₀)
  have hnhd : Set.Ioo 0 (tauS s ^ 2) ∩ f ⁻¹' Set.Ioi 0 ∈ 𝓝 t₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀) (hf_cont (isOpen_Ioi.mem_nhds hf_pos))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhd
  have hsub : Metric.ball t₀ r ⊆ Function.support f ∩ Set.Ioo 0 (tauS s ^ 2) := fun x hx ↦
    ⟨(Set.mem_Ioi.mp (hr_sub hx).2).ne', (hr_sub hx).1⟩
  have hball_pos : (0 : ℝ≥0∞) < volume (Metric.ball t₀ r) := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  exact hball_pos.trans_le (measure_mono hsub)

/-- Strict positivity of `gpOrthNormSq s p n` for `2 ≤ s` and `1 ≤ p ≤ s`. -/
theorem gpOrthNormSq_pos {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    0 < gpOrthNormSq s p n :=
  (isMonicOrthogonalOn_gp hs hp1 hps).normSq_pos n

/-- Normalization `gpOrthNormSq s p 0 = 1` from total mass `∫ gpSpectralDensity = 1`. -/
theorem gpOrthNormSq_zero {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) :
    gpOrthNormSq s p 0 = 1 := by
  rw [gpOrthNormSq_def, Polynomial.gramSchmidtNormSq_eq, Polynomial.gramSchmidtMonicPoly_zero]
  simp only [Polynomial.eval_one, one_pow, one_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
    gpSpectralDensity_eq_zero_of_not_mem s p ht]
  exact integral_gpSpectralDensity hs hp1

private lemma integral_gpProbMeasure_eq_setIntegral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (f : ℝ → E) :
    ∫ t : ℝ, f t ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∫ t in Set.Ioo 0 (tauS s ^ 2), gpSpectralDensity s p t • f t := by
  rw [gpProbMeasure_toMeasure, gpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gpSpectralDensity hs hp1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : ℝ ↦ (ENNReal.ofReal (gpSpectralDensity s p t)).toReal • f t) =
      fun t : ℝ ↦ gpSpectralDensity s p t • f t := by
    ext t
    rw [ENNReal.toReal_ofReal (gpSpectralDensity_nonneg hs hp1 hps t)]
  rw [hcongr, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    rw [gpSpectralDensity_eq_zero_of_not_mem s p ht, zero_smul]]

/-- Orthogonality of `gpMonicOrthPoly s p` against the probability measure `gpProbMeasure`
(`\label{def:jacobi}`). -/
theorem integral_gpMonicOrthPoly_mul_gpProbMeasure {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) (m n : ℕ) :
    ∫ t : ℝ, (gpMonicOrthPoly s p m).eval t * (gpMonicOrthPoly s p n).eval t
      ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) =
      if m = n then gpOrthNormSq s p n else 0 := by
  rw [integral_gpProbMeasure_eq_setIntegral_Ioo hs hp1 hps]
  have hrew : (fun t : ℝ ↦ gpSpectralDensity s p t •
        ((gpMonicOrthPoly s p m).eval t * (gpMonicOrthPoly s p n).eval t)) =
      fun t : ℝ ↦ (gpMonicOrthPoly s p m).eval t * (gpMonicOrthPoly s p n).eval t *
        gpSpectralDensity s p t := by
    ext t; simp [smul_eq_mul, mul_comm]
  rw [hrew]
  exact (isMonicOrthogonalOn_gp hs hp1 hps).ortho m n

/-- Diagonal Jacobi recurrence coefficient $b_n^{(p)}$ (`\label{def:jacobi}`,
`\eqref{eq:three-term}`). -/
noncomputable def gpJacobiDiag (s p n : ℕ) : ℝ :=
  Polynomial.monicRecAlpha (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p)
    (gpMonicOrthPoly s p) (gpOrthNormSq s p) n

theorem gpJacobiDiag_def (s p n : ℕ) :
    gpJacobiDiag s p n =
      Polynomial.monicRecAlpha (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p)
        (gpMonicOrthPoly s p) (gpOrthNormSq s p) n := by
  rfl

/-- Off-diagonal Jacobi recurrence coefficient $a_n^{(p)} := \sqrt{h_n^{(p)} / h_{n-1}^{(p)}}$ for
$n \ge 1$ and $a_0^{(p)} = 0$ (`\label{def:jacobi}`, `\eqref{eq:three-term}`). -/
noncomputable def gpJacobiOffDiag (s p n : ℕ) : ℝ :=
  Real.sqrt (Polynomial.monicRecBeta (gpOrthNormSq s p) n)

theorem gpJacobiOffDiag_def (s p n : ℕ) :
    gpJacobiOffDiag s p n = Real.sqrt (Polynomial.monicRecBeta (gpOrthNormSq s p) n) := by
  rfl

@[simp]
theorem gpJacobiOffDiag_zero (s p : ℕ) : gpJacobiOffDiag s p 0 = 0 := by
  simp [gpJacobiOffDiag_def]

/-- Explicit ratio formula $a_{n+1}^{(p)} = \sqrt{h_{n+1}^{(p)} / h_n^{(p)}}$. -/
theorem gpJacobiOffDiag_succ (s p n : ℕ) :
    gpJacobiOffDiag s p (n + 1) = Real.sqrt (gpOrthNormSq s p (n + 1) / gpOrthNormSq s p n) := by
  simp [gpJacobiOffDiag_def]

/-- Strict positivity $a_n^{(p)} > 0$ for all $n \ge 1$ when $2 \le s$ and $1 \le p \le s$
(`\label{def:jacobi}`). -/
theorem gpJacobiOffDiag_pos {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) {n : ℕ}
    (hn : 1 ≤ n) : 0 < gpJacobiOffDiag s p n := by
  rw [gpJacobiOffDiag_def]
  exact Real.sqrt_pos.mpr
    (Polynomial.monicRecBeta_pos (gpOrthNormSq_pos hs hp1 hps) (by omega))

/-- Squared off-diagonal identity $(a_n^{(p)})^2 = \beta_n^{(p)}$. -/
theorem gpJacobiOffDiag_sq {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    gpJacobiOffDiag s p n ^ 2 = Polynomial.monicRecBeta (gpOrthNormSq s p) n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [gpJacobiOffDiag_def]
    exact Real.sq_sqrt (Polynomial.monicRecBeta_pos (gpOrthNormSq_pos hs hp1 hps) (by omega)).le

/-- **Polynomial three-term recurrence (`\label{def:jacobi}`, `\eqref{eq:three-term}`):**
$X P_n^{(p)} = P_{n+1}^{(p)} + b_n^{(p)} P_n^{(p)} + (a_n^{(p)})^2 P_{n-1}^{(p)}$ with
$P_{-1}^{(p)} \equiv 0$. -/
theorem gpMonicOrthPoly_three_term {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    Polynomial.X * gpMonicOrthPoly s p n =
      gpMonicOrthPoly s p (n + 1) +
        Polynomial.C (gpJacobiDiag s p n) * gpMonicOrthPoly s p n +
        Polynomial.C (gpJacobiOffDiag s p n ^ 2) *
          (if n = 0 then 0 else gpMonicOrthPoly s p (n - 1)) := by
  have hrec := (isMonicOrthogonalOn_gp hs hp1 hps).three_term_recurrence n
  rw [← gpJacobiDiag_def, ← gpJacobiOffDiag_sq hs hp1 hps n] at hrec
  cases n with
  | zero => simpa using hrec
  | succ m => simpa using hrec

/-- **Pointwise three-term recurrence (`\label{def:jacobi}`, `\eqref{eq:three-term}`):**
$t P_n^{(p)}(t) = P_{n+1}^{(p)}(t) + b_n^{(p)} P_n^{(p)}(t) + (a_n^{(p)})^2 P_{n-1}^{(p)}(t)$ with
$P_{-1}^{(p)} \equiv 0$. -/
theorem gpMonicOrthPoly_three_term_eval {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (n : ℕ) (t : ℝ) :
    t * (gpMonicOrthPoly s p n).eval t =
      (gpMonicOrthPoly s p (n + 1)).eval t +
        gpJacobiDiag s p n * (gpMonicOrthPoly s p n).eval t +
        gpJacobiOffDiag s p n ^ 2 *
          (if n = 0 then 0 else (gpMonicOrthPoly s p (n - 1)).eval t) := by
  have h := congrArg (Polynomial.eval t) (gpMonicOrthPoly_three_term hs hp1 hps n)
  cases n <;> simpa using h

/-- Uniform interval bound $0 \le b_n^{(p)} \le \tau_s^2$ on diagonal Jacobi coefficients. -/
theorem gpJacobiDiag_mem_Icc {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    gpJacobiDiag s p n ∈ Set.Icc 0 (tauS s ^ 2) := by
  have hO := isMonicOrthogonalOn_gp hs hp1 hps
  have hpos := gpOrthNormSq_pos hs hp1 hps n
  rw [gpJacobiDiag_def, Polynomial.monicRecAlpha_def, Set.mem_Icc]
  have hint_x : IntegrableOn
      (fun x : ℝ ↦ x * ((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x)
      (Set.Ioo 0 (tauS s ^ 2)) := by
    simpa [sq, mul_assoc] using hO.integrable_mul_x n n
  have hint_sq : IntegrableOn
      (fun x : ℝ ↦ ((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x)
      (Set.Ioo 0 (tauS s ^ 2)) := by
    simpa [sq] using hO.integrable n n
  have hnn : 0 ≤ ∫ x in Set.Ioo 0 (tauS s ^ 2),
      x * ((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (mul_nonneg hx.1.le (sq_nonneg _)) (gpSpectralDensity_nonneg hs hp1 hps x)
  have hhi : (∫ x in Set.Ioo 0 (tauS s ^ 2),
        x * ((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x) ≤
      tauS s ^ 2 * gpOrthNormSq s p n := by
    rw [← hO.integral_sq_eq n, ← integral_const_mul]
    refine setIntegral_mono_on hint_x (hint_sq.const_mul _) measurableSet_Ioo fun x hx ↦ ?_
    have hw_nn : 0 ≤ ((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x :=
      mul_nonneg (sq_nonneg _) (gpSpectralDensity_nonneg hs hp1 hps x)
    calc x * ((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x
        = x * (((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x) := by ring
      _ ≤ tauS s ^ 2 * (((gpMonicOrthPoly s p n).eval x) ^ 2 * gpSpectralDensity s p x) :=
          mul_le_mul_of_nonneg_right hx.2.le hw_nn
  exact ⟨div_nonneg hnn hpos.le, (div_le_iff₀ hpos).mpr hhi⟩

/-- Uniform interval bound $0 \le a_n^{(p)} \le \tau_s^2$ on off-diagonal Jacobi coefficients. -/
theorem gpJacobiOffDiag_mem_Icc {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    gpJacobiOffDiag s p n ∈ Set.Icc 0 (tauS s ^ 2) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hR : 0 < tauS s ^ 2 := pow_pos (tauS_pos hs) 2
  cases n with
  | zero => simp [hR.le]
  | succ m =>
    have hO := isMonicOrthogonalOn_gp hs hp1 hps
    let P := gpMonicOrthPoly s p
    let h := gpOrthNormSq s p
    let w := gpSpectralDensity s p
    let R := tauS s ^ 2
    have hm_pos : 0 < h m := hO.normSq_pos m
    have hm1_pos : 0 < h (m + 1) := hO.normSq_pos (m + 1)
    let lam : ℝ := h (m + 1) / (R ^ 2 * h m)
    let Q : Polynomial ℝ := Polynomial.C lam * Polynomial.X * P m - P (m + 1)
    have hQ_nn : 0 ≤ ∫ x in Set.Ioo 0 R, (Q.eval x) ^ 2 * w x :=
      setIntegral_nonneg measurableSet_Ioo fun x _ ↦
        mul_nonneg (sq_nonneg _) (gpSpectralDensity_nonneg hs hp1 hps x)
    have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * ((P m).eval x) ^ 2 * w x) (Set.Ioo 0 R) := by
      have hrew : (fun x : ℝ ↦ x ^ 2 * ((P m).eval x) ^ 2 * w x) =
          fun x : ℝ ↦ (Polynomial.X * P m).eval x * (Polynomial.X * P m).eval x * w x := by
        ext x; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring
      rw [hrew]
      exact hO.integrableOn_eval_mul_eval_mul_weight _ _
    have hint2 : IntegrableOn (fun x : ℝ ↦ x * (P (m + 1)).eval x * (P m).eval x * w x)
        (Set.Ioo 0 R) := hO.integrable_mul_x (m + 1) m
    have hint3 : IntegrableOn (fun x : ℝ ↦ ((P (m + 1)).eval x) ^ 2 * w x) (Set.Ioo 0 R) := by
      refine (hO.integrable (m + 1) (m + 1)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      ring
    have hQ_exp : (∫ x in Set.Ioo 0 R, (Q.eval x) ^ 2 * w x) =
        lam ^ 2 * (∫ x in Set.Ioo 0 R, x ^ 2 * ((P m).eval x) ^ 2 * w x) -
          2 * lam * h (m + 1) + h (m + 1) := by
      have hfun : ∀ x : ℝ, (Q.eval x) ^ 2 * w x =
          (lam ^ 2 * (x ^ 2 * ((P m).eval x) ^ 2 * w x) -
            (2 * lam) * (x * (P (m + 1)).eval x * (P m).eval x * w x)) +
            ((P (m + 1)).eval x) ^ 2 * w x := fun x ↦ by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
      simp_rw [hfun]
      have ha := integral_add ((hint1.const_mul (lam ^ 2)).sub (hint2.const_mul (2 * lam))) hint3
      simp only [Pi.sub_apply] at ha
      rw [ha, integral_sub (hint1.const_mul (lam ^ 2)) (hint2.const_mul (2 * lam)),
        integral_const_mul, integral_const_mul]
      have heq1 : ∫ x in Set.Ioo 0 R, x * (P (m + 1)).eval x * (P m).eval x * w x = h (m + 1) :=
        hO.integral_x_mul_poly_succ_mul m
      have heq2 : ∫ x in Set.Ioo 0 R, ((P (m + 1)).eval x) ^ 2 * w x = h (m + 1) :=
        hO.integral_sq_eq (m + 1)
      rw [heq1, heq2]
    have hx2_le : (∫ x in Set.Ioo 0 R, x ^ 2 * ((P m).eval x) ^ 2 * w x) ≤ R ^ 2 * h m := by
      have hint_m : IntegrableOn (fun x : ℝ ↦ ((P m).eval x) ^ 2 * w x) (Set.Ioo 0 R) := by
        refine (hO.integrable m m).congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
        ring
      have heq_m : h m = ∫ x in Set.Ioo 0 R, ((P m).eval x) ^ 2 * w x :=
        (hO.integral_sq_eq m).symm
      rw [heq_m, ← integral_const_mul]
      refine setIntegral_mono_on hint1 (hint_m.const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      have hw_nn : 0 ≤ ((P m).eval x) ^ 2 * w x :=
        mul_nonneg (sq_nonneg _) (gpSpectralDensity_nonneg hs hp1 hps x)
      calc x ^ 2 * ((P m).eval x) ^ 2 * w x
          = x ^ 2 * (((P m).eval x) ^ 2 * w x) := by ring
        _ ≤ R ^ 2 * (((P m).eval x) ^ 2 * w x) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le 2) hw_nn
    have hineq : 0 ≤ lam ^ 2 * (R ^ 2 * h m) - 2 * lam * h (m + 1) + h (m + 1) := by
      have := mul_le_mul_of_nonneg_left hx2_le (sq_nonneg lam)
      linarith [hQ_nn, hQ_exp]
    have hsimp : lam ^ 2 * (R ^ 2 * h m) - 2 * lam * h (m + 1) + h (m + 1) =
        h (m + 1) * (1 - h (m + 1) / (R ^ 2 * h m)) := by
      dsimp [lam]
      have hden : R ^ 2 * h m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR.ne') hm_pos.ne'
      field_simp [hden]
      ring
    rw [hsimp] at hineq
    have h1 : 0 ≤ 1 - h (m + 1) / (R ^ 2 * h m) :=
      nonneg_of_mul_nonneg_right hineq hm1_pos
    have hrat : h (m + 1) / h m ≤ R ^ 2 := by
      have hdiv : h (m + 1) / (R ^ 2 * h m) ≤ 1 := by linarith
      have hmul := (div_le_one (mul_pos (pow_pos hR 2) hm_pos)).mp hdiv
      exact (div_le_iff₀ hm_pos).mpr hmul
    rw [gpJacobiOffDiag_succ]
    exact (Real.sqrt_le_sqrt hrat).trans_eq (Real.sqrt_sq hR.le)

end MonicOrthogonalPolynomials

/-! ### 2. Canonical Half-Line Jacobi Operator `gpJacobiOp` on `L2Nat` (`\label{def:jacobi}`) -/

section CanonicalJacobiOperator

/-- Bounded `ℓ^∞(ℤ; ℝ)` extension of the off-diagonal Jacobi sequence $k \mapsto a_{k+1}^{(p)}$
for $k \ge 0$ (`0` for $k < 0$). -/
noncomputable def gpJacobiOffDiagLp (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun k : ℤ ↦ if 0 ≤ k then gpJacobiOffDiag s p (k.natAbs + 1) else 0,
    memℓp_infty ⟨tauS s ^ 2, by
      rintro _ ⟨k, rfl⟩
      by_cases hk : 0 ≤ k
      · simp only [hk, ↓reduceIte]
        have hbd := gpJacobiOffDiag_mem_Icc hs hp1 hps (k.natAbs + 1)
        rw [Real.norm_of_nonneg hbd.1]
        exact hbd.2
      · simp [hk, sq_nonneg]⟩⟩

@[simp]
theorem gpJacobiOffDiagLp_apply_natCast (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (k : ℕ) :
    gpJacobiOffDiagLp s p hs hp1 hps (k : ℤ) = gpJacobiOffDiag s p (k + 1) := by
  simp [gpJacobiOffDiagLp]

@[simp]
theorem gpJacobiOffDiagLp_apply_neg (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {k : ℤ} (hk : k < 0) :
    gpJacobiOffDiagLp s p hs hp1 hps k = 0 := by
  simp [gpJacobiOffDiagLp, not_le.mpr hk]

/-- Bounded `ℓ^∞(ℤ; ℝ)` extension of the diagonal Jacobi sequence $k \mapsto b_k^{(p)}$ for
$k \ge 0$ (`0` for $k < 0$). -/
noncomputable def gpJacobiDiagLp (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun k : ℤ ↦ if 0 ≤ k then gpJacobiDiag s p k.natAbs else 0,
    memℓp_infty ⟨tauS s ^ 2, by
      rintro _ ⟨k, rfl⟩
      by_cases hk : 0 ≤ k
      · simp only [hk, ↓reduceIte]
        have hbd := gpJacobiDiag_mem_Icc hs hp1 hps k.natAbs
        rw [Real.norm_of_nonneg hbd.1]
        exact hbd.2
      · simp [hk, sq_nonneg]⟩⟩

@[simp]
theorem gpJacobiDiagLp_apply_natCast (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (k : ℕ) :
    gpJacobiDiagLp s p hs hp1 hps (k : ℤ) = gpJacobiDiag s p k := by
  simp [gpJacobiDiagLp]

@[simp]
theorem gpJacobiDiagLp_apply_neg (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {k : ℤ} (hk : k < 0) :
    gpJacobiDiagLp s p hs hp1 hps k = 0 := by
  simp [gpJacobiDiagLp, not_le.mpr hk]

/-- **Canonical Jacobi operator $J_p$ associated with $\mathcal G_p$ (`\label{def:jacobi}`):**
bounded self-adjoint half-line Jacobi operator on `L2Nat = ℓ²(ℕ₀; ℂ)` with diagonal entries
$b_n^{(p)}$ (`gpJacobiDiag`) and off-diagonal entries $a_n^{(p)}$ (`gpJacobiOffDiag`). -/
noncomputable def gpJacobiOp (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    L2Nat →L[ℂ] L2Nat :=
  JacobiOperator.halfLineJacobi (gpJacobiOffDiagLp s p hs hp1 hps)
    (gpJacobiDiagLp s p hs hp1 hps)

theorem gpJacobiOp_def (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    gpJacobiOp s p hs hp1 hps =
      JacobiOperator.halfLineJacobi (gpJacobiOffDiagLp s p hs hp1 hps)
        (gpJacobiDiagLp s p hs hp1 hps) := by
  rfl

@[simp]
theorem gpJacobiOp_apply_zero {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (ψ : L2Nat) :
    gpJacobiOp s p hs hp1 hps ψ 0 =
      (gpJacobiOffDiag s p 1 : ℂ) * ψ 1 + (gpJacobiDiag s p 0 : ℂ) * ψ 0 := by
  rw [gpJacobiOp_def, JacobiOperator.halfLineJacobi_apply_zero]
  simpa using congrArg₂ (· + ·)
    (congrArg (fun x : ℝ ↦ (x : ℂ) * ψ 1) (gpJacobiOffDiagLp_apply_natCast s p hs hp1 hps 0))
    (congrArg (fun x : ℝ ↦ (x : ℂ) * ψ 0) (gpJacobiDiagLp_apply_natCast s p hs hp1 hps 0))

@[simp]
theorem gpJacobiOp_apply_succ {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (ψ : L2Nat)
    (k : ℕ) :
    gpJacobiOp s p hs hp1 hps ψ (k + 1) =
      (gpJacobiOffDiag s p (k + 2) : ℂ) * ψ (k + 2) +
        (gpJacobiDiag s p (k + 1) : ℂ) * ψ (k + 1) +
        (gpJacobiOffDiag s p (k + 1) : ℂ) * ψ k := by
  rw [gpJacobiOp_def, JacobiOperator.halfLineJacobi_apply_succ]
  simp only [gpJacobiOffDiagLp_apply_natCast, gpJacobiDiagLp_apply_natCast]

/-- Self-adjointness of `gpJacobiOp s p hs hp1 hps` on `L2Nat` (`\label{def:jacobi}`). -/
theorem isSelfAdjoint_gpJacobiOp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    IsSelfAdjoint (gpJacobiOp s p hs hp1 hps) :=
  JacobiOperator.isSelfAdjoint_halfLineJacobi _ _

/-- Action of `gpJacobiOp` on the standard orthonormal basis vectors `l2Basis n` (`n ≥ 0`). -/
theorem gpJacobiOp_l2Basis {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    gpJacobiOp s p hs hp1 hps (l2Basis n) =
      (gpJacobiOffDiag s p (n + 1) : ℂ) • l2Basis (n + 1) +
        (gpJacobiDiag s p n : ℂ) • l2Basis n +
        (gpJacobiOffDiag s p n : ℂ) • l2Basis (n - 1) := by
  ext i
  cases i with
  | zero =>
    rw [gpJacobiOp_apply_zero]
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      l2Basis_apply, lp.single_apply, Pi.single_apply]
    rcases n with _ | _ | m <;> simp
  | succ k =>
    rw [gpJacobiOp_apply_succ]
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      l2Basis_apply, lp.single_apply, Pi.single_apply]
    by_cases h1 : n = k + 2
    · subst n; simp
    · by_cases h2 : n = k + 1
      · subst n; simp
      · by_cases h3 : n = k
        · subst n
          rcases k with _ | m
          · simp
          · have hm3 : m + 2 ≠ m := by omega
            simp [hm3]
        · rcases n with _ | m
          · simp [Ne.symm h3]
          · have hm1 : k + 2 ≠ m + 1 := Ne.symm h1
            have hm2 : k ≠ m := by omega
            have hm3 : k ≠ m + 1 := Ne.symm h3
            have hm5 : k + 1 ≠ m := by omega
            simp [hm1, hm2, hm3, hm5]

/-- Tridiagonal matrix entries $\langle e_i, J_p e_j \rangle$ of `gpJacobiOp` in the standard
basis `l2Basis` (`\label{def:jacobi}`). -/
theorem inner_l2Basis_gpJacobiOp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (i j : ℕ) :
    ⟪l2Basis i, gpJacobiOp s p hs hp1 hps (l2Basis j)⟫_ℂ =
      if i = j then (gpJacobiDiag s p i : ℂ)
      else if i + 1 = j then (gpJacobiOffDiag s p j : ℂ)
      else if j + 1 = i then (gpJacobiOffDiag s p i : ℂ)
      else 0 := by
  rw [gpJacobiOp_l2Basis hs hp1 hps j]
  simp only [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp l2Basis.orthonormal]
  by_cases h1 : i = j
  · subst j
    rcases i with _ | m <;> simp
  · by_cases h2 : i + 1 = j
    · subst j
      have hi2 : i ≠ i + 2 := by omega
      simp [hi2]
    · by_cases h3 : j + 1 = i
      · subst i
        rcases j with _ | m
        · simp
        · have hm2 : m + 2 ≠ m := by omega
          simp [hm2]
      · rcases j with _ | m
        · have hi1 : i ≠ 1 := fun h ↦ h3 (by omega)
          have hi1' : 1 ≠ i := Ne.symm hi1
          simp [h1, hi1, hi1']
        · have hm1 : i ≠ m + 2 := fun h ↦ h3 (by omega)
          have hm2 : i ≠ m := fun h ↦ h2 (by omega)
          simp [h1, h3, hm1, hm2]

end CanonicalJacobiOperator

/-! ### 3. Spectral Multiplication Model, Exact Spectrum, and Weyl Identity (`\label{thm:weyl}`) -/

section SpectralAndWeyl

private lemma integral_complex_ofReal_meas (μ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, (f x : ℂ) ∂μ) = ((∫ x : ℝ, f x ∂μ : ℝ) : ℂ) := by
  simpa using integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)

private lemma ae_mem_Icc_gpProbMeasure {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    ∀ᵐ t : ℝ ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ),
      t ∈ Set.Icc 0 (tauS s ^ 2) :=
  ae_iff.mpr (by simpa [Set.compl_def] using gpProbMeasure_compl_Icc_eq_zero hs hp1 hps)

private lemma memLp_gpProbMeasure_of_continuous {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) (q : ℝ≥0∞) {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f q ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 (tauS s ^ 2)) hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_mem_Icc_gpProbMeasure hs hp1 hps).mono hC)

private noncomputable def gpNormOrthPolyFun (s p n : ℕ) (t : ℝ) : ℂ :=
  (((Real.sqrt (gpOrthNormSq s p n))⁻¹ * (gpMonicOrthPoly s p n).eval t : ℝ) : ℂ)

private lemma continuous_gpNormOrthPolyFun (s p n : ℕ) :
    Continuous (gpNormOrthPolyFun s p n) :=
  Complex.continuous_ofReal.comp (continuous_const.mul (gpMonicOrthPoly s p n).continuous)

/-- Normalized orthogonal polynomial $p_n^{(p)}(t) = h_n^{(p)\,-1/2} P_n^{(p)}(t)$ embedded in
$L^2(\mathbb{R}, \nu_p; \mathbb{C})$. -/
noncomputable def gpOrthPolyL2 (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    Lp ℂ 2 ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) :=
  (memLp_gpProbMeasure_of_continuous hs hp1 hps 2 (continuous_gpNormOrthPolyFun s p n)).toLp _

private lemma coeFn_gpOrthPolyL2 {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    (gpOrthPolyL2 s p hs hp1 hps n : ℝ → ℂ)
      =ᵐ[((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)]
      gpNormOrthPolyFun s p n :=
  MemLp.coeFn_toLp _

private lemma coeFn_gpOrthPolyL2_zero {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    (gpOrthPolyL2 s p hs hp1 hps 0 : ℝ → ℂ)
      =ᵐ[((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)]
      fun _ ↦ (1 : ℂ) := by
  refine (coeFn_gpOrthPolyL2 hs hp1 hps 0).trans (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [gpNormOrthPolyFun, gpOrthNormSq_zero hs hp1]

/-- Orthonormality of `(gpOrthPolyL2 s p hs hp1 hps n)_{n ≥ 0}` in $L^2(\nu_p)$. -/
theorem orthonormal_gpOrthPolyL2 {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    Orthonormal ℂ (gpOrthPolyL2 s p hs hp1 hps) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have hae : ∀ᵐ t : ℝ ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ),
      ⟪gpOrthPolyL2 s p hs hp1 hps i t, gpOrthPolyL2 s p hs hp1 hps j t⟫_ℂ =
        (((Real.sqrt (gpOrthNormSq s p i))⁻¹ * (Real.sqrt (gpOrthNormSq s p j))⁻¹ : ℝ) : ℂ) *
          (((gpMonicOrthPoly s p i).eval t * (gpMonicOrthPoly s p j).eval t : ℝ) : ℂ) := by
    filter_upwards [coeFn_gpOrthPolyL2 hs hp1 hps i, coeFn_gpOrthPolyL2 hs hp1 hps j]
      with t hti htj
    rw [hti, htj]
    simp only [gpNormOrthPolyFun, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae hae, integral_const_mul, integral_complex_ofReal_meas,
    integral_gpMonicOrthPoly_mul_gpProbMeasure hs hp1 hps i j]
  split_ifs with hij
  · subst hij
    have hj_pos := gpOrthNormSq_pos hs hp1 hps i
    have hsq : (Real.sqrt (gpOrthNormSq s p i))⁻¹ * (Real.sqrt (gpOrthNormSq s p i))⁻¹ *
        gpOrthNormSq s p i = 1 := by
      calc (Real.sqrt (gpOrthNormSq s p i))⁻¹ * (Real.sqrt (gpOrthNormSq s p i))⁻¹ *
              gpOrthNormSq s p i
          = (Real.sqrt (gpOrthNormSq s p i) * Real.sqrt (gpOrthNormSq s p i))⁻¹ *
              gpOrthNormSq s p i := by ring
        _ = (gpOrthNormSq s p i)⁻¹ * gpOrthNormSq s p i := by rw [Real.mul_self_sqrt hj_pos.le]
        _ = 1 := inv_mul_cancel₀ hj_pos.ne'
    exact_mod_cast hsq
  · simp

/-- Canonical linear isometry $V : \ell^2(\mathbb{N}_0) \to L^2(\nu_p)$ sending `l2Basis n` to the
normalized orthogonal polynomial `gpOrthPolyL2 s p hs hp1 hps n` (`\label{thm:weyl}`). -/
noncomputable def gpSpectralIsometry (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    L2Nat →ₗᵢ[ℂ] Lp ℂ 2 ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) :=
  (orthonormal_gpOrthPolyL2 hs hp1 hps).orthogonalFamily.linearIsometry

/-- Action of `gpSpectralIsometry` on the standard basis vector `l2Basis n`. -/
theorem gpSpectralIsometry_l2Basis {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    gpSpectralIsometry s p hs hp1 hps (l2Basis n) = gpOrthPolyL2 s p hs hp1 hps n := by
  rw [gpSpectralIsometry, l2Basis_apply, OrthogonalFamily.linearIsometry_apply_single]
  exact one_smul ℂ (gpOrthPolyL2 s p hs hp1 hps n)

/-- Bounded multiplication operator $(M f)(t) = t f(t)$ on $L^2(\nu_p)$ (`\label{thm:weyl}`). -/
noncomputable def gpMulOp (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    Lp ℂ 2 ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) →L[ℂ]
      Lp ℂ 2 ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL
    ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) ∞ 2 2
    ((memLp_gpProbMeasure_of_continuous hs hp1 hps ∞ Complex.continuous_ofReal).toLp _)

private lemma coeFn_gpMulOp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (g : Lp ℂ 2 ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)) :
    (gpMulOp s p hs hp1 hps g : ℝ → ℂ)
      =ᵐ[((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)]
      fun t ↦ (t : ℂ) * g t := by
  have h1 : (gpMulOp s p hs hp1 hps g : ℝ → ℂ)
      =ᵐ[((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)]
      fun t ↦ ((memLp_gpProbMeasure_of_continuous hs hp1 hps ∞
        Complex.continuous_ofReal).toLp _ : ℝ → ℂ) t * g t := by
    rw [gpMulOp, ContinuousLinearMap.holderL_apply_apply]
    exact (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      ((memLp_gpProbMeasure_of_continuous hs hp1 hps ∞ Complex.continuous_ofReal).toLp _) g
  filter_upwards [h1, MemLp.coeFn_toLp
    (memLp_gpProbMeasure_of_continuous hs hp1 hps ∞ Complex.continuous_ofReal)] with t ht hm
  rw [ht, hm]

private lemma norm_orthPoly_three_term_eval {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (n : ℕ) (t : ℝ) :
    (t : ℂ) * gpNormOrthPolyFun s p n t =
      (gpJacobiOffDiag s p (n + 1) : ℂ) * gpNormOrthPolyFun s p (n + 1) t +
        (gpJacobiDiag s p n : ℂ) * gpNormOrthPolyFun s p n t +
        (gpJacobiOffDiag s p n : ℂ) * gpNormOrthPolyFun s p (n - 1) t := by
  simp only [gpNormOrthPolyFun]
  norm_cast
  have hrec := gpMonicOrthPoly_three_term_eval hs hp1 hps n t
  have hn_pos := gpOrthNormSq_pos hs hp1 hps n
  have hn1_pos := gpOrthNormSq_pos hs hp1 hps (n + 1)
  have hsn_ne : Real.sqrt (gpOrthNormSq s p n) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsn1_ne : Real.sqrt (gpOrthNormSq s p (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
  have ha_succ : gpJacobiOffDiag s p (n + 1) =
      Real.sqrt (gpOrthNormSq s p (n + 1)) / Real.sqrt (gpOrthNormSq s p n) := by
    rw [gpJacobiOffDiag_succ, Real.sqrt_div hn1_pos.le]
  have htop : gpJacobiOffDiag s p (n + 1) *
      ((Real.sqrt (gpOrthNormSq s p (n + 1)))⁻¹ * (gpMonicOrthPoly s p (n + 1)).eval t) =
      (Real.sqrt (gpOrthNormSq s p n))⁻¹ * (gpMonicOrthPoly s p (n + 1)).eval t := by
    rw [ha_succ]
    field_simp [hsn_ne, hsn1_ne]
  cases n with
  | zero =>
    simp only [gpJacobiOffDiag_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hrec ⊢
    rw [htop]
    linear_combination (Real.sqrt (gpOrthNormSq s p 0))⁻¹ * hrec
  | succ m =>
    have hm_pos := gpOrthNormSq_pos hs hp1 hps m
    have hsm_ne : Real.sqrt (gpOrthNormSq s p m) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have ha_m : gpJacobiOffDiag s p (m + 1) =
        Real.sqrt (gpOrthNormSq s p (m + 1)) / Real.sqrt (gpOrthNormSq s p m) := by
      rw [gpJacobiOffDiag_succ, Real.sqrt_div hn_pos.le]
    have hsub : gpJacobiOffDiag s p (m + 1) *
        ((Real.sqrt (gpOrthNormSq s p m))⁻¹ * (gpMonicOrthPoly s p m).eval t) =
        (Real.sqrt (gpOrthNormSq s p (m + 1)))⁻¹ *
          (gpJacobiOffDiag s p (m + 1) ^ 2 * (gpMonicOrthPoly s p m).eval t) := by
      rw [ha_m]
      field_simp [hsm_ne, hsn_ne]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec ⊢
    rw [htop, hsub]
    linear_combination (Real.sqrt (gpOrthNormSq s p (m + 1)))⁻¹ * hrec

private lemma clm_ext_l2Basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L₁ L₂ : L2Nat →L[ℂ] F} (h : ∀ n : ℕ, L₁ (l2Basis n) = L₂ (l2Basis n)) : L₁ = L₂ := by
  ext x
  have h1 := (l2Basis.hasSum_repr x).mapL L₁
  have h2 := (l2Basis.hasSum_repr x).mapL L₂
  have hcongr : (fun n : ℕ ↦ L₁ (l2Basis.repr x n • l2Basis n)) =
      fun n : ℕ ↦ L₂ (l2Basis.repr x n • l2Basis n) := by
    ext n; rw [map_smul, map_smul, h n]
  exact h1.unique (hcongr ▸ h2)

/-- **Spectral intertwining identity (`\label{thm:weyl}`):**
`gpSpectralIsometry` intertwines `gpJacobiOp` on `L2Nat` with multiplication by `t` (`gpMulOp`)
on $L^2(\nu_p)$. -/
theorem gpSpectralIsometry_comp_gpJacobiOp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    (gpSpectralIsometry s p hs hp1 hps).toContinuousLinearMap ∘L gpJacobiOp s p hs hp1 hps =
      gpMulOp s p hs hp1 hps ∘L (gpSpectralIsometry s p hs hp1 hps).toContinuousLinearMap := by
  refine clm_ext_l2Basis fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    gpJacobiOp_l2Basis hs hp1 hps n, map_add, map_smul, gpSpectralIsometry_l2Basis]
  symm
  rw [Lp.ext_iff]
  let e := gpOrthPolyL2 s p hs hp1 hps
  have h_add1 := Lp.coeFn_add
    ((gpJacobiOffDiag s p (n + 1) : ℂ) • e (n + 1) + (gpJacobiDiag s p n : ℂ) • e n)
    ((gpJacobiOffDiag s p n : ℂ) • e (n - 1))
  have h_add2 := Lp.coeFn_add
    ((gpJacobiOffDiag s p (n + 1) : ℂ) • e (n + 1)) ((gpJacobiDiag s p n : ℂ) • e n)
  have h_sm1 := Lp.coeFn_smul (gpJacobiOffDiag s p (n + 1) : ℂ) (e (n + 1))
  have h_sm2 := Lp.coeFn_smul (gpJacobiDiag s p n : ℂ) (e n)
  have h_sm3 := Lp.coeFn_smul (gpJacobiOffDiag s p n : ℂ) (e (n - 1))
  filter_upwards [coeFn_gpMulOp hs hp1 hps (e n), coeFn_gpOrthPolyL2 hs hp1 hps n,
    coeFn_gpOrthPolyL2 hs hp1 hps (n + 1), coeFn_gpOrthPolyL2 hs hp1 hps (n - 1),
    h_add1, h_add2, h_sm1, h_sm2, h_sm3]
    with t hmul he_n he_succ he_pred ha1 ha2 hs1 hs2 hs3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hs1 hs2 hs3
  rw [hmul, ha1, ha2, hs1, hs2, hs3, he_n, he_succ, he_pred]
  exact norm_orthPoly_three_term_eval hs hp1 hps n t

private lemma inner_ofReal_mul_self (t : ℝ) (w : ℂ) :
    ⟪w, (t : ℂ) * w⟫_ℂ = ((t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.inner_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  have hnorm : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination (t : ℂ) * hnorm

/-- Quadratic-form reality and interval bounds $0 \le \langle \psi, J_p \psi \rangle \le
\zeta_c^{-2} \|\psi\|^2$ (`\label{def:jacobi}`). -/
theorem inner_gpJacobiOp_im_and_re_bounds {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (ψ : L2Nat) :
    (⟪ψ, gpJacobiOp s p hs hp1 hps ψ⟫_ℂ).im = 0 ∧
      0 ≤ (⟪ψ, gpJacobiOp s p hs hp1 hps ψ⟫_ℂ).re ∧
      (⟪ψ, gpJacobiOp s p hs hp1 hps ψ⟫_ℂ).re ≤ (zetaC s ^ 2)⁻¹ * ‖ψ‖ ^ 2 := by
  let ν : Measure ℝ := ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)
  let V := gpSpectralIsometry s p hs hp1 hps
  let M := gpMulOp s p hs hp1 hps
  let J := gpJacobiOp s p hs hp1 hps
  have hVJ : V (J ψ) = M (V ψ) :=
    congrArg (fun T : L2Nat →L[ℂ] Lp ℂ 2 ν ↦ T ψ) (gpSpectralIsometry_comp_gpJacobiOp hs hp1 hps)
  have hinner_eq : ⟪ψ, J ψ⟫_ℂ = ∫ t : ℝ, (((t * ‖(V ψ : ℝ → ℂ) t‖ ^ 2 : ℝ)) : ℂ) ∂ν := by
    rw [← V.inner_map_map ψ (J ψ), hVJ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gpMulOp hs hp1 hps (V ψ)] with t hmt
    rw [hmt, inner_ofReal_mul_self]
  rw [hinner_eq, integral_complex_ofReal_meas]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re]
    exact integral_nonneg_of_ae ((ae_mem_Icc_gpProbMeasure hs hp1 hps).mono fun t ht ↦
      mul_nonneg ht.1 (sq_nonneg _))
  · rw [Complex.ofReal_re, ← tauS_sq_eq_inv_zetaC_sq]
    have hint_t : Integrable (fun t : ℝ ↦ t * ‖(V ψ : ℝ → ℂ) t‖ ^ 2) ν := by
      have h1 := (Complex.reCLM.integrable_comp (L2.integrable_inner (V ψ) (M (V ψ))))
      refine h1.congr ?_
      filter_upwards [coeFn_gpMulOp hs hp1 hps (V ψ)] with t hmt
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [hmt, inner_ofReal_mul_self, Complex.ofReal_re]
    have hint_n : Integrable (fun t : ℝ ↦ ‖(V ψ : ℝ → ℂ) t‖ ^ 2) ν :=
      (Lp.memLp (V ψ)).integrable_norm_pow (by norm_num)
    have hint_eq : ∫ t : ℝ, ‖(V ψ : ℝ → ℂ) t‖ ^ 2 ∂ν = ‖ψ‖ ^ 2 := by
      have hre : (⟪V ψ, V ψ⟫_ℂ).re = ∫ t : ℝ, ‖(V ψ : ℝ → ℂ) t‖ ^ 2 ∂ν := by
        rw [L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (V ψ) (V ψ))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        have h1 := inner_ofReal_mul_self 1 ((V ψ : ℝ → ℂ) t)
        rw [Complex.ofReal_one, one_mul, one_mul] at h1
        rw [h1, Complex.ofReal_re]
      have hpsi : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm
      rw [← hre, V.inner_map_map, hpsi]
    calc ∫ t : ℝ, t * ‖(V ψ : ℝ → ℂ) t‖ ^ 2 ∂ν
        ≤ ∫ t : ℝ, tauS s ^ 2 * ‖(V ψ : ℝ → ℂ) t‖ ^ 2 ∂ν :=
          integral_mono_ae hint_t (hint_n.const_mul _)
            ((ae_mem_Icc_gpProbMeasure hs hp1 hps).mono fun t ht ↦
              mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _))
      _ = tauS s ^ 2 * ∫ t : ℝ, ‖(V ψ : ℝ → ℂ) t‖ ^ 2 ∂ν := integral_const_mul _ _
      _ = tauS s ^ 2 * ‖ψ‖ ^ 2 := by rw [hint_eq]

/-- **Spectral inclusion (`\label{def:jacobi}`):**
the real spectrum of `gpJacobiOp s p hs hp1 hps` is contained in $[0, \zeta_c^{-2}]$. -/
theorem spectrum_real_gpJacobiOp_subset_Icc {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    spectrum ℝ (gpJacobiOp s p hs hp1 hps) ⊆ Set.Icc 0 (zetaC s ^ 2)⁻¹ := by
  have hsa := isSelfAdjoint_gpJacobiOp hs hp1 hps
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hsa,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  refine ⟨fun ψ _ ↦ ?_, fun ψ _ ↦ ?_⟩
  · rw [zero_mul, inner_re_symm]
    exact (inner_gpJacobiOp_im_and_re_bounds hs hp1 hps ψ).2.1
  · rw [inner_re_symm]
    exact (inner_gpJacobiOp_im_and_re_bounds hs hp1 hps ψ).2.2

/-- Complex spectrum inclusion $\sigma_{\mathbb{C}}(J_p) \subseteq [0, \zeta_c^{-2}]$
(`\label{def:jacobi}`). -/
theorem spectrum_complex_gpJacobiOp_subset_image_Icc {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) :
    spectrum ℂ (gpJacobiOp s p hs hp1 hps) ⊆ ((↑) : ℝ → ℂ) '' Set.Icc 0 (zetaC s ^ 2)⁻¹ := by
  rw [gpJacobiOp_def, JacobiOperator.spectrum_complex_halfLineJacobi_eq_image_real]
  exact Set.image_mono (spectrum_real_gpJacobiOp_subset_Icc hs hp1 hps)

/-- Invertibility of $I - u J_p$ on `L2Nat` for all $u \in \mathbb{C} \setminus [\zeta_c^2, \infty)$
(`\label{thm:weyl}`). -/
theorem isUnit_one_sub_smul_gpJacobiOp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    IsUnit ((1 : L2Nat →L[ℂ] L2Nat) - u • gpJacobiOp s p hs hp1 hps) := by
  let J := gpJacobiOp s p hs hp1 hps
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hres : u⁻¹ ∈ resolventSet ℂ J := by
      by_contra hnot
      have hspec : u⁻¹ ∈ spectrum ℂ J := hnot
      obtain ⟨t, htIcc, htu⟩ := spectrum_complex_gpJacobiOp_subset_image_Icc hs hp1 hps hspec
      have ht0 : t ≠ 0 := fun h0 ↦ inv_ne_zero hu0 (by simpa [h0] using htu.symm)
      have ht_pos : 0 < t := lt_of_le_of_ne htIcc.1 ht0.symm
      have hinv_ge : zetaC s ^ 2 ≤ t⁻¹ := by
        have := inv_anti₀ ht_pos htIcc.2
        rwa [inv_inv] at this
      have hu_eq : u = ((t⁻¹ : ℝ) : ℂ) := by
        rw [← inv_inv u, ← htu, Complex.ofReal_inv]
      have hu_set := hu
      rw [gpSlitPlane_eq_setOf] at hu_set
      exact hu_set (t⁻¹) hinv_ge hu_eq
    have hu_unit : IsUnit (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) u) :=
      (IsUnit.mk0 u hu0).map (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat))
    have hprod : (1 : L2Nat →L[ℂ] L2Nat) - u • J =
        Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) u *
          (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) u⁻¹ - J) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ hu0, map_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    rw [hprod]
    exact hu_unit.mul hres

/-- **Weyl function identity (`\label{thm:weyl}`, `\eqref{eq:weyl}`):**
for $2 \le s$, $1 \le p \le s$, and $u \in \mathbb{C} \setminus [\zeta_c^2, \infty)$,
$\mathcal G_p(u) = \langle e_0, (I - u J_p)^{-1} e_0 \rangle$. -/
theorem gpCont_eq_weyl_resolvent {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    gpCont s p u =
      ⟪l2Basis 0,
        Ring.inverse ((1 : L2Nat →L[ℂ] L2Nat) - u • gpJacobiOp s p hs hp1 hps)
          (l2Basis 0)⟫_ℂ := by
  let ν : Measure ℝ := ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)
  let V := gpSpectralIsometry s p hs hp1 hps
  let M := gpMulOp s p hs hp1 hps
  let J := gpJacobiOp s p hs hp1 hps
  let A : L2Nat →L[ℂ] L2Nat := 1 - u • J
  have hA_unit : IsUnit A := isUnit_one_sub_smul_gpJacobiOp hs hp1 hps hu
  let ψ := Ring.inverse A (l2Basis 0)
  have hAψ : A ψ = l2Basis 0 := by
    have hmul : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hA_unit
    have := congrArg (fun T : L2Nat →L[ℂ] L2Nat ↦ T (l2Basis 0)) hmul
    simpa [ψ, mul_apply_eq_comp, one_apply_eq_self] using this
  have hVJ : V (J ψ) = M (V ψ) :=
    congrArg (fun T : L2Nat →L[ℂ] Lp ℂ 2 ν ↦ T ψ) (gpSpectralIsometry_comp_gpJacobiOp hs hp1 hps)
  have hVAψ : V (l2Basis 0) = V ψ - u • M (V ψ) := by
    rw [← hAψ]
    change V (ψ - u • J ψ) = _
    rw [map_sub, map_smul, hVJ]
  have hu' : u ∈ cutSlitPlane (tauS s ^ 2)⁻¹ := by
    rwa [tauS_sq_eq_inv_zetaC_sq, inv_inv, ← gpSlitPlane_def]
  have hae_Vψ : ∀ᵐ t : ℝ ∂ν, (V ψ : ℝ → ℂ) t = (1 - u * (t : ℂ))⁻¹ := by
    filter_upwards [ae_mem_Icc_gpProbMeasure hs hp1 hps,
      gpSpectralIsometry_l2Basis hs hp1 hps 0 ▸ coeFn_gpOrthPolyL2_zero hs hp1 hps,
      Lp.ext_iff.mp hVAψ, Lp.coeFn_sub (V ψ) (u • M (V ψ)), Lp.coeFn_smul u (M (V ψ)),
      coeFn_gpMulOp hs hp1 hps (V ψ)] with t htIcc he0 heq hsub hsm hmul
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
    have h1 : (1 : ℂ) = (1 - u * (t : ℂ)) * (V ψ : ℝ → ℂ) t := by
      calc (1 : ℂ) = (V (l2Basis 0) : ℝ → ℂ) t := he0.symm
        _ = (V ψ : ℝ → ℂ) t - u * ((t : ℂ) * (V ψ : ℝ → ℂ) t) := by rw [heq, hsub, hsm, hmul]
        _ = (1 - u * (t : ℂ)) * (V ψ : ℝ → ℂ) t := by ring
    have hne : 1 - u * (t : ℂ) ≠ 0 := one_sub_mul_ne_zero_of_mem_cutSlitPlane hu' htIcc
    exact eq_inv_of_mul_eq_one_right (mul_comm (1 - u * (t : ℂ)) _ ▸ h1.symm)
  rw [gpCont_eq_gpProbMeasure_stieltjes hs hp1 hps u, ← V.inner_map_map (l2Basis 0) ψ,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gpSpectralIsometry_l2Basis hs hp1 hps 0 ▸ coeFn_gpOrthPolyL2_zero hs hp1 hps,
    hae_Vψ] with t he0 hψt
  rw [he0, hψt, RCLike.inner_apply, map_one, mul_one]

private lemma neg_im_inner_resolvent_gpJacobiOp_add_I {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -(⟪l2Basis 0,
        Ring.inverse
          (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) ((t₀ : ℂ) + (ε : ℂ) * Complex.I) -
            gpJacobiOp s p hs hp1 hps)
          (l2Basis 0)⟫_ℂ).im =
      ∫ t in Set.Ioo 0 (tauS s ^ 2),
        ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t := by
  let J := gpJacobiOp s p hs hp1 hps
  let z : ℂ := (t₀ : ℂ) + (ε : ℂ) * Complex.I
  let A : L2Nat →L[ℂ] L2Nat := Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) z - J
  have hz_sub_im : ∀ t : ℝ, (z - (t : ℂ)).im = ε := fun t ↦ by simp [z]
  have hz_im : z.im = ε := by simp [z]
  have hz_ne : z ≠ 0 := fun h ↦ hε.ne' (by simpa [h] using hz_im.symm)
  have hzin_im : (z⁻¹).im ≠ 0 := by
    rw [Complex.inv_im, hz_im]
    exact div_ne_zero (neg_ne_zero.mpr hε.ne') (Complex.normSq_pos.mpr hz_ne).ne'
  have hzin_slit : z⁻¹ ∈ gpSlitPlane s := mem_gpSlitPlane_iff.mpr (Or.inl hzin_im)
  have hu1 : IsUnit ((1 : L2Nat →L[ℂ] L2Nat) - z⁻¹ • J) :=
    isUnit_one_sub_smul_gpJacobiOp hs hp1 hps hzin_slit
  have hz_unit : IsUnit (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) z) :=
    (IsUnit.mk0 z hz_ne).map (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat))
  have hAz_eq : A = Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) z *
      ((1 : L2Nat →L[ℂ] L2Nat) - z⁻¹ • J) := by
    dsimp [A]
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  have hAz_unit : IsUnit A := hAz_eq ▸ hz_unit.mul hu1
  let ψ_u := Ring.inverse ((1 : L2Nat →L[ℂ] L2Nat) - z⁻¹ • J) (l2Basis 0)
  have hψ_eq : Ring.inverse A (l2Basis 0) = z⁻¹ • ψ_u := by
    have h1 : ((1 : L2Nat →L[ℂ] L2Nat) - z⁻¹ • J) ψ_u = l2Basis 0 := by
      have hmul := Ring.mul_inverse_cancel _ hu1
      have := congrArg (fun T : L2Nat →L[ℂ] L2Nat ↦ T (l2Basis 0)) hmul
      simpa [ψ_u, mul_apply_eq_comp, one_apply_eq_self] using this
    have h2 : A (z⁻¹ • ψ_u) = l2Basis 0 := by
      rw [hAz_eq, mul_apply_eq_comp, map_smul, h1, Algebra.algebraMap_eq_smul_one,
        smul_apply, one_apply_eq_self, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    have hmul := Ring.inverse_mul_cancel A hAz_unit
    have h3 := congrArg (fun T : L2Nat →L[ℂ] L2Nat ↦ T (z⁻¹ • ψ_u)) hmul
    rw [mul_apply_eq_comp, one_apply_eq_self, h2] at h3
    exact h3
  have hzt_ne : ∀ t : ℝ, z - (t : ℂ) ≠ 0 := fun t hsub ↦ by
    have h := hz_sub_im t
    rw [hsub, Complex.zero_im] at h
    exact hε.ne h
  have hinner : ⟪l2Basis 0, Ring.inverse A (l2Basis 0)⟫_ℂ =
      ∫ t in Set.Ioo 0 (tauS s ^ 2),
        gpSpectralDensity s p t • ((z - (t : ℂ))⁻¹ : ℂ) := by
    rw [hψ_eq, inner_smul_right, ← gpCont_eq_weyl_resolvent hs hp1 hps hzin_slit,
      gpCont_eq_gpProbMeasure_stieltjes hs hp1 hps z⁻¹, ← integral_const_mul,
      integral_gpProbMeasure_eq_setIntegral_Ioo hs hp1 hps]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    congr 1
    have hprod : (z - (t : ℂ)) * (z⁻¹ * (1 - z⁻¹ * (t : ℂ))⁻¹) = 1 := by
      have h1 : 1 - z⁻¹ * (t : ℂ) = z⁻¹ * (z - (t : ℂ)) := by
        rw [mul_sub, inv_mul_cancel₀ hz_ne]
      have h1_ne : 1 - z⁻¹ * (t : ℂ) ≠ 0 := by
        rw [h1]; exact mul_ne_zero (inv_ne_zero hz_ne) (hzt_ne t)
      calc (z - (t : ℂ)) * (z⁻¹ * (1 - z⁻¹ * (t : ℂ))⁻¹)
          = (z⁻¹ * (z - (t : ℂ))) * (1 - z⁻¹ * (t : ℂ))⁻¹ := by ring
        _ = (1 - z⁻¹ * (t : ℂ)) * (1 - z⁻¹ * (t : ℂ))⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ h1_ne
    exact eq_inv_of_mul_eq_one_right hprod
  have hint_ker : IntegrableOn
      (fun t : ℝ ↦ gpSpectralDensity s p t • ((z - (t : ℂ))⁻¹ : ℂ))
      (Set.Ioo 0 (tauS s ^ 2)) := by
    have haesm : AEStronglyMeasurable
        (fun t : ℝ ↦ gpSpectralDensity s p t • ((z - (t : ℂ))⁻¹ : ℂ))
        (volume.restrict (Set.Ioo 0 (tauS s ^ 2))) := by
      have hinv_cont : Continuous fun t : ℝ ↦ (z - (t : ℂ))⁻¹ :=
        (continuous_const.sub Complex.continuous_ofReal).inv₀ hzt_ne
      exact (((measurable_gpSpectralDensity hs hp1).aestronglyMeasurable.smul
        hinv_cont.aestronglyMeasurable)).restrict
    refine Integrable.mono'
      (((integrable_gpSpectralDensity hs hp1).norm.const_mul ε⁻¹).integrableOn) haesm
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_smul, norm_inv]
    have hge : ε ≤ ‖z - (t : ℂ)‖ := by
      calc ε = |(z - (t : ℂ)).im| := by rw [hz_sub_im t, abs_of_pos hε]
        _ ≤ ‖z - (t : ℂ)‖ := Complex.abs_im_le_norm _
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hε hge) (norm_nonneg _)).trans_eq (mul_comm _ _)
  change -(⟪l2Basis 0, Ring.inverse A (l2Basis 0)⟫_ℂ).im = _
  rw [hinner, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_ker,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp only [Function.comp_apply, Complex.imCLM_apply]
  have hnsq : Complex.normSq (z - (t : ℂ)) = (t₀ - t) ^ 2 + ε ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, hz_sub_im t]
    ring
  rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.inv_im, hz_sub_im t, hnsq]
  ring

private lemma mem_spectrum_real_gpJacobiOp_of_mem_Ioo {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (tauS s ^ 2)) :
    t₀ ∈ spectrum ℝ (gpJacobiOp s p hs hp1 hps) := by
  let J := gpJacobiOp s p hs hp1 hps
  by_contra hnot
  have hres0 : (t₀ : ℂ) ∈ resolventSet ℂ J := by
    by_contra hspec0
    have hspecC : (t₀ : ℂ) ∈ spectrum ℂ (gpJacobiOp s p hs hp1 hps) := hspec0
    rw [gpJacobiOp_def, JacobiOperator.spectrum_complex_halfLineJacobi_eq_image_real] at hspecC
    rcases hspecC with ⟨x, hx, hxt₀⟩
    exact hnot (Complex.ofReal_injective hxt₀ ▸ hx)
  let A : ℂ → L2Nat →L[ℂ] L2Nat := fun z ↦ Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) z - J
  have hA0_unit : IsUnit (A (t₀ : ℂ)) := hres0
  have hA0_sa : IsSelfAdjoint (A (t₀ : ℂ)) := by
    have ht0_sa : IsSelfAdjoint (Algebra.algebraMap ℂ (L2Nat →L[ℂ] L2Nat) (t₀ : ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, RCLike.star_def,
        Complex.conj_ofReal, star_one]
    exact ht0_sa.sub (isSelfAdjoint_gpJacobiOp hs hp1 hps)
  have him0 : (⟪l2Basis 0, Ring.inverse (A (t₀ : ℂ)) (l2Basis 0)⟫_ℂ).im = 0 := by
    let φ := Ring.inverse (A (t₀ : ℂ)) (l2Basis 0)
    have hAφ : A (t₀ : ℂ) φ = l2Basis 0 := by
      have hmul := Ring.mul_inverse_cancel (A (t₀ : ℂ)) hA0_unit
      have := congrArg (fun T : L2Nat →L[ℂ] L2Nat ↦ T (l2Basis 0)) hmul
      simpa [φ, mul_apply_eq_comp, one_apply_eq_self] using this
    have hconj : starRingEnd ℂ ⟪l2Basis 0, φ⟫_ℂ = ⟪l2Basis 0, φ⟫_ℂ := by
      calc starRingEnd ℂ ⟪l2Basis 0, φ⟫_ℂ = ⟪φ, A (t₀ : ℂ) φ⟫_ℂ := by rw [← hAφ, inner_conj_symm]
        _ = ⟪(ContinuousLinearMap.adjoint (A (t₀ : ℂ))) φ, φ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪l2Basis 0, φ⟫_ℂ := by
            rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hA0_sa, hAφ]
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  let z : ℝ → ℂ := fun ε ↦ (t₀ : ℂ) + (ε : ℂ) * Complex.I
  let f : ℝ → ℝ := fun ε ↦ (⟪l2Basis 0, Ring.inverse (A (z ε)) (l2Basis 0)⟫_ℂ).im
  have hf_cont : ContinuousAt f 0 := by
    have hz_cont : ContinuousAt z 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hz0 : z 0 = (t₀ : ℂ) := by simp [z]
    have hA_cont : Continuous A := by
      have h1 : A = fun w : ℂ ↦ w • (1 : L2Nat →L[ℂ] L2Nat) - J := by
        ext w ψ; simp [A, Algebra.algebraMap_eq_smul_one]
      rw [h1]
      exact (continuous_id.smul continuous_const).sub continuous_const
    have hAz_cont : ContinuousAt (A ∘ z) 0 :=
      ContinuousAt.comp (hz0.symm ▸ hA_cont.continuousAt) hz_cont
    have hinv_cont : ContinuousAt (Ring.inverse ∘ (A ∘ z)) 0 := by
      have hinv0 : ContinuousAt Ring.inverse ((A ∘ z) 0) := by
        rw [Function.comp_apply, hz0]
        simpa using NormedRing.inverse_continuousAt hA0_unit.unit
      exact ContinuousAt.comp hinv0 hAz_cont
    have heval_cont : Continuous fun T : L2Nat →L[ℂ] L2Nat ↦ (⟪l2Basis 0, T (l2Basis 0)⟫_ℂ).im :=
      Complex.continuous_im.comp
        (continuous_const.inner (ContinuousLinearMap.apply ℂ L2Nat (l2Basis 0)).continuous)
    exact heval_cont.continuousAt.comp hinv_cont
  have hf_lim : Tendsto (fun ε : ℝ ↦ -f ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : -f 0 = 0 := by
      dsimp [f, z]
      rw [zero_mul, add_zero, him0, neg_zero]
    have hlim : Tendsto (fun ε : ℝ ↦ -f ε) (𝓝[>] 0) (𝓝 (-f 0)) :=
      hf_cont.neg.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at hlim
  let c : ℝ := gpSpectralDensity s p t₀ / 2
  have hc_pos : 0 < c := half_pos (gpSpectralDensity_pos_on_Ioo hs hp1 hps ht₀)
  have hcont_w : ContinuousAt (gpSpectralDensity s p) t₀ :=
    (continuousOn_gpSpectralDensity hs hp1).continuousAt (isOpen_Ioo.mem_nhds ht₀)
  have hnhd : Set.Ioo 0 (tauS s ^ 2) ∩ (gpSpectralDensity s p) ⁻¹' Set.Ioi c ∈ 𝓝 t₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀)
      (hcont_w (isOpen_Ioi.mem_nhds (half_lt_self (gpSpectralDensity_pos_on_Ioo hs hp1 hps ht₀))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhd
  have hev_ge : ∀ᶠ ε : ℝ in 𝓝[>] 0, c ≤ -f ε := by
    refine eventually_of_mem (Ioo_mem_nhdsGT hr_pos) fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε.1
    rw [show -f ε = _ from neg_im_inner_resolvent_gpJacobiOp_add_I hs hp1 hps t₀ hε_pos]
    have hsub_ε : Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ Set.Ioo 0 (tauS s ^ 2) := fun t ht ↦ by
      have hball : t ∈ Metric.ball t₀ r := by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
      exact (hr_sub hball).1
    have hint_g : IntegrableOn
        (fun t : ℝ ↦ ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t)
        (Set.Ioo 0 (tauS s ^ 2)) := by
      have haesm : AEStronglyMeasurable
          (fun t : ℝ ↦ ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t)
          (volume.restrict (Set.Ioo 0 (tauS s ^ 2))) := by
        have hrat_cont : Continuous fun t : ℝ ↦ ε / ((t₀ - t) ^ 2 + ε ^ 2) :=
          continuous_const.div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            fun t ↦ (by positivity : (0 : ℝ) < (t₀ - t) ^ 2 + ε ^ 2).ne'
        exact (hrat_cont.measurable.mul
          (measurable_gpSpectralDensity hs hp1)).aestronglyMeasurable.restrict
      refine Integrable.mono'
        (((integrable_gpSpectralDensity hs hp1).norm.const_mul ε⁻¹).integrableOn) haesm
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg hε_pos.le (by positivity))]
      have hle : ε / ((t₀ - t) ^ 2 + ε ^ 2) ≤ ε⁻¹ := by
        have h1 : ε ^ 2 ≤ (t₀ - t) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
        calc ε / ((t₀ - t) ^ 2 + ε ^ 2) ≤ ε / ε ^ 2 :=
              div_le_div_of_nonneg_left hε_pos.le (pow_pos hε_pos 2) h1
          _ = ε⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hε_pos.ne', one_div]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hlo1 : (∫ t in Set.Ioo (t₀ - ε) (t₀ + ε),
          ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t) ≤
        ∫ t in Set.Ioo 0 (tauS s ^ 2),
          ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t :=
      setIntegral_mono_set hint_g
        (ae_of_all _ fun t ↦ mul_nonneg (div_nonneg hε_pos.le (by positivity))
          (gpSpectralDensity_nonneg hs hp1 hps t))
        (ae_of_all volume fun t ht ↦ hsub_ε ht)
    have hlo2 : c ≤ ∫ t in Set.Ioo (t₀ - ε) (t₀ + ε),
          ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t := by
      have hint_const : IntegrableOn (fun _ : ℝ ↦ c / (2 * ε)) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hval : ∫ _ in Set.Ioo (t₀ - ε) (t₀ + ε), c / (2 * ε) = c := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [hε_pos]), smul_eq_mul]
        have h2e : 2 * ε ≠ 0 := by positivity
        calc (t₀ + ε - (t₀ - ε)) * (c / (2 * ε)) = (2 * ε) * (c / (2 * ε)) := by ring
          _ = c := mul_div_cancel₀ c h2e
      rw [← hval]
      refine setIntegral_mono_on hint_const (hint_g.mono_set hsub_ε) measurableSet_Ioo
        fun t ht ↦ ?_
      have hball : t ∈ Metric.ball t₀ r := by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
      have hwt : c ≤ gpSpectralDensity s p t := (Set.mem_Ioi.mp (hr_sub hball).2).le
      have hsq : (t₀ - t) ^ 2 ≤ ε ^ 2 := by nlinarith [ht.1, ht.2]
      have hker_ge : (2 * ε)⁻¹ ≤ ε / ((t₀ - t) ^ 2 + ε ^ 2) := by
        have hden : 0 < (t₀ - t) ^ 2 + ε ^ 2 := by positivity
        calc (2 * ε)⁻¹ = ε / (2 * ε ^ 2) := by field_simp [hε_pos.ne']
          _ ≤ ε / ((t₀ - t) ^ 2 + ε ^ 2) :=
              div_le_div_of_nonneg_left hε_pos.le hden (by linarith)
      calc c / (2 * ε) = (2 * ε)⁻¹ * c := by ring
        _ ≤ ε / ((t₀ - t) ^ 2 + ε ^ 2) * gpSpectralDensity s p t :=
            mul_le_mul hker_ge hwt hc_pos.le (div_nonneg hε_pos.le (by positivity))
    exact hlo2.trans hlo1
  have hc_le : c ≤ 0 := ge_of_tendsto hf_lim hev_ge
  linarith

/-- **Exact real spectrum (`\label{def:jacobi}`, `\label{thm:weyl}`):**
$\sigma_{\mathbb{R}}(J_p) = [0, \zeta_c^{-2}]$ for $2 \le s$ and $1 \le p \le s$. -/
theorem spectrum_real_gpJacobiOp_eq_Icc {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    spectrum ℝ (gpJacobiOp s p hs hp1 hps) = Set.Icc 0 (zetaC s ^ 2)⁻¹ := by
  refine Set.Subset.antisymm (spectrum_real_gpJacobiOp_subset_Icc hs hp1 hps) ?_
  have hclosed : IsClosed (spectrum ℝ (gpJacobiOp s p hs hp1 hps)) :=
    (JacobiOperator.isCompact_spectrum_real_halfLineJacobi _ _).isClosed
  have hIoo : Set.Ioo 0 (tauS s ^ 2) ⊆ spectrum ℝ (gpJacobiOp s p hs hp1 hps) :=
    fun _ ht ↦ mem_spectrum_real_gpJacobiOp_of_mem_Ioo hs hp1 hps ht
  have hcl := hclosed.closure_subset_iff.mpr hIoo
  rwa [closure_Ioo (pow_pos (tauS_pos hs) 2).ne, tauS_sq_eq_inv_zetaC_sq] at hcl

/-- **Exact complex spectrum (`\label{def:jacobi}`, `\label{thm:weyl}`):**
$\sigma_{\mathbb{C}}(J_p) = [0, \zeta_c^{-2}]$ (embedded in $\mathbb{C}$). -/
theorem spectrum_complex_gpJacobiOp_eq_image_Icc {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) :
    spectrum ℂ (gpJacobiOp s p hs hp1 hps) = ((↑) : ℝ → ℂ) '' Set.Icc 0 (zetaC s ^ 2)⁻¹ := by
  rw [gpJacobiOp_def, JacobiOperator.spectrum_complex_halfLineJacobi_eq_image_real,
    ← gpJacobiOp_def, spectrum_real_gpJacobiOp_eq_Icc hs hp1 hps]

/-- **Reciprocal resolvent-domain equivalence (`\label{thm:weyl}`):**
for $u \ne 0$, $u^{-1} \in \rho(J_p)$ iff $u \in \mathbb{C} \setminus [\zeta_c^2, \infty)$. -/
theorem inv_mem_resolventSet_gpJacobiOp_iff {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {u : ℂ} (hu : u ≠ 0) :
    u⁻¹ ∈ resolventSet ℂ (gpJacobiOp s p hs hp1 hps) ↔ u ∈ gpSlitPlane s := by
  have hspec_iff : u⁻¹ ∈ resolventSet ℂ (gpJacobiOp s p hs hp1 hps) ↔
      u⁻¹ ∉ spectrum ℂ (gpJacobiOp s p hs hp1 hps) := by
    simp [spectrum]
  rw [hspec_iff, spectrum_complex_gpJacobiOp_eq_image_Icc hs hp1 hps]
  constructor
  · intro hnot
    rw [gpSlitPlane_eq_setOf]
    intro x hx hu_eq
    have hx_pos : 0 < x := (pow_pos (zetaC_pos hs) 2).trans_le hx
    refine hnot ⟨x⁻¹, ⟨inv_nonneg.mpr hx_pos.le, inv_anti₀ (pow_pos (zetaC_pos hs) 2) hx⟩, ?_⟩
    rw [hu_eq, Complex.ofReal_inv]
  · intro hslit ⟨t, htIcc, htu⟩
    have ht0 : t ≠ 0 := fun h0 ↦ inv_ne_zero hu (by simpa [h0] using htu.symm)
    have ht_pos : 0 < t := lt_of_le_of_ne htIcc.1 ht0.symm
    have hinv_ge : zetaC s ^ 2 ≤ t⁻¹ := by
      have := inv_anti₀ ht_pos htIcc.2
      rwa [inv_inv] at this
    have hu_eq : u = ((t⁻¹ : ℝ) : ℂ) := by
      rw [← inv_inv u, ← htu, Complex.ofReal_inv]
    have hslit_set := hslit
    rw [gpSlitPlane_eq_setOf] at hslit_set
    exact hslit_set (t⁻¹) hinv_ge hu_eq

/-- **Resolvent-parameter Weyl identity (`\label{thm:weyl}`, `\eqref{eq:weyl}`):**
for $u \ne 0$ with $u^{-1} \in \rho(J_p)$, $I - u J_p$ is invertible and
$\mathcal G_p(u) = \langle e_0, (I - u J_p)^{-1} e_0 \rangle$. -/
theorem gpCont_eq_weyl_resolvent_of_inv_mem_resolventSet {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p)
    (hps : p ≤ s) {u : ℂ} (hu : u ≠ 0)
    (hres : u⁻¹ ∈ resolventSet ℂ (gpJacobiOp s p hs hp1 hps)) :
    IsUnit ((1 : L2Nat →L[ℂ] L2Nat) - u • gpJacobiOp s p hs hp1 hps) ∧
      gpCont s p u =
        ⟪l2Basis 0,
          Ring.inverse ((1 : L2Nat →L[ℂ] L2Nat) - u • gpJacobiOp s p hs hp1 hps)
            (l2Basis 0)⟫_ℂ := by
  have hslit : u ∈ gpSlitPlane s :=
    (inv_mem_resolventSet_gpJacobiOp_iff hs hp1 hps hu).mp hres
  exact ⟨isUnit_one_sub_smul_gpJacobiOp hs hp1 hps hslit,
    gpCont_eq_weyl_resolvent hs hp1 hps hslit⟩

end SpectralAndWeyl

end Papers.arxiv_2603_23424
