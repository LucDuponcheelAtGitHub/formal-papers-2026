module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.TransitionFinitePoles
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Infinite-Pole Transition Formula

This module formalizes Section 4 (`sec_infinite_poles`: `lem:polespart`, `thm:infinitepoles`) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):

- Principal-part series `infinitePolesSeries p r a s = ∑' n, polePrincipalPart p r a n s` and
  formal inverse Laplace transform `formalInverseTransform p r a t` (`eq:formalinverse`).
- Analyticity off `{i p_n}`, meromorphy on `ℂ`, local Laurent decomposition at each `i p_n`,
  exponential growth bounds (`eq:funi`), continuity, local integrability, and the bilateral
  Laplace-pair characterization of `infinitePolesSeries` (`lem_polespart`, under
  `eq:convergenceinfinitepoles`).
- The infinite-pole transition formula (`thm_infinitepoles`, `eq:infinitetransitionformula`),
  showing both pointwise `HasSum` convergence and uniform convergence on every compact subset of
  `ℝ` of the residue series $\sum_n \mathrm{Res}_{s = i p_n}((e^{s t} - 1) F(s) / s)$ to
  $\mu_r(t) - \mu_l(t)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Definitions (L433–448, `eq:formalinverse`, `eq:convergenceinfinitepoles`):
    `polePrincipalPart`, `infinitePolesSeries`, `formalInverseTransform`.
  - Lemma 4.1 (L442–489, Eq. (15)):
    `infinitePolesSeries_analyticAt_of_ne`, `infinitePolesSeries_meromorphicOn`,
    `infinitePolesSeries_laurent_sub`, `norm_formalInverseTransform_le`,
    `continuous_formalInverseTransform`, `locallyIntegrable_formalInverseTransform`,
    `isAbsContLaplacePair_infinitePolesSeries`, `lem_polespart`.
  - Theorem 4.2 (L491–529, Eq. (16)):
    `thm_infinitepoles_eq_integral`, `thm_infinitepoles`.

## Source notes

In `Revised_Laplace_ghosts.tex` (L476–482), the display for the Laplace integral of $f(t)$
on $(0, +\infty)$ accidentally omits the $e^{i p_n t}$ factor from `eq:formalinverse`; including it
yields $\int_0^{+\infty} e^{-s t} e^{i p_n t} t^{k-1}/(k-1)!\,dt = (s - i p_n)^{-k}$ exactly.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

/-! ### Principal Parts, Infinite-Pole Series, and Formal Inverse Transform -/

/-- The $n$-th principal-part Laurent polynomial $\sum_{k=1}^{r_n} a_{n,k} / (s - i p_n)^k$
around $s = i p_n$. -/
noncomputable def polePrincipalPart (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (n : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (r n), a n k / (s - (p n : ℂ) * Complex.I) ^ k

/-- Function-level unfolding of `polePrincipalPart`. -/
theorem polePrincipalPart_def (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) (n : ℕ) :
    polePrincipalPart p r a n = fun s : ℂ ↦
      ∑ k ∈ Finset.Icc 1 (r n), a n k / (s - (p n : ℂ) * Complex.I) ^ k := by
  unfold polePrincipalPart; rfl

/-- Pointwise evaluation of `polePrincipalPart`. -/
@[simp, grind =]
theorem polePrincipalPart_apply (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) (n : ℕ) (s : ℂ) :
    polePrincipalPart p r a n s =
      ∑ k ∈ Finset.Icc 1 (r n), a n k / (s - (p n : ℂ) * Complex.I) ^ k := by
  unfold polePrincipalPart; rfl

/-- The formal principal-part series $P(s) = \sum_{n=0}^{\infty} P_n(s)$. -/
noncomputable def infinitePolesSeries (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (s : ℂ) : ℂ :=
  ∑' n : ℕ, polePrincipalPart p r a n s

/-- Function-level unfolding of `infinitePolesSeries`. -/
theorem infinitePolesSeries_def (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) :
    infinitePolesSeries p r a = fun s : ℂ ↦ ∑' n : ℕ, polePrincipalPart p r a n s := by
  unfold infinitePolesSeries; rfl

/-- Pointwise evaluation of `infinitePolesSeries`. -/
@[simp, grind =]
theorem infinitePolesSeries_apply (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) (s : ℂ) :
    infinitePolesSeries p r a s = ∑' n : ℕ, polePrincipalPart p r a n s := by
  unfold infinitePolesSeries; rfl

/-- The formal inverse Laplace transform `eq:formalinverse` associated to the principal-part
series: $f(t) = \sum_{n=0}^{\infty} e^{i p_n t} \sum_{k=1}^{r_n} a_{n,k} \frac{t^{k-1}}{(k-1)!}$.
-/
noncomputable def formalInverseTransform (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (t : ℝ) : ℂ :=
  ∑' n : ℕ, Complex.exp ((p n : ℂ) * Complex.I * (t : ℂ)) *
    ∑ k ∈ Finset.Icc 1 (r n), a n k * ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))

/-- Function-level unfolding of `formalInverseTransform`. -/
theorem formalInverseTransform_def (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) :
    formalInverseTransform p r a = fun t : ℝ ↦
      ∑' n : ℕ, Complex.exp ((p n : ℂ) * Complex.I * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r n), a n k * ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  unfold formalInverseTransform; rfl

/-- Pointwise evaluation of `formalInverseTransform`. -/
@[simp, grind =]
theorem formalInverseTransform_apply (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) (t : ℝ) :
    formalInverseTransform p r a t =
      ∑' n : ℕ, Complex.exp ((p n : ℂ) * Complex.I * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r n), a n k * ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  unfold formalInverseTransform; rfl

/-! ### Local Decomposition, Analyticity, and Meromorphy of `infinitePolesSeries` -/

private lemma sub_im_le_norm_sub_mul_I_of_gt {s : ℂ} {R q : ℝ} (hq : R < |q|) :
    R - |s.im| ≤ ‖s - (q : ℂ) * Complex.I‖ := by
  calc R - |s.im| ≤ |q| - |s.im| := by linarith
    _ ≤ |q - s.im| := abs_sub_abs_le_abs_sub q s.im
    _ = |(s - (q : ℂ) * Complex.I).im| := by rw [abs_sub_comm]; simp
    _ ≤ ‖s - (q : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _

private lemma norm_polePrincipalPart_le_of_one_le {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    {n : ℕ} {s : ℂ} (hs : 1 ≤ ‖s - (p n : ℂ) * Complex.I‖) :
    ‖polePrincipalPart p r a n s‖ ≤ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ := by
  rw [polePrincipalPart_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_div, norm_pow]; exact div_le_self (norm_nonneg _) (one_le_pow₀ hs)

private lemma analyticAt_polePrincipalPart {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    {n : ℕ} {s : ℂ} (hne : s ≠ (p n : ℂ) * Complex.I) :
    AnalyticAt ℂ (polePrincipalPart p r a n) s := by
  simp only [polePrincipalPart_def]
  exact Finset.analyticAt_fun_sum (Finset.Icc 1 (r n)) fun k _ ↦
    analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow k)
      (pow_ne_zero k (sub_ne_zero.mpr hne))

private lemma exists_local_decomp_infinitePolesSeries {p : ℕ → ℝ} {r : ℕ → ℕ}
    {a : ℕ → ℕ → ℂ} (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv1 : Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖) (s₀ : ℂ) :
    ∃ (F : Finset ℕ) (tail : ℂ → ℂ),
      (∀ n : ℕ, n ∈ F ↔ |p n| ≤ |s₀.im| + 2) ∧ AnalyticAt ℂ tail s₀ ∧
      (∀ s ∈ Metric.ball s₀ 1, Summable fun n : ℕ ↦ polePrincipalPart p r a n s) ∧
      infinitePolesSeries p r a =ᶠ[𝓝 s₀]
        fun s : ℂ ↦ (∑ n ∈ F, polePrincipalPart p r a n s) + tail s := by
  let F : Finset ℕ := (hp_disc (|s₀.im| + 2)).toFinset
  let tail : ℂ → ℂ := fun s ↦ ∑' n : ↑((F : Set ℕ)ᶜ), polePrincipalPart p r a n.1 s
  have hF_mem : ∀ n : ℕ, n ∈ F ↔ |p n| ≤ |s₀.im| + 2 := fun _ ↦ by simp [F]
  have hden_gt : ∀ n ∉ F, ∀ s ∈ Metric.ball s₀ 1, 1 < ‖s - (p n : ℂ) * Complex.I‖ := by
    intro n hn s hs
    have him : |s.im - s₀.im| < 1 := (Complex.abs_im_le_norm (s - s₀)).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
    have htri : |s.im| ≤ |s.im - s₀.im| + |s₀.im| := by simpa using abs_add_le (s.im - s₀.im) s₀.im
    have hgt : |s₀.im| + 2 < |p n| := lt_of_not_ge fun hle ↦ hn ((hF_mem n).mpr hle)
    linarith [sub_im_le_norm_sub_mul_I_of_gt (s := s) hgt]
  have htail_an : AnalyticAt ℂ tail s₀ :=
    ((SummableLocallyUniformlyOn_of_locally_bounded Metric.isOpen_ball fun K hK _ ↦
      ⟨fun n : ↑((F : Set ℕ)ᶜ) ↦ ∑ k ∈ Finset.Icc 1 (r n.1), ‖a n.1 k‖,
        hconv1.comp_injective Subtype.coe_injective, fun n s hs ↦
          norm_polePrincipalPart_le_of_one_le (hden_gt n.1 n.2 s (hK hs)).le⟩).differentiableOn
      Metric.isOpen_ball fun n s hs ↦ (analyticAt_polePrincipalPart fun h0 ↦ by
        have h1 := hden_gt n.1 n.2 s hs; rw [h0, sub_self, norm_zero] at h1
        linarith).differentiableAt).analyticAt (Metric.ball_mem_nhds s₀ zero_lt_one)
  have hsum : ∀ s ∈ Metric.ball s₀ 1, Summable fun n : ℕ ↦ polePrincipalPart p r a n s :=
    fun s hs ↦ (Finset.summable_compl_iff F).mp ((hconv1.comp_injective
      Subtype.coe_injective).of_norm_bounded fun n ↦
        norm_polePrincipalPart_le_of_one_le (hden_gt n.1 n.2 s hs).le)
  refine ⟨F, tail, hF_mem, htail_an, hsum, Filter.eventuallyEq_of_mem
    (Metric.ball_mem_nhds s₀ zero_lt_one) fun s hs ↦ ?_⟩
  rw [infinitePolesSeries_apply, (hsum s hs).sum_add_tsum_compl (s := F)]

private lemma hconv_one {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ := by simpa using hconv 1 zero_lt_one

/-- Pointwise summability of `infinitePolesSeries p r a s` at every $s \in \mathbb{C}$. -/
theorem summable_infinitePolesSeries {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    (s : ℂ) : Summable fun n : ℕ ↦ polePrincipalPart p r a n s :=
  (exists_local_decomp_infinitePolesSeries hp_disc
    (hconv_one hconv) s).choose_spec.choose_spec.2.2.1 s (Metric.mem_ball_self zero_lt_one)

/-- Away from the poles $\{i p_n\}$, `infinitePolesSeries p r a` is complex analytic. -/
theorem infinitePolesSeries_analyticAt_of_ne {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ (p n : ℂ) * Complex.I) :
    AnalyticAt ℂ (infinitePolesSeries p r a) s := by
  obtain ⟨F, tail, _, htail_an, _, hEq⟩ :=
    exists_local_decomp_infinitePolesSeries hp_disc (hconv_one hconv) s
  exact ((Finset.analyticAt_fun_sum F fun n _ ↦ analyticAt_polePrincipalPart (hs n)).add
    htail_an).congr hEq.symm

/-- Under `eq:convergenceinfinitepoles` and discrete pole locations, `infinitePolesSeries p r a`
is meromorphic on $\mathbb{C}$ (`lem:polespart`). -/
theorem infinitePolesSeries_meromorphicOn {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    MeromorphicOn (infinitePolesSeries p r a) univ := fun s _ ↦ by
  obtain ⟨F, tail, _, htail_an, _, hEq⟩ :=
    exists_local_decomp_infinitePolesSeries hp_disc (hconv_one hconv) s
  refine ((MeromorphicAt.fun_sum fun n _ ↦ ?_).add htail_an.meromorphicAt).congr
    (nhdsWithin_le_nhds hEq.symm)
  simp only [polePrincipalPart_def]; exact MeromorphicAt.fun_sum fun k _ ↦ by fun_prop

/-- Around each pole $s = i p_n$, subtracting `polePrincipalPart p r a n` from
`infinitePolesSeries p r a` leaves a function analytic at $i p_n$. -/
theorem infinitePolesSeries_laurent_sub {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_inj : Function.Injective p) (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    (n : ℕ) :
    AnalyticAt ℂ (fun s : ℂ ↦ infinitePolesSeries p r a s - polePrincipalPart p r a n s)
      ((p n : ℂ) * Complex.I) := by
  let s₀ : ℂ := (p n : ℂ) * Complex.I
  obtain ⟨F, tail, hF_mem, htail_an, _, hEq⟩ :=
    exists_local_decomp_infinitePolesSeries hp_disc (hconv_one hconv) s₀
  have hg_an : AnalyticAt ℂ (fun s ↦ (∑ m ∈ F.erase n, polePrincipalPart p r a m s) + tail s)
      s₀ := by
    refine (Finset.analyticAt_fun_sum (F.erase n) fun m hm ↦ ?_).add htail_an
    refine analyticAt_polePrincipalPart fun h0 ↦ (Finset.mem_erase.mp hm).1 (hp_inj ?_).symm
    simpa [s₀] using congrArg Complex.im h0
  refine hg_an.congr ?_
  filter_upwards [hEq] with s hs
  rw [hs, ← Finset.add_sum_erase _ _ ((hF_mem n).mpr (by simp [s₀]))]; ring

/-! ### Growth Bound, Continuity, and Laplace Transform of `formalInverseTransform` -/

private noncomputable def invTerm (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((p n : ℂ) * Complex.I * (t : ℂ)) *
    ∑ k ∈ Finset.Icc 1 (r n), a n k * ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))

private lemma formalInverseTransform_eq_tsum_invTerm (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (t : ℝ) : formalInverseTransform p r a t = ∑' n : ℕ, invTerm p r a n t :=
  formalInverseTransform_apply p r a t

private lemma norm_invTerm_le {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (t : ℝ) :
    ‖invTerm p r a n t‖ ≤
      (ε * ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) * Real.exp (ε * |t|) := by
  have hexp : ‖Complex.exp ((p n : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show ((p n : ℂ) * Complex.I * (t : ℂ)).re = 0 by simp [mul_assoc],
      Real.exp_zero]
  rw [invTerm, norm_mul, hexp, one_mul, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hdiv_le : |t| ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp (ε * |t|) / ε ^ (k - 1) := by
    rw [le_div_iff₀ (pow_pos hε _), mul_comm _ (ε ^ (k - 1)), ← mul_div_assoc, ← mul_pow]
    exact Real.pow_div_factorial_le_exp (ε * |t|) (by positivity) (k - 1)
  have heps : ε * (‖a n k‖ / ε ^ k) = ‖a n k‖ / ε ^ (k - 1) := by
    rw [show ε ^ k = ε * ε ^ (k - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1, pow_succ']]
    field_simp [hε.ne']
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, heps]
  exact (mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)).trans_eq (by ring)

/-- Sub-exponential growth bound `eq:funi` on `formalInverseTransform`: for every $\varepsilon > 0$
there exists $C \ge 0$ such that $\|f(t)\| \le C e^{\varepsilon |t|}$ for all $t \in \mathbb{R}$. -/
theorem norm_formalInverseTransform_le {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖formalInverseTransform p r a t‖ ≤ C * Real.exp (ε * |t|) := fun ε hε ↦ by
  let M : ℕ → ℝ := fun n ↦ ε * ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k
  refine ⟨∑' n : ℕ, M n, tsum_nonneg fun n ↦ by positivity, fun t ↦ ?_⟩
  have hbd_sum := ((hconv ε hε).mul_left ε).mul_right (Real.exp (ε * |t|))
  have hnorm_sum : Summable fun n : ℕ ↦ ‖invTerm p r a n t‖ :=
    hbd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_invTerm_le hε n t)
  rw [formalInverseTransform_eq_tsum_invTerm]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum (fun n ↦ norm_invTerm_le hε n t) hbd_sum).trans_eq tsum_mul_right)

private lemma continuous_invTerm (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ) (n : ℕ) :
    Continuous (invTerm p r a n) := by
  unfold invTerm
  exact Continuous.mul (by fun_prop) (continuous_finsetSum _ fun _ _ ↦ by fun_prop)

/-- Under `eq:convergenceinfinitepoles`, `formalInverseTransform p r a` is continuous on
$\mathbb{R}$. -/
theorem continuous_formalInverseTransform {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    Continuous (formalInverseTransform p r a) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let R : ℝ := |t₀| + 1
  have hcont_sub : Continuous (fun t : ↥(Metric.ball t₀ 1) ↦ ∑' n : ℕ, invTerm p r a n t.1) := by
    refine continuous_tsum (u := fun n ↦ (∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖) * Real.exp R)
      (fun n ↦ (continuous_invTerm p r a n).comp continuous_subtype_val)
      ((hconv_one hconv).mul_right (Real.exp R)) fun n t ↦ ?_
    have ht_abs : |t.1| ≤ R := by
      have hdist : |t.1 - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp t.2
      have htri : |t.1| ≤ |t.1 - t₀| + |t₀| := by simpa using abs_add_le (t.1 - t₀) t₀
      linarith
    exact (norm_invTerm_le zero_lt_one n t.1).trans (by
      simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_abs)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  refine (ContinuousOn.continuousAt ?_ (Metric.ball_mem_nhds t₀ zero_lt_one))
  rw [continuousOn_iff_continuous_domRestrict, show (Metric.ball t₀ 1).domRestrict
    (formalInverseTransform p r a) = fun t : ↥(Metric.ball t₀ 1) ↦
      ∑' n : ℕ, invTerm p r a n t.1 from by ext t; exact formalInverseTransform_eq_tsum_invTerm ..]
  exact hcont_sub

/-- Under `eq:convergenceinfinitepoles`, `formalInverseTransform p r a` is locally integrable on
$\mathbb{R}$. -/
theorem locallyIntegrable_formalInverseTransform {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    LocallyIntegrable (formalInverseTransform p r a) volume :=
  (continuous_formalInverseTransform hconv).locallyIntegrable

private lemma integrableOn_pow_mul_cexp_neg_mul_Ioi (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
  refine Integrable.mono' (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m hz)
    ((by fun_prop : Continuous fun t : ℝ ↦ _).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp,
    show (-z * (t : ℂ)).re = -(z.re * t) by simp]

private lemma integral_pow_mul_cexp_neg_mul_Ioi (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * Complex.exp (-z * (t : ℂ)) =
      (m.factorial : ℂ) / z ^ (m + 1) := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hz) 0]; simp [neg_div_neg_eq]
  | succ m ih =>
    have hibp : ∀ B : ℝ, 0 ≤ B →
        ∫ t in (0 : ℝ)..B, (t : ℂ) ^ (m + 1) * Complex.exp (-z * (t : ℂ)) =
          -(B : ℂ) ^ (m + 1) * Complex.exp (-z * (B : ℂ)) / z + ((m + 1 : ℕ) : ℂ) / z *
            ∫ t in (0 : ℝ)..B, (t : ℂ) ^ m * Complex.exp (-z * (t : ℂ)) := fun B _ ↦ by
      have hu : ∀ x ∈ uIcc (0 : ℝ) B, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m) x :=
        fun x _ ↦ by simpa using (hasDerivAt_pow (m + 1) (x : ℂ)).comp_ofReal
      have hv : ∀ x ∈ uIcc (0 : ℝ) B, HasDerivAt (fun t : ℝ ↦ -Complex.exp (-z * (t : ℂ)) / z)
          (Complex.exp (-z * (x : ℂ))) x := fun x _ ↦
        ((((hasDerivAt_id (x : ℂ)).const_mul (-z)).cexp).neg.div_const
          z).comp_ofReal.congr_deriv (by simp only [id, mul_one]; field_simp [hz_ne])
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((by fun_prop : Continuous _).intervalIntegrable 0 B)
        ((by fun_prop : Continuous _).intervalIntegrable 0 B)]
      simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero]
      simp_rw [show ∀ t : ℝ, ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m *
          (-Complex.exp (-z * (t : ℂ)) / z) = -(((m + 1 : ℕ) : ℂ) / z) *
          ((t : ℂ) ^ m * Complex.exp (-z * (t : ℂ))) from fun _ ↦ by ring,
        intervalIntegral.integral_const_mul]; ring
    have hlim_bd : Tendsto (fun B : ℝ ↦
        -(B : ℂ) ^ (m + 1) * Complex.exp (-z * (B : ℂ)) / z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
          (tendsto_id.const_mul_atTop hz)).const_mul (1 / (z.re ^ (m + 1) * ‖z‖)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
      rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hB, Complex.norm_exp, show (-z * (B : ℂ)).re = -(z.re * B) by simp, mul_pow]
      field_simp [hz.ne', (norm_pos_iff.mpr hz_ne).ne']; rfl
    have hres := tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_pow_mul_cexp_neg_mul_Ioi (m + 1) hz) tendsto_id).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun B hB ↦ hibp B hB))
      (hlim_bd.add ((tendsto_const_nhds (x := ((m + 1 : ℕ) : ℂ) / z)).mul
        (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_pow_mul_cexp_neg_mul_Ioi m hz)
          tendsto_id)))
    rw [hres, zero_add, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private lemma integrable_cexp_neg_mul_Ioi_of_formalInverse {p : ℕ → ℝ} {r : ℕ → ℕ}
    {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t)
      (Ioi 0) volume := by
  obtain ⟨C, -, hC⟩ := norm_formalInverseTransform_le hconv (s.re / 2) (half_pos hs)
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)) 0).const_mul C)
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).mul
      (continuous_formalInverseTransform hconv)).aestronglyMeasurable.restrict
    (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
  refine (mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le).trans_eq ?_
  rw [abs_of_nonneg (ht : 0 < t).le, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma integral_Ioi_cexp_neg_mul_formalInverseTransform {p : ℕ → ℝ} {r : ℕ → ℕ}
    {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t) =
      infinitePolesSeries p r a s := by
  let ε : ℝ := s.re / 2
  have hε : 0 < ε := half_pos hs
  let M : ℕ → ℝ := fun n ↦ ε * ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k
  let F : ℕ → ℝ → ℂ := fun n t ↦ Complex.exp (-s * (t : ℂ)) * invTerm p r a n t
  have hF_bd : ∀ n : ℕ, ∀ t ∈ Ioi (0 : ℝ), ‖F n t‖ ≤ M n * Real.exp (-ε * t) := fun n t ht ↦ by
    dsimp only [F]; rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
    refine (mul_le_mul_of_nonneg_left (norm_invTerm_le hε n t) (Real.exp_pos _).le).trans_eq ?_
    rw [abs_of_nonneg (ht : 0 < t).le, mul_left_comm, ← Real.exp_add]; congr 2; dsimp [ε]; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul (M n))
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).mul
        (continuous_invTerm p r a n)).aestronglyMeasurable.restrict
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ hF_bd n t ht)
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    refine ((hconv ε hε).mul_left ε |>.mul_right (1 / ε)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦
      (setIntegral_mono_on (hF_int n).norm ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε)
        0).const_mul (M n)) measurableSet_Ioi (hF_bd n)).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hε) 0]
    simp only [M, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [show (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t) =
      fun t : ℝ ↦ ∑' n : ℕ, F n t from by
      ext t; rw [formalInverseTransform_eq_tsum_invTerm, ← tsum_mul_left],
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum, infinitePolesSeries_apply]
  refine tsum_congr fun n ↦ ?_
  let z : ℂ := s - (p n : ℂ) * Complex.I
  have hz : 0 < z.re := by simpa [z] using hs
  have hF_fn : F n = fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 (r n),
      (a n k / ((k - 1).factorial : ℂ)) * ((t : ℂ) ^ (k - 1) * Complex.exp (-z * (t : ℂ))) := by
    ext t; dsimp only [F, invTerm, z]; rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add, show -s * (t : ℂ) + (p n : ℂ) * Complex.I * (t : ℂ) =
      -(s - (p n : ℂ) * Complex.I) * (t : ℂ) by ring]; ring
  rw [hF_fn, MeasureTheory.integral_finsetSum (Finset.Icc 1 (r n)) fun k _ ↦
      (integrableOn_pow_mul_cexp_neg_mul_Ioi (k - 1) hz).const_mul _, polePrincipalPart_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul, integral_pow_mul_cexp_neg_mul_Ioi (k - 1) hz,
    Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
  have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [z]; field_simp [hfac]

private lemma formalInverseTransform_neg_reflect (p : ℕ → ℝ) (r : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (u : ℝ) :
    formalInverseTransform (fun n ↦ -p n) r (fun n k ↦ -a n k * (-1) ^ (k - 1)) u =
      -formalInverseTransform p r a (-u) := by
  simp only [formalInverseTransform_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib,
    show Complex.exp (((-p n : ℝ) : ℂ) * Complex.I * (u : ℂ)) =
      Complex.exp ((p n : ℂ) * Complex.I * ((-u : ℝ) : ℂ)) by congr 1; simp [Complex.ofReal_neg]]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_neg, show (-↑u : ℂ) = (-1 : ℂ) * (u : ℂ) by ring, mul_pow]; ring

private lemma infinitePolesSeries_neg_reflect {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    {s : ℂ} (hs : s.re < 0) :
    infinitePolesSeries (fun n ↦ -p n) r (fun n k ↦ -a n k * (-1) ^ (k - 1)) (-s) =
      infinitePolesSeries p r a s := by
  simp only [infinitePolesSeries_apply, polePrincipalPart_apply]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hw : s - (p n : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hpow : (-1 : ℂ) ^ k = (-1 : ℂ) * (-1 : ℂ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1, pow_succ']
  rw [show (-s - ((-p n : ℝ) : ℂ) * Complex.I) ^ k =
      (-1 : ℂ) * (-1 : ℂ) ^ (k - 1) * (s - (p n : ℂ) * Complex.I) ^ k by
    rw [show (-s - ((-p n : ℝ) : ℂ) * Complex.I) = -(s - (p n : ℂ) * Complex.I) by
      simp [Complex.ofReal_neg]; ring, neg_eq_neg_one_mul, mul_pow, hpow]]
  field_simp [pow_ne_zero k hw, pow_ne_zero (k - 1) (by norm_num : (-1 : ℂ) ≠ 0)]

private lemma cexp_neg_mul_formalInverse_reflect {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (s : ℂ) (t : ℝ) :
    Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t =
      -(Complex.exp (-(-s) * ((-t : ℝ) : ℂ)) *
        formalInverseTransform (fun n ↦ -p n) r (fun n k ↦ -a n k * (-1) ^ (k - 1)) (-t)) := by
  rw [formalInverseTransform_neg_reflect]; simp [Complex.ofReal_neg, mul_neg]

private lemma integrable_cexp_neg_mul_Iio_of_formalInverse {p : ℕ → ℝ} {r : ℕ → ℕ}
    {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t)
      (Iio 0) volume := by
  have hIio := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).mpr
    (integrable_cexp_neg_mul_Ioi_of_formalInverse (p := fun n ↦ -p n)
      (a := fun n k ↦ -a n k * (-1) ^ (k - 1))
      (fun ε hε ↦ by simpa [norm_mul, norm_pow] using hconv ε hε) (s := -s)
      (by simpa using neg_pos.mpr hs)).neg
  rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) from by ext t; simp] at hIio
  exact hIio.congr_fun (fun t _ ↦ (cexp_neg_mul_formalInverse_reflect s t).symm) measurableSet_Iio

private lemma neg_integral_Iio_cexp_neg_mul_formalInverseTransform {p : ℕ → ℝ} {r : ℕ → ℕ}
    {a : ℕ → ℕ → ℂ}
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    {s : ℂ} (hs : s.re < 0) :
    (-∫ t in Iio (0 : ℝ), Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t) =
      infinitePolesSeries p r a s := by
  have h1 : (∫ t in Iio (0 : ℝ), Complex.exp (-s * (t : ℂ)) * formalInverseTransform p r a t) =
      ∫ t in Neg.neg ⁻¹' Ioi (0 : ℝ), -(Complex.exp (-(-s) * ((-t : ℝ) : ℂ)) *
        formalInverseTransform (fun n ↦ -p n) r (fun n k ↦ -a n k * (-1) ^ (k - 1)) (-t)) := by
    rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) from by ext t; simp]
    exact setIntegral_congr_fun measurableSet_Iio fun t _ ↦ cexp_neg_mul_formalInverse_reflect s t
  rw [h1, (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (fun u : ℝ ↦
      -(Complex.exp (-(-s) * (u : ℂ)) * formalInverseTransform (fun n ↦ -p n) r
        (fun n k ↦ -a n k * (-1) ^ (k - 1)) u)) (Ioi 0), integral_neg, neg_neg,
    integral_Ioi_cexp_neg_mul_formalInverseTransform
      (fun ε hε ↦ by simpa [norm_mul, norm_pow] using hconv ε hε)
      (by simpa using neg_pos.mpr hs), infinitePolesSeries_neg_reflect hs]

private lemma tendsto_intervalIntegral_of_integrable {h : ℝ → ℂ} (hh : Integrable h volume) :
    Tendsto (fun q : ℝ × ℝ ↦ ∫ t in q.1..q.2, h t) (atBot ×ˢ atTop) (𝓝 (∫ t : ℝ, h t)) := by
  rw [show ∫ t : ℝ, h t = (∫ t in Iic (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), h t by
    rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ]]
  exact (((intervalIntegral_tendsto_integral_Iic 0 hh.integrableOn tendsto_id).comp
    tendsto_fst).add ((intervalIntegral_tendsto_integral_Ioi 0 hh.integrableOn tendsto_id).comp
    tendsto_snd)).congr fun _ ↦
    intervalIntegral.integral_add_adjacent_intervals hh.intervalIntegrable hh.intervalIntegrable

/-- The half-line cutoffs $f_l(t) = f(t)(H(t) - 1)$ and $f_r(t) = f(t) H(t)$ of
`formalInverseTransform p r a` form an absolutely continuous Laplace pair for
`infinitePolesSeries p r a` on $\mathbb{C}$ with separatrix $\mathrm{Re}\,s = 0$
(`lem:polespart`). -/
theorem isAbsContLaplacePair_infinitePolesSeries {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    let f := formalInverseTransform p r a
    let f_l := fun t : ℝ ↦ if t < 0 then -f t else 0
    let f_r := fun t : ℝ ↦ if 0 ≤ t then f t else 0
    IsAbsContLaplacePair (infinitePolesSeries p r a) f_l f_r ⊥ 0 ⊤ := by
  intro f f_l f_r
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_formalInverseTransform hconv
  refine
    { hac := EReal.bot_lt_coe 0, hcb := EReal.coe_lt_top 0
      meromorphicOn := fun s _ ↦ infinitePolesSeries_meromorphicOn hp_disc hconv s (mem_univ s)
      locInt_left := (show f_l = (Iio (0 : ℝ)).indicator (-f) from by
        ext t; simp [f_l, indicator, mem_Iio]) ▸ hf_loc.neg.indicator measurableSet_Iio
      locInt_right := (show f_r = (Ici (0 : ℝ)).indicator f from by
        ext t; simp [f_r, indicator, mem_Ici]) ▸ hf_loc.indicator measurableSet_Ici
      rep_left := fun s hs ↦ ?_, rep_right := fun s hs ↦ ?_ }
  · have hs_neg : s.re < 0 := EReal.coe_lt_coe_iff.mp (mem_verticalStrip_iff _ _ _ |>.mp hs).2
    have hind : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f_l t) =
        (Iio (0 : ℝ)).indicator (fun t : ℝ ↦ -(Complex.exp (-s * (t : ℂ)) * f t)) := by
      ext t; by_cases ht : t < 0 <;> simp [f_l, indicator, mem_Iio, ht]
    rw [show infinitePolesSeries p r a s = ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f_l t by
      rw [hind, integral_indicator measurableSet_Iio, integral_neg,
        neg_integral_Iio_cexp_neg_mul_formalInverseTransform hconv hs_neg]]
    exact tendsto_intervalIntegral_of_integrable (((integrable_indicator_iff measurableSet_Iio).mpr
      (integrable_cexp_neg_mul_Iio_of_formalInverse hconv hs_neg).neg).congr
      (EventuallyEq.of_eq hind.symm))
  · have hs_pos : 0 < s.re := EReal.coe_lt_coe_iff.mp (mem_verticalStrip_iff _ _ _ |>.mp hs).1
    have hind : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f_r t) =
        (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [f_r, indicator, mem_Ici, ht]
    rw [show infinitePolesSeries p r a s = ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f_r t by
      rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_Ioi_cexp_neg_mul_formalInverseTransform hconv hs_pos]]
    exact tendsto_intervalIntegral_of_integrable (((integrable_indicator_iff measurableSet_Ici).mpr
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrable_cexp_neg_mul_Ioi_of_formalInverse hconv hs_pos))).congr
      (EventuallyEq.of_eq hind.symm))

/-- **Principal-part Laplace pair lemma** (`lem:polespart`): under `eq:convergenceinfinitepoles`
and discrete pole locations, `formalInverseTransform p r a` is locally integrable, splits into
half-line cutoffs $(f_l, f_r)$ forming an absolutely continuous Laplace pair for
`infinitePolesSeries p r a` on $\mathbb{C}$ with $f_r - f_l = f$, and `infinitePolesSeries p r a`
is meromorphic on $\mathbb{C}$. -/
theorem lem_polespart {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k) :
    let f := formalInverseTransform p r a
    let f_l := fun t : ℝ ↦ if t < 0 then -f t else 0
    let f_r := fun t : ℝ ↦ if 0 ≤ t then f t else 0
    LocallyIntegrable f volume ∧
      IsAbsContLaplacePair (infinitePolesSeries p r a) f_l f_r ⊥ 0 ⊤ ∧
      (∀ t : ℝ, f_r t - f_l t = f t) ∧
      MeromorphicOn (infinitePolesSeries p r a) univ := by
  intro f f_l f_r
  refine ⟨locallyIntegrable_formalInverseTransform hconv,
    isAbsContLaplacePair_infinitePolesSeries hp_disc hconv, fun t ↦ ?_,
    infinitePolesSeries_meromorphicOn hp_disc hconv⟩
  by_cases ht : 0 ≤ t <;> simp [f_l, f_r, ht, not_lt.mpr, lt_of_not_ge]

/-! ### The Infinite-Pole Transition Theorem (`thm:infinitepoles`) -/

private lemma isMidpointNormalized_sub {f g : ℝ → ℂ} (hf : LocallyBoundedVariationOn f univ)
    (hg : LocallyBoundedVariationOn g univ) (hnf : Function.IsMidpointNormalized f)
    (hng : Function.IsMidpointNormalized g) : Function.IsMidpointNormalized (f - g) := by
  rw [Function.isMidpointNormalized_iff]
  refine ⟨by simp [hnf.zero, hng.zero], fun t ↦ ?_⟩
  have hRL : Function.rightLim (f - g) t = Function.rightLim f t - Function.rightLim g t :=
    _root_.rightLim_eq_of_tendsto ((hf.tendsto_rightLim t).sub (hg.tendsto_rightLim t))
  have hLR : Function.leftLim (f - g) t = Function.leftLim f t - Function.leftLim g t :=
    _root_.leftLim_eq_of_tendsto ((hf.tendsto_leftLim t).sub (hg.tendsto_leftLim t))
  rw [hRL, hLR, Pi.sub_apply, hnf.apply_eq t, hng.apply_eq t, ← smul_sub]; congr 1; abel

private lemma hasBilateralLaplace_sub {μ ν : ℝ → ℂ} {s F G : ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hν : LocallyBoundedVariationOn ν univ)
    (hF : BilateralLaplace.HasBilateralLaplace μ s F)
    (hG : BilateralLaplace.HasBilateralLaplace ν s G) :
    BilateralLaplace.HasBilateralLaplace (fun t ↦ μ t - ν t) s (F - G) := by
  rw [BilateralLaplace.hasBilateralLaplace_iff] at hF hG ⊢
  refine (hF.sub hG).congr fun q ↦ ?_
  rw [show (fun t : ℝ ↦ μ t - ν t) = μ + -ν from by ext t; simp [sub_eq_add_neg],
    BilateralLaplace.riemannStieltjesCExp_add_fun (hμ.intervalIntegrable q.1 q.2)
      (hν.intervalIntegrable q.1 q.2).neg,
    BilateralLaplace.riemannStieltjesCExp_neg, sub_eq_add_neg]

private lemma isLaplacePair_sub {a_left b_right : ℝ} (ha : a_left < 0) (hb : 0 < b_right)
    {F G : ℂ → ℂ} {μ_l μ_r ν_l ν_r : ℝ → ℂ}
    (hF : IsLaplacePair F μ_l μ_r (a_left : EReal) 0 (b_right : EReal))
    (hG : IsLaplacePair G ν_l ν_r ⊥ 0 ⊤)
    (hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ F s - G s)
      (verticalStrip (a_left : EReal) (b_right : EReal))) :
    IsLaplacePair (fun s : ℂ ↦ F s - G s) (fun t ↦ μ_l t - ν_l t) (fun t ↦ μ_r t - ν_r t)
      (a_left : EReal) 0 (b_right : EReal) where
  hac := EReal.coe_lt_coe_iff.mpr ha
  hcb := EReal.coe_lt_coe_iff.mpr hb
  meromorphicOn s hs := ((hdiff.analyticOnNhd (isOpen_verticalStrip _ _)) s hs).meromorphicAt
  lbv_left := hF.lbv_left.sub hG.lbv_left
  lbv_right := hF.lbv_right.sub hG.lbv_right
  norm_left := isMidpointNormalized_sub hF.lbv_left hG.lbv_left hF.norm_left hG.norm_left
  norm_right := isMidpointNormalized_sub hF.lbv_right hG.lbv_right hF.norm_right hG.norm_right
  rep_left := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsa hs0 ↦
    hasBilateralLaplace_sub hF.lbv_left hG.lbv_left (hF.rep_left.apply hsa hs0)
      (hG.rep_left.apply (EReal.bot_lt_coe s.re) hs0)
  rep_right := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hs0 hsb ↦
    hasBilateralLaplace_sub hF.lbv_right hG.lbv_right (hF.rep_right.apply hs0 hsb)
      (hG.rep_right.apply hs0 (EReal.coe_lt_top s.re))

/-- **Integral form of the infinite-pole transition formula** (`thm:infinitepoles` intermediate
identity): $\mu_r(t) - \mu_l(t) = \int_0^t f(u)\,du$ where $f$ is `formalInverseTransform p r a`.
-/
theorem thm_infinitepoles_eq_integral {a_left b_right : ℝ} (ha : a_left < 0) (hb : 0 < b_right)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a_left : EReal) 0 (b_right : EReal))
    {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    (hH_diff : DifferentiableOn ℂ (fun s : ℂ ↦ F s - infinitePolesSeries p r a s)
      (verticalStrip (a_left : EReal) (b_right : EReal)))
    (hH_PL : SatisfiesPLCondition (fun s : ℂ ↦ F s - infinitePolesSeries p r a s)
      a_left b_right) :
    ∀ t : ℝ, μ_r t - μ_l t = ∫ u in (0 : ℝ)..t, formalInverseTransform p r a u := by
  let f := formalInverseTransform p r a
  let f_l := fun t : ℝ ↦ if t < 0 then -f t else 0
  let f_r := fun t : ℝ ↦ if 0 ≤ t then f t else 0
  have hP_ac := isAbsContLaplacePair_infinitePolesSeries hp_disc hconv
  have hhol := thm_hol ha hb (isLaplacePair_sub ha hb hLP hP_ac.toIsLaplacePair hH_diff)
    hH_PL hH_diff
  intro t
  rw [show μ_r t - μ_l t = absContPrimitive f_r t - absContPrimitive f_l t by
    linear_combination hhol t, absContPrimitive_apply, absContPrimitive_apply,
    ← intervalIntegral.integral_sub
      (hP_ac.locInt_right.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (hP_ac.locInt_left.integrableOn_isCompact isCompact_uIcc).intervalIntegrable]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    by_cases hu : 0 ≤ u <;> simp [hu, not_lt.mpr, lt_of_not_ge]

/-- **Infinite-pole transition theorem** (`thm:infinitepoles`, `eq:infinitetransitionformula`):
if $F$ is a Laplace pair $(\mu_l, \mu_r)$ on $\Omega_{a, b}$ ($a < 0 < b$) whose principal-part
series $P$ satisfies `eq:convergenceinfinitepoles` with injective discrete pole positions $p_n$,
and whose holomorphic part $H = F - P$ satisfies `SatisfiesPLCondition`, then
$$\mu_r(t) - \mu_l(t) =
  \sum_{n=0}^{\infty} \mathrm{Res}_{s = i p_n}\!\left((e^{s t} - 1)\frac{F(s)}{s}\right)$$
holds pointwise unconditionally (`HasSum`) and the partial sums converge uniformly on every
compact subset of $\mathbb{R}$. -/
theorem thm_infinitepoles {a_left b_right : ℝ} (ha : a_left < 0) (hb : 0 < b_right)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a_left : EReal) 0 (b_right : EReal))
    {p : ℕ → ℝ} {r : ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hp_inj : Function.Injective p) (hp_disc : ∀ R : ℝ, {n : ℕ | |p n| ≤ R}.Finite)
    (hconv : ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖ / ε ^ k)
    (hH_diff : DifferentiableOn ℂ (fun s : ℂ ↦ F s - infinitePolesSeries p r a s)
      (verticalStrip (a_left : EReal) (b_right : EReal)))
    (hH_PL : SatisfiesPLCondition (fun s : ℂ ↦ F s - infinitePolesSeries p r a s)
      a_left b_right) :
    (∀ t : ℝ, HasSum (fun n : ℕ ↦ TauCeti.Contour.residue
        (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s) ((p n : ℂ) * Complex.I))
        (μ_r t - μ_l t)) ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun N : ℕ ↦ fun t : ℝ ↦
        ∑ n ∈ Finset.range N, TauCeti.Contour.residue
          (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s) ((p n : ℂ) * Complex.I))
        (fun t : ℝ ↦ μ_r t - μ_l t) atTop K := by
  let res : ℕ → ℝ → ℂ := fun n t ↦ TauCeti.Contour.residue
    (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s) ((p n : ℂ) * Complex.I)
  have hint_eq := thm_infinitepoles_eq_integral ha hb hLP hp_disc hconv hH_diff hH_PL
  have hres_eq : ∀ n t, res n t = ∫ u in (0 : ℝ)..t, invTerm p r a n u := fun n t ↦ by
    have hs₀ : (p n : ℂ) * Complex.I ∈ verticalStrip (a_left : EReal) (b_right : EReal) := by
      rw [mem_verticalStrip_iff]; simp [ha, hb]
    have hg_an : AnalyticAt ℂ (fun s : ℂ ↦ (F s - infinitePolesSeries p r a s) +
        (infinitePolesSeries p r a s - polePrincipalPart p r a n s)) ((p n : ℂ) * Complex.I) :=
      (hH_diff.analyticAt ((isOpen_verticalStrip _ _).mem_nhds hs₀)).add
        (infinitePolesSeries_laurent_sub hp_inj hp_disc hconv n)
    exact residue_sub_one_cexp_mul_div_of_laurent hg_an (Eventually.of_forall fun s ↦ by
      dsimp only; rw [← polePrincipalPart_apply]; ring) t
  have hf_loc := locallyIntegrable_formalInverseTransform (p := p) hconv
  let M : ℝ → ℕ → ℝ := fun R n ↦ (∑ k ∈ Finset.Icc 1 (r n), ‖a n k‖) * Real.exp R
  have hM_sum : ∀ R : ℝ, Summable (M R) := fun R ↦ (hconv_one hconv).mul_right (Real.exp R)
  have hrem_bd : ∀ R : ℝ, 0 ≤ R → ∀ t : ℝ, |t| ≤ R → ∀ S : Finset ℕ,
      ‖(μ_r t - μ_l t) - ∑ n ∈ S, res n t‖ ≤ ((∑' n : ℕ, M R n) - ∑ n ∈ S, M R n) * R := by
    intro R hR t ht S
    rw [show (μ_r t - μ_l t) - ∑ n ∈ S, res n t =
        ∫ u in (0 : ℝ)..t, (formalInverseTransform p r a u - ∑ n ∈ S, invTerm p r a n u) by
      rw [hint_eq t, Finset.sum_congr rfl fun n _ ↦ hres_eq n t,
        ← intervalIntegral.integral_finsetSum fun n _ ↦
          (continuous_invTerm p r a n).intervalIntegrable 0 t,
        ← intervalIntegral.integral_sub
          (hf_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
          ((continuous_finsetSum S fun n _ ↦ continuous_invTerm p r a n).intervalIntegrable 0 t)],
      ← eq_sub_of_add_eq' ((hM_sum R).sum_add_tsum_compl (s := S))]
    have hpt : ∀ u ∈ uIoc (0 : ℝ) t, ‖formalInverseTransform p r a u - ∑ n ∈ S, invTerm p r a n u‖
        ≤ ∑' n : ↑((S : Set ℕ)ᶜ), M R n.1 := fun u hu ↦ by
      have hu_abs : |u| ≤ R := abs_le.mpr
        ⟨(le_min (neg_nonpos.mpr hR) (abs_le.mp ht).1).trans (uIoc_subset_uIcc hu).1,
          (uIoc_subset_uIcc hu).2.trans (max_le hR (abs_le.mp ht).2)⟩
      have hbd : ∀ n : ℕ, ‖invTerm p r a n u‖ ≤ M R n := fun n ↦
        (norm_invTerm_le zero_lt_one n u).trans <| by
          simpa [M] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_abs)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hsub : Summable fun n : ↑((S : Set ℕ)ᶜ) ↦ M R n.1 :=
        (hM_sum R).comp_injective Subtype.coe_injective
      have hnorm : Summable fun n : ↑((S : Set ℕ)ᶜ) ↦ ‖invTerm p r a n.1 u‖ :=
        hsub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hbd n.1
      have hsum_u : Summable fun n : ℕ ↦ invTerm p r a n u :=
        ((hconv_one hconv).mul_right (Real.exp |u|)).of_norm_bounded fun n ↦ by
          simpa using norm_invTerm_le zero_lt_one n u
      rw [formalInverseTransform_eq_tsum_invTerm, show (∑' n : ℕ, invTerm p r a n u) -
          ∑ n ∈ S, invTerm p r a n u = ∑' n : ↑((S : Set ℕ)ᶜ), invTerm p r a n.1 u from
        (eq_sub_of_add_eq' (hsum_u.sum_add_tsum_compl (s := S))).symm]
      exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n ↦ hbd n.1) hsub)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht (tsum_nonneg fun _ ↦ by positivity)
  refine ⟨fun t ↦ ?_, fun K hK ↦ ?_⟩
  · have hM_has := (hM_sum |t|).hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at hM_has ⊢
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [sub_self, zero_mul] using
        ((tendsto_const_nhds (x := ∑' n : ℕ, M |t| n)).sub hM_has).mul_const |t|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun S ↦ ?_)
    rw [norm_sub_rev]; exact hrem_bd |t| (abs_nonneg t) t le_rfl S
  · obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded
    let R : ℝ := max R₀ 1
    have hlim : Tendsto (fun N : ℕ ↦ ((∑' n : ℕ, M R n) - ∑ n ∈ Finset.range N, M R n) * R)
        atTop (𝓝 0) := by
      simpa only [sub_self, zero_mul] using ((tendsto_const_nhds (x := ∑' n : ℕ, M R n)).sub
        ((Summable.hasSum_iff_tendsto_nat (hM_sum R)).mp (hM_sum R).hasSum)).mul_const R
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN t ht
    rw [dist_eq_norm]
    exact (hrem_bd R (by dsimp [R]; positivity) t (by
      simpa only [Real.dist_eq, sub_zero] using (hR₀ ht).trans (le_max_left R₀ 1))
      (Finset.range N)).trans_lt hN

end Papers.arxiv_2604_04162
