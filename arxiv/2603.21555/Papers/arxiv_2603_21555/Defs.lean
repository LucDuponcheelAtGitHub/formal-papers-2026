module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   the secondary zeta function about $s=1$ and its coefficients", arXiv:2603.21555v2,
   https://arxiv.org/abs/2603.21555. Original paper copyright (c) 2026 Artur Kawalec, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
public import PaperLib.NumberTheory.LSeries.SelbergArgument
public import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.DigammaAsymptotic

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Riemann–von Mangoldt Decomposition for the Secondary Zeta Function

This module formalizes the foundational objects of Sections 1 and 2 of Artur Kawalec,
*On the series expansion of the secondary zeta function about $s=1$ and its coefficients*
(`arXiv:2603.21555v2`):

* `zetaOrd`: ordered positive imaginary parts $\gamma_k > 0$ of nontrivial zeros of $\zeta(s)$
  (counted with multiplicity), satisfying $14 < \gamma_k$ unconditionally and
  $\rho_k = \frac{1}{2} + i \gamma_k$ under `RiemannHypothesis`.
* `zeroCountN`, `rvmMainL`, `zeroCountQ`, `rvmArgS`, `rvmSmoothF`: the zero-counting function
  $N(T) = \sum_{0 < \gamma < T} 1$ and its Riemann–von Mangoldt decomposition
  $N(T) = L(T) + Q(T)$ with $Q(T) = S(T) + f(T)$ away from zero ordinates, together with the
  unconditional asymptotic bounds $S(T) = O(\log T)$, $f(T) = O(1 / T)$, $Q(T) = O(\log T)$, and
  certified bounds on $-Q(1) = L(1)$.
* `lowerConstB`, `truncZeroLogSum`, `asympMainTermA`: the lower boundary constant $B_m$,
  truncated ordinate sums $\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma}$, and the closed-form
  logarithmic main integral $A_m(T)$ (Eq. 13).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 1. Positive Ordinates of Nontrivial Zeta Zeros -/

/-- The $k$-th positive imaginary part $\gamma_k > 0$ of the nontrivial zeros of `riemannZeta`
(0-indexed, counted with multiplicity in nondecreasing order), formalizing $\gamma_n$ in
Section 1 (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L40`). -/
@[expose] noncomputable def zetaOrd (k : ℕ) : ℝ :=
  Complex.zetaZeroPosOrd k

/-- Definitional unfolding of `zetaOrd`. -/
@[simp]
theorem zetaOrd_def (k : ℕ) : zetaOrd k = Complex.zetaZeroPosOrd k :=
  rfl

/-- Every positive ordinate $\gamma_k$ satisfies $14 < \gamma_k$ unconditionally. -/
theorem fourteen_lt_zetaOrd (k : ℕ) : 14 < zetaOrd k := by
  rw [zetaOrd_def, Complex.zetaZeroPosOrd_def]
  have habs := Complex.fourteen_lt_abs_im_zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).1
  rwa [abs_of_pos (Complex.upperHalfZetaZeroEquivNat k).2] at habs

/-- Every positive ordinate $\gamma_k$ satisfies $1 < \gamma_k$. -/
theorem one_lt_zetaOrd (k : ℕ) : 1 < zetaOrd k :=
  lt_trans (by norm_num : (1 : ℝ) < 14) (fourteen_lt_zetaOrd k)

/-- Every positive ordinate $\gamma_k$ is strictly positive. -/
theorem zetaOrd_pos (k : ℕ) : 0 < zetaOrd k :=
  Complex.zetaZeroPosOrd_pos k

/-- Every positive ordinate $\gamma_k$ has strictly positive logarithm. -/
theorem log_zetaOrd_pos (k : ℕ) : 0 < Real.log (zetaOrd k) :=
  Real.log_pos (one_lt_zetaOrd k)

/-- The sequence of positive ordinates $k \mapsto \gamma_k$ is monotone nondecreasing. -/
theorem zetaOrd_mono : Monotone zetaOrd :=
  Complex.zetaZeroPosOrd_mono

/-- The positive ordinates $\gamma_k$ tend to $+\infty$ as $k \to \infty$. -/
theorem tendsto_zetaOrd_atTop : Tendsto zetaOrd atTop atTop :=
  Complex.tendsto_zetaZeroPosOrd_atTop

/-- Under `RiemannHypothesis`, every upper-half-plane nontrivial zero in the canonical enumeration
lies on the critical line as $\frac{1}{2} + i \gamma_k$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L40`). -/
theorem zetaZeroVal_eq_half_add_zetaOrd_mul_I_of_rh (hRH : RiemannHypothesis) (k : ℕ) :
    Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).1 =
      (1 / 2 : ℂ) + (zetaOrd k : ℂ) * I := by
  have hre : (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).1).re = 1 / 2 :=
    Complex.zetaZeroVal_re_eq_half_of_rh hRH _
  apply Complex.ext
  · simp [hre]
  · simp [zetaOrd_def, Complex.zetaZeroPosOrd_def]

/-- Every upper-half-plane nontrivial zero in the canonical enumeration lies on the critical line
as $\frac{1}{2} + i \gamma_k$ (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L40`;
discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`zetaZeroVal_eq_half_add_zetaOrd_mul_I_of_rh`). -/
theorem zetaZeroVal_eq_half_add_zetaOrd_mul_I (k : ℕ) :
    Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).1 =
      (1 / 2 : ℂ) + (zetaOrd k : ℂ) * I :=
  zetaZeroVal_eq_half_add_zetaOrd_mul_I_of_rh PaperLib.RiemannZeta.riemannHypothesis k

/-- For every $T : \mathbb{R}$, only finitely many indices $k \in \mathbb{N}$ satisfy
$\gamma_k < T$. -/
theorem finite_zetaOrd_lt (T : ℝ) : {k : ℕ | zetaOrd k < T}.Finite := by
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp tendsto_zetaOrd_atTop) T
  refine (Finset.range K).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hle := hK k (Nat.le_of_not_lt hge)
  linarith [Set.mem_ofPred_eq.mp hk]

/-- Canonical `Finset ℕ` of indices $k$ with $\gamma_k < T$. -/
noncomputable def zetaOrdFinsetLt (T : ℝ) : Finset ℕ :=
  (finite_zetaOrd_lt T).toFinset

/-- Membership characterization for `zetaOrdFinsetLt`. -/
@[simp]
theorem mem_zetaOrdFinsetLt {T : ℝ} {k : ℕ} :
    k ∈ zetaOrdFinsetLt T ↔ zetaOrd k < T := by
  simp [zetaOrdFinsetLt]

/-- Monotonicity of `zetaOrdFinsetLt` with respect to $T$. -/
theorem zetaOrdFinsetLt_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    zetaOrdFinsetLt T₁ ⊆ zetaOrdFinsetLt T₂ := by
  intro k hk
  rw [mem_zetaOrdFinsetLt] at hk ⊢
  exact lt_of_lt_of_le hk h

/-- For $T \le 14$, `zetaOrdFinsetLt T` is empty because every $\gamma_k > 14$. -/
theorem zetaOrdFinsetLt_eq_empty_of_le_fourteen {T : ℝ} (hT : T ≤ 14) :
    zetaOrdFinsetLt T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_zetaOrdFinsetLt] at hk
  linarith [fourteen_lt_zetaOrd k]

/-- If $T > 0$ avoids every positive ordinate $\gamma_k$, then $T$ avoids `(zetaZeroVal i).im`
for every nontrivial zero index $i$. -/
theorem zetaZeroVal_im_ne_of_ne_zetaOrd {T : ℝ} (hT : 0 < T)
    (havoid : ∀ k : ℕ, T ≠ zetaOrd k) (i : Complex.ZetaZeroIdx) :
    (Complex.zetaZeroVal i).im ≠ T := by
  intro him
  have hipos : 0 < (Complex.zetaZeroVal i).im := by linarith
  let u : Complex.UpperHalfZetaZeroIdx := ⟨i, hipos⟩
  let k : ℕ := Complex.upperHalfZetaZeroEquivNat.symm u
  have hk : zetaOrd k = T := by
    rw [zetaOrd_def, Complex.zetaZeroPosOrd_def, Equiv.apply_symm_apply]
    exact him
  exact havoid k hk.symm

/-! ### 2. Zero-Counting Function and Riemann–von Mangoldt Decomposition -/

/-- The zero-counting function $N(T) = \sum_{0 < \gamma < T} 1$ up to height $T$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L67-L69`). -/
@[expose] noncomputable def zeroCountN (T : ℝ) : ℕ :=
  Complex.zetaZeroCount T

/-- Definitional unfolding of `zeroCountN`. -/
theorem zeroCountN_def (T : ℝ) : zeroCountN T = Complex.zetaZeroCount T :=
  rfl

/-- `zeroCountN T` equals the cardinality of `zetaOrdFinsetLt T`, matching
$N(T) = \sum_{0 < \gamma < T} 1$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L67-L69`). -/
theorem zeroCountN_eq_card_zetaOrdFinsetLt (T : ℝ) :
    zeroCountN T = (zetaOrdFinsetLt T).card := by
  classical
  rw [zeroCountN_def, Complex.zetaZeroCount_eq_card]
  symm
  refine Finset.card_bij
    (fun k _ ↦ (Complex.upperHalfZetaZeroEquivNat k).1)
    (fun k hk ↦ ?_)
    (fun k₁ _ k₂ _ h ↦ Complex.upperHalfZetaZeroEquivNat.injective (Subtype.ext h))
    (fun i hi ↦ ?_)
  · rw [mem_zetaOrdFinsetLt] at hk
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨(Complex.upperHalfZetaZeroEquivNat k).2, hk⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo] at hi
    let u : Complex.UpperHalfZetaZeroIdx := ⟨i, hi.1⟩
    refine ⟨Complex.upperHalfZetaZeroEquivNat.symm u, ?_, ?_⟩
    · rw [mem_zetaOrdFinsetLt, zetaOrd_def, Complex.zetaZeroPosOrd_def,
        Equiv.apply_symm_apply]
      exact hi.2
    · simp [u]

/-- For $T \le 14$, there are no nontrivial zeros below height $T$. -/
theorem zeroCountN_eq_zero_of_le_fourteen {T : ℝ} (hT : T ≤ 14) : zeroCountN T = 0 := by
  rw [zeroCountN_eq_card_zetaOrdFinsetLt, zetaOrdFinsetLt_eq_empty_of_le_fourteen hT,
    Finset.card_empty]

/-- At $T = 1$, $N(1) = 0$. -/
@[simp]
theorem zeroCountN_one : zeroCountN 1 = 0 :=
  zeroCountN_eq_zero_of_le_fourteen (by norm_num)

/-- Monotonicity of `zeroCountN`. -/
theorem zeroCountN_mono : Monotone zeroCountN :=
  Complex.zetaZeroCount_mono

/-- Dominant main term $L(T) = \frac{7}{8} + \frac{T}{2\pi}\log\left(\frac{T}{2\pi}\right) -
\frac{T}{2\pi}$ in the Riemann–von Mangoldt formula
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L82-L84`). -/
@[expose] noncomputable def rvmMainL (T : ℝ) : ℝ :=
  7 / 8 + (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi)

/-- Definitional formula for `rvmMainL`. -/
theorem rvmMainL_def (T : ℝ) :
    rvmMainL T =
      7 / 8 + (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) :=
  rfl

/-- For $T > 0$, `rvmMainL T` agrees with `Complex.riemannVonMangoldtMain T`. -/
theorem rvmMainL_eq_riemannVonMangoldtMain {T : ℝ} (hT : 0 < T) :
    rvmMainL T = Complex.riemannVonMangoldtMain T := by
  rw [rvmMainL_def, Complex.riemannVonMangoldtMain_eq]
  have hpos1 : 0 < T / (2 * Real.pi) := div_pos hT (by positivity)
  have hdiv : T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 := by
    rw [div_div]
  rw [hdiv, Real.log_div hpos1.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Continuity of `rvmMainL` on $(0, \infty)$. -/
theorem continuousOn_rvmMainL : ContinuousOn rvmMainL (Set.Ioi 0) := by
  intro t ht
  have ht_pos : 0 < t := ht
  have hq : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' (by positivity)
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) t :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
      (Real.continuousAt_log hq) (continuousAt_id.div_const _)
  have hc : ContinuousAt
      (fun x : ℝ ↦
        7 / 8 + (x / (2 * Real.pi)) * Real.log (x / (2 * Real.pi)) - x / (2 * Real.pi)) t :=
    (continuousAt_const.add ((continuousAt_id.div_const _).mul hlog)).sub
      (continuousAt_id.div_const _)
  exact hc.continuousWithinAt

/-- Derivative of `rvmMainL` for $t > 0$:
$L'(t) = \frac{1}{2\pi} \log\left(\frac{t}{2\pi}\right)$. -/
theorem hasDerivAt_rvmMainL {t : ℝ} (ht : 0 < t) :
    HasDerivAt rvmMainL (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hq_pos : 0 < t / (2 * Real.pi) := div_pos ht h2pi_pos
  have hlin : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa [one_div] using (hasDerivAt_id t).div_const (2 * Real.pi)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) / (t / (2 * Real.pi))) t := by
    have h1 := (Real.hasDerivAt_log hq_pos.ne').comp t hlin
    change HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) _ t at h1
    exact h1.congr_deriv (by ring)
  have hprod : HasDerivAt (fun x : ℝ ↦ (x / (2 * Real.pi)) * Real.log (x / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) + 1 / (2 * Real.pi)) t := by
    refine (hlin.mul hlog).congr_deriv ?_
    field_simp [ht.ne', h2pi_pos.ne']
  have hfun : rvmMainL = fun x : ℝ ↦
      7 / 8 + (x / (2 * Real.pi)) * Real.log (x / (2 * Real.pi)) - x / (2 * Real.pi) :=
    funext rvmMainL_def
  rw [hfun]
  refine (((hasDerivAt_const t (7 / 8 : ℝ)).add hprod).sub hlin).congr_deriv ?_
  ring

/-- Remainder term $Q(T) = N(T) - L(T)$ in the Riemann–von Mangoldt formula
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L77-L88`). -/
@[expose] noncomputable def zeroCountQ (T : ℝ) : ℝ :=
  (zeroCountN T : ℝ) - rvmMainL T

/-- Definitional formula for `zeroCountQ`. -/
theorem zeroCountQ_def (T : ℝ) : zeroCountQ T = (zeroCountN T : ℝ) - rvmMainL T :=
  rfl

/-- Exact Riemann–von Mangoldt decomposition $N(T) = L(T) + Q(T)$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L77-L79`). -/
theorem zeroCountN_eq_rvmMainL_add_zeroCountQ (T : ℝ) :
    (zeroCountN T : ℝ) = rvmMainL T + zeroCountQ T := by
  simp [zeroCountQ]

/-- Interval integrability of `zeroCountQ` on any interval `[a, b]` inside `(0, ∞)`. -/
theorem intervalIntegrable_zeroCountQ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable zeroCountQ volume a b := by
  have hN : IntervalIntegrable (fun t : ℝ ↦ (zeroCountN t : ℝ)) volume a b :=
    (Monotone.comp Nat.mono_cast zeroCountN_mono).intervalIntegrable
  have hsub : uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rw [Set.mem_Ioi]
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le ha h1
    · exact lt_of_lt_of_le hb h1
  have hL : IntervalIntegrable rvmMainL volume a b :=
    (continuousOn_rvmMainL.mono hsub).intervalIntegrable
  exact hN.sub hL

/-- Argument-variation term $S(T) = \frac{1}{\pi}\arg \zeta(\frac{1}{2} + iT)$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L91-L93`). -/
@[expose] noncomputable def rvmArgS (T : ℝ) : ℝ :=
  Complex.backlundS T

/-- Definitional formula for `rvmArgS`. -/
theorem rvmArgS_def (T : ℝ) : rvmArgS T = Complex.backlundS T :=
  rfl

/-- Smooth Stirling remainder term
$f(T) = \frac{1}{\pi}\left(\theta(T) - \left(\frac{T}{2}\log\frac{T}{2\pi} - \frac{T}{2} -
\frac{\pi}{8}\right)\right)$ in $Q(T) = S(T) + f(T)$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L86-L97`). -/
@[expose] noncomputable def rvmSmoothF (T : ℝ) : ℝ :=
  (ExplicitPrimeAbundancy.riemannSiegelTheta T -
    ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) / Real.pi

/-- Continuity of `rvmSmoothF` on $(0, \infty)$. -/
theorem continuousOn_rvmSmoothF : ContinuousOn rvmSmoothF (Set.Ioi 0) := by
  intro t ht
  have ht_pos : 0 < t := ht
  have hq : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' (by positivity)
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) t :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
      (Real.continuousAt_log hq) (continuousAt_id.div_const _)
  have hc : ContinuousAt
      (fun x : ℝ ↦
        (ExplicitPrimeAbundancy.riemannSiegelTheta x -
          ((x / 2) * Real.log (x / (2 * Real.pi)) - x / 2 - Real.pi / 8)) / Real.pi) t :=
    (ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.continuousAt.sub
      ((((continuousAt_id.div_const 2).mul hlog).sub
        (continuousAt_id.div_const 2)).sub continuousAt_const)).div_const _
  exact hc.continuousWithinAt

/-- For every height $T$ avoiding nontrivial zero ordinates, `zeroCountN T` agrees with
`ExplicitPrimeAbundancy.zetaZeroCount T`. -/
theorem zeroCountN_eq_epa_of_avoid {T : ℝ}
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ T) :
    zeroCountN T = ExplicitPrimeAbundancy.zetaZeroCount T := by
  have hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T := by
    intro ρ hρ him
    have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
      (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hρ
    let s : Complex.ZetaZeroSupport := ⟨ρ, hdiv⟩
    let i : Complex.ZetaZeroIdx := ⟨s, ⟨0, Complex.zetaZeroMult_pos s⟩⟩
    exact havoid i (by rw [Complex.zetaZeroVal_def]; exact him)
  classical
  let F := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset
  let P : Finset Complex.ZetaZeroSupport := F.image Sigma.fst
  rw [zeroCountN_def, Complex.zetaZeroCount_eq_card]
  have hF_sigma : F = P.sigma (fun _ ↦ Finset.univ) := by
    ext ⟨ρ, j⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, P, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨ρ, j⟩, h, rfl⟩
    · rintro ⟨⟨ρ', j'⟩, h, rfl⟩
      simpa only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Complex.zetaZeroVal_def] using h
  have hcard : F.card = ∑ ρ ∈ P, Complex.zetaZeroMult ρ := by
    rw [hF_sigma, Finset.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_fin _
  rw [hcard, ExplicitPrimeAbundancy.zetaZeroCount_eq]
  have hsupp : (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0) ⊆
      ((P.image Subtype.val : Finset ℂ) : Set ℂ) := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
        by_contra hne
        have han : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion ρ :=
          TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
        rw [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hne, ENat.toNat_zero] at hρ
        exact hρ rfl
      have hltT : ρ.im < T := lt_of_le_of_ne hcond.2 (hno ρ hξ0)
      have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
        (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hξ0
      let s : Complex.ZetaZeroSupport := ⟨ρ, hdiv⟩
      let i : Complex.ZetaZeroIdx := ⟨s, ⟨0, Complex.zetaZeroMult_pos s⟩⟩
      have hiF : i ∈ F := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo, Complex.zetaZeroVal_def]
        exact ⟨hcond.1, hltT⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨s, Finset.mem_image.mpr ⟨i, hiF, rfl⟩, rfl⟩)
    · exact (hρ rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rcases Finset.mem_image.mp hs with ⟨i, hiF, rfl⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo, Complex.zetaZeroVal_def] at hiF
  have hcond : 0 < (i.1 : ℂ).im ∧ (i.1 : ℂ).im ≤ T := ⟨hiF.1, hiF.2.le⟩
  simp only [hcond, and_self, ↓reduceIte]
  have hξ_univ : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have han := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt (i.1 : ℂ)
  have hne_top : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (i.1 : ℂ) ≠ ⊤ :=
    hξ_univ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2)
      (Set.mem_univ _) (by
        rw [(hξ_univ 2 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr
          (Complex.zetaEntireCompletion_ne_zero_of_one_le_re (s := 2) (by norm_num))]
        simp)
  have hdiv_eq :
      MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (i.1 : ℂ) =
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (i.1 : ℂ) : ℤ) := by
    rw [hξ_univ.meromorphicOn.divisor_apply (Set.mem_univ _), han.meromorphicOrderAt_eq]
    have hcast :
        (analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (i.1 : ℂ)).map
          (Nat.cast : ℕ → ℤ) =
          ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (i.1 : ℂ) : ℤ) :
            WithTop ℤ) := by
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]
      simp
    rw [hcast, WithTop.untop₀_coe]
  rw [Complex.zetaZeroMult_def, hdiv_eq, Int.toNat_natCast]

/-- Exact decomposition $Q(T) = S(T) + f(T)$ for $T > 0$ avoiding zero ordinates
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L86-L88`). -/
theorem zeroCountQ_eq_rvmArgS_add_rvmSmoothF_of_avoid {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ T) :
    zeroCountQ T = rvmArgS T + rvmSmoothF T := by
  rw [zeroCountQ, rvmArgS, rvmSmoothF, zeroCountN_eq_epa_of_avoid havoid,
    Complex.backlundS_eq_zetaZeroCount_sub hT havoid, rvmMainL_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Almost everywhere on $(0, \infty)$, $Q(T) = S(T) + f(T)$. -/
theorem zeroCountQ_ae_eq_rvmArgS_add_rvmSmoothF :
    zeroCountQ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun T ↦ rvmArgS T + rvmSmoothF T := by
  have hU : (Set.univ : Set Complex.ZetaZeroIdx).Countable := by
    have hunion : (Set.univ : Set Complex.ZetaZeroIdx) =
        ⋃ n : ℕ, {i : Complex.ZetaZeroIdx |
          (Complex.zetaZeroVal i).im ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge |(Complex.zetaZeroVal i).im|
      exact ⟨n, neg_le_of_abs_le hn, (le_abs_self _).trans hn⟩
    rw [hunion]
    exact Set.countable_iUnion fun n ↦
      (Complex.finite_zetaZeroIdx_im_mem_Icc (-(n : ℝ)) n).countable
  have hnull : volume ((fun i : Complex.ZetaZeroIdx ↦ (Complex.zetaZeroVal i).im) '' Set.univ) =
      0 := (hU.image _).measure_zero volume
  have havoid_ae : ∀ᵐ T : ℝ ∂volume, ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ T := by
    rw [ae_iff]
    convert hnull using 2
    ext T
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae havoid_ae] with T hT havoid
  exact zeroCountQ_eq_rvmArgS_add_rvmSmoothF_of_avoid hT havoid

/-! ### 3. Unconditional Growth Bounds (Eq. 9) and Evaluation of `-Q(1)` (Eq. 27) -/

/-- Explicit Stirling bound $|f(T)| \le \frac{5}{\pi T}$ for $T \ge 1$. -/
theorem abs_rvmSmoothF_le {T : ℝ} (hT : 1 ≤ T) :
    |rvmSmoothF T| ≤ 5 / (Real.pi * T) := by
  rw [rvmSmoothF, abs_div, abs_of_pos Real.pi_pos]
  calc |ExplicitPrimeAbundancy.riemannSiegelTheta T -
        ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)| / Real.pi
      ≤ (5 / T) / Real.pi :=
        div_le_div_of_nonneg_right
          (ExplicitPrimeAbundancy.abs_riemannSiegelTheta_sub_le hT) Real.pi_pos.le
    _ = 5 / (Real.pi * T) := by rw [div_div, mul_comm]

/-- Asymptotic bound $f(T) = O(1 / T)$ as $T \to \infty$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L95-L97`). -/
theorem rvmSmoothF_isBigO_inv :
    rvmSmoothF =O[atTop] fun T : ℝ ↦ 1 / T := by
  refine IsBigO.of_bound (5 / Real.pi) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos one_pos hTpos).le]
  calc |rvmSmoothF T| ≤ 5 / (Real.pi * T) := abs_rvmSmoothF_le hT
    _ = (5 / Real.pi) * (1 / T) := by ring

/-- Explicit Backlund bound $|Q(T)| \le 5 \log T + 22$ for all $T \ge 10$. -/
theorem abs_zeroCountQ_le_of_ge_ten {T : ℝ} (hT : 10 ≤ T) :
    |zeroCountQ T| ≤ 5 * Real.log T + 22 := by
  rw [zeroCountQ, zeroCountN_def, rvmMainL_eq_riemannVonMangoldtMain (by linarith)]
  exact Complex.abs_zetaZeroCount_sub_main_le hT

/-- Uniform logarithmic bound $|Q(T)| \le 27 \log T + 2$ for all $T \ge 1$. -/
theorem abs_zeroCountQ_le {T : ℝ} (hT : 1 ≤ T) :
    |zeroCountQ T| ≤ 27 * Real.log T + 2 := by
  by_cases h10 : 10 ≤ T
  · have hlog10 : 1 ≤ Real.log 10 := by
      have hexp : Real.exp 1 ≤ 10 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hlogT : 1 ≤ Real.log T := hlog10.trans (Real.log_le_log (by norm_num) h10)
    have hbd := abs_zeroCountQ_le_of_ge_ten h10
    linarith
  · push Not at h10
    have hN0 : zeroCountN T = 0 := zeroCountN_eq_zero_of_le_fourteen (by linarith)
    rw [zeroCountQ, hN0, Nat.cast_zero, zero_sub, abs_neg, rvmMainL_def]
    have hTpos : 0 < T := by linarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hq_pos : 0 < T / (2 * Real.pi) := div_pos hTpos (by positivity)
    have hq_lt2 : T / (2 * Real.pi) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hlog_2pi : Real.log (2 * Real.pi) < 2 := by
      linarith [ExplicitPrimeAbundancy.log_two_pi_lt]
    have hlog_q_lb : -2 ≤ Real.log (T / (2 * Real.pi)) := by
      rw [Real.log_div hTpos.ne' (by positivity)]
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT
      linarith
    have hlog_q_ub : Real.log (T / (2 * Real.pi)) ≤ 1 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log (T / (2 * Real.pi)) ≤ Real.log (Real.exp 1) :=
            Real.log_le_log hq_pos (hq_lt2.le.trans he)
        _ = 1 := Real.log_exp 1
    have hprod_abs : |(T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))| ≤
        2 * (T / (2 * Real.pi)) := by
      rw [abs_mul, abs_of_pos hq_pos]
      have habs2 : |Real.log (T / (2 * Real.pi))| ≤ 2 := abs_le.mpr ⟨hlog_q_lb, by linarith⟩
      calc (T / (2 * Real.pi)) * |Real.log (T / (2 * Real.pi))|
          ≤ (T / (2 * Real.pi)) * 2 := mul_le_mul_of_nonneg_left habs2 hq_pos.le
        _ = 2 * (T / (2 * Real.pi)) := mul_comm _ _
    rcases le_or_gt T 3 with hT3 | hT3
    · have hq_half : T / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT
      have hlog_np : Real.log (T / (2 * Real.pi)) ≤ 0 :=
        Real.log_nonpos hq_pos.le (by linarith)
      have h1 : 0 ≤ -(T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hq_pos.le hlog_np)
      have h2 : -(T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) ≤ 1 := by
        nlinarith [hlog_q_lb, hq_half]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hlog3 : (1 : ℝ) ≤ Real.log T := by
        have hexp : Real.exp 1 ≤ T := le_trans Real.exp_one_lt_d9.le (by linarith)
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
      have h1 : |7 / 8 + T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi)| ≤
          7 / 8 + 2 * (T / (2 * Real.pi)) + T / (2 * Real.pi) := by
        calc |7 / 8 + T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi)|
            ≤ |(7 / 8 : ℝ)| + |T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))| +
                |T / (2 * Real.pi)| :=
              (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 7 / 8 + 2 * (T / (2 * Real.pi)) + T / (2 * Real.pi) := by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8), abs_of_pos hq_pos]
              linarith [hprod_abs]
      linarith

/-- Asymptotic bound $Q(T) = O(\log T)$ as $T \to \infty$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L95-L97`). -/
theorem zeroCountQ_isBigO_log :
    zeroCountQ =O[atTop] Real.log := by
  refine IsBigO.of_bound 29 ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
  have hlog10 : 1 ≤ Real.log 10 := by
    have hexp : Real.exp 1 ≤ 10 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlogT : 1 ≤ Real.log T := hlog10.trans (Real.log_le_log (by norm_num) hT)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hlogT)]
  linarith [abs_zeroCountQ_le (by linarith : 1 ≤ T)]

/-- Explicit Backlund bound $|S(T)| \le 5 \log T + 23$ for $T \ge 10$ avoiding positive ordinates
$T \ne \gamma_k$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L65,L95-L97`). -/
theorem abs_rvmArgS_le_of_ge_ten {T : ℝ} (hT : 10 ≤ T) (havoid : ∀ k : ℕ, T ≠ zetaOrd k) :
    |rvmArgS T| ≤ 5 * Real.log T + 23 :=
  Complex.abs_backlundS_le_of_ge_ten hT (zetaZeroVal_im_ne_of_ne_zetaOrd (by linarith) havoid)

/-- The filter of heights $T \to \infty$ avoiding positive ordinates $\gamma_k$ is nontrivial
(`NeBot`), because every open interval $(M, M + 1)$ is infinite whereas only finitely many
ordinates lie below $M + 1$. -/
theorem neBot_atTop_inf_avoid_zetaOrd :
    (atTop ⊓ 𝓟 {T : ℝ | ∀ k : ℕ, T ≠ zetaOrd k}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hS
  have hinf : (Set.Ioo (max M 1) (max M 1 + 1)).Infinite := Set.Ioo_infinite (by linarith)
  have hfin : ((zetaOrd '' {k : ℕ | zetaOrd k < max M 1 + 1}) : Set ℝ).Finite :=
    (finite_zetaOrd_lt (max M 1 + 1)).image zetaOrd
  obtain ⟨T, ⟨hT_mem, hT_not⟩⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨T, hM T ((le_max_left M 1).trans hT_mem.1.le), fun k hk ↦ hT_not ?_⟩
  exact ⟨k, by rw [Set.mem_ofPred_eq, ← hk]; exact hT_mem.2, hk.symm⟩

/-- Asymptotic bound $S(T) = O(\log T)$ as $T \to \infty$ away from zero ordinates
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L65,L95-L97`). -/
theorem rvmArgS_isBigO_log :
    rvmArgS =O[atTop ⊓ 𝓟 {T : ℝ | ∀ k : ℕ, T ≠ zetaOrd k}] Real.log := by
  refine IsBigO.of_bound 28 ?_
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT havoid
  have hlog10 : 1 ≤ Real.log 10 := by
    have hexp : Real.exp 1 ≤ 10 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlogT : 1 ≤ Real.log T := hlog10.trans (Real.log_le_log (by norm_num) hT)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hlogT)]
  linarith [abs_rvmArgS_le_of_ge_ten hT havoid]

/-- Exact evaluation $-Q(1) = L(1) = \frac{7}{8} + \frac{1}{2\pi}\log(\frac{1}{2\pi}) -
\frac{1}{2\pi}$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L211-L217`). -/
theorem neg_zeroCountQ_one_eq_rvmMainL_one :
    -zeroCountQ 1 = rvmMainL 1 := by
  simp [zeroCountQ, zeroCountN_one]

/-- Certified enclosure $0.423337 < -Q(1) < 0.423338$ verifying the numerical value
$-Q(1) = 0.42333783699382573900\ldots$ in Equation (27)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L211-L217`). -/
theorem neg_zeroCountQ_one_bounds :
    (423337 / 1000000 : ℝ) < -zeroCountQ 1 ∧ -zeroCountQ 1 < (423338 / 1000000 : ℝ) := by
  rw [neg_zeroCountQ_one_eq_rvmMainL_one, rvmMainL_def]
  have hlog_inv : Real.log (1 / (2 * Real.pi)) = -Real.log (2 * Real.pi) := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv]
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  have hlog2pi_lo : (18378770 / 10000000 : ℝ) < Real.log (2 * Real.pi) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h1 : Real.exp (18378770 / 10000000 : ℝ) ≤ (1121724589 / 1000000000 : ℝ) ^ 16 :=
      ExplicitPrimeAbundancy.exp_le_pow_of_le (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have h2 : (1121724589 / 1000000000 : ℝ) ^ 16 < 2 * 3.14159265 := by norm_num
    linarith
  have hlog2pi_hi : Real.log (2 * Real.pi) < (18378771 / 10000000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 : (224344919 / 200000000 : ℝ) ^ 16 ≤ Real.exp (18378771 / 10000000 : ℝ) :=
      ExplicitPrimeAbundancy.exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have h2 : 2 * 3.14159266 < (224344919 / 200000000 : ℝ) ^ 16 := by norm_num
    linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  constructor
  · have hsub : 7 / 8 + 1 / (2 * Real.pi) * -Real.log (2 * Real.pi) - 1 / (2 * Real.pi) =
        7 / 8 - (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) := by ring
    rw [hsub]
    have hub : (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) < 451663 / 1000000 := by
      rw [div_lt_iff₀ h2pi_pos]
      linarith
    linarith
  · have hsub : 7 / 8 + 1 / (2 * Real.pi) * -Real.log (2 * Real.pi) - 1 / (2 * Real.pi) =
        7 / 8 - (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) := by ring
    rw [hsub]
    have hlb : 451662 / 1000000 < (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) := by
      rw [lt_div_iff₀ h2pi_pos]
      linarith
    linarith

/-! ### 4. Lower Boundary Constant `B_m`, Truncated Ordinate Sums, and Main Term `A_m(T)` -/

/-- Lower integration boundary constant $B_m = -Q(1)$ if $m = 0$ and $0$ if $m > 0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L113-L119`). -/
@[expose] noncomputable def lowerConstB (m : ℕ) : ℝ :=
  if m = 0 then -zeroCountQ 1 else 0

/-- Evaluation of `lowerConstB` at $m = 0$. -/
@[simp]
theorem lowerConstB_zero : lowerConstB 0 = -zeroCountQ 1 :=
  rfl

/-- Evaluation of `lowerConstB` for $m > 0$. -/
@[simp]
theorem lowerConstB_succ (m : ℕ) : lowerConstB (m + 1) = 0 :=
  rfl

/-- Truncated logarithmic zero-ordinate sum $\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma}$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L55,L105`). -/
@[expose] noncomputable def truncZeroLogSum (m : ℕ) (T : ℝ) : ℝ :=
  ∑ k ∈ zetaOrdFinsetLt T, (Real.log (zetaOrd k)) ^ m / zetaOrd k

/-- Definitional formula for `truncZeroLogSum`. -/
theorem truncZeroLogSum_def (m : ℕ) (T : ℝ) :
    truncZeroLogSum m T = ∑ k ∈ zetaOrdFinsetLt T, (Real.log (zetaOrd k)) ^ m / zetaOrd k :=
  rfl

/-- For $T \le 14$, `truncZeroLogSum m T = 0`. -/
theorem truncZeroLogSum_eq_zero_of_le_fourteen (m : ℕ) {T : ℝ} (hT : T ≤ 14) :
    truncZeroLogSum m T = 0 := by
  simp [truncZeroLogSum, zetaOrdFinsetLt_eq_empty_of_le_fourteen hT]

/-- At $T = 1$, `truncZeroLogSum m 1 = 0`. -/
@[simp]
theorem truncZeroLogSum_one (m : ℕ) : truncZeroLogSum m 1 = 0 :=
  truncZeroLogSum_eq_zero_of_le_fourteen m (by norm_num)

/-- Closed-form logarithmic main term
$A_m(T) = \frac{1}{2\pi(m+1)(m+2)} \log^{m+1}(T) \log\left(\frac{T^{m+1}}{(2\pi)^{m+2}}\right)$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L55,L122-L127`). -/
@[expose] noncomputable def asympMainTermA (m : ℕ) (T : ℝ) : ℝ :=
  (1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) *
    (Real.log T) ^ (m + 1) *
    Real.log (T ^ (m + 1) / (2 * Real.pi) ^ (m + 2))

/-- Definitional formula for `asympMainTermA`. -/
theorem asympMainTermA_def (m : ℕ) (T : ℝ) :
    asympMainTermA m T =
      (1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) *
        (Real.log T) ^ (m + 1) *
        Real.log (T ^ (m + 1) / (2 * Real.pi) ^ (m + 2)) :=
  rfl

/-- At $T = 1$, $A_m(1) = 0$ for every $m \in \mathbb{N}$. -/
@[simp]
theorem asympMainTermA_one (m : ℕ) : asympMainTermA m 1 = 0 := by
  simp [asympMainTermA]

/-- Expanded polynomial-in-$\log T$ form of `asympMainTermA` for $T > 0$. -/
theorem asympMainTermA_eq_expanded (m : ℕ) {T : ℝ} (hT : 0 < T) :
    asympMainTermA m T =
      (1 / (2 * Real.pi)) *
        ((Real.log T) ^ (m + 2) / ((m + 2 : ℕ) : ℝ) -
          Real.log (2 * Real.pi) * (Real.log T) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  rw [asympMainTermA]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpowT : T ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hT.ne'
  have hpowP : (2 * Real.pi) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) h2pi.ne'
  rw [Real.log_div hpowT hpowP, Real.log_pow, Real.log_pow]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [h2pi.ne', hm1, hm2]
  ring

/-- Exact integral identity (Equation 13,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L122-L127`):
for every $m \in \mathbb{N}$ and $T > 0$,
$$\frac{1}{2\pi} \int_1^T \frac{\log^m(t) \log(t / (2\pi))}{t}\,dt = A_m(T).$$ -/
theorem integral_log_pow_mul_log_div_eq_asympMainTermA (m : ℕ) {T : ℝ} (hT : 0 < T) :
    (1 / (2 * Real.pi)) *
      (∫ t in (1 : ℝ)..T, (Real.log t) ^ m * Real.log (t / (2 * Real.pi)) / t) =
      asympMainTermA m T := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℝ → ℝ := fun t ↦
    (Real.log t) ^ (m + 2) / ((m + 2 : ℕ) : ℝ) -
      Real.log (2 * Real.pi) * (Real.log t) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) T,
      HasDerivAt F ((Real.log t) ^ m * Real.log (t / (2 * Real.pi)) / t) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · exact lt_of_lt_of_le hT h1
    have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (m + 2) / ((m + 2 : ℕ) : ℝ))
        ((Real.log t) ^ (m + 1) * t⁻¹) t := by
      have hp := (hd_log.pow (m + 2)).div_const ((m + 2 : ℕ) : ℝ)
      refine hp.congr_deriv ?_
      rw [show m + 2 - 1 = m + 1 by omega]
      field_simp [hm2]
    have hd2 : HasDerivAt
        (fun x : ℝ ↦ Real.log (2 * Real.pi) * (Real.log x) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
        (Real.log (2 * Real.pi) * (Real.log t) ^ m * t⁻¹) t := by
      have hp := ((hd_log.pow (m + 1)).const_mul (Real.log (2 * Real.pi))).div_const
        ((m + 1 : ℕ) : ℝ)
      refine hp.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      field_simp [hm1]
    refine (hd1.sub hd2).congr_deriv ?_
    rw [Real.log_div ht_pos.ne' h2pi.ne', pow_succ (Real.log t) m, div_eq_mul_inv]
    ring
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (Real.log t) ^ m * Real.log (t / (2 * Real.pi)) / t) (uIcc 1 T) := by
    intro t ht
    have ht_pos : 0 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · exact lt_of_lt_of_le hT h1
    have hq_ne : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' h2pi.ne'
    have hlog_q : ContinuousAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) t :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
        (Real.continuousAt_log hq_ne) (continuousAt_id.div_const _)
    exact ((((Real.continuousAt_log ht_pos.ne').pow m).mul hlog_q).div
      continuousAt_id ht_pos.ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hF1 : F 1 = 0 := by
    simp [F]
  rw [hftc, hF1, sub_zero, asympMainTermA_eq_expanded m hT]

end Papers.arxiv_2603_21555
