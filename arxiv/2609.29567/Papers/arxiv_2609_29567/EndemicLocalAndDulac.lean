module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A Mathematical Study of
   an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard
   Numerical Schemes", arXiv:2609.29567v1, https://arxiv.org/abs/2609.29567v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Papers.arxiv_2609_29567.Model
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Local Stability of the Endemic Equilibrium, Bendixson–Dulac Exclusion, and Cutoff Flow

This module establishes the local asymptotic stability of the disease-endemic equilibrium
$\widehat{E}_* = (I_*, N_*)$ (and $E_* = (S_*, I_*)$) whenever $\mathcal{R}_0 > 1$, the
Bendixson–Dulac exclusion of non-constant periodic orbits in the positive quadrant
$\{(I, N) \mid I > 0,\, N > 0\}$ using the Dulac multiplier $D(I, N) = 1 / I$, and a compactly
supported $C^2$ globally Lipschitz cutoff flow on $\mathbb{R}^2$ agreeing with `sisINField` on
compact boxes $[0, R]^2$.

## Main declarations

* `Papers.arxiv_2609_29567.deeINJacobian`: the $2 \times 2$ Jacobian matrix of `sisINField p` at
  `deeIN p`.
* `Papers.arxiv_2609_29567.hasFDerivAt_sisINField_deeIN`,
  `Papers.arxiv_2609_29567.trace_deeINJacobian_neg`,
  `Papers.arxiv_2609_29567.det_deeINJacobian_pos`: Hurwitz linearization of `sisINField p` at
  `deeIN p` when `1 < basicReproNumber p`.
* `Papers.arxiv_2609_29567.isLocallyAsymptoticallyStable_deeIN`,
  `Papers.arxiv_2609_29567.isLocallyAsymptoticallyStable_dee`: local asymptotic stability of
  `deeIN p` and `dee p` when `1 < basicReproNumber p`.
* `Papers.arxiv_2609_29567.dulac_divergence_sisINField_neg`,
  `Papers.arxiv_2609_29567.no_periodic_sisINField_pos`: Dulac divergence identity and
  non-existence of non-constant periodic orbits in `{y : ℝ × ℝ | 0 < y.1 ∧ 0 < y.2}`.
* `Papers.arxiv_2609_29567.euclid2ToProd`, `Papers.arxiv_2609_29567.sisINCutoffField`,
  `Papers.arxiv_2609_29567.sisINCutoffFlow`,
  `Papers.arxiv_2609_29567.not_isPeriodicPoint_sisINCutoffFlow_pos`: smooth compactly-supported
  cutoff flow on `EuclideanSpace ℝ (Fin 2)` and periodic-point exclusion on `[0, R]^2 ∩ {I > 0}`.

## Source correspondence

- Compiled source: `Hoang_BookChapter_August2026.tex`
  (`arXiv:2609.29567v1`), Section 2 (Theorem 2.2, lines 290–321).
-/

public section

open Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2609_29567

/-! ### 1. Jacobian of `sisINField` at `deeIN` and Local Asymptotic Stability -/

/-- The `2 × 2` Jacobian matrix of `sisINField p` evaluated at the disease-endemic equilibrium
`deeIN p = (I_*, N_*)`. -/
@[expose] noncomputable def deeINJacobian (p : SISParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  let I_star := (deeIN p).1
  let N_star := (deeIN p).2
  !![-p.β * I_star / satDenom p.b N_star,
     p.β * I_star * (satDenom p.b N_star -
       (N_star - I_star) * (p.b + p.b / Real.sqrt (1 + 2 * p.b * N_star))) /
       satDenom p.b N_star ^ 2;
     -p.δ,
     -p.μ]

theorem deeINJacobian_def (p : SISParams) :
    deeINJacobian p =
      let I_star := (deeIN p).1
      let N_star := (deeIN p).2
      !![-p.β * I_star / satDenom p.b N_star,
         p.β * I_star * (satDenom p.b N_star -
           (N_star - I_star) * (p.b + p.b / Real.sqrt (1 + 2 * p.b * N_star))) /
           satDenom p.b N_star ^ 2;
         -p.δ,
         -p.μ] := rfl

@[simp] theorem deeINJacobian_zero_zero (p : SISParams) :
    deeINJacobian p 0 0 = -p.β * (deeIN p).1 / satDenom p.b (deeIN p).2 := rfl

@[simp] theorem deeINJacobian_zero_one (p : SISParams) :
    deeINJacobian p 0 1 =
      p.β * (deeIN p).1 * (satDenom p.b (deeIN p).2 -
        ((deeIN p).2 - (deeIN p).1) *
          (p.b + p.b / Real.sqrt (1 + 2 * p.b * (deeIN p).2))) /
        satDenom p.b (deeIN p).2 ^ 2 := rfl

@[simp] theorem deeINJacobian_one_zero (p : SISParams) :
    deeINJacobian p 1 0 = -p.δ := rfl

@[simp] theorem deeINJacobian_one_one (p : SISParams) :
    deeINJacobian p 1 1 = -p.μ := rfl

private lemma deeIN_N_pos {p : SISParams} (h : 1 < basicReproNumber p) :
    0 < (deeIN p).2 := by
  obtain ⟨hI, hIN, _, _⟩ := deeIN_spec h
  linarith

private lemma deeIN_rate_eq {p : SISParams} (h : 1 < basicReproNumber p) :
    p.β * ((deeIN p).2 - (deeIN p).1) / satDenom p.b (deeIN p).2 = p.μ + p.δ + p.γ := by
  obtain ⟨hI, _, _, heq⟩ := deeIN_spec h
  have h1 : p.β * ((deeIN p).2 - (deeIN p).1) * (deeIN p).1 / satDenom p.b (deeIN p).2 -
      (p.μ + p.δ + p.γ) * (deeIN p).1 = 0 := congrArg Prod.fst heq
  have hmul : (p.β * ((deeIN p).2 - (deeIN p).1) / satDenom p.b (deeIN p).2 -
      (p.μ + p.δ + p.γ)) * (deeIN p).1 = 0 := by
    linarith [show p.β * ((deeIN p).2 - (deeIN p).1) * (deeIN p).1 / satDenom p.b (deeIN p).2 =
      (p.β * ((deeIN p).2 - (deeIN p).1) / satDenom p.b (deeIN p).2) * (deeIN p).1 by ring]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hI.ne')

theorem deeINJacobian_zero_zero_neg {p : SISParams} (h : 1 < basicReproNumber p) :
    deeINJacobian p 0 0 < 0 := by
  obtain ⟨hI, _, _, _⟩ := deeIN_spec h
  have hN := deeIN_N_pos h
  have hden := satDenom_pos p.b_pos hN.le
  have hβ := p.β_pos
  rw [deeINJacobian_zero_zero]
  exact div_neg_of_neg_of_pos (by nlinarith) hden

theorem deeINJacobian_zero_one_pos {p : SISParams} (h : 1 < basicReproNumber p) :
    0 < deeINJacobian p 0 1 := by
  obtain ⟨hI, _, _, _⟩ := deeIN_spec h
  have hN := deeIN_N_pos h
  have hb := p.b_pos
  have hβ := p.β_pos
  have hden := satDenom_pos hb hN.le
  have hrad : 0 < 1 + 2 * p.b * (deeIN p).2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 + 2 * p.b * (deeIN p).2) := Real.sqrt_pos.mpr hrad
  have hsq : Real.sqrt (1 + 2 * p.b * (deeIN p).2) ^ 2 = 1 + 2 * p.b * (deeIN p).2 :=
    Real.sq_sqrt hrad.le
  set N := (deeIN p).2
  set S := Real.sqrt (1 + 2 * p.b * N)
  have hN_term : 0 < satDenom p.b N - N * (p.b + p.b / S) := by
    rw [satDenom_apply]
    have hkey : (1 + S) * S - p.b * N = S + (1 + p.b * N) := by nlinarith
    have heq : 1 + p.b * N + S - N * (p.b + p.b / S) = (S + (1 + p.b * N)) / S := by
      field_simp [hsqrt.ne']
      ring_nf at hkey ⊢
      linarith
    rw [heq]
    positivity
  have hderiv_pos : 0 < p.b + p.b / S := by positivity
  have hnum : 0 < satDenom p.b N - (N - (deeIN p).1) * (p.b + p.b / S) := by nlinarith
  rw [deeINJacobian_zero_one]
  exact div_pos (mul_pos (mul_pos hβ hI) hnum) (sq_pos_of_pos hden)

theorem trace_deeINJacobian_neg {p : SISParams} (h : 1 < basicReproNumber p) :
    (deeINJacobian p).trace < 0 := by
  rw [Matrix.trace_fin_two, deeINJacobian_one_one]
  linarith [deeINJacobian_zero_zero_neg h, p.μ_pos]

theorem det_deeINJacobian_pos {p : SISParams} (h : 1 < basicReproNumber p) :
    0 < (deeINJacobian p).det := by
  rw [Matrix.det_fin_two, deeINJacobian_one_zero, deeINJacobian_one_one]
  have h00 := deeINJacobian_zero_zero_neg h
  have h01 := deeINJacobian_zero_one_pos h
  have hδ := p.δ_pos
  have hμ := p.μ_pos
  nlinarith

/-- Fréchet derivative of `sisINField p` at `deeIN p` when `1 < basicReproNumber p`. -/
theorem hasFDerivAt_sisINField_deeIN {p : SISParams} (h : 1 < basicReproNumber p) :
    HasFDerivAt (sisINField p) (ODE.prodMatrixCLM (deeINJacobian p)) (deeIN p) := by
  have hb := p.b_pos
  have hN := deeIN_N_pos h
  have hden := satDenom_pos hb hN.le
  have hrad : 0 < 1 + 2 * p.b * (deeIN p).2 := by nlinarith
  have hU_open : IsOpen {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    isOpen_lt continuous_const continuous_snd
  have hmemU : deeIN p ∈ {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} := by
    change -(1 / (2 * p.b)) < (deeIN p).2
    have hneg : -(1 / (2 * p.b)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith
  have hdiff : DifferentiableAt ℝ (sisINField p) (deeIN p) :=
    ((sisINField_contDiffOn p).differentiableOn (by norm_num)).differentiableAt
      (hU_open.mem_nhds hmemU)
  set L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (sisINField p) (deeIN p)
  have hL : HasFDerivAt (sisINField p) L (deeIN p) := hdiff.hasFDerivAt
  have hL_e1 : L (1, 0) = ODE.prodMatrixCLM (deeINJacobian p) (1, 0) := by
    have hc1 : HasDerivAt (fun t : ℝ ↦ ((deeIN p).1 + t, (deeIN p).2)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (deeIN p).1).prodMk (hasDerivAt_const 0 (deeIN p).2)
    have hL0 : HasFDerivAt (sisINField p) L ((deeIN p).1 + 0, (deeIN p).2) := by
      simpa only [add_zero, Prod.mk.eta] using hL
    have hcomp : HasDerivAt (fun t : ℝ ↦ sisINField p ((deeIN p).1 + t, (deeIN p).2))
        (L (1, 0)) 0 := by
      simpa only [Function.comp_def] using hL0.comp_hasDerivAt (0 : ℝ) hc1
    have hd_fst : HasDerivAt (fun t : ℝ ↦ (sisINField p ((deeIN p).1 + t, (deeIN p).2)).1)
        (deeINJacobian p 0 0) 0 := by
      let c : ℝ := p.β / satDenom p.b (deeIN p).2
      have hquad : HasDerivAt
          (fun t : ℝ ↦ c * ((deeIN p).2 - ((deeIN p).1 + t)) * ((deeIN p).1 + t) -
            (p.μ + p.δ + p.γ) * ((deeIN p).1 + t))
          ((c * (-1)) * ((deeIN p).1 + 0) + (c * ((deeIN p).2 - ((deeIN p).1 + 0))) * 1 -
            (p.μ + p.δ + p.γ) * 1) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (deeIN p).1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (deeIN p).1
        have hsub : HasDerivAt (fun t : ℝ ↦ (deeIN p).2 - ((deeIN p).1 + t)) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (deeIN p).2).fun_sub hlin
        have hm1 : HasDerivAt
            (fun t : ℝ ↦ (c * ((deeIN p).2 - ((deeIN p).1 + t))) * ((deeIN p).1 + t))
            ((c * (-1)) * ((deeIN p).1 + 0) + (c * ((deeIN p).2 - ((deeIN p).1 + 0))) * 1) 0 :=
          (hsub.const_mul c).mul hlin
        have hm2 : HasDerivAt (fun t : ℝ ↦ (p.μ + p.δ + p.γ) * ((deeIN p).1 + t))
            ((p.μ + p.δ + p.γ) * 1) 0 := hlin.const_mul _
        exact hm1.sub hm2
      have hfun : (fun t : ℝ ↦ (sisINField p ((deeIN p).1 + t, (deeIN p).2)).1) =
          (fun t : ℝ ↦ c * ((deeIN p).2 - ((deeIN p).1 + t)) * ((deeIN p).1 + t) -
            (p.μ + p.δ + p.γ) * ((deeIN p).1 + t)) := by
        funext t
        simp only [sisINField_fst, c]
        ring
      have hval : (c * (-1)) * ((deeIN p).1 + 0) + (c * ((deeIN p).2 - ((deeIN p).1 + 0))) * 1 -
          (p.μ + p.δ + p.γ) * 1 = deeINJacobian p 0 0 := by
        have hrate := deeIN_rate_eq h
        rw [deeINJacobian_zero_zero, ← hrate]
        dsimp [c]
        ring
      rw [hfun, ← hval]
      exact hquad
    have hd_snd : HasDerivAt (fun t : ℝ ↦ (sisINField p ((deeIN p).1 + t, (deeIN p).2)).2)
        (deeINJacobian p 1 0) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (deeIN p).1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (deeIN p).1
      have hd := (hasDerivAt_const (0 : ℝ) (p.Λ - p.μ * (deeIN p).2)).fun_sub
        (hlin.const_mul p.δ)
      have hfun : (fun t : ℝ ↦ (sisINField p ((deeIN p).1 + t, (deeIN p).2)).2) =
          (fun t : ℝ ↦ (p.Λ - p.μ * (deeIN p).2) - p.δ * ((deeIN p).1 + t)) := by
        funext t; simp only [sisINField_snd]
      rw [hfun]
      convert hd using 1
      simp
    rw [hcomp.unique (hd_fst.prodMk hd_snd)]
    ext <;> simp
  have hL_e2 : L (0, 1) = ODE.prodMatrixCLM (deeINJacobian p) (0, 1) := by
    have hc2 : HasDerivAt (fun t : ℝ ↦ ((deeIN p).1, (deeIN p).2 + t)) (0, 1) 0 :=
      (hasDerivAt_const 0 (deeIN p).1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (deeIN p).2)
    have hL0 : HasFDerivAt (sisINField p) L ((deeIN p).1, (deeIN p).2 + 0) := by
      simpa only [add_zero, Prod.mk.eta] using hL
    have hcomp : HasDerivAt (fun t : ℝ ↦ sisINField p ((deeIN p).1, (deeIN p).2 + t))
        (L (0, 1)) 0 := by
      simpa only [Function.comp_def] using hL0.comp_hasDerivAt (0 : ℝ) hc2
    have hd_fst : HasDerivAt (fun t : ℝ ↦ (sisINField p ((deeIN p).1, (deeIN p).2 + t)).1)
        (deeINJacobian p 0 1) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (deeIN p).2 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (deeIN p).2
      have hnum : HasDerivAt (fun t : ℝ ↦ ((deeIN p).2 + t) - (deeIN p).1) 1 0 := by
        simpa using hlin.sub_const (deeIN p).1
      have hs0 : HasDerivAt (satDenom p.b)
          (p.b + p.b / Real.sqrt (1 + 2 * p.b * (deeIN p).2)) ((deeIN p).2 + 0) := by
        convert hasDerivAt_satDenom hb hrad using 1
        simp
      have hden_d : HasDerivAt (fun t : ℝ ↦ satDenom p.b ((deeIN p).2 + t))
          (p.b + p.b / Real.sqrt (1 + 2 * p.b * (deeIN p).2)) 0 := by
        simpa only [Function.comp_def, mul_one] using hs0.comp (0 : ℝ) hlin
      have hden0 : satDenom p.b ((deeIN p).2 + 0) ≠ 0 := by
        rw [add_zero]; exact hden.ne'
      have hquot := (hnum.div hden_d hden0).const_mul (p.β * (deeIN p).1)
      have hd := hquot.sub_const ((p.μ + p.δ + p.γ) * (deeIN p).1)
      have hfun : (fun t : ℝ ↦ (sisINField p ((deeIN p).1, (deeIN p).2 + t)).1) =
          (fun t : ℝ ↦ (p.β * (deeIN p).1) *
            (((deeIN p).2 + t - (deeIN p).1) / satDenom p.b ((deeIN p).2 + t)) -
            (p.μ + p.δ + p.γ) * (deeIN p).1) := by
        funext t; simp only [sisINField_fst]; ring
      rw [hfun]
      convert hd using 1
      simp only [add_zero, deeINJacobian_zero_one]
      ring
    have hd_snd : HasDerivAt (fun t : ℝ ↦ (sisINField p ((deeIN p).1, (deeIN p).2 + t)).2)
        (deeINJacobian p 1 1) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (deeIN p).2 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (deeIN p).2
      have hd := ((hasDerivAt_const (0 : ℝ) p.Λ).fun_sub (hlin.const_mul p.μ)).sub_const
        (p.δ * (deeIN p).1)
      have hfun : (fun t : ℝ ↦ (sisINField p ((deeIN p).1, (deeIN p).2 + t)).2) =
          (fun t : ℝ ↦ p.Λ - p.μ * ((deeIN p).2 + t) - p.δ * (deeIN p).1) := by
        funext t; simp only [sisINField_snd]
      rw [hfun]
      convert hd using 1
      simp
    rw [hcomp.unique (hd_fst.prodMk hd_snd)]
    ext <;> simp
  have hEq : L = ODE.prodMatrixCLM (deeINJacobian p) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hL_e1, hL_e2]
  rwa [← hEq]

/-- Local asymptotic stability of `deeIN p` for `sisINField p` whenever `1 < basicReproNumber p`. -/
theorem isLocallyAsymptoticallyStable_deeIN {p : SISParams} (h : 1 < basicReproNumber p) :
    ODE.IsLocallyAsymptoticallyStable (sisINField p) (deeIN p) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (deeIN_spec h).2.2.2 (hasFDerivAt_sisINField_deeIN h)
    (trace_deeINJacobian_neg h) (det_deeINJacobian_pos h)

/-- Local asymptotic stability of `dee p` for `sisField p` whenever `1 < basicReproNumber p`. -/
theorem isLocallyAsymptoticallyStable_dee {p : SISParams} (h : 1 < basicReproNumber p) :
    ODE.IsLocallyAsymptoticallyStable (sisField p) (dee p) := by
  have hconj : (fun y ↦ siToIN (sisField p (siToIN.symm y))) = sisINField p :=
    funext fun y ↦ siToIN_conj_sisField p y
  have hstab := isLocallyAsymptoticallyStable_deeIN h
  rw [← hconj, deeIN_def] at hstab
  exact (ODE.isLocallyAsymptoticallyStable_conj_iff siToIN (sisField p) (dee p)).mp hstab

/-! ### 2. Bendixson–Dulac Criterion and Non-Existence of Positive Periodic Orbits -/

/-- With Dulac multiplier `D(I, N) = 1 / I`, the divergence of `(f(I, N) / I, g(I, N) / I)` is
strictly negative on `{I > 0, N > 0}`:
`∂_I (f(I, N) / I) + ∂_N (g(I, N) / I) = -β / h(N) - μ / I < 0`. -/
theorem dulac_divergence_sisINField_neg (p : SISParams) {I N : ℝ} (hI : 0 < I) (hN : 0 < N) :
    deriv (fun s ↦ (sisINField p (s, N)).1 / s) I +
      deriv (fun t ↦ (sisINField p (I, t)).2 / I) N =
      -p.β / satDenom p.b N - p.μ / I ∧
    -p.β / satDenom p.b N - p.μ / I < 0 := by
  have hden := satDenom_pos p.b_pos hN.le
  have hd1 : HasDerivAt (fun s ↦ (sisINField p (s, N)).1 / s) (-p.β / satDenom p.b N) I := by
    have hlin : HasDerivAt (fun s : ℝ ↦ p.β * (N - s) / satDenom p.b N - (p.μ + p.δ + p.γ))
        (-p.β / satDenom p.b N) I := by
      have h1 : HasDerivAt (fun s : ℝ ↦ N - s) (-1) I := by
        simpa using (hasDerivAt_const I N).fun_sub (hasDerivAt_id I)
      convert ((h1.const_mul p.β).div_const (satDenom p.b N)).sub_const (p.μ + p.δ + p.γ) using 1
      ring
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.mem_nhds hI)] with s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs
    simp only [sisINField_fst]
    field_simp [hs_ne]
  have hd2 : HasDerivAt (fun t ↦ (sisINField p (I, t)).2 / I) (-p.μ / I) N := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p.Λ - p.μ * t - p.δ * I) (-p.μ) N := by
      simpa using ((hasDerivAt_const N p.Λ).fun_sub ((hasDerivAt_id N).const_mul p.μ)).sub_const
        (p.δ * I)
    exact h1.div_const I
  have hβ := p.β_pos
  have hμ := p.μ_pos
  refine ⟨by rw [hd1.deriv, hd2.deriv]; ring, ?_⟩
  have h1 : 0 < p.β / satDenom p.b N := div_pos hβ hden
  have h2 : 0 < p.μ / I := div_pos hμ hI
  have h3 : -p.β / satDenom p.b N = -(p.β / satDenom p.b N) := by ring
  linarith

/-! ### 3. Smooth Compactly-Supported Cutoff Flow on `EuclideanSpace ℝ (Fin 2)` -/

/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
@[expose] noncomputable def euclid2ToProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) where
  toFun := fun u ↦ (u 0, u 1)
  invFun := fun y ↦ WithLp.toLp 2 ![y.1, y.2]
  left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  continuous_toFun :=
    (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := (0 : Fin 2))).continuous.prodMk
      (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := (1 : Fin 2))).continuous
  continuous_invFun :=
    (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ)
      (n := 0)).continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd)

@[simp] theorem euclid2ToProd_apply_fst (u : EuclideanSpace ℝ (Fin 2)) :
    (euclid2ToProd u).1 = u 0 := rfl

@[simp] theorem euclid2ToProd_apply_snd (u : EuclideanSpace ℝ (Fin 2)) :
    (euclid2ToProd u).2 = u 1 := rfl

@[simp] theorem euclid2ToProd_symm_apply_zero (y : ℝ × ℝ) :
    (euclid2ToProd.symm y) 0 = y.1 := rfl

@[simp] theorem euclid2ToProd_symm_apply_one (y : ℝ × ℝ) :
    (euclid2ToProd.symm y) 1 = y.2 := rfl

private noncomputable def boxCutoff (b R : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (4 * b * y.2 + 1) *
    Real.smoothTransition (R + 1 - y.2) *
    Real.smoothTransition (R ^ 2 + 1 - y.1 ^ 2)

private lemma contDiff_boxCutoff (b R : ℝ) : ContDiff ℝ ∞ (boxCutoff b R) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ 4 * b * y.2 + 1 :=
    (contDiff_const.mul contDiff_snd).add contDiff_const
  have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ R + 1 - y.2 :=
    contDiff_const.sub contDiff_snd
  have h3 : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ R ^ 2 + 1 - y.1 ^ 2 :=
    contDiff_const.sub (contDiff_fst.pow 2)
  exact ((Real.smoothTransition.contDiff.comp h1).mul
    (Real.smoothTransition.contDiff.comp h2)).mul
    (Real.smoothTransition.contDiff.comp h3)

private lemma boxCutoff_eq_one {b R : ℝ} (hb : 0 < b) (hR : 2 ≤ R) {y : ℝ × ℝ}
    (hy1_lo : 0 ≤ y.1) (hy1_hi : y.1 ≤ R) (hy2_lo : 0 ≤ y.2) (hy2_hi : y.2 ≤ R) :
    boxCutoff b R y = 1 := by
  have hsq : y.1 ^ 2 ≤ R ^ 2 := by nlinarith
  simp only [boxCutoff]
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Compactly supported $C^2$ vector field on `EuclideanSpace ℝ (Fin 2)` agreeing with
`sisINField p` on `[0, R] × [0, R]`. -/
noncomputable def sisINCutoffField (p : SISParams) (R : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  boxCutoff p.b R (euclid2ToProd u) • euclid2ToProd.symm (sisINField p (euclid2ToProd u))

theorem sisINCutoffField_eq_of_mem_box {p : SISParams} {R : ℝ} (hR : 2 ≤ R)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hy1_lo : 0 ≤ (euclid2ToProd u).1) (hy1_hi : (euclid2ToProd u).1 ≤ R)
    (hy2_lo : 0 ≤ (euclid2ToProd u).2) (hy2_hi : (euclid2ToProd u).2 ≤ R) :
    sisINCutoffField p R u = euclid2ToProd.symm (sisINField p (euclid2ToProd u)) := by
  simp [sisINCutoffField, boxCutoff_eq_one p.b_pos hR hy1_lo hy1_hi hy2_lo hy2_hi]

theorem contDiff_sisINCutoffField (p : SISParams) (R : ℝ) :
    ContDiff ℝ 2 (sisINCutoffField p R) := by
  have hb := p.b_pos
  have he2 : ContDiff ℝ ∞ euclid2ToProd := euclid2ToProd.contDiff
  have he2s : ContDiff ℝ ∞ euclid2ToProd.symm := euclid2ToProd.symm.contDiff
  have hcut : ContDiff ℝ 2 (fun u ↦ boxCutoff p.b R (euclid2ToProd u)) :=
    ((contDiff_boxCutoff p.b R).of_le (by norm_num)).comp (he2.of_le (by norm_num))
  refine contDiff_iff_contDiffAt.mpr fun u ↦ ?_
  by_cases hu : -(1 / (2 * p.b)) < (euclid2ToProd u).2
  · have hfield : ContDiffAt ℝ 2
        (fun w ↦ euclid2ToProd.symm (sisINField p (euclid2ToProd w))) u :=
      (he2s.of_le (by norm_num)).contDiffAt.comp u
        (((sisINField_contDiffOn p).contDiffAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hu)).comp u
            (he2.of_le (by norm_num)).contDiffAt)
    exact hcut.contDiffAt.smul hfield
  · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) |
        (euclid2ToProd w).2 < -(1 / (4 * p.b))} :=
      isOpen_lt (continuous_snd.comp euclid2ToProd.continuous) continuous_const
    have hmem : u ∈ {w : EuclideanSpace ℝ (Fin 2) |
        (euclid2ToProd w).2 < -(1 / (4 * p.b))} := by
      change (euclid2ToProd u).2 < -(1 / (4 * p.b))
      have hle : (euclid2ToProd u).2 ≤ -(1 / (2 * p.b)) := not_lt.mp hu
      have hlt : -(1 / (2 * p.b)) < -(1 / (4 * p.b)) := by
        rw [neg_lt_neg_iff]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw' : (euclid2ToProd w).2 < -(1 / (4 * p.b)) := hw
    have hmul : 4 * p.b * (euclid2ToProd w).2 + 1 ≤ 0 := by
      have h1 := mul_lt_mul_of_pos_left hw' (by positivity : 0 < 4 * p.b)
      have h2 : 4 * p.b * -(1 / (4 * p.b)) = -1 := by field_simp [hb.ne']
      linarith
    have hst : Real.smoothTransition (4 * p.b * (euclid2ToProd w).2 + 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos hmul
    dsimp only [sisINCutoffField, boxCutoff]
    rw [hst, zero_mul, zero_mul, zero_smul]

theorem hasCompactSupport_sisINCutoffField (p : SISParams) (R : ℝ) :
    HasCompactSupport (sisINCutoffField p R) := by
  have hb := p.b_pos
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    euclid2ToProd ⁻¹' (Icc (-(|R| + 2)) (|R| + 2) ×ˢ Icc (-(1 / (4 * p.b))) (|R| + 2))
  have hK : IsCompact K :=
    euclid2ToProd.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  refine HasCompactSupport.of_support_subset_isCompact hK fun u hu ↦ ?_
  rw [Function.mem_support] at hu
  have hcut_ne : boxCutoff p.b R (euclid2ToProd u) ≠ 0 :=
    fun hc ↦ hu (by simp [sisINCutoffField, hc])
  have h1 : 0 < 4 * p.b * (euclid2ToProd u).2 + 1 := by
    by_contra hle; push Not at hle
    apply hcut_ne
    dsimp only [boxCutoff]
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, zero_mul]
  have h2 : 0 < R + 1 - (euclid2ToProd u).2 := by
    by_contra hle; push Not at hle
    apply hcut_ne
    dsimp only [boxCutoff]
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, zero_mul]
  have h3 : 0 < R ^ 2 + 1 - (euclid2ToProd u).1 ^ 2 := by
    by_contra hle; push Not at hle
    apply hcut_ne
    dsimp only [boxCutoff]
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
  have hy2_lo : -(1 / (4 * p.b)) ≤ (euclid2ToProd u).2 := by
    have hmul : -1 ≤ 4 * p.b * (euclid2ToProd u).2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 4 * p.b)
    have h4 : 4 * p.b * (euclid2ToProd u).2 / (4 * p.b) = (euclid2ToProd u).2 := by
      field_simp [hb.ne']
    have h5 : -1 / (4 * p.b) = -(1 / (4 * p.b)) := by ring
    linarith
  have hy2_hi : (euclid2ToProd u).2 ≤ |R| + 2 := by linarith [le_abs_self R]
  have hy1_sq : (euclid2ToProd u).1 ^ 2 ≤ (|R| + 2) ^ 2 := by
    have hRsq : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
    nlinarith [abs_nonneg R]
  have hy1_abs : |(euclid2ToProd u).1| ≤ |R| + 2 := by
    nlinarith [sq_abs (euclid2ToProd u).1, abs_nonneg (euclid2ToProd u).1, abs_nonneg R]
  exact ⟨⟨(abs_le.mp hy1_abs).1, (abs_le.mp hy1_abs).2⟩, ⟨hy2_lo, hy2_hi⟩⟩

/-- Global Lipschitz constant for `sisINCutoffField p R`. -/
noncomputable def sisINCutoffLipschitzConst (p : SISParams) (R : ℝ) : ℝ≥0 :=
  Classical.choose (ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_sisINCutoffField p R) (contDiff_sisINCutoffField p R) (by norm_num))

theorem lipschitzWith_sisINCutoffField (p : SISParams) (R : ℝ) :
    LipschitzWith (sisINCutoffLipschitzConst p R) (sisINCutoffField p R) :=
  Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_sisINCutoffField p R) (contDiff_sisINCutoffField p R) (by norm_num))

/-- Global $C^2$ flow on `EuclideanSpace ℝ (Fin 2)` generated by `sisINCutoffField p R`. -/
noncomputable def sisINCutoffFlow (p : SISParams) (R : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (sisINCutoffField p R) (lipschitzWith_sisINCutoffField p R)

theorem contDiff_sisINCutoffFlow (p : SISParams) (R : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (sisINCutoffFlow p R)) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry (sisINCutoffFlow p R)) :=
    TauCeti.contDiff_flowOfLipschitz 1 (sisINCutoffField p R)
      (lipschitzWith_sisINCutoffField p R) (contDiff_sisINCutoffField p R)
  exact h2.of_le (by norm_num)

theorem hasDerivAt_sisINCutoffFlow (p : SISParams) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sisINCutoffFlow p R s w)
      (sisINCutoffField p R (sisINCutoffFlow p R t w)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_sisINCutoffField p R) w t

private lemma complex_mul_div_neg_of_pos (p : SISParams) {z : ℂ} (hz : 0 < z.re ∧ 0 < z.im) :
    fderiv ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).1) z 1 +
      fderiv ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).2) z Complex.I < 0 := by
  have hb := p.b_pos
  have hden := satDenom_pos hb hz.2.le
  have hU_open : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hre_cd : ContDiff ℝ 2 (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
  have him_cd : ContDiff ℝ 2 (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
  have hpair_cd : ContDiff ℝ 2 (fun w : ℂ ↦ (w.re, w.im)) := hre_cd.prodMk him_cd
  have hfield_cd : ContDiffOn ℝ 2 (fun w : ℂ ↦ sisINField p (w.re, w.im))
      {w : ℂ | 0 < w.re ∧ 0 < w.im} :=
    (sisINField_contDiffOn p).comp hpair_cd.contDiffOn fun w hw ↦ by
      change -(1 / (2 * p.b)) < w.im
      have hneg : -(1 / (2 * p.b)) < 0 := neg_lt_zero.mpr (by positivity)
      linarith [hw.2]
  have hinv_cd : ContDiffOn ℝ 2 (fun w : ℂ ↦ w.re⁻¹) {w : ℂ | 0 < w.re ∧ 0 < w.im} :=
    hre_cd.contDiffOn.inv fun w hw ↦ ne_of_gt hw.1
  have hF_diff : DifferentiableAt ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).1) z :=
    ((hinv_cd.mul (contDiffOn_fst.comp hfield_cd (mapsTo_univ _ _))).differentiableOn
      (by norm_num)).differentiableAt (hU_open.mem_nhds hz)
  have hG_diff : DifferentiableAt ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).2) z :=
    ((hinv_cd.mul (contDiffOn_snd.comp hfield_cd (mapsTo_univ _ _))).differentiableOn
      (by norm_num)).differentiableAt (hU_open.mem_nhds hz)
  have hF_dir : HasDerivAt (fun s : ℝ ↦ (z + (s : ℂ)).re⁻¹ *
      (sisINField p ((z + (s : ℂ)).re, (z + (s : ℂ)).im)).1)
      (fderiv ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).1) z 1) 0 := by
    have hc : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_id (0 : ℝ))).const_add z
    have hF0 : HasFDerivAt (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).1)
        (fderiv ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).1) z)
        (z + ((0 : ℝ) : ℂ)) := by
      simpa using hF_diff.hasFDerivAt
    exact hF0.comp_hasDerivAt (0 : ℝ) hc
  have hG_dir : HasDerivAt (fun t : ℝ ↦ (z + (t : ℂ) * Complex.I).re⁻¹ *
      (sisINField p ((z + (t : ℂ) * Complex.I).re, (z + (t : ℂ) * Complex.I).im)).2)
      (fderiv ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).2) z Complex.I) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_id (0 : ℝ))).mul_const Complex.I).const_add z
    have hG0 : HasFDerivAt (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).2)
        (fderiv ℝ (fun w : ℂ ↦ w.re⁻¹ * (sisINField p (w.re, w.im)).2) z)
        (z + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hG_diff.hasFDerivAt
    exact hG0.comp_hasDerivAt (0 : ℝ) hc
  have hd1 : HasDerivAt (fun s : ℝ ↦ (z + (s : ℂ)).re⁻¹ *
      (sisINField p ((z + (s : ℂ)).re, (z + (s : ℂ)).im)).1) (-p.β / satDenom p.b z.im) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ p.β * (z.im - (z.re + s)) / satDenom p.b z.im -
        (p.μ + p.δ + p.γ)) (-p.β / satDenom p.b z.im) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ z.im - (z.re + s)) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z.im).fun_sub
          ((hasDerivAt_id (0 : ℝ)).const_add z.re)
      convert ((h1.const_mul p.β).div_const (satDenom p.b z.im)).sub_const (p.μ + p.δ + p.γ) using 1
      ring
    refine hlin.congr_of_eventuallyEq ?_
    have hopen_s : IsOpen {s : ℝ | 0 < z.re + s} :=
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    filter_upwards [hopen_s.mem_nhds (by simpa using hz.1)] with s hs
    have hs_ne : z.re + s ≠ 0 := ne_of_gt hs
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      sisINField_fst]
    field_simp [hs_ne]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (z + (t : ℂ) * Complex.I).re⁻¹ *
      (sisINField p ((z + (t : ℂ) * Complex.I).re, (z + (t : ℂ) * Complex.I).im)).2)
      (-p.μ / z.re) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ z.re⁻¹ * (p.Λ - p.μ * (z.im + t) - p.δ * z.re))
        (z.re⁻¹ * (-p.μ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p.Λ - p.μ * (z.im + t) - p.δ * z.re) (-p.μ) 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) p.Λ).fun_sub
          (((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul p.μ)).sub_const (p.δ * z.re)
      exact h1.const_mul z.re⁻¹
    have hfun : (fun t : ℝ ↦ (z + (t : ℂ) * Complex.I).re⁻¹ *
        (sisINField p ((z + (t : ℂ) * Complex.I).re, (z + (t : ℂ) * Complex.I).im)).2) =
        (fun t : ℝ ↦ z.re⁻¹ * (p.Λ - p.μ * (z.im + t) - p.δ * z.re)) := by
      funext t
      simp [sisINField_snd]
    rw [hfun]
    convert hlin using 1
    ring
  rw [hF_dir.unique hd1, hG_dir.unique hd2]
  have hneg_sum := (dulac_divergence_sisINField_neg p hz.1 hz.2).2
  rwa [sub_eq_add_neg, ← neg_div] at hneg_sum

/-- No periodic point of `sisINCutoffFlow p R` (`2 ≤ R`) has its full orbit inside
`[0, R] × [0, R]` and `{I > 0, N > 0}`. -/
theorem not_isPeriodicPoint_sisINCutoffFlow_pos (p : SISParams) {R : ℝ} (hR : 2 ≤ R)
    {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hpos : ∀ t : ℝ, 0 < (euclid2ToProd (sisINCutoffFlow p R t z₀)).1 ∧
      0 < (euclid2ToProd (sisINCutoffFlow p R t z₀)).2)
    (hbox : ∀ t : ℝ, (euclid2ToProd (sisINCutoffFlow p R t z₀)).1 ≤ R ∧
      (euclid2ToProd (sisINCutoffFlow p R t z₀)).2 ≤ R) :
    ¬ (sisINCutoffFlow p R).IsPeriodicPoint z₀ := by
  intro hper
  let Φ := sisINCutoffFlow p R
  let T₀ : ℝ := Φ.minimalPeriod z₀
  have hT₀_pos : 0 < T₀ := Φ.isPeriodicPoint_iff_minimalPeriod_pos.mp hper
  have hT₀_eq : Φ T₀ z₀ = z₀ := Φ.apply_minimalPeriod z₀
  have hnonstat : ∃ t, Φ t z₀ ≠ z₀ := by
    by_contra hall; push Not at hall
    exact hper.1 hall
  have hinj_flow : InjOn (fun t : ℝ ↦ Φ t z₀) (Ico 0 T₀) := by
    intro s hs t ht heq
    dsimp only at heq
    have hdiff_eq : Φ (t - s) z₀ = z₀ := by
      calc Φ (t - s) z₀ = Φ (-s + t) z₀ := by ring_nf
        _ = Φ (-s) (Φ t z₀) := by rw [← Φ.map_add]
        _ = Φ (-s) (Φ s z₀) := by rw [heq]
        _ = Φ (-s + s) z₀ := by rw [← Φ.map_add]
        _ = Φ 0 z₀ := by rw [neg_add_cancel]
        _ = z₀ := Φ.map_zero_apply z₀
    obtain ⟨n, hn⟩ := (Φ.apply_eq_self_iff_exists_zsmul hnonstat).mp hdiff_eq
    rw [zsmul_eq_mul] at hn
    have hlt1 : (n : ℝ) * T₀ < 1 * T₀ := by linarith [hs.1, ht.2]
    have hlt2 : (-1 : ℝ) * T₀ < (n : ℝ) * T₀ := by linarith [hs.2, ht.1]
    have hn_lt : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt1 hT₀_pos.le
    have hn_gt : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right hlt2 hT₀_pos.le
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero, zero_mul] at hn
    linarith
  let y : ℝ → ℝ × ℝ := fun t ↦ euclid2ToProd (Φ t z₀)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (sisINField p (y t)) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ Φ s z₀) (sisINCutoffField p R (Φ t z₀)) t :=
      TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_sisINCutoffField p R) z₀ t
    have hd2 : HasDerivAt y (euclid2ToProd (sisINCutoffField p R (Φ t z₀))) t :=
      euclid2ToProd.hasFDerivAt.comp_hasDerivAt t hd1
    have hbox_t := hbox t
    have hpos_t := hpos t
    rw [sisINCutoffField_eq_of_mem_box hR (hpos_t.1).le hbox_t.1 (hpos_t.2).le hbox_t.2,
      ContinuousLinearEquiv.apply_symm_apply] at hd2
    exact hd2
  let γ : ℝ → ℂ := fun t ↦ ⟨(y t).1, (y t).2⟩
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hy_cont : Continuous y :=
    euclid2ToProd.continuous.comp
      ((contDiff_sisINCutoffFlow p R).continuous.comp (continuous_id.prodMk continuous_const))
  have hγ_cont : Continuous γ := by
    rw [show γ = fun t ↦ ((y t).1 : ℂ) + ((y t).2 : ℂ) * Complex.I by
      funext t; apply Complex.ext <;> simp [γ]]
    exact (Complex.continuous_ofReal.comp (continuous_fst.comp hy_cont)).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp hy_cont)).mul continuous_const)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T₀ := by
    refine ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hT₀_pos.le
      (fun t _ ↦ ⟨(hy_deriv t).fst, (hy_deriv t).snd⟩) ?_ ?_
    · have hcont : Continuous fun t : ℝ ↦ (sisINField p (y t)).1 := by
        have h1 : ContinuousOn (fun w : ℝ × ℝ ↦ (sisINField p w).1)
            {w : ℝ × ℝ | -(1 / (2 * p.b)) < w.2} :=
          continuousOn_fst.comp ((sisINField_contDiffOn p).continuousOn) (mapsTo_univ _ _)
        refine h1.comp_continuous hy_cont fun t ↦ ?_
        change -(1 / (2 * p.b)) < (y t).2
        have hneg : -(1 / (2 * p.b)) < 0 := neg_lt_zero.mpr (by have := p.b_pos; positivity)
        linarith [(hpos t).2]
      exact hcont.continuousOn
    · have hcont : Continuous fun t : ℝ ↦ (sisINField p (y t)).2 := by
        have h1 : ContinuousOn (fun w : ℝ × ℝ ↦ (sisINField p w).2)
            {w : ℝ × ℝ | -(1 / (2 * p.b)) < w.2} :=
          continuousOn_snd.comp ((sisINField_contDiffOn p).continuousOn) (mapsTo_univ _ _)
        refine h1.comp_continuous hy_cont fun t ↦ ?_
        change -(1 / (2 * p.b)) < (y t).2
        have hneg : -(1 / (2 * p.b)) < 0 := neg_lt_zero.mpr (by have := p.b_pos; positivity)
        linarith [(hpos t).2]
      exact hcont.continuousOn
  have hK_cpt : IsCompact (γ '' uIcc 0 T₀) :=
    isCompact_uIcc.image_of_continuousOn hγ_cont.continuousOn
  have hK_ne : (γ '' uIcc 0 T₀).Nonempty := ⟨γ 0, ⟨0, left_mem_uIcc, rfl⟩⟩
  obtain ⟨z_re, hz_re_mem, hz_re_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne Complex.continuous_re.continuousOn
  obtain ⟨z_im, hz_im_mem, hz_im_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
  have hm_re_pos : 0 < z_re.re := by
    rcases hz_re_mem with ⟨t, -, rfl⟩
    exact (hpos t).1
  have hm_im_pos : 0 < z_im.im := by
    rcases hz_im_mem with ⟨t, -, rfl⟩
    exact (hpos t).2
  let C_box : Set ℂ := {z : ℂ | z_re.re ≤ z.re ∧ z_im.im ≤ z.im}
  have hC_closed : IsClosed C_box :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hC_conv : Convex ℝ C_box := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [C_box, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    exact ⟨by nlinarith [hz₁.1, hz₂.1], by nlinarith [hz₁.2, hz₂.2]⟩
  have hK_sub_C : γ '' uIcc 0 T₀ ⊆ C_box :=
    fun z hz ↦ ⟨hz_re_min hz, hz_im_min hz⟩
  have hC_sub_U : C_box ⊆ {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    fun _ hz ↦ ⟨lt_of_lt_of_le hm_re_pos hz.1, lt_of_lt_of_le hm_im_pos hz.2⟩
  have hfilled : TauCeti.filledHull (γ '' uIcc 0 T₀) ⊆ {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (TauCeti.filledHull_subset_closedConvexHull hK_ne).trans
      ((closedConvexHull_min hK_sub_C hC_conv hC_closed).trans hC_sub_U)
  have hB_cd : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re⁻¹) {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    Complex.reCLM.contDiff.contDiffOn.inv fun w hw ↦ ne_of_gt hw.1
  have hfield_cd : ContDiffOn ℝ 1 (fun w : ℂ ↦ sisINField p (w.re, w.im))
      {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    ((sisINField_contDiffOn p).of_le (by norm_num)).comp
      (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff).contDiffOn fun w hw ↦ by
        change -(1 / (2 * p.b)) < w.im
        have hneg : -(1 / (2 * p.b)) < 0 := neg_lt_zero.mpr (by have := p.b_pos; positivity)
        linarith [hw.2]
  refine ODE.not_simpleClosed_tangent_of_mul_div_neg hU_open hB_cd
    (contDiffOn_fst.comp hfield_cd (mapsTo_univ _ _))
    (contDiffOn_snd.comp hfield_cd (mapsTo_univ _ _))
    (fun z hz ↦ complex_mul_div_neg_of_pos p hz)
    hT₀_pos hγ_ac
    (by simp [γ, y, Φ, hT₀_eq])
    (fun s hs t ht heq ↦ hinj_flow hs ht (euclid2ToProd.injective
      (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq))))
    hfilled ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t _ ↦ ?_
  have hdγ : HasDerivAt γ ⟨(sisINField p (y t)).1, (sisINField p (y t)).2⟩ t := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ((y s).1 : ℂ) + ((y s).2 : ℂ) * Complex.I)
        (((sisINField p (y t)).1 : ℂ) + ((sisINField p (y t)).2 : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy_deriv t).fst).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy_deriv t).snd).mul_const Complex.I)
    rwa [show (fun s : ℝ ↦ ((y s).1 : ℂ) + ((y s).2 : ℂ) * Complex.I) = γ by
        funext s; apply Complex.ext <;> simp [γ],
      show (((sisINField p (y t)).1 : ℂ) + ((sisINField p (y t)).2 : ℂ) * Complex.I) =
        ⟨(sisINField p (y t)).1, (sisINField p (y t)).2⟩ by apply Complex.ext <;> simp] at hsum
  rw [hdγ.deriv]
  simp only [Function.comp_apply, γ]
  ring

/-- **Bendixson–Dulac periodic orbit exclusion**: `sisINField p` admits no non-constant periodic
solution in `{y : ℝ × ℝ | 0 < y.1 ∧ 0 < y.2}`. -/
theorem no_periodic_sisINField_pos (p : SISParams) {y : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T) (hy : ∀ t : ℝ, HasDerivAt y (sisINField p (y t)) t)
    (hper : Function.Periodic y T) (hpos : ∀ t : ℝ, 0 < (y t).1 ∧ 0 < (y t).2) :
    ∀ t : ℝ, y t = y 0 := by
  by_contra hnc
  push Not at hnc
  obtain ⟨t₁, ht₁⟩ := hnc
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_fst.comp hy_cont).continuousOn)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_snd.comp hy_cont).continuousOn)
  let R : ℝ := max 2 (max M₁ M₂ + 1)
  have hR : 2 ≤ R := le_max_left _ _
  have hper_mod : ∀ t : ℝ, ∃ s ∈ Icc 0 T, y t = y s := by
    intro t
    let k : ℤ := ⌊t / T⌋
    let s : ℝ := t - (k : ℝ) * T
    have hs0 : 0 ≤ s := sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le _))
    have hsT : s ≤ T := by
      have hlt := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
      dsimp [s, k] at hlt ⊢; linarith
    refine ⟨s, ⟨hs0, hsT⟩, ?_⟩
    have hshift : y (s + (k : ℝ) * T) = y s := by
      simpa [zsmul_eq_mul] using hper.zsmul k s
    rwa [show s + (k : ℝ) * T = t by dsimp [s]; ring] at hshift
  have hbox_y : ∀ t : ℝ, (y t).1 ≤ R ∧ (y t).2 ≤ R := by
    intro t
    obtain ⟨s, hs, hys⟩ := hper_mod t
    rw [hys]
    have h1 : (y s).1 ≤ M₁ := (le_abs_self _).trans (hM₁ s hs)
    have h2 : (y s).2 ≤ M₂ := (le_abs_self _).trans (hM₂ s hs)
    have hb1 : M₁ + 1 ≤ R := by
      dsimp [R]; linarith [le_max_left M₁ M₂, le_max_right 2 (max M₁ M₂ + 1)]
    have hb2 : M₂ + 1 ≤ R := by
      dsimp [R]; linarith [le_max_right M₁ M₂, le_max_right 2 (max M₁ M₂ + 1)]
    exact ⟨by linarith, by linarith⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ euclid2ToProd.symm (y t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (sisINCutoffField p R (u t)) t := by
    intro t
    have hd : HasDerivAt u (euclid2ToProd.symm (sisINField p (y t))) t :=
      euclid2ToProd.symm.hasFDerivAt.comp_hasDerivAt t (hy t)
    have hbox_t := hbox_y t
    have hpos_t := hpos t
    rw [sisINCutoffField_eq_of_mem_box hR]
    · exact hd
    · simpa [u] using (hpos_t.1).le
    · simpa [u] using hbox_t.1
    · simpa [u] using (hpos_t.2).le
    · simpa [u] using hbox_t.2
  have hu_flow : ∀ t : ℝ, u t = sisINCutoffFlow p R t (u 0) :=
    fun t ↦ TauCeti.eq_flowOfLipschitz (lipschitzWith_sisINCutoffField p R) hu_deriv t
  have hper_pt : (sisINCutoffFlow p R).IsPeriodicPoint (u 0) := by
    rw [Flow.isPeriodicPoint_iff]
    refine ⟨fun hstat ↦ ht₁ ?_, T, hT, ?_⟩
    · have h0 := hstat t₁
      rw [← hu_flow t₁] at h0
      exact euclid2ToProd.symm.injective h0
    · rw [← hu_flow T]
      have hper0 : y T = y 0 := by simpa using hper 0
      simp [u, hper0]
  refine not_isPeriodicPoint_sisINCutoffFlow_pos p hR (fun t ↦ ?_) (fun t ↦ ?_) hper_pt
  · rw [← hu_flow t]; simpa [u] using hpos t
  · rw [← hu_flow t]; simpa [u] using hbox_y t

end Papers.arxiv_2609_29567
