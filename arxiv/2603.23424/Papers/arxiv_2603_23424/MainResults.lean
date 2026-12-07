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

public import Papers.arxiv_2603_23424.ResonantExpansion
public import Papers.arxiv_2603_23424.SlitGrowth
public import Papers.arxiv_2603_23424.UnivalenceGeom
public import Papers.arxiv_2603_23424.JacobiRealization
public import Papers.arxiv_2603_23424.SoftSpectrum

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Main Theorems and Reduced Branch-Point Exponent Analysis (`arXiv:2603.23424v2`)

Assembles the remaining headline results from Sections `\ref{sec:intro}`, `\ref{sec:regime-2}`,
and `\ref{sec:univalence}` of Oleg Alekseev, *Spectral Structure of the Mixed Hessian of the
Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`):

* `lem_xi_one_exponents` (`\label{lem:xi-one-exponents}`): reduced ${}_{q_p+1}F_{q_p}$ ODE on
  `cutSlitPlane 1`, exact Frobenius indicial polynomial at $\xi = 1$ with exponents
  `frobeniusExponentsAtOne q_p` (`{0, 2}` for `q_p = 1`, `0, ..., q_p - 1, 2` for `q_p ≥ 2`),
  simplicity of `0`, at-most-simplicity of `1`, and uniqueness proof ruling out `log(1 - ξ)` and
  `(1 - ξ) log(1 - ξ)` terms in the local continuation of `gpCont`.
* `prop_univ_regularity` (`\label{prop:univ-regularity}`): existence and finiteness of lateral
  limits of `gpCont` (with first two derivatives), `gramWeightCont`, and `rhoDiscontinuity`
  everywhere along `(ζ_c^2, ∞)` and specifically at `ζ_univ^2`.
* `thm_B` (`\label{thm:B}`, `\eqref{eq:intro-resonant}`): complete scalar analytic continuation
  theorem (slit-plane uniqueness, generalized hypergeometric ODE, resonant expansion, Gram-weight
  Euler recovery, divergence mechanism, positive edge density, Cauchy–Stieltjes representation,
  growth at infinity, and for `1 ≤ p ≤ s` positive Stieltjes–Perron measure and Jacobi–Weyl
  realization).
* `prop_C` (`\label{prop:C}`, `\eqref{eq:intro-separation}`): strict separation
  `ζ_c < ζ_univ`, univalence and boundary smoothness of `conformalMap` at `ζ_c`, coexistence
  with Theorem A rank-one logarithmic instability across every block `1 ≤ q`, `β > 0`, and
  regularity of the continued scalar data at `ζ_univ^2`.
* `prop_C_joint_witness_s2`: concrete non-vacuity witness at `s = 2, q = 1, p = 1, β = 1`.

## Source correspondence

* Section `\ref{sec:intro}` (`sections/intro.tex`): `\label{thm:B}`, `\label{prop:C}`.
* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex`): `\label{lem:xi-one-exponents}`.
* Section `\ref{sec:univalence}` (`sections/univalence.tex`): `\label{prop:univ-regularity}`.

## Formalization notes

None directly in these statements (`thm_B` and `prop_univ_regularity` use the repaired resolvent
sign `rhoDiscontinuity` matching `\eqref{eq:rho-edge}` and `\eqref{eq:perron}`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal NNReal Real Topology InnerProductSpace

namespace Papers.arxiv_2603_23424

/-! ### 1. Frobenius Indicial Polynomial and Log-Branch Helpers at `ξ = 1` -/

section FrobeniusIndicialAtOne

private def stirlingS : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, j + 1 => ((j + 1 : ℕ) : ℂ) * stirlingS k (j + 1) + stirlingS k j

private lemma stirlingS_lt : ∀ k j : ℕ, k < j → stirlingS k j = 0
  | 0, j, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rfl
  | k + 1, j, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    dsimp only [stirlingS]
    rw [stirlingS_lt k (m + 1) (by omega), stirlingS_lt k m (by omega), mul_zero, add_zero]

private lemma stirlingS_self : ∀ k : ℕ, stirlingS k k = 1
  | 0 => rfl
  | k + 1 => by
    dsimp only [stirlingS]
    rw [stirlingS_lt k (k + 1) (Nat.lt_succ_self k), stirlingS_self k, mul_zero, zero_add]

private lemma list_sum_eq_fin_sum (L : List ℂ) :
    L.sum = ∑ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a as ih => rw [List.sum_cons, ih]; simp [Fin.sum_univ_succ]

private lemma iterEulerThetaOp_eq_sum_stirlingS :
    ∀ (k : ℕ) {f : ℂ → ℂ} {U : Set ℂ}, IsOpen U → AnalyticOnNhd ℂ f U →
      ∀ {z : ℂ}, z ∈ U →
        Hypergeometric.iterEulerThetaOp k f z =
          ∑ j ∈ Finset.range (k + 1), stirlingS k j * z ^ j * iteratedDeriv j f z
  | 0, _, _, _, _, _, _ => by simp [Hypergeometric.iterEulerThetaOp_zero, stirlingS]
  | k + 1, f, U, hU, hf, z, hz => by
    have hev : Hypergeometric.iterEulerThetaOp k f =ᶠ[𝓝 z]
        fun w : ℂ ↦ ∑ j ∈ Finset.range (k + 1),
          stirlingS k j * w ^ j * iteratedDeriv j f w :=
      eventually_of_mem (hU.mem_nhds hz) fun _ hw ↦
        iterEulerThetaOp_eq_sum_stirlingS k hU hf hw
    have hiter : ∀ m : ℕ, AnalyticOnNhd ℂ (iteratedDeriv m f) U := by
      intro m
      induction m with
      | zero => simpa using hf
      | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv
    have hder_fun : ∀ j : ℕ,
        HasDerivAt (fun w : ℂ ↦ stirlingS k j * w ^ j * iteratedDeriv j f w)
          (stirlingS k j * ((j : ℂ) * z ^ (j - 1)) * iteratedDeriv j f z +
            stirlingS k j * z ^ j * iteratedDeriv (j + 1) f z) z := fun j ↦ by
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ j) ((j : ℂ) * z ^ (j - 1)) z :=
        hasDerivAt_pow j z
      have hd_j : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f z) z := by
        rw [iteratedDeriv_succ]
        exact (hiter j z hz).differentiableAt.hasDerivAt
      exact ((hpow.const_mul (stirlingS k j)).mul hd_j).congr_deriv (by ring)
    have hsum_d : HasDerivAt
        (fun w : ℂ ↦ ∑ j ∈ Finset.range (k + 1),
          stirlingS k j * w ^ j * iteratedDeriv j f w)
        (∑ j ∈ Finset.range (k + 1),
          (stirlingS k j * ((j : ℂ) * z ^ (j - 1)) * iteratedDeriv j f z +
            stirlingS k j * z ^ j * iteratedDeriv (j + 1) f z)) z :=
      HasDerivAt.fun_sum fun j _ ↦ hder_fun j
    have hmul_z : ∀ j : ℕ,
        z * (stirlingS k j * ((j : ℂ) * z ^ (j - 1)) * iteratedDeriv j f z +
          stirlingS k j * z ^ j * iteratedDeriv (j + 1) f z) =
        stirlingS k j * (j : ℂ) * z ^ j * iteratedDeriv j f z +
          stirlingS k j * z ^ (j + 1) * iteratedDeriv (j + 1) f z := fun j ↦ by
      cases j with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, pow_one, mul_one]
        ring
      | succ m =>
        have hpow_z : z * z ^ m = z ^ (m + 1) := by rw [← pow_succ']
        calc z * (stirlingS k (m + 1) * (((m + 1 : ℕ) : ℂ) * z ^ m) *
              iteratedDeriv (m + 1) f z +
              stirlingS k (m + 1) * z ^ (m + 1) * iteratedDeriv (m + 2) f z)
            = stirlingS k (m + 1) * ((m + 1 : ℕ) : ℂ) * (z * z ^ m) *
                iteratedDeriv (m + 1) f z +
              stirlingS k (m + 1) * (z * z ^ (m + 1)) * iteratedDeriv (m + 2) f z := by ring
          _ = stirlingS k (m + 1) * ((m + 1 : ℕ) : ℂ) * z ^ (m + 1) *
                iteratedDeriv (m + 1) f z +
              stirlingS k (m + 1) * z ^ (m + 2) * iteratedDeriv (m + 2) f z := by
                rw [hpow_z, ← pow_succ']
    rw [Hypergeometric.iterEulerThetaOp_succ,
      Hypergeometric.eulerThetaOp_congr_of_eventuallyEq hev,
      Hypergeometric.eulerThetaOp_apply, hsum_d.deriv, Finset.mul_sum]
    simp_rw [hmul_z, Finset.sum_add_distrib]
    have hfirst : (∑ j ∈ Finset.range (k + 1),
          stirlingS k j * (j : ℂ) * z ^ j * iteratedDeriv j f z) =
        ∑ j ∈ Finset.range (k + 1),
          stirlingS k (j + 1) * ((j + 1 : ℕ) : ℂ) * z ^ (j + 1) *
            iteratedDeriv (j + 1) f z := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun j ↦
        stirlingS k (j + 1) * ((j + 1 : ℕ) : ℂ) * z ^ (j + 1) *
          iteratedDeriv (j + 1) f z) k,
        stirlingS_lt k (k + 1) (Nat.lt_succ_self k)]
      simp
    rw [hfirst, ← Finset.sum_add_distrib]
    have hrhs : (∑ j ∈ Finset.range (k + 1 + 1),
          stirlingS (k + 1) j * z ^ j * iteratedDeriv j f z) =
        ∑ j ∈ Finset.range (k + 1),
          stirlingS (k + 1) (j + 1) * z ^ (j + 1) * iteratedDeriv (j + 1) f z := by
      rw [Finset.sum_range_succ']
      simp [stirlingS]
    rw [hrhs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [stirlingS]
    ring

private lemma evalThetaOp_eq_sum_stirlingS (P : ℂ[X]) {N : ℕ} (hN : P.natDegree ≤ N)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    Hypergeometric.evalThetaOp P f z =
      ∑ j ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (N + 1), P.coeff k * stirlingS k j) *
          z ^ j * iteratedDeriv j f z := by
  rw [Hypergeometric.evalThetaOp_def]
  have hsup : P.support ⊆ Finset.range (N + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hN))
  rw [Polynomial.sum_eq_of_subset _ (fun _ ↦ by simp) hsup]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      P.coeff k * Hypergeometric.iterEulerThetaOp k f z =
        ∑ j ∈ Finset.range (N + 1),
          (P.coeff k * stirlingS k j) * z ^ j * iteratedDeriv j f z := by
    intro k hk
    have hk_le : k + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [iterEulerThetaOp_eq_sum_stirlingS k hU hf hz, Finset.mul_sum]
    have hsplit :
        (∑ j ∈ Finset.range (k + 1),
            (P.coeff k * stirlingS k j) * z ^ j * iteratedDeriv j f z) =
          ∑ j ∈ Finset.range (N + 1),
            (P.coeff k * stirlingS k j) * z ^ j * iteratedDeriv j f z := by
      refine Finset.sum_subset (Finset.range_mono hk_le) fun j _ hj ↦ ?_
      have hkj : k < j := by
        rw [Finset.mem_range, not_lt] at hj
        omega
      rw [stirlingS_lt k j hkj, mul_zero, zero_mul, zero_mul]
    rw [← hsplit]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]

private lemma prod_X_add_C_spec :
    ∀ (n : ℕ) (v : Fin n → ℂ),
      (∏ i : Fin n, (X + C (v i))).natDegree ≤ n ∧
      (∏ i : Fin n, (X + C (v i))).coeff n = 1 ∧
      (1 ≤ n → (∏ i : Fin n, (X + C (v i))).coeff (n - 1) = ∑ i : Fin n, v i)
  | 0, _ => by simp
  | n + 1, v => by
    obtain ⟨hdeg, hlead, hpred⟩ := prod_X_add_C_spec n (fun i : Fin n ↦ v i.succ)
    let Q : ℂ[X] := ∏ i : Fin n, (X + C (v i.succ))
    have hdegQ : Q.natDegree ≤ n := hdeg
    have hleadQ : Q.coeff n = 1 := hlead
    have hpredQ : 1 ≤ n → Q.coeff (n - 1) = ∑ i : Fin n, v i.succ := hpred
    have hprod : (∏ i : Fin (n + 1), (X + C (v i))) = (X + C (v 0)) * Q :=
      Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ X + C (v i))
    rw [hprod]
    have hdeg1 : (X + C (v 0)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    have hdeg_mul : ((X + C (v 0)) * Q).natDegree ≤ n + 1 :=
      natDegree_mul_le.trans (by omega)
    have hX : ∀ k : ℕ, ((X + C (v 0)) * Q).coeff (k + 1) = Q.coeff k + v 0 * Q.coeff (k + 1) :=
      fun k ↦ by rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    have hlead_mul : ((X + C (v 0)) * Q).coeff (n + 1) = 1 := by
      rw [hX n, hleadQ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegQ), mul_zero,
        add_zero]
    refine ⟨hdeg_mul, hlead_mul, fun _ ↦ ?_⟩
    rw [Nat.add_sub_cancel, Fin.sum_univ_succ]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hQ1 : Q = 1 := Finset.prod_empty
      simp [hQ1]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hQm : Q.coeff m = ∑ i : Fin (m + 1), v i.succ := by
        simpa using hpredQ (Nat.succ_pos m)
      rw [hX m, hQm, hleadQ, mul_one, add_comm]

private lemma iteratedDeriv_one_sub_cpow (c : ℂ) :
    ∀ (j : ℕ) {z : ℂ}, 1 - z ∈ Complex.slitPlane →
      iteratedDeriv j (fun x : ℂ ↦ (1 - x) ^ c) z =
        (-1 : ℂ) ^ j * (∏ i ∈ Finset.range j, (c - (i : ℂ))) * (1 - z) ^ (c - (j : ℂ))
  | 0, _, _ => by simp
  | j + 1, z, hz => by
    let U : Set ℂ := {x : ℂ | 1 - x ∈ Complex.slitPlane}
    have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hderiv_all : ∀ x ∈ U, HasDerivAt (fun w : ℂ ↦ (1 - w) ^ c)
        (-c * (1 - x) ^ (c - 1)) x := fun x hx ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℂ)
      exact (hlin.cpow_const hx).congr_deriv (by ring)
    have hev : deriv (fun w : ℂ ↦ (1 - w) ^ c) =ᶠ[𝓝 z] fun x : ℂ ↦ -c * (1 - x) ^ (c - 1) :=
      eventually_of_mem (hU.mem_nhds hz) fun x hx ↦ (hderiv_all x hx).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
      iteratedDeriv_one_sub_cpow (c - 1) j hz]
    have hprod : ∏ i ∈ Finset.range (j + 1), (c - (i : ℂ)) =
        c * ∏ i ∈ Finset.range j, (c - 1 - (i : ℂ)) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; ring
    have hexp : c - 1 - (j : ℂ) = c - ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hprod, hexp, pow_succ]
    ring

private lemma analyticOnNhd_one_sub_cpow (ρ : ℂ) :
    AnalyticOnNhd ℂ (fun x : ℂ ↦ (1 - x) ^ ρ) {x : ℂ | 1 - x ∈ Complex.slitPlane} := by
  refine DifferentiableOn.analyticOnNhd (fun x hx ↦ ?_)
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) x := by
    simpa using (hasDerivAt_id' x).const_sub (1 : ℂ)
  exact (hlin.cpow_const hx).differentiableAt.differentiableWithinAt

private lemma tendsto_hypergeometricDiffOp_one_sub_cpow {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    (ρ : ℂ) :
    let q := gpReducedOrder s p
    let α' := gpReducedAlphaVec s p ∘ Fin.cast (gpReducedBetaList_length_add_one_eq hs hp)
    let β' := Fin.cons (1 : ℂ) (gpReducedBetaVec s p)
    Tendsto (fun w : ℝ ↦
        Hypergeometric.hypergeometricDiffOp α' β' (fun z : ℂ ↦ (1 - z) ^ ρ) ((1 - w : ℝ) : ℂ) /
          ((w : ℂ) ^ (ρ - (q : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℂ) ^ q * (∏ k ∈ Finset.range q, (ρ - (k : ℂ))) * (2 - ρ))) := by
  intro q α' β'
  let N : ℕ := q + 1
  let M : ℕ := (gpReducedBetaList s p).length + 1
  have hMN : M = N := by dsimp only [M, N, q]; rw [gpReducedOrder_def]
  let P_R := Hypergeometric.hypergeometricPolyRight β'
  let P_L := Hypergeometric.hypergeometricPolyLeft α'
  have hPR_spec := prod_X_add_C_spec M (fun j : Fin M ↦ β' j - 1)
  have hPL_spec := prod_X_add_C_spec M α'
  have hPR_eq : P_R = ∏ j : Fin M, (X + C (β' j - 1)) :=
    Hypergeometric.hypergeometricPolyRight_def β'
  have hPL_eq : P_L = ∏ i : Fin M, (X + C (α' i)) :=
    Hypergeometric.hypergeometricPolyLeft_def α'
  rw [← hPR_eq] at hPR_spec
  rw [← hPL_eq] at hPL_spec
  have hPR_deg : P_R.natDegree ≤ N := hMN ▸ hPR_spec.1
  have hPL_deg : P_L.natDegree ≤ N := hMN ▸ hPL_spec.1
  have hPR_lead : P_R.coeff N = 1 := hMN ▸ hPR_spec.2.1
  have hPL_lead : P_L.coeff N = 1 := hMN ▸ hPL_spec.2.1
  have hM1 : 1 ≤ M := by omega
  have hexcess : P_R.coeff q - P_L.coeff q = (2 - (q : ℂ)) := by
    have hq_eq : q = M - 1 := by dsimp only [M, q]; rw [gpReducedOrder_def]; omega
    rw [hq_eq, hPR_spec.2.2 hM1, hPL_spec.2.2 hM1]
    have hsum_R : (∑ j : Fin M, (β' j - 1)) = (gpReducedBetaList s p).sum - (q : ℂ) := by
      have hlen_q : (gpReducedBetaList s p).length = q := (gpReducedOrder_def s p).symm
      rw [Fin.sum_univ_succ]
      dsimp only [β']
      rw [Fin.cons_zero, sub_self, zero_add]
      have hb_sum : (∑ k : Fin (gpReducedBetaList s p).length, gpReducedBetaVec s p k) =
          (gpReducedBetaList s p).sum := by
        rw [list_sum_eq_fin_sum]
        exact Finset.sum_congr rfl fun k _ ↦ gpReducedBetaVec_apply s p k
      simp_rw [Fin.cons_succ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one, hb_sum, hlen_q]
    have hsum_L : (∑ i : Fin M, α' i) = (gpReducedAlphaList s p).sum := by
      dsimp only [α']
      rw [list_sum_eq_fin_sum]
      exact Finset.sum_equiv (Fin.castOrderIso (gpReducedBetaList_length_add_one_eq hs hp)).toEquiv
        (by simp) (fun i _ ↦ gpReducedAlphaVec_apply s p _)
    rw [hsum_R, hsum_L, show (gpReducedBetaList s p).sum - (q : ℂ) -
        (gpReducedAlphaList s p).sum =
        ((gpReducedBetaList s p).sum - (gpReducedAlphaList s p).sum) - (q : ℂ) by ring,
      gpReducedBetaList_def, gpReducedAlphaList_def, (gp_reduced_hypergeom_data hs hp).2.2.2.1,
      ← hq_eq]
  let cR : ℕ → ℂ := fun j ↦ ∑ k ∈ Finset.range (N + 1), P_R.coeff k * stirlingS k j
  let cL : ℕ → ℂ := fun j ↦ ∑ k ∈ Finset.range (N + 1), P_L.coeff k * stirlingS k j
  have hcR_N : cR N = 1 := by
    dsimp only [cR]
    rw [Finset.sum_range_succ, stirlingS_self, hPR_lead, mul_one]
    have h0 : ∑ k ∈ Finset.range N, P_R.coeff k * stirlingS k N = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [stirlingS_lt k N (Finset.mem_range.mp hk), mul_zero]
    rw [h0, zero_add]
  have hcL_N : cL N = 1 := by
    dsimp only [cL]
    rw [Finset.sum_range_succ, stirlingS_self, hPL_lead, mul_one]
    have h0 : ∑ k ∈ Finset.range N, P_L.coeff k * stirlingS k N = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [stirlingS_lt k N (Finset.mem_range.mp hk), mul_zero]
    rw [h0, zero_add]
  have hc_sub_q : cR q - cL q = 2 - (q : ℂ) := by
    dsimp only [cR, cL]
    rw [show N + 1 = (q + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h0R : ∑ k ∈ Finset.range q, P_R.coeff k * stirlingS k q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [stirlingS_lt k q (Finset.mem_range.mp hk), mul_zero]
    have h0L : ∑ k ∈ Finset.range q, P_L.coeff k * stirlingS k q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [stirlingS_lt k q (Finset.mem_range.mp hk), mul_zero]
    rw [h0R, h0L, zero_add, zero_add, stirlingS_self, mul_one, mul_one]
    have hRN : P_R.coeff (q + 1) = 1 := hPR_lead
    have hLN : P_L.coeff (q + 1) = 1 := hPL_lead
    rw [hRN, hLN]
    linear_combination hexcess
  let U : Set ℂ := {x : ℂ | 1 - x ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hf_ana : AnalyticOnNhd ℂ (fun x : ℂ ↦ (1 - x) ^ ρ) U := analyticOnNhd_one_sub_cpow ρ
  let term : ℕ → ℝ → ℂ := fun j w ↦
    (cR j - ((1 - w : ℝ) : ℂ) * cL j) * ((1 - w : ℝ) : ℂ) ^ j *
      ((-1 : ℂ) ^ j * (∏ i ∈ Finset.range j, (ρ - (i : ℂ))) * (w : ℂ) ^ ((q : ℂ) - (j : ℂ)))
  have hev_eq : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ),
      Hypergeometric.hypergeometricDiffOp α' β' (fun x : ℂ ↦ (1 - x) ^ ρ) ((1 - w : ℝ) : ℂ) /
          ((w : ℂ) ^ (ρ - (q : ℂ))) =
        ∑ j ∈ Finset.range (N + 1), term j w := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
    have hw_pos : 0 < w := hw.1
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    let z : ℂ := ((1 - w : ℝ) : ℂ)
    have h1z : 1 - z = (w : ℂ) := by dsimp [z]; push_cast; ring
    have hzU : z ∈ U := by
      dsimp only [U, Set.mem_ofPred_eq]
      rw [h1z]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hw_pos))
    have hdiff_eq : Hypergeometric.hypergeometricDiffOp α' β' (fun x : ℂ ↦ (1 - x) ^ ρ) z =
        ∑ j ∈ Finset.range (N + 1), (cR j - z * cL j) * z ^ j *
          iteratedDeriv j (fun x : ℂ ↦ (1 - x) ^ ρ) z := by
      rw [Hypergeometric.hypergeometricDiffOp_apply,
        evalThetaOp_eq_sum_stirlingS P_R hPR_deg hU hf_ana hzU,
        evalThetaOp_eq_sum_stirlingS P_L hPL_deg hU hf_ana hzU,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cR, cL]
      ring
    rw [hdiff_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_one_sub_cpow ρ j hzU, h1z]
    have hpow_div : (w : ℂ) ^ (ρ - (j : ℂ)) / (w : ℂ) ^ (ρ - (q : ℂ)) =
        (w : ℂ) ^ ((q : ℂ) - (j : ℂ)) := by
      rw [div_eq_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl hwC)),
        ← Complex.cpow_add _ _ hwC,
        show (q : ℂ) - (j : ℂ) + (ρ - (q : ℂ)) = ρ - (j : ℂ) by ring]
    dsimp only [term, z]
    rw [mul_div_assoc, mul_div_assoc, hpow_div]
  have hz_lim : Tendsto (fun w : ℝ ↦ ((1 - w : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hc : ContinuousAt (fun w : ℝ ↦ ((1 - w : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub continuousAt_id)
    have h0 : ((1 - (0 : ℝ) : ℝ) : ℂ) = 1 := by simp
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hlow_lim : ∀ j ∈ Finset.range q, Tendsto (term j) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro j hj
    have hj_lt : j < q := Finset.mem_range.mp hj
    have hpow_nat : ∀ w : ℝ, 0 < w →
        (w : ℂ) ^ ((q : ℂ) - (j : ℂ)) = (w : ℂ) ^ (q - j) := fun w _ ↦ by
      rw [show (q : ℂ) - (j : ℂ) = ((q - j : ℕ) : ℂ) by
        rw [Nat.cast_sub hj_lt.le], Complex.cpow_natCast]
    have hw_lim : Tendsto (fun w : ℝ ↦ (w : ℂ) ^ ((q : ℂ) - (j : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun w : ℝ ↦ (w : ℂ) ^ (q - j)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℝ ↦ (w : ℂ) ^ (q - j)) 0 :=
          (Complex.continuous_ofReal.pow (q - j)).continuousAt
        have hzero : ((0 : ℝ) : ℂ) ^ (q - j) = 0 := by
          rw [Complex.ofReal_zero, zero_pow (by omega)]
        exact (hzero ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      exact h0.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ (hpow_nat w hw).symm)
    have hlim :=
      ((((tendsto_const_nhds (x := cR j)).sub
          (hz_lim.mul (tendsto_const_nhds (x := cL j)))).mul
          (hz_lim.pow j))).mul
        ((tendsto_const_nhds
            (x := (-1 : ℂ) ^ j * (∏ i ∈ Finset.range j, (ρ - (i : ℂ))))).mul hw_lim)
    simpa [term, mul_zero] using hlim
  have hq_lim : Tendsto (term q) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 - (q : ℂ)) * ((-1 : ℂ) ^ q * (∏ i ∈ Finset.range q, (ρ - (i : ℂ)))))) := by
    have hev_q : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ),
        term q w = (cR q - ((1 - w : ℝ) : ℂ) * cL q) * ((1 - w : ℝ) : ℂ) ^ q *
          ((-1 : ℂ) ^ q * (∏ i ∈ Finset.range q, (ρ - (i : ℂ)))) := by
      filter_upwards [self_mem_nhdsWithin] with w _
      dsimp only [term]
      rw [sub_self, Complex.cpow_zero, mul_one]
    have hlim :=
      (((tendsto_const_nhds (x := cR q)).sub
          (hz_lim.mul (tendsto_const_nhds (x := cL q)))).mul
        (hz_lim.pow q)).mul
        (tendsto_const_nhds (x := (-1 : ℂ) ^ q * (∏ i ∈ Finset.range q, (ρ - (i : ℂ)))))
    rw [one_pow, mul_one, one_mul, hc_sub_q] at hlim
    exact hlim.congr' (hev_q.mono fun _ h ↦ h.symm)
  have hN_lim : Tendsto (term N) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ))))) := by
    have hev_N : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ),
        term N w = ((1 - w : ℝ) : ℂ) ^ N *
          ((-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ)))) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      dsimp only [term]
      rw [hcR_N, hcL_N, mul_one, show (1 : ℂ) - ((1 - w : ℝ) : ℂ) = (w : ℂ) by push_cast; ring,
        show (q : ℂ) - (N : ℂ) = -1 by dsimp [N]; push_cast; ring,
        Complex.cpow_neg_one]
      calc (w : ℂ) * ((1 - w : ℝ) : ℂ) ^ N *
            ((-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ))) * (w : ℂ)⁻¹)
          = ((w : ℂ) * (w : ℂ)⁻¹) * ((1 - w : ℝ) : ℂ) ^ N *
              ((-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ)))) := by ring
        _ = ((1 - w : ℝ) : ℂ) ^ N *
              ((-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ)))) := by
              rw [mul_inv_cancel₀ hwC, one_mul]
    have hlim := (hz_lim.pow N).mul
      (tendsto_const_nhds (x := (-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ)))))
    rw [one_pow, one_mul] at hlim
    exact hlim.congr' (hev_N.mono fun _ h ↦ h.symm)
  have hsum_lim : Tendsto (fun w : ℝ ↦ ∑ j ∈ Finset.range (N + 1), term j w) (𝓝[>] (0 : ℝ))
      (𝓝 ((0 : ℂ) + (2 - (q : ℂ)) * ((-1 : ℂ) ^ q * (∏ i ∈ Finset.range q, (ρ - (i : ℂ)))) +
        (-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ))))) := by
    have hsplit : ∀ w : ℝ, ∑ j ∈ Finset.range (N + 1), term j w =
        (∑ j ∈ Finset.range q, term j w) + term q w + term N w := fun w ↦ by
      rw [show N + 1 = q + 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ]
    simpa only [hsplit, Finset.sum_const_zero] using
      ((tendsto_finsetSum (Finset.range q) hlow_lim).add hq_lim).add hN_lim
  have htarget : (0 : ℂ) + (2 - (q : ℂ)) * ((-1 : ℂ) ^ q * (∏ i ∈ Finset.range q, (ρ - (i : ℂ)))) +
        (-1 : ℂ) ^ N * (∏ i ∈ Finset.range N, (ρ - (i : ℂ))) =
      (-1 : ℂ) ^ q * (∏ k ∈ Finset.range q, (ρ - (k : ℂ))) * (2 - ρ) := by
    dsimp only [N]
    rw [pow_succ, Finset.prod_range_succ]
    ring
  rw [htarget] at hsum_lim
  exact hsum_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)

private lemma complex_arg_pos_of_im_pos_mr {w : ℂ} (hw : 0 < w.im) : 0 < w.arg := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  have hsin_pos : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]
    exact div_pos hw (norm_pos_iff.mpr hw_ne)
  by_contra hle
  rw [not_lt] at hle
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
    (by linarith [Complex.neg_pi_lt_arg w])
  rw [Real.sin_neg] at hsin_nn
  linarith

private lemma complex_arg_neg_of_im_neg_mr {w : ℂ} (hw : w.im < 0) : w.arg < 0 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
  have hsin_neg : Real.sin w.arg < 0 := by
    rw [Complex.sin_arg]
    exact div_neg_of_neg_of_pos hw (norm_pos_iff.mpr hw_ne)
  by_contra hnn
  rw [not_lt] at hnn
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hnn (Complex.arg_le_pi w)
  linarith

private lemma complex_log_neg_of_im_pos_mr {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  let z : ℂ := Complex.log w - Real.pi * Complex.I
  have hexp : Complex.exp z = -w := by
    dsimp only [z]
    rw [Complex.exp_sub, Complex.exp_log hw_ne, Complex.exp_pi_mul_I]
    ring
  have harg_pos : 0 < w.arg := complex_arg_pos_of_im_pos_mr hw
  have him_gt : -Real.pi < z.im := by
    simp only [z, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.neg_pi_lt_arg w]
  have him_le : z.im ≤ Real.pi := by
    simp only [z, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.arg_le_pi w, Real.pi_pos]
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma complex_log_neg_of_im_neg_mr {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
  let z : ℂ := Complex.log w + Real.pi * Complex.I
  have hexp : Complex.exp z = -w := by
    dsimp only [z]
    rw [Complex.exp_add, Complex.exp_log hw_ne, Complex.exp_pi_mul_I, mul_neg_one]
  have harg_neg : w.arg < 0 := complex_arg_neg_of_im_neg_mr hw
  have him_gt : -Real.pi < z.im := by
    simp only [z, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
  have him_le : z.im ≤ Real.pi := by
    simp only [z, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma tendsto_log_one_sub_upper_xi {ξ₀ : ℝ} (hξ₀ : 1 < ξ₀) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ Complex.log (1 - ((ξ₀ : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.log (ξ₀ - 1) : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
  have hw0 : 0 < ξ₀ - 1 := sub_pos.mpr hξ₀
  have hneg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Complex.log (1 - ((ξ₀ : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I)) =
        Complex.log (((ξ₀ - 1 : ℝ) : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I) -
          (Real.pi : ℂ) * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have him : 0 < (((ξ₀ - 1 : ℝ) : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I).im := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact div_pos hε hc
    have hid : 1 - ((ξ₀ : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I) =
        -(((ξ₀ - 1 : ℝ) : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hid, complex_log_neg_of_im_pos_mr him]
  have hslit : ((ξ₀ - 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hw0))
  have hcont_in : Tendsto
      (fun ε : ℝ ↦ ((ξ₀ - 1 : ℝ) : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((ξ₀ - 1 : ℝ) : ℂ)) := by
    have hct : ContinuousAt
        (fun ε : ℝ ↦ ((ξ₀ - 1 : ℝ) : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I) 0 :=
      continuousAt_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).continuousAt.mul
          continuousAt_const)
    have h0 : ((ξ₀ - 1 : ℝ) : ℂ) + (((0 : ℝ) / c : ℝ) : ℂ) * Complex.I = ((ξ₀ - 1 : ℝ) : ℂ) := by
      simp
    exact (h0 ▸ hct.tendsto).mono_left nhdsWithin_le_nhds
  have hlog_t : Tendsto (fun ε : ℝ ↦
      Complex.log (((ξ₀ - 1 : ℝ) : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I) -
        (Real.pi : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.log ((ξ₀ - 1 : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I)) :=
    (((Complex.hasDerivAt_log hslit).differentiableAt.continuousAt.tendsto).comp
      hcont_in).sub_const _
  rw [← Complex.ofReal_log hw0.le] at hlog_t
  exact hlog_t.congr' (hneg.mono fun _ h ↦ h.symm)

private lemma tendsto_log_one_sub_lower_xi {ξ₀ : ℝ} (hξ₀ : 1 < ξ₀) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ Complex.log (1 - ((ξ₀ : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.log (ξ₀ - 1) : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
  have hw0 : 0 < ξ₀ - 1 := sub_pos.mpr hξ₀
  have hneg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Complex.log (1 - ((ξ₀ : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I)) =
        Complex.log (((ξ₀ - 1 : ℝ) : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I) +
          (Real.pi : ℂ) * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have him : (((ξ₀ - 1 : ℝ) : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I).im < 0 := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_lt_zero]
      exact div_pos hε hc
    have hid : 1 - ((ξ₀ : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I) =
        -(((ξ₀ - 1 : ℝ) : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hid, complex_log_neg_of_im_neg_mr him]
  have hslit : ((ξ₀ - 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hw0))
  have hcont_in : Tendsto
      (fun ε : ℝ ↦ ((ξ₀ - 1 : ℝ) : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((ξ₀ - 1 : ℝ) : ℂ)) := by
    have hct : ContinuousAt
        (fun ε : ℝ ↦ ((ξ₀ - 1 : ℝ) : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I) 0 :=
      continuousAt_const.sub
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).continuousAt.mul
          continuousAt_const)
    have h0 : ((ξ₀ - 1 : ℝ) : ℂ) - (((0 : ℝ) / c : ℝ) : ℂ) * Complex.I = ((ξ₀ - 1 : ℝ) : ℂ) := by
      simp
    exact (h0 ▸ hct.tendsto).mono_left nhdsWithin_le_nhds
  have hlog_t : Tendsto (fun ε : ℝ ↦
      Complex.log (((ξ₀ - 1 : ℝ) : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I) +
        (Real.pi : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.log ((ξ₀ - 1 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)) :=
    (((Complex.hasDerivAt_log hslit).differentiableAt.continuousAt.tendsto).comp
      hcont_in).add_const _
  rw [← Complex.ofReal_log hw0.le] at hlog_t
  exact hlog_t.congr' (hneg.mono fun _ h ↦ h.symm)

private lemma xi_upper_tendsto (ξ₀ : ℝ) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (ξ₀ : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 (ξ₀ : ℂ)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (ξ₀ : ℂ) + ((ε / c : ℝ) : ℂ) * Complex.I) 0 :=
    continuousAt_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).continuousAt.mul
        continuousAt_const)
  have h0 : (ξ₀ : ℂ) + (((0 : ℝ) / c : ℝ) : ℂ) * Complex.I = (ξ₀ : ℂ) := by simp
  exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

private lemma xi_lower_tendsto (ξ₀ : ℝ) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (ξ₀ : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 (ξ₀ : ℂ)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (ξ₀ : ℂ) - ((ε / c : ℝ) : ℂ) * Complex.I) 0 :=
    continuousAt_const.sub
      ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).continuousAt.mul
        continuousAt_const)
  have h0 : (ξ₀ : ℂ) - (((0 : ℝ) / c : ℝ) : ℂ) * Complex.I = (ξ₀ : ℂ) := by simp
  exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

end FrobeniusIndicialAtOne

/-! ### 2. Reduced Local Model (`\label{lem:xi-one-exponents}`) -/

section ReducedLocalModel

/-- **Lemma (`\label{lem:xi-one-exponents}`, Reduced local model at the branch point):**
for `2 ≤ s` and `1 ≤ p`, setting $\xi = \zeta_c^{-2} u$:
1. The reduced hypergeometric form ${}_{q_p+1}F_{q_p}$ has `1 ≤ q_p`, parameter excess `2`,
   agrees with `gpCont s p` on `‖u‖ < ζ_c^2`, and satisfies the reduced Fuchsian ODE
   `Hypergeometric.hypergeometricDiffOp` on `cutSlitPlane 1`.
2. At $\xi = 1$, the exact Frobenius indicial polynomial of the reduced differential operator has
   root set `frobeniusExponentsAtOne (gpReducedOrder s p)`, which equals `[(0 : ℂ), 2]` when
   `q_p = 1` and `(List.range q_p).map Nat.cast ++ [2]` when `q_p ≥ 2`, with `0` simple and `1`
   occurring at most once.
3. Consequently, `gpCont s p (ζ_c^2 * ξ)` admits a local resonant expansion at `ξ = 1` with no
   `log(1 - ξ)` or `(1 - ξ) log(1 - ξ)` terms, and in any local decomposition
   `a ξ + (c₀ + c₁ * (1 - ξ) + b ξ * (1 - ξ)^2) * log(1 - ξ)` with analytic `a, b`, necessarily
   `c₀ = 0` and `c₁ = 0`. -/
theorem lem_xi_one_exponents {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    1 ≤ gpReducedOrder s p ∧
    (gpReducedAlphaList s p).length = gpReducedOrder s p + 1 ∧
    (gpReducedBetaList s p).sum - (gpReducedAlphaList s p).sum = 2 ∧
    (∀ u : ℂ, ‖u‖ < zetaC s ^ 2 →
      gpCont s p u =
        Hypergeometric.generalized (gpReducedAlphaVec s p) (gpReducedBetaVec s p)
          (u / ((zetaC s ^ 2 : ℝ) : ℂ))) ∧
    (∀ ξ ∈ cutSlitPlane 1,
      Hypergeometric.hypergeometricDiffOp
        (gpReducedAlphaVec s p ∘ Fin.cast (gpReducedBetaList_length_add_one_eq hs hp))
        (Fin.cons 1 (gpReducedBetaVec s p))
        (fun w : ℂ ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * w)) ξ = 0) ∧
    (∀ ρ : ℂ,
      Tendsto (fun w : ℝ ↦
        Hypergeometric.hypergeometricDiffOp
          (gpReducedAlphaVec s p ∘ Fin.cast (gpReducedBetaList_length_add_one_eq hs hp))
          (Fin.cons 1 (gpReducedBetaVec s p))
          (fun z : ℂ ↦ (1 - z) ^ ρ) ((1 - w : ℝ) : ℂ) /
            ((w : ℂ) ^ (ρ - (gpReducedOrder s p : ℂ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((-1 : ℂ) ^ gpReducedOrder s p *
          (∏ k ∈ Finset.range (gpReducedOrder s p), (ρ - (k : ℂ))) * (2 - ρ))) ∧
      ((-1 : ℂ) ^ gpReducedOrder s p *
          (∏ k ∈ Finset.range (gpReducedOrder s p), (ρ - (k : ℂ))) * (2 - ρ) = 0 ↔
        ρ ∈ frobeniusExponentsAtOne (gpReducedOrder s p))) ∧
    ((gpReducedOrder s p = 1 →
        frobeniusExponentsAtOne (gpReducedOrder s p) = [(0 : ℂ), (2 : ℂ)]) ∧
      (2 ≤ gpReducedOrder s p →
        frobeniusExponentsAtOne (gpReducedOrder s p) =
          (List.range (gpReducedOrder s p)).map (Nat.cast : ℕ → ℂ) ++ [(2 : ℂ)]) ∧
      (∃! i : Fin (frobeniusExponentsAtOne (gpReducedOrder s p)).length,
        (frobeniusExponentsAtOne (gpReducedOrder s p))[i] = 0) ∧
      (∀ i j : Fin (frobeniusExponentsAtOne (gpReducedOrder s p)).length,
        (frobeniusExponentsAtOne (gpReducedOrder s p))[i] = 1 →
        (frobeniusExponentsAtOne (gpReducedOrder s p))[j] = 1 → i = j)) ∧
    (∃ (δ : ℝ) (a₀ b₀ : ℂ → ℂ), 0 < δ ∧
      AnalyticOnNhd ℂ a₀ (Metric.ball (1 : ℂ) δ) ∧
      AnalyticOnNhd ℂ b₀ (Metric.ball (1 : ℂ) δ) ∧
      (∀ ξ ∈ Metric.ball (1 : ℂ) δ ∩ cutSlitPlane 1,
        gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * ξ) =
          a₀ ξ + b₀ ξ * (1 - ξ) ^ 2 * Complex.log (1 - ξ)) ∧
      b₀ 1 = (edgeLogCoeff s p : ℂ)) ∧
    (∀ (δ : ℝ) (a b : ℂ → ℂ) (c₀ c₁ : ℂ), 0 < δ →
      AnalyticOnNhd ℂ a (Metric.ball (1 : ℂ) δ) →
      AnalyticOnNhd ℂ b (Metric.ball (1 : ℂ) δ) →
      (∀ ξ ∈ Metric.ball (1 : ℂ) δ ∩ cutSlitPlane 1,
        gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * ξ) =
          a ξ + (c₀ + c₁ * (1 - ξ) + b ξ * (1 - ξ) ^ 2) * Complex.log (1 - ξ)) →
      c₀ = 0 ∧ c₁ = 0) := by
  have hdata := gp_reduced_hypergeom_data hs hp
  have hq_pos := one_le_gpReducedOrder hs hp
  have hlen_alpha : (gpReducedAlphaList s p).length = gpReducedOrder s p + 1 := by
    rw [gpReducedAlphaList_def, gpReducedOrder_def, gpReducedBetaList_def]
    exact hdata.2.2.1
  have hsum_diff : (gpReducedBetaList s p).sum - (gpReducedAlphaList s p).sum = 2 := by
    rw [gpReducedBetaList_def, gpReducedAlphaList_def]
    exact hdata.2.2.2.1
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hzc2C : ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzc2_pos.ne'
  refine ⟨hq_pos, hlen_alpha, hsum_diff,
    fun _ hu ↦ gpCont_eq_reduced_hypergeometric_generalized hs hp hu,
    fun _ hξ ↦ gpCont_reduced_hypergeometricDiffOp_eq_zero hs hp hξ,
    fun ρ ↦ ⟨tendsto_hypergeometricDiffOp_one_sub_cpow hs hp ρ, ?_⟩,
    ⟨fun h1 ↦ by rw [h1, frobeniusExponentsAtOne_one], fun _ ↦ rfl,
      frobeniusExponentsAtOne_zero_simple hq_pos,
      frobeniusExponentsAtOne_one_at_most_once (gpReducedOrder s p)⟩, ?_, ?_⟩
  · have hneg1 : (-1 : ℂ) ^ gpReducedOrder s p ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfr : frobeniusExponentsAtOne (gpReducedOrder s p) =
        (List.range (gpReducedOrder s p)).map (Nat.cast : ℕ → ℂ) ++ [(2 : ℂ)] := rfl
    rw [hfr]
    simp only [mul_eq_zero, hneg1, false_or, Finset.prod_eq_zero_iff, Finset.mem_range,
      sub_eq_zero, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr rfl
  · obtain ⟨r, A, B, hr, hA, hB, _, heq, hB_val, _⟩ := thm_resonant_expansion hs hp
    let δ := r / zetaC s ^ 2
    have hδ : 0 < δ := div_pos hr hzc2_pos
    let a₀ : ℂ → ℂ := fun ξ ↦ A (((zetaC s ^ 2 : ℝ) : ℂ) * ξ)
    let b₀ : ℂ → ℂ := fun ξ ↦ B (((zetaC s ^ 2 : ℝ) : ℂ) * ξ)
    have hmap : ∀ ξ ∈ Metric.ball (1 : ℂ) δ,
        ((zetaC s ^ 2 : ℝ) : ℂ) * ξ ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r := fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hξ ⊢
      have hsub : ((zetaC s ^ 2 : ℝ) : ℂ) * ξ - ((zetaC s ^ 2 : ℝ) : ℂ) =
          ((zetaC s ^ 2 : ℝ) : ℂ) * (ξ - 1) := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hzc2_pos.le]
      exact (mul_lt_mul_of_pos_left hξ hzc2_pos).trans_eq (mul_div_cancel₀ r hzc2_pos.ne')
    refine ⟨δ, a₀, b₀, hδ, fun ξ hξ ↦ (hA _ (hmap ξ hξ)).comp (analyticAt_const.mul analyticAt_id),
      fun ξ hξ ↦ (hB _ (hmap ξ hξ)).comp (analyticAt_const.mul analyticAt_id), ?_, ?_⟩
    · intro ξ ⟨hξ_ball, hξ_cut⟩
      have hslit : ((zetaC s ^ 2 : ℝ) : ℂ) * ξ ∈ gpSlitPlane s := by
        rw [gpSlitPlane_eq_setOf]
        intro x hx hmul
        rw [cutSlitPlane_def] at hξ_cut
        have hξ_eq : ξ = ((x / zetaC s ^ 2 : ℝ) : ℂ) := by
          calc ξ = (((zetaC s ^ 2 : ℝ) : ℂ) * ξ) / ((zetaC s ^ 2 : ℝ) : ℂ) :=
                (mul_div_cancel_left₀ ξ hzc2C).symm
            _ = ((x / zetaC s ^ 2 : ℝ) : ℂ) := by rw [hmul, Complex.ofReal_div]
        exact hξ_cut (x / zetaC s ^ 2) ((one_le_div hzc2_pos).mpr hx) hξ_eq
      have hres := heq _ ⟨hmap ξ hξ_ball, hslit⟩
      rw [mul_div_cancel_left₀ ξ hzc2C] at hres
      exact hres
    · dsimp only [b₀]
      rw [mul_one]
      exact hB_val
  · intro δ a b c₀ c₁ hδ ha hb heq_ab
    obtain ⟨r, A, B, hr, hA, hB, _, heq_res, _, _⟩ := thm_resonant_expansion hs hp
    let δ₀ : ℝ := min δ (r / zetaC s ^ 2)
    have hδ₀ : 0 < δ₀ := lt_min hδ (div_pos hr hzc2_pos)
    have heq_Ioo : ∀ ξ₀ ∈ Set.Ioo (1 : ℝ) (1 + δ₀),
        c₀ + c₁ * (1 - (ξ₀ : ℂ)) + b (ξ₀ : ℂ) * (1 - (ξ₀ : ℂ)) ^ 2 =
          B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ)) ^ 2 := by
      intro ξ₀ hξ₀
      let u₀ : ℝ := zetaC s ^ 2 * ξ₀
      have hu₀_mem : u₀ ∈ Set.Ioo (zetaC s ^ 2) (zetaC s ^ 2 + r) := by
        refine ⟨by dsimp [u₀]; nlinarith [hξ₀.1], ?_⟩
        have hξ_lt : ξ₀ < 1 + r / zetaC s ^ 2 :=
          lt_of_lt_of_le hξ₀.2 (by linarith [min_le_right δ (r / zetaC s ^ 2)])
        dsimp [u₀]
        calc zetaC s ^ 2 * ξ₀ < zetaC s ^ 2 * (1 + r / zetaC s ^ 2) :=
              mul_lt_mul_of_pos_left hξ_lt hzc2_pos
          _ = zetaC s ^ 2 + r := by rw [mul_add, mul_one, mul_div_cancel₀ r hzc2_pos.ne']
      have hdisc1 := gpDisc_eq_of_resonant_expansion hs hp hr hA hB heq_res hu₀_mem
      have hu₀_div : (u₀ : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ) = (ξ₀ : ℂ) := by
        dsimp [u₀]; rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ hzc2C]
      rw [hu₀_div] at hdisc1
      have hξ₀_ball : (ξ₀ : ℂ) ∈ Metric.ball (1 : ℂ) δ := by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hξ₀.1)]
        linarith [hξ₀.2, min_le_left δ (r / zetaC s ^ 2)]
      have hball_nhd : Metric.ball (1 : ℂ) δ ∈ 𝓝 (ξ₀ : ℂ) := Metric.isOpen_ball.mem_nhds hξ₀_ball
      have hev_up : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          gpCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I) =
            a ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) +
              (c₀ + c₁ * (1 - ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) +
                b ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) *
                  (1 - ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) ^ 2) *
                Complex.log (1 - ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) := by
        filter_upwards [(xi_upper_tendsto ξ₀ (zetaC s ^ 2)).eventually hball_nhd,
          self_mem_nhdsWithin] with ε hball (hε : 0 < ε)
        have hcut : (ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I ∈ cutSlitPlane 1 :=
          mem_cutSlitPlane_iff.mpr (Or.inl (by
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            exact (div_pos hε hzc2_pos).ne'))
        have hu_mul : ((u₀ : ℂ) + (ε : ℂ) * Complex.I) =
            ((zetaC s ^ 2 : ℝ) : ℂ) * ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) := by
          dsimp [u₀]
          rw [Complex.ofReal_mul, Complex.ofReal_div, mul_add]
          congr 1
          rw [← mul_assoc, mul_div_cancel₀ _ hzc2C]
        rw [hu_mul]
        exact heq_ab _ ⟨hball, hcut⟩
      have hev_lo : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          gpCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I) =
            a ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) +
              (c₀ + c₁ * (1 - ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) +
                b ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) *
                  (1 - ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) ^ 2) *
                Complex.log (1 - ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) := by
        filter_upwards [(xi_lower_tendsto ξ₀ (zetaC s ^ 2)).eventually hball_nhd,
          self_mem_nhdsWithin] with ε hball (hε : 0 < ε)
        have hcut : (ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I ∈ cutSlitPlane 1 :=
          mem_cutSlitPlane_iff.mpr (Or.inl (by
            simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_ne_zero]
            exact (div_pos hε hzc2_pos).ne'))
        have hu_mul : ((u₀ : ℂ) - (ε : ℂ) * Complex.I) =
            ((zetaC s ^ 2 : ℝ) : ℂ) * ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) := by
          dsimp [u₀]
          rw [Complex.ofReal_mul, Complex.ofReal_div, mul_sub]
          congr 1
          rw [← mul_assoc, mul_div_cancel₀ _ hzc2C]
        rw [hu_mul]
        exact heq_ab _ ⟨hball, hcut⟩
      have hlat := tendsto_lateral_cut_limits hs hp hu₀_mem.1
      have hup_t := hlat.2.2.1
      have hlo_t := hlat.2.2.2.1
      let P : ℂ := c₀ + c₁ * (1 - (ξ₀ : ℂ)) + b (ξ₀ : ℂ) * (1 - (ξ₀ : ℂ)) ^ 2
      let L0 : ℂ := (Real.log (ξ₀ - 1) : ℂ)
      let Vp : ℂ := a (ξ₀ : ℂ) + P * (L0 - (Real.pi : ℂ) * Complex.I)
      let Vm : ℂ := a (ξ₀ : ℂ) + P * (L0 + (Real.pi : ℂ) * Complex.I)
      have ha_c := (ha (ξ₀ : ℂ) hξ₀_ball).continuousAt
      have hb_c := (hb (ξ₀ : ℂ) hξ₀_ball).continuousAt
      have hup_rhs : Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 Vp) := by
        have hxi_u := xi_upper_tendsto ξ₀ (zetaC s ^ 2)
        have hP_u : Tendsto (fun ε : ℝ ↦
            c₀ + c₁ * (1 - ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) +
              b ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) *
                (1 - ((ξ₀ : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 P) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hxi_u))).add
            ((hb_c.tendsto.comp hxi_u).mul ((tendsto_const_nhds.sub hxi_u).pow 2))
        have hV := (ha_c.tendsto.comp hxi_u).add
          (hP_u.mul (tendsto_log_one_sub_upper_xi hξ₀.1 (zetaC s ^ 2) hzc2_pos))
        exact hV.congr' (hev_up.mono fun _ h ↦ h.symm)
      have hlo_rhs : Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 Vm) := by
        have hxi_l := xi_lower_tendsto ξ₀ (zetaC s ^ 2)
        have hP_l : Tendsto (fun ε : ℝ ↦
            c₀ + c₁ * (1 - ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) +
              b ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) *
                (1 - ((ξ₀ : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)) ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 P) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hxi_l))).add
            ((hb_c.tendsto.comp hxi_l).mul ((tendsto_const_nhds.sub hxi_l).pow 2))
        have hV := (ha_c.tendsto.comp hxi_l).add
          (hP_l.mul (tendsto_log_one_sub_lower_xi hξ₀.1 (zetaC s ^ 2) hzc2_pos))
        exact hV.congr' (hev_lo.mono fun _ h ↦ h.symm)
      have hdisc2 : gpDisc s p u₀ = -2 * (Real.pi : ℂ) * Complex.I * P := by
        rw [gpDisc_def, tendsto_nhds_unique hup_t hup_rhs, tendsto_nhds_unique hlo_t hlo_rhs]
        dsimp only [Vp, Vm]
        ring
      have hfac_ne : -2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul_eq : (-2 * (Real.pi : ℂ) * Complex.I) * P =
          (-2 * (Real.pi : ℂ) * Complex.I) * (B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) *
            (1 - (ξ₀ : ℂ)) ^ 2) := by
        have huC : (u₀ : ℂ) = ((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ) := by dsimp [u₀]; push_cast; rfl
        rw [← hdisc2, hdisc1, huC]
        ring
      exact mul_left_cancel₀ hfac_ne hmul_eq
    have hofReal : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.ofReal_one ▸ Complex.continuous_ofReal.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have h1_sub : Tendsto (fun ξ₀ : ℝ ↦ (1 - (ξ₀ : ℂ))) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℂ))).sub hofReal
    have hb_lim : Tendsto (fun ξ₀ : ℝ ↦ b (ξ₀ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (b 1)) :=
      (hb 1 (Metric.mem_ball_self hδ)).continuousAt.tendsto.comp hofReal
    have hB_lim : Tendsto (fun ξ₀ : ℝ ↦ B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)))
        (𝓝[>] (1 : ℝ)) (𝓝 (B ((zetaC s ^ 2 : ℝ) : ℂ))) := by
      have hm : Tendsto (fun ξ₀ : ℝ ↦ ((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 ((zetaC s ^ 2 : ℝ) : ℂ)) := by
        simpa only [mul_one] using tendsto_const_nhds.mul hofReal
      exact (hB _ (Metric.mem_ball_self hr)).continuousAt.tendsto.comp hm
    have hc₀ : c₀ = 0 := by
      have hlhs : Tendsto
          (fun ξ₀ : ℝ ↦ c₀ + c₁ * (1 - (ξ₀ : ℂ)) + b (ξ₀ : ℂ) * (1 - (ξ₀ : ℂ)) ^ 2)
          (𝓝[>] (1 : ℝ)) (𝓝 c₀) := by
        simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
          (tendsto_const_nhds.add (tendsto_const_nhds.mul h1_sub)).add (hb_lim.mul (h1_sub.pow 2))
      have hrhs : Tendsto
          (fun ξ₀ : ℝ ↦ B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ)) ^ 2)
          (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using hB_lim.mul (h1_sub.pow 2)
      have hlhs' : Tendsto
          (fun ξ₀ : ℝ ↦ B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ)) ^ 2)
          (𝓝[>] (1 : ℝ)) (𝓝 c₀) :=
        hlhs.congr' (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right 1 hδ₀)) heq_Ioo)
      exact tendsto_nhds_unique hlhs' hrhs
    have heq_Ioo1 : ∀ ξ₀ ∈ Set.Ioo (1 : ℝ) (1 + δ₀),
        c₁ + b (ξ₀ : ℂ) * (1 - (ξ₀ : ℂ)) =
          B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ)) := by
      intro ξ₀ hξ₀
      have h1 := heq_Ioo ξ₀ hξ₀
      rw [hc₀, zero_add] at h1
      have hne : 1 - (ξ₀ : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [hξ₀.1]
      have hfac : (1 - (ξ₀ : ℂ)) * (c₁ + b (ξ₀ : ℂ) * (1 - (ξ₀ : ℂ))) =
          (1 - (ξ₀ : ℂ)) * (B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ))) := by
        linear_combination h1
      exact mul_left_cancel₀ hne hfac
    have hc₁ : c₁ = 0 := by
      have hlhs : Tendsto (fun ξ₀ : ℝ ↦ c₁ + b (ξ₀ : ℂ) * (1 - (ξ₀ : ℂ)))
          (𝓝[>] (1 : ℝ)) (𝓝 c₁) := by
        simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hb_lim.mul h1_sub)
      have hrhs : Tendsto
          (fun ξ₀ : ℝ ↦ B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ)))
          (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using hB_lim.mul h1_sub
      have hlhs' : Tendsto
          (fun ξ₀ : ℝ ↦ B (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ₀ : ℂ)) * (1 - (ξ₀ : ℂ)))
          (𝓝[>] (1 : ℝ)) (𝓝 c₁) :=
        hlhs.congr' (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right 1 hδ₀)) heq_Ioo1)
      exact tendsto_nhds_unique hlhs' hrhs
    exact ⟨hc₀, hc₁⟩

end ReducedLocalModel

/-! ### 3. Regularity at the Geometric Threshold (`\label{prop:univ-regularity}`) -/

section GeometricThresholdRegularity

/-- **Proposition (`\label{prop:univ-regularity}`, Regularity at the geometric threshold):**
for `2 ≤ s` and `1 ≤ p`, we have `zetaC s ^ 2 < zetaUniv s ^ 2`, and for every `u > zetaC s ^ 2`
(and specifically at `u = zetaUniv s ^ 2`):
1. The upper and lower branches of `gpCont s p` extend holomorphically to a full neighborhood of
   `u` (`lem_interior_cut_ordinary`).
2. Lateral limits (both half-plane and vertical-ray) of `gpCont s p`, its first two derivatives,
   `gramWeightCont s p`, and `(1 / π) Im(gramWeightCont s p (u + i ε)) → rhoDiscontinuity s p u`
   all exist and are finite. -/
theorem prop_univ_regularity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    zetaC s ^ 2 < zetaUniv s ^ 2 ∧
    (∀ u : ℝ, zetaC s ^ 2 < u →
      Tendsto (gpCont s p) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ)) (𝓝 (gpUpperVal s p u)) ∧
      Tendsto (gpCont s p) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ)) (𝓝 (gpLowerVal s p u)) ∧
      (∃ v₁p v₂p v₁m v₂m : ℂ,
        Tendsto (deriv (gpCont s p)) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ)) (𝓝 v₁p) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ)) (𝓝 v₂p) ∧
        Tendsto (deriv (gpCont s p)) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ)) (𝓝 v₁m) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ)) (𝓝 v₂m)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ))
        (𝓝 (gramWeightUpperVal s p u)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ))
        (𝓝 (gramWeightLowerVal s p u)) ∧
      Tendsto (fun ε : ℝ ↦ (1 / Real.pi) * (gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (rhoDiscontinuity s p u)) ∧
      (rhoDiscontinuity s p u : ℂ) =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p u) ∧
    (Tendsto (gpCont s p) (𝓝[{z : ℂ | 0 < z.im}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gpUpperVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (gpCont s p) (𝓝[{z : ℂ | z.im < 0}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gpLowerVal s p (zetaUniv s ^ 2))) ∧
      (∃ v₁p v₂p v₁m v₂m : ℂ,
        Tendsto (deriv (gpCont s p)) (𝓝[{z : ℂ | 0 < z.im}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
          (𝓝 v₁p) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{z : ℂ | 0 < z.im}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
          (𝓝 v₂p) ∧
        Tendsto (deriv (gpCont s p)) (𝓝[{z : ℂ | z.im < 0}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
          (𝓝 v₁m) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{z : ℂ | z.im < 0}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
          (𝓝 v₂m)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | 0 < z.im}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gramWeightUpperVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | z.im < 0}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gramWeightLowerVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (fun ε : ℝ ↦ (1 / Real.pi) *
          (gramWeightCont s p (((zetaUniv s ^ 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (rhoDiscontinuity s p (zetaUniv s ^ 2))) ∧
      ((rhoDiscontinuity s p (zetaUniv s ^ 2) : ℂ) =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p (zetaUniv s ^ 2))) := by
  have hzc_lt : zetaC s < zetaUniv s := (prop_separation hs).2.2
  have hsq_lt : zetaC s ^ 2 < zetaUniv s ^ 2 :=
    pow_lt_pow_left₀ hzc_lt (zetaC_pos hs).le two_ne_zero
  have hgen : ∀ u : ℝ, zetaC s ^ 2 < u →
      Tendsto (gpCont s p) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ)) (𝓝 (gpUpperVal s p u)) ∧
      Tendsto (gpCont s p) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ)) (𝓝 (gpLowerVal s p u)) ∧
      (∃ v₁p v₂p v₁m v₂m : ℂ,
        Tendsto (deriv (gpCont s p)) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ)) (𝓝 v₁p) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ)) (𝓝 v₂p) ∧
        Tendsto (deriv (gpCont s p)) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ)) (𝓝 v₁m) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ)) (𝓝 v₂m)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ))
        (𝓝 (gramWeightUpperVal s p u)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | z.im < 0}] (u : ℂ))
        (𝓝 (gramWeightLowerVal s p u)) ∧
      Tendsto (fun ε : ℝ ↦ (1 / Real.pi) * (gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (rhoDiscontinuity s p u)) ∧
      (rhoDiscontinuity s p u : ℂ) =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p u := by
    intro u hu
    have hlat := tendsto_lateral_cut_limits hs hp hu
    have hrho_lim : Tendsto
        (fun ε : ℝ ↦ (1 / Real.pi) * (gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (rhoDiscontinuity s p u)) := by
      rw [rhoDiscontinuity_def]
      exact tendsto_const_nhds.mul
        ((Complex.continuous_im.tendsto _).comp hlat.2.2.2.2.2.2.2.1)
    exact ⟨hlat.1, hlat.2.1, hlat.2.2.2.2.1, hlat.2.2.2.2.2.1, hlat.2.2.2.2.2.2.1,
      hrho_lim, (ofReal_rhoDiscontinuity_eq hs hp hu).1⟩
  exact ⟨hsq_lt, hgen, hgen (zetaUniv s ^ 2) hsq_lt⟩

end GeometricThresholdRegularity

/-! ### 4. Headline Theorem B (`\label{thm:B}`) and Proposition C (`\label{prop:C}`) -/

section MainTheoremBAndPropC

/-- **Theorem B (`\label{thm:B}`, Analytic continuation of the scalar Gram data):**
for all `2 ≤ s` and `1 ≤ p`:
1. `gpCont s p` is the unique single-valued holomorphic extension of `gpPowerSeries s p` from
   `Metric.ball 0 (zetaC s ^ 2)` to `gpSlitPlane s`.
2. It agrees with the generalized hypergeometric functions `gpAlphaVec`/`gpBetaVec` and reduced
   `gpReducedAlphaVec`/`gpReducedBetaVec` on `‖u‖ < ζ_c^2`, and satisfies the reduced Fuchsian ODE
   on `cutSlitPlane 1`.
3. Near `u = ζ_c^2`, `gpCont s p` admits the resonant expansion
   `A u + B u * (1 - u / ζ_c^2)^2 * log(1 - u / ζ_c^2)` with `A, B` analytic near `ζ_c^2`,
   `B (ζ_c^2) = edgeLogCoeff s p < 0`, and explicit rational-over-`π` value.
4. `gramWeightCont s p` is recovered by the squared Euler operator `(1/p)(p + s u d/du)^2` on
   `gpSlitPlane s`, agrees with `gramWeight s p ζ` for `|ζ| < ζ_c`, exhibits the logarithmic
   divergence mechanism as `ζ ↑ ζ_c`, and has positive edge discontinuity density
   `rhoEdgeVal s p = -(2s^2/p) edgeLogCoeff s p > 0`.
5. `gpCont s p` admits the Cauchy–Stieltjes representation against `gpSignedMeasure s p` on
   `[0, ζ_c^{-2}]` with `O(|u|^{-p/s}(1 + log|u|))` growth at infinity.
6. In the positive range `p ≤ s`, `gpMeasure s p` is an absolutely continuous Borel probability
   measure on `[0, ζ_c^{-2}]` given by Stieltjes–Perron inversion, and `gpCont s p` is the
   Weyl `m`-function `⟪e₀, (I - u J_p)⁻¹ e₀⟫` of the self-adjoint Jacobi operator `gpJacobiOp`
   with `spectrum ℝ (gpJacobiOp ...) = [0, ζ_c^{-2}]`. -/
theorem thm_B {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (AnalyticOnNhd ℂ (gpCont s p) (gpSlitPlane s) ∧
      Set.EqOn (gpCont s p) (gpPowerSeries s p) (Metric.ball (0 : ℂ) (zetaC s ^ 2)) ∧
      ∀ G : ℂ → ℂ, AnalyticOnNhd ℂ G (gpSlitPlane s) →
        Set.EqOn G (gpPowerSeries s p) (Metric.ball (0 : ℂ) (zetaC s ^ 2)) →
        Set.EqOn G (gpCont s p) (gpSlitPlane s)) ∧
    ((∀ u : ℂ, ‖u‖ < zetaC s ^ 2 →
        gpCont s p u = Hypergeometric.generalized (gpAlphaVec s p) (gpBetaVec s p)
          (u / ((zetaC s ^ 2 : ℝ) : ℂ)) ∧
        gpCont s p u = Hypergeometric.generalized (gpReducedAlphaVec s p) (gpReducedBetaVec s p)
          (u / ((zetaC s ^ 2 : ℝ) : ℂ))) ∧
      (∀ ξ ∈ cutSlitPlane 1,
        Hypergeometric.hypergeometricDiffOp
          (gpReducedAlphaVec s p ∘ Fin.cast (gpReducedBetaList_length_add_one_eq hs hp))
          (Fin.cons 1 (gpReducedBetaVec s p))
          (fun w : ℂ ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * w)) ξ = 0)) ∧
    (∃ (r : ℝ) (A B : ℂ → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ A (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      AnalyticOnNhd ℂ B (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∩ gpSlitPlane s,
        gpCont s p u =
          A u + B u * (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
            Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) ∧
      B ((zetaC s ^ 2 : ℝ) : ℂ) = (edgeLogCoeff s p : ℂ) ∧
      edgeLogCoeff s p < 0) ∧
    (AnalyticOnNhd ℂ (gramWeightCont s p) (gpSlitPlane s) ∧
      (∀ u : ℂ, gramWeightCont s p u = (1 / (p : ℂ)) * ((eulerOp s p)^[2] (gpCont s p) u)) ∧
      (∀ ζ : ℝ, |ζ| < zetaC s → gramWeightCont s p ((ζ : ℂ) ^ 2) = (gramWeight s p ζ : ℂ)) ∧
      (∃ A_tilde_p : ℝ,
        Tendsto (fun ζ : ℝ ↦
          gramWeight s p ζ -
            (A_tilde_p + (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p *
              Real.log (1 - ζ ^ 2 / zetaC s ^ 2)))
          (𝓝[<] zetaC s) (𝓝 0)) ∧
      Tendsto (fun ζ : ℝ ↦ gramWeight s p ζ) (𝓝[<] zetaC s) atTop ∧
      Tendsto (rhoDiscontinuity s p) (𝓝[>] (zetaC s ^ 2)) (𝓝 (rhoEdgeVal s p)) ∧
      0 < rhoEdgeVal s p) ∧
    ((∀ u ∈ gpSlitPlane s,
        gpCont s p u =
          (∫ t in Set.Icc 0 (zetaC s ^ 2)⁻¹, (1 - u * (t : ℂ))⁻¹
              ∂(gpSignedMeasure s p).toJordanDecomposition.posPart) -
            (∫ t in Set.Icc 0 (zetaC s ^ 2)⁻¹, (1 - u * (t : ℂ))⁻¹
              ∂(gpSignedMeasure s p).toJordanDecomposition.negPart)) ∧
      gpCont s p =O[Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s)]
        (fun u : ℂ ↦ ‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖))) ∧
    (∀ hps : p ≤ s,
      IsProbabilityMeasure (gpMeasure s p) ∧
      gpMeasure s p ≪ volume ∧
      (∀ t ∈ Set.Ioo 0 (zetaC s ^ 2)⁻¹,
        gpSpectralDensity s p t = (1 / (Real.pi * t)) * (gpUpperVal s p t⁻¹).im) ∧
      spectrum ℝ (gpJacobiOp s p hs hp hps) = Set.Icc 0 (zetaC s ^ 2)⁻¹ ∧
      (∀ u ∈ gpSlitPlane s,
        gpCont s p u =
          ⟪l2Basis 0,
            Ring.inverse ((1 : L2Nat →L[ℂ] L2Nat) - u • gpJacobiOp s p hs hp hps)
              (l2Basis 0)⟫_ℂ)) := by
  obtain ⟨r, A, B, hr, hA, hB, _, heq, hB_val, hB_neg⟩ := thm_resonant_expansion hs hp
  obtain ⟨⟨A_tilde_p, hdiv⟩, htop, _⟩ := cor_divergence_mechanism hs hp
  obtain ⟨hedge_lim, _, hedge_pos⟩ := thm_edge_density hs hp
  have hst := prop_stieltjes hs hp
  refine ⟨gp_analytic_continuation_unique hs hp,
    ⟨fun u hu ↦ ⟨gpCont_eq_hypergeometric_generalized hs hp hu,
      gpCont_eq_reduced_hypergeometric_generalized hs hp hu⟩,
      fun ξ hξ ↦ gpCont_reduced_hypergeometricDiffOp_eq_zero hs hp hξ⟩,
    ⟨r, A, B, hr, hA, hB, heq, hB_val, hB_neg⟩,
    ⟨analyticOnNhd_gramWeightCont hs hp, gramWeightCont_def s p,
      fun ζ hζ ↦ gramWeightCont_eq_gramWeight hs hp hζ,
      ⟨A_tilde_p, hdiv⟩, htop, hedge_lim, hedge_pos⟩,
    ⟨hst.1, gpCont_isBigO_infty hs hp⟩, fun hps ↦ ?_⟩
  have hsp := thm_spectral_density hs hp hps
  refine ⟨hsp.1, hsp.2.2.2.1, fun t ht ↦ (hsp.2.2.2.2.2 t ht).1,
    spectrum_real_gpJacobiOp_eq_Icc hs hp hps, fun u hu ↦ gpCont_eq_weyl_resolvent hs hp hps hu⟩

/-- **Proposition C (`\label{prop:C}`, Separation of thresholds):**
for every `2 ≤ s`:
1. Strict threshold separation `zetaC s < zetaUniv s` with exact ratio
   `zetaC s / zetaUniv s = ((s - 1) / s) ^ s < 1`.
2. Univalence and boundary smoothness at criticality: for any `r, a > 0` with `a / r = zetaC s`,
   `conformalMap (r : ℂ) (a : ℂ) s` is injective on `{w : ℂ | 1 < ‖w‖}` and extends injectively
   to `{w : ℂ | 1 ≤ ‖w‖}` with `deriv (conformalMap (r : ℂ) (a : ℂ) s) w ≠ 0` everywhere on
   `{w : ℂ | 1 ≤ ‖w‖}` (and the full threshold dichotomy `prop_univ_threshold` holds).
3. Coexistence with Theorem A: for every symmetry sector `1 ≤ q` and weight `β > 0`, the rank-one
   logarithmic instability `thm_A hs hq hβ` occurs at `ζ ↑ zetaC s < zetaUniv s`.
4. Regularity at `zetaUniv s`: for every `p ≥ 1`, `zetaC s ^ 2 < zetaUniv s ^ 2` and all lateral
   boundary limits of `gpCont s p` (and first two derivatives), `gramWeightCont s p`, and
   `rhoDiscontinuity s p` exist and are finite at `u = zetaUniv s ^ 2`. -/
theorem prop_C {s : ℕ} (hs : 2 ≤ s) :
    (zetaC s < zetaUniv s ∧
      zetaC s / zetaUniv s = (((s : ℝ) - 1) / (s : ℝ)) ^ s ∧
      zetaC s / zetaUniv s < 1) ∧
    (∀ {r a : ℝ}, 0 < r → 0 < a → a / r = zetaC s →
      Set.InjOn (conformalMap (r : ℂ) (a : ℂ) s) {w : ℂ | 1 < ‖w‖} ∧
      Set.InjOn (conformalMap (r : ℂ) (a : ℂ) s) {w : ℂ | 1 ≤ ‖w‖} ∧
      ∀ w : ℂ, 1 ≤ ‖w‖ → deriv (conformalMap (r : ℂ) (a : ℂ) s) w ≠ 0) ∧
    (∀ {q : ℕ}, 1 ≤ q → ∀ {β : ℝ}, 0 < β →
      Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ 0 - spikeNormSq s q β * logSpike s ζ)
        (𝓝[<] zetaC s)
        (𝓝 ((⟪weightedSpikeVec s q β,
          remLimitOp s q β (weightedSpikeVec s q β)⟫_ℂ).re / spikeNormSq s q β)) ∧
      (∀ n : ℕ, 0 ≤ softLimitEigVal s q β n ∧
        Tendsto (fun ζ : ℝ ↦ gramEigVal s q β ζ (n + 1))
          (𝓝[<] zetaC s) (𝓝 (softLimitEigVal s q β n))) ∧
      (∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s → ∀ n : ℕ,
        gramEigVal s q β ζ n = hessianEigVal s q β ζ n)) ∧
    (∀ {p : ℕ}, 1 ≤ p →
      zetaC s ^ 2 < zetaUniv s ^ 2 ∧
      Tendsto (gpCont s p) (𝓝[{z : ℂ | 0 < z.im}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gpUpperVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (gpCont s p) (𝓝[{z : ℂ | z.im < 0}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gpLowerVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | 0 < z.im}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gramWeightUpperVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (gramWeightCont s p) (𝓝[{z : ℂ | z.im < 0}] ((zetaUniv s ^ 2 : ℝ) : ℂ))
        (𝓝 (gramWeightLowerVal s p (zetaUniv s ^ 2))) ∧
      Tendsto (fun ε : ℝ ↦ (1 / Real.pi) *
          (gramWeightCont s p (((zetaUniv s ^ 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (rhoDiscontinuity s p (zetaUniv s ^ 2)))) := by
  have hsep := prop_separation hs
  refine ⟨⟨hsep.2.2, hsep.1, hsep.2.1⟩, ?_, ?_, ?_⟩
  · intro r a hr ha heq
    exact (prop_univ_threshold hs hr ha).1 (heq ▸ hsep.2.2)
  · intro q hq β hβ
    have hA := thm_A hs hq hβ
    exact ⟨hA.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩
  · intro p hp
    have hreg := prop_univ_regularity hs hp
    exact ⟨hreg.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1,
      hreg.2.2.2.2.2.2.2.1⟩

/-- **Joint non-vacuity witness (`s = 2, q = 1, p = 1, β = 1, r = 4, a = 1`):**
verifies that all standing hypotheses of Theorems A and B, Proposition C, and `prop_univ_regularity`
hold simultaneously on a non-degenerate model (`ζ_c = 1/4 < 1 = ζ_univ`, `B(1/16) = -1/(2π) < 0`,
`ρ₁(1/16) = 4/π > 0`, univalent smooth conformal map `4w + w⁻¹` at `ζ = ζ_c`). -/
theorem prop_C_joint_witness_s2 :
    zetaC 2 = 1 / 4 ∧
    zetaUniv 2 = 1 ∧
    zetaC 2 < zetaUniv 2 ∧
    edgeLogCoeff 2 1 = -(1 / (2 * Real.pi)) ∧
    rhoEdgeVal 2 1 = 4 / Real.pi ∧
    Set.InjOn (conformalMap (4 : ℂ) (1 : ℂ) 2) {w : ℂ | 1 ≤ ‖w‖} ∧
    (∀ w : ℂ, 1 ≤ ‖w‖ → deriv (conformalMap (4 : ℂ) (1 : ℂ) 2) w ≠ 0) := by
  have hzc : zetaC 2 = 1 / 4 := by rw [zetaC_def]; norm_num
  have hzu : zetaUniv 2 = 1 := by rw [zetaUniv_def]; norm_num
  have hB : edgeLogCoeff 2 1 = -(1 / (2 * Real.pi)) := by
    rw [edgeLogCoeff_def]; norm_num; ring
  have hrho : rhoEdgeVal 2 1 = 4 / Real.pi := by
    rw [rhoEdgeVal_def, hB]; ring
  have hC := prop_C (s := 2) le_rfl
  have huniv := hC.2.1 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1) (by norm_num [hzc])
  exact ⟨hzc, hzu, hC.1.1, hB, hrho, huniv.2.1, huniv.2.2⟩

end MainTheoremBAndPropC

end Papers.arxiv_2603_23424
