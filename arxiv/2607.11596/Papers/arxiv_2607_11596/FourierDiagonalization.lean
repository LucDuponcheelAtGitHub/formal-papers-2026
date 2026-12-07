module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11596.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Brillouin Grid, QFT Diagonalization, and Fourier Symbol Taylor Expansion

Spectral analysis of periodic shift-stencil operators $A_h = \sum_{t \in T} c_t S_t$ on
$G_N = \mathbb{Z}_N^d$ and local Taylor expansion of their Fourier symbol $\widehat{H}(\theta)$
around $\theta = 0$, following Section 2 (`prop:shift-lcu`(ii)–(iii)) and Section 4
(`sec:spectral_analysis`, `def:brillouin`, `thm:diagonalization`, `thm:symbol-expansion`) of
Mahmud and Herrman (`arXiv:2607.11596v1`).

## Main declarations

- `Papers.arxiv_2607_11596.brillouinFreq`, `Papers.arxiv_2607_11596.fourierBasisVec`,
  `Papers.arxiv_2607_11596.inner_fourierBasisVec`,
  `Papers.arxiv_2607_11596.fourierOrthonormalBasis`,
  `Papers.arxiv_2607_11596.fourierCoeff`,
  `Papers.arxiv_2607_11596.sum_norm_sq_fourierCoeff`,
  `Papers.arxiv_2607_11596.sum_fourierCoeff_smul_fourierBasisVec`: discrete Brillouin grid
  $\Theta_N = \{2\pi k / N : k \in \mathbb{Z}_N^d\}$, orthonormal Fourier basis states
  $\ket{\chi_{\theta_k}}$, Parseval identity, and Fourier reconstruction (`def:brillouin`).
- `Papers.arxiv_2607_11596.shiftLM_fourierBasisVec`,
  `Papers.arxiv_2607_11596.shiftCLM_fourierBasisVec`,
  `Papers.arxiv_2607_11596.stencilLM_fourierBasisVec`,
  `Papers.arxiv_2607_11596.stencilCLM_fourierBasisVec`,
  `Papers.arxiv_2607_11596.stencilOp_diagonal_repr`,
  `Papers.arxiv_2607_11596.stencilCLM_spectral_decomp`: simultaneous diagonalization of
  periodic lattice shifts $S_t$ and shift-stencil operators $A_h$ in the discrete Fourier basis
  (`thm:diagonalization`, `prop:shift-lcu`(ii)).
- `Papers.arxiv_2607_11596.stencilLM_eq_iff_foldedCoeff_eq`: one-to-one correspondence between
  modulo-$N$ reduced stencil coefficient functions $\bar{c} : \mathbb{Z}_N^d \to \mathbb{C}$ and
  shift-stencil operators $A_h$ (`prop:shift-lcu`(iii)).
- `Papers.arxiv_2607_11596.norm_exp_neg_I_sub_taylor_le`,
  `Papers.arxiv_2607_11596.sum_piAntidiag_monomial_eq_dot_pow`,
  `Papers.arxiv_2607_11596.fourierSymbolRemainder`,
  `Papers.arxiv_2607_11596.fourierSymbol_taylor_expansion`,
  `Papers.arxiv_2607_11596.norm_fourierSymbolRemainder_le`,
  `Papers.arxiv_2607_11596.fourierSymbol_momentOrder_expansion`: multivariate Taylor expansion of
  $\widehat{H}(\theta)$ in terms of discrete moments $\mu_\alpha$, remainder bound
  $|R_{r+1}(\theta)| \le \frac{\|\theta\|_2^{r+1}}{(r+1)!} \sum_{t \in T} |c_t| \|t\|_2^{r+1}$,
  and leading-order expansion $(-i)^m P_m(\theta)$ for moment order $m$ (`thm:symbol-expansion`).

## Source correspondence

- Section 2 (`sec:background`), Proposition `prop:shift-lcu`(ii)–(iii).
- Section 4 (`sec:spectral_analysis`), Definition `def:brillouin`, Theorem `thm:diagonalization`
  (`eq:shift-eigen`, `eq:diag`), Theorem `thm:symbol-expansion` (`eq:symbol-expansion`,
  `eq:symbol-remainder`, `eq:symbol-leading`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11596

open Finset

section BrillouinGridAndBasis

/-- Discrete Brillouin grid frequency $\theta_k = \frac{2\pi}{N} k \in \mathbb{R}^d$ associated
with grid index $k \in G_N = \mathbb{Z}_N^d$ via canonical representatives
$(k_i).\mathrm{val} \in \{0, \dots, N-1\}$ (`def:brillouin`). -/
noncomputable def brillouinFreq {d : ℕ} (N : ℕ) (k : Fin d → ZMod N) (i : Fin d) : ℝ :=
  2 * Real.pi * ((k i).val : ℝ) / (N : ℝ)

/-- Definitional formula $\theta_{k, i} = 2\pi (k_i).\mathrm{val} / N$ for `brillouinFreq`. -/
theorem brillouinFreq_def {d : ℕ} (N : ℕ) (k : Fin d → ZMod N) (i : Fin d) :
    brillouinFreq N k i = 2 * Real.pi * ((k i).val : ℝ) / (N : ℝ) := by
  rfl

/-- Discrete Fourier basis state $\ket{\chi_{\theta_k}} := N^{-d/2} \sum_{j \in G_N}
e^{i j \cdot \theta_k} \ket{j} \in \ell^2(G_N)$ (`def:brillouin`). -/
noncomputable def fourierBasisVec (d N : ℕ) (k : Fin d → ZMod N) : SystemSpace d N :=
  WithLp.toLp 2 fun j : Fin d → ZMod N ↦
    (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ))

/-- Coordinate evaluation of `fourierBasisVec` at grid site $j \in G_N$. -/
theorem fourierBasisVec_apply (d N : ℕ) (k j : Fin d → ZMod N) :
    (fourierBasisVec d N k).ofLp j =
      (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ)) := by
  rfl

private lemma root_of_unity_sum_zmod (N : ℕ) [NeZero N] (a b : ZMod N) :
    (∑ x : ZMod N,
      Complex.exp (Complex.I * ((x.val : ℂ) *
        ((2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)))) =
      if a = b then (N : ℂ) else 0 := by
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) /
    (N : ℂ))
  have hterm : ∀ x : ZMod N,
      Complex.exp (Complex.I * ((x.val : ℂ) *
        ((2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) = ω ^ x.val := by
    intro x
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hsum_range : (∑ x : ZMod N, ω ^ x.val) = ∑ m ∈ Finset.range N, ω ^ m := by
    refine Finset.sum_nbij' (fun x : ZMod N ↦ x.val) (fun m : ℕ ↦ (m : ZMod N))
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ ZMod.natCast_zmod_val x)
      (fun m hm ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hm))
      (fun _ _ ↦ rfl)
  rw [hsum_range]
  by_cases hab : a = b
  · subst hab
    have hω1 : ω = 1 := by simp [ω]
    simp [hω1]
  · simp only [hab, ↓reduceIte]
    have hωN : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I *
          (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
          (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0C]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hω_ne : ω ≠ 1 := by
      rw [ne_eq, Complex.exp_eq_one_iff]
      rintro ⟨m, heq⟩
      have ha_lt : a.val < N := ZMod.val_lt a
      have hb_lt : b.val < N := ZMod.val_lt b
      have hval_ne : a.val ≠ b.val := fun h ↦ hab (ZMod.val_injective N h)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul := congrArg (· * (N : ℂ)) heq
      have hlhs : 2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) / (N : ℂ) *
          (N : ℂ) = (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0C]
      rw [hlhs] at hmul
      have hrhs : (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) =
          ((m * (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hrhs] at hmul
      have hintC : (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) :=
        mul_right_cancel₀ hpi_ne hmul
      have hint : (b.val : ℤ) - (a.val : ℤ) = m * (N : ℤ) := Int.cast_injective hintC
      have hbounds : -(N : ℤ) < (b.val : ℤ) - (a.val : ℤ) ∧
          (b.val : ℤ) - (a.val : ℤ) < (N : ℤ) := by omega
      have hmul_bounds : -(N : ℤ) < m * (N : ℤ) ∧ m * (N : ℤ) < (N : ℤ) := hint ▸ hbounds
      have hm0 : m = 0 := by nlinarith
      subst hm0
      omega
    have hgeom := geom_sum_mul ω N
    rw [hωN, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hω_ne)

/-- Orthonormality of the discrete Fourier basis states:
$\langle \chi_{\theta_k}, \chi_{\theta_{k'}} \rangle = \delta_{k, k'}$ (`def:brillouin`). -/
theorem inner_fourierBasisVec {d N : ℕ} [NeZero N] (k k' : Fin d → ZMod N) :
    inner ℂ (fourierBasisVec d N k) (fourierBasisVec d N k') = if k = k' then 1 else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin d → ZMod N,
      inner ℂ ((fourierBasisVec d N k).ofLp j) ((fourierBasisVec d N k').ofLp j) =
        ((((N : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 : ℝ) : ℂ) *
          ∏ i : Fin d, Complex.exp (Complex.I * (((j i).val : ℂ) *
            ((2 * Real.pi * (((k' i).val : ℝ) - ((k i).val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) := by
    intro j
    rw [RCLike.inner_apply, fourierBasisVec_apply, fourierBasisVec_apply]
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul (starRingEnd ℂ), Complex.conj_I, map_sum]
    have hconj_sum :
        (∑ i : Fin d, (starRingEnd ℂ) (((j i).val : ℂ) * (brillouinFreq N k i : ℂ))) =
          ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal]
    rw [hconj_sum]
    have hexp_combine :
        Complex.exp (-Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ)) *
          Complex.exp (Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k' i : ℂ)) =
          ∏ i : Fin d, Complex.exp (Complex.I * (((j i).val : ℂ) *
            ((2 * Real.pi * (((k' i).val : ℝ) - ((k i).val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_sum]
      congr 1
      rw [neg_mul, ← sub_eq_neg_add, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [brillouinFreq_def]
      push_cast
      ring
    calc
      (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k' i : ℂ)) *
          ((((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ)))
        = ((((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ)) *
              Complex.exp (Complex.I * ∑ i : Fin d, ((j i).val : ℂ) *
                (brillouinFreq N k' i : ℂ))) := by ring
      _ = ((((N : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 : ℝ) : ℂ) *
            ∏ i : Fin d, Complex.exp (Complex.I * (((j i).val : ℂ) *
              ((2 * Real.pi * (((k' i).val : ℝ) - ((k i).val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) := by
          rw [hexp_combine, ← sq]
          push_cast
          rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hprod_sum :
      (∑ j : Fin d → ZMod N, ∏ i : Fin d,
        Complex.exp (Complex.I * (((j i).val : ℂ) *
          ((2 * Real.pi * (((k' i).val : ℝ) - ((k i).val : ℝ)) / (N : ℝ) : ℝ) : ℂ)))) =
      ∏ i : Fin d, ∑ x : ZMod N,
        Complex.exp (Complex.I * ((x.val : ℂ) *
          ((2 * Real.pi * (((k' i).val : ℝ) - ((k i).val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) :=
    (Fintype.prod_sum (fun i (x : ZMod N) ↦
      Complex.exp (Complex.I * ((x.val : ℂ) *
        ((2 * Real.pi * (((k' i).val : ℝ) - ((k i).val : ℝ)) / (N : ℝ) : ℝ) : ℂ))))).symm
  rw [hprod_sum]
  simp_rw [root_of_unity_sum_zmod]
  by_cases hkk : k = k'
  · subst hkk
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnorm_fac : ((N : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 * (N : ℝ) ^ d = 1 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_add hN_pos]
      have hexp : -(d : ℝ) / 2 * (2 : ℕ) + (d : ℝ) = 0 := by
        push_cast
        ring
      rw [hexp, Real.rpow_zero]
    exact_mod_cast hnorm_fac
  · simp only [hkk, ↓reduceIte]
    have hex : ∃ i : Fin d, k i ≠ k' i := Function.ne_iff.mp hkk
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin d, if k i = k' i then (N : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
    rw [hprod0, mul_zero]

/-- Each discrete Fourier basis state $\ket{\chi_{\theta_k}}$ has unit $\ell^2(G_N)$ norm. -/
theorem norm_fourierBasisVec {d N : ℕ} [NeZero N] (k : Fin d → ZMod N) :
    ‖fourierBasisVec d N k‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fourierBasisVec]
  simp

/-- The family $\{\ket{\chi_{\theta_k}}\}_{k \in \mathbb{Z}_N^d}$ is orthonormal in
$\ell^2(G_N)$ (`def:brillouin`). -/
theorem orthonormal_fourierBasisVec (d N : ℕ) [NeZero N] :
    Orthonormal ℂ (fourierBasisVec d N) := by
  rw [orthonormal_iff_ite]
  exact fun k k' ↦ inner_fourierBasisVec k k'

/-- Orthonormal basis $\{\ket{\chi_{\theta_k}}\}_{k \in \mathbb{Z}_N^d}$ of $\ell^2(G_N)$
indexed by the discrete Brillouin grid (`def:brillouin`). -/
noncomputable def fourierOrthonormalBasis (d N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin d → ZMod N) ℂ (SystemSpace d N) := by
  have hcard : Fintype.card (Fin d → ZMod N) = Module.finrank ℂ (SystemSpace d N) := by
    change Fintype.card (Fin d → ZMod N) =
      Module.finrank ℂ (PiLp 2 (fun _ : (Fin d → ZMod N) ↦ ℂ))
    rw [(WithLp.linearEquiv 2 ℂ ((Fin d → ZMod N) → ℂ)).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  exact (basisOfLinearIndependentOfCardEqFinrank' (K := ℂ) (fourierBasisVec d N)
    (orthonormal_fourierBasisVec d N).linearIndependent hcard).toOrthonormalBasis
    (by
      simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
      exact orthonormal_fourierBasisVec d N)

/-- Evaluation of `fourierOrthonormalBasis` at index $k \in \mathbb{Z}_N^d$. -/
@[simp, grind =]
theorem fourierOrthonormalBasis_apply (d N : ℕ) [NeZero N] (k : Fin d → ZMod N) :
    fourierOrthonormalBasis d N k = fourierBasisVec d N k := by
  rw [fourierOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Discrete Fourier coefficient $\widehat{v}(k) := \langle \chi_{\theta_k}, v \rangle$ of
$v \in \ell^2(G_N)$. -/
noncomputable def fourierCoeff (d N : ℕ) [NeZero N] (v : SystemSpace d N)
    (k : Fin d → ZMod N) : ℂ :=
  inner ℂ (fourierBasisVec d N k) v

/-- Definitional inner-product formula for `fourierCoeff`. -/
theorem fourierCoeff_def (d N : ℕ) [NeZero N] (v : SystemSpace d N) (k : Fin d → ZMod N) :
    fourierCoeff d N v k = inner ℂ (fourierBasisVec d N k) v := by
  rfl

/-- Compatibility between `fourierCoeff` and `(fourierOrthonormalBasis d N).repr`. -/
theorem fourierCoeff_eq_repr (d N : ℕ) [NeZero N] (v : SystemSpace d N) (k : Fin d → ZMod N) :
    fourierCoeff d N v k = (fourierOrthonormalBasis d N).repr v k := by
  rw [fourierCoeff_def, (fourierOrthonormalBasis d N).repr_apply_apply,
    fourierOrthonormalBasis_apply]

/-- Parseval identity for the discrete Fourier basis on $\ell^2(G_N)$:
$\sum_{k \in \mathbb{Z}_N^d} |\langle \chi_{\theta_k}, v \rangle|^2 = \|v\|^2$. -/
theorem sum_norm_sq_fourierCoeff (d N : ℕ) [NeZero N] (v : SystemSpace d N) :
    ∑ k : Fin d → ZMod N, ‖fourierCoeff d N v k‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [fourierCoeff_def, fourierOrthonormalBasis_apply] using
    (fourierOrthonormalBasis d N).sum_sq_norm_inner_right v

/-- Fourier reconstruction of $v \in \ell^2(G_N)$ in the discrete Fourier basis:
$\sum_{k \in \mathbb{Z}_N^d} \langle \chi_{\theta_k}, v \rangle \ket{\chi_{\theta_k}} = v$. -/
theorem sum_fourierCoeff_smul_fourierBasisVec (d N : ℕ) [NeZero N] (v : SystemSpace d N) :
    ∑ k : Fin d → ZMod N, fourierCoeff d N v k • fourierBasisVec d N k = v := by
  simpa only [fourierCoeff_def, fourierOrthonormalBasis_apply] using
    (fourierOrthonormalBasis d N).sum_repr' v

end BrillouinGridAndBasis

section FourierDiagonalization

private lemma zmod_sub_int_mul_brillouinFreq (N : ℕ) [NeZero N] (a b : ZMod N) (t : ℤ) :
    ∃ q : ℤ, ((a - (t : ZMod N)).val : ℝ) * (2 * Real.pi * (b.val : ℝ) / (N : ℝ)) =
      (((a.val : ℝ) - (t : ℝ)) * (2 * Real.pi * (b.val : ℝ) / (N : ℝ))) +
        (q : ℝ) * (2 * Real.pi) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsub_cast : a - (t : ZMod N) = (((a.val : ℤ) - t : ℤ) : ZMod N) := by simp
  have hval : ((a - (t : ZMod N)).val : ℤ) = ((a.val : ℤ) - t) % (N : ℤ) := by
    rw [hsub_cast]
    exact ZMod.val_intCast (n := N) ((a.val : ℤ) - t)
  let q0 : ℤ := ((a.val : ℤ) - t) / (N : ℤ)
  have hdiv : (N : ℤ) * q0 + ((a.val : ℤ) - t) % (N : ℤ) = (a.val : ℤ) - t :=
    Int.mul_ediv_add_emod ((a.val : ℤ) - t) (N : ℤ)
  have hdivR : (N : ℝ) * (q0 : ℝ) + ((((a.val : ℤ) - t) % (N : ℤ) : ℤ) : ℝ) =
      (a.val : ℝ) - (t : ℝ) := by
    exact_mod_cast hdiv
  refine ⟨-q0 * (b.val : ℤ), ?_⟩
  have hcast_nat : ((a - (t : ZMod N)).val : ℝ) =
      ((((a.val : ℤ) - t) % (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hval
  rw [hcast_nat]
  have hrem : ((((a.val : ℤ) - t) % (N : ℤ) : ℤ) : ℝ) =
      (a.val : ℝ) - (t : ℝ) - (N : ℝ) * (q0 : ℝ) := by linarith
  rw [hrem, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  field_simp [hN0]
  ring

/-- **Theorem 4.2, Eq. (`eq:shift-eigen`)**: every discrete Fourier basis state
$\ket{\chi_{\theta_k}}$ is an eigenstate of the periodic lattice shift $S_t$ with eigenvalue
$e^{-i t \cdot \theta_k}$. -/
theorem shiftLM_fourierBasisVec (d N : ℕ) [NeZero N] (t : Fin d → ℤ) (k : Fin d → ZMod N) :
    shiftLM d N t (fourierBasisVec d N k) =
      Complex.exp (-Complex.I * ∑ i : Fin d, (t i : ℂ) * (brillouinFreq N k i : ℂ)) •
        fourierBasisVec d N k := by
  ext j
  rw [shiftLM_apply, fourierBasisVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasisVec_apply]
  choose q hq using fun i : Fin d ↦ zmod_sub_int_mul_brillouinFreq N (j i) (k i) (t i)
  have hexp_eq :
      Complex.exp (Complex.I * ∑ i : Fin d,
        ((j i - (t i : ZMod N)).val : ℂ) * (brillouinFreq N k i : ℂ)) =
      Complex.exp (-Complex.I * ∑ i : Fin d, (t i : ℂ) * (brillouinFreq N k i : ℂ)) *
        Complex.exp (Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ)) := by
    rw [← Complex.exp_add]
    have harg :
        Complex.I * ∑ i : Fin d, ((j i - (t i : ZMod N)).val : ℂ) * (brillouinFreq N k i : ℂ) =
        (-Complex.I * ∑ i : Fin d, (t i : ℂ) * (brillouinFreq N k i : ℂ) +
          Complex.I * ∑ i : Fin d, ((j i).val : ℂ) * (brillouinFreq N k i : ℂ)) +
          ((∑ i : Fin d, q i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hsum :
          (∑ i : Fin d, ((j i - (t i : ZMod N)).val : ℂ) * (brillouinFreq N k i : ℂ)) =
          (∑ i : Fin d, (((j i).val : ℂ) - (t i : ℂ)) * (brillouinFreq N k i : ℂ)) +
            ((∑ i : Fin d, q i : ℤ) : ℂ) * (2 * Real.pi) := by
        have hterm : ∀ i : Fin d,
            ((j i - (t i : ZMod N)).val : ℂ) * (brillouinFreq N k i : ℂ) =
            (((j i).val : ℂ) - (t i : ℂ)) * (brillouinFreq N k i : ℂ) +
              (q i : ℂ) * (2 * Real.pi) := by
          intro i
          have hqi : (((j i - (t i : ZMod N)).val : ℝ) * (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ)) :
              ℂ) =
              ((((j i).val : ℝ) - (t i : ℝ)) * (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ)) +
                (q i : ℝ) * (2 * Real.pi) : ℂ) := by
            exact_mod_cast hq i
          simp only [brillouinFreq_def]
          push_cast at hqi ⊢
          exact hqi
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        push_cast
        rfl
      rw [hsum]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  ring

/-- Continuous-linear-map version of `shiftLM_fourierBasisVec` (`eq:shift-eigen`). -/
theorem shiftCLM_fourierBasisVec (d N : ℕ) [NeZero N] (t : Fin d → ℤ) (k : Fin d → ZMod N) :
    shiftCLM d N t (fourierBasisVec d N k) =
      Complex.exp (-Complex.I * ∑ i : Fin d, (t i : ℂ) * (brillouinFreq N k i : ℂ)) •
        fourierBasisVec d N k := by
  ext j
  rw [shiftCLM_apply, ← shiftLM_apply]
  exact congrArg (fun v : SystemSpace d N ↦ v.ofLp j) (shiftLM_fourierBasisVec d N t k)

/-- **Theorem 4.2, Eq. (`eq:diag`)**: every discrete Fourier basis state $\ket{\chi_{\theta_k}}$
is an eigenstate of the shift-stencil operator $A_h$ with eigenvalue
$\widehat{H}(\theta_k) = \sum_{t \in T} c_t e^{-i t \cdot \theta_k}$. -/
theorem stencilLM_fourierBasisVec (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (k : Fin d → ZMod N) :
    stencilLM d N S (fourierBasisVec d N k) =
      fourierSymbol S (brillouinFreq N k) • fourierBasisVec d N k := by
  ext j
  rw [stencilLM_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fourierSymbol_def S,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hshift := congrArg (fun v : SystemSpace d N ↦ v.ofLp j) (shiftLM_fourierBasisVec d N t k)
  rw [shiftLM_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hshift
  rw [hshift, ← mul_assoc]
  congr 4
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (t i : ℂ) (brillouinFreq N k i : ℂ)

/-- Continuous-linear-map version of `stencilLM_fourierBasisVec` (`eq:diag`). -/
theorem stencilCLM_fourierBasisVec (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (k : Fin d → ZMod N) :
    stencilCLM d N S (fourierBasisVec d N k) =
      fourierSymbol S (brillouinFreq N k) • fourierBasisVec d N k := by
  ext j
  have h := congrArg (fun f : SystemSpace d N →ₗ[ℂ] SystemSpace d N ↦
    (f (fourierBasisVec d N k)).ofLp j) (stencilCLM_toLinearMap d N S)
  simpa only [ContinuousLinearMap.coe_coe, stencilLM_fourierBasisVec] using h

/-- Matrix representation of $A_h$ in the discrete Fourier basis (`prop:shift-lcu`(ii),
`thm:diagonalization`):
$\langle \chi_{\theta_k}, A_h \chi_{\theta_{k'}} \rangle = \delta_{k, k'} \widehat{H}(\theta_k)$. -/
theorem stencilOp_diagonal_repr (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (k k' : Fin d → ZMod N) :
    inner ℂ (fourierBasisVec d N k) (stencilCLM d N S (fourierBasisVec d N k')) =
      if k = k' then fourierSymbol S (brillouinFreq N k) else 0 := by
  rw [stencilCLM_fourierBasisVec d N S, inner_smul_right, inner_fourierBasisVec]
  split_ifs with h
  · subst h
    ring
  · ring

/-- Spectral decomposition $A_h v = \sum_{k \in \mathbb{Z}_N^d} \widehat{H}(\theta_k)
\langle \chi_{\theta_k}, v \rangle \ket{\chi_{\theta_k}}$ (`prop:shift-lcu`(ii)). -/
theorem stencilCLM_spectral_decomp (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (v : SystemSpace d N) :
    stencilCLM d N S v =
      ∑ k : Fin d → ZMod N,
        (fourierSymbol S (brillouinFreq N k) * fourierCoeff d N v k) • fourierBasisVec d N k := by
  conv_lhs => rw [← sum_fourierCoeff_smul_fourierBasisVec d N v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, stencilCLM_fourierBasisVec d N S, smul_smul, mul_comm]

/-- Evaluation of the Fourier symbol at discrete Brillouin frequencies $\theta_k$ in terms of the
modulo-$N$ folded stencil coefficients $\bar{c}(r)$ (`prop:shift-lcu`(ii)–(iii)). -/
theorem fourierSymbol_brillouinFreq_eq_sum_foldedCoeff {d : ℕ} (N : ℕ) [NeZero N]
    (S : ShiftStencil d) (k : Fin d → ZMod N) :
    fourierSymbol S (brillouinFreq N k) =
      ∑ r : Fin d → ZMod N, S.foldedCoeff N r *
        Complex.exp (-Complex.I * ∑ i : Fin d, ((r i).val : ℂ) * (brillouinFreq N k i : ℂ)) := by
  classical
  have hpart : S.offsets =
      (Finset.univ : Finset (Fin d → ZMod N)).biUnion
        (fun r ↦ S.offsets.filter fun t ↦ (fun i ↦ (t i : ZMod N)) = r) := by
    ext t
    simp
  rw [fourierSymbol_def]
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ShiftStencil.foldedCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    congr 1
    have hzero : ∀ i : Fin d, (((r i - (t i : ZMod N)).val : ℝ) *
        (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ))) = 0 := by
      intro i
      have hri : r i = (t i : ZMod N) := (congrFun ht.2 i).symm
      simp [hri]
    choose q hq using fun i : Fin d ↦ zmod_sub_int_mul_brillouinFreq N (r i) (k i) (t i)
    have hexp :
        Complex.exp (-Complex.I * ∑ i : Fin d, (brillouinFreq N k i : ℂ) * (t i : ℂ)) =
        Complex.exp (-Complex.I * ∑ i : Fin d, ((r i).val : ℂ) * (brillouinFreq N k i : ℂ)) := by
      have harg :
          -Complex.I * ∑ i : Fin d, (brillouinFreq N k i : ℂ) * (t i : ℂ) =
          (-Complex.I * ∑ i : Fin d, ((r i).val : ℂ) * (brillouinFreq N k i : ℂ)) +
            ((-(∑ i : Fin d, q i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hsum :
            (∑ i : Fin d, (((r i).val : ℂ) - (t i : ℂ)) * (brillouinFreq N k i : ℂ)) +
              ((∑ i : Fin d, q i : ℤ) : ℂ) * (2 * Real.pi) = 0 := by
          have hterm : ∀ i : Fin d,
              (((r i).val : ℂ) - (t i : ℂ)) * (brillouinFreq N k i : ℂ) +
                (q i : ℂ) * (2 * Real.pi) = 0 := by
            intro i
            have hqi : (((r i - (t i : ZMod N)).val : ℝ) *
                (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ)) : ℂ) =
                ((((r i).val : ℝ) - (t i : ℝ)) * (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ)) +
                  (q i : ℝ) * (2 * Real.pi) : ℂ) := by
              exact_mod_cast hq i
            have hz : (((r i - (t i : ZMod N)).val : ℝ) *
                (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ)) : ℂ) = 0 := by
              exact_mod_cast hzero i
            rw [hz] at hqi
            simp only [brillouinFreq_def]
            push_cast at hqi ⊢
            exact hqi.symm
          calc
            (∑ i : Fin d, (((r i).val : ℂ) - (t i : ℂ)) * (brillouinFreq N k i : ℂ)) +
                ((∑ i : Fin d, q i : ℤ) : ℂ) * (2 * Real.pi)
              = ∑ i : Fin d, ((((r i).val : ℂ) - (t i : ℂ)) * (brillouinFreq N k i : ℂ) +
                  (q i : ℂ) * (2 * Real.pi)) := by
                push_cast
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            _ = 0 := Finset.sum_eq_zero fun i _ ↦ hterm i
        have hsum' :
            (∑ i : Fin d, ((r i).val : ℂ) * (brillouinFreq N k i : ℂ)) -
              (∑ i : Fin d, (brillouinFreq N k i : ℂ) * (t i : ℂ)) +
              ((∑ i : Fin d, q i : ℤ) : ℂ) * (2 * Real.pi) = 0 := by
          convert hsum using 2
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        push_cast at hsum' ⊢
        linear_combination Complex.I * hsum'
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact hexp
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    rw [Finset.mem_filter] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)

/-- **Proposition 2.1(iii) (`prop:shift-lcu`)**: for $[NeZero\ N]$, two shift stencils induce the
same shift-stencil operator $A_h$ on $\ell^2(G_N)$ if and only if their modulo-$N$ reduced
coefficient functions $\bar{c} : \mathbb{Z}_N^d \to \mathbb{C}$ agree pointwise. -/
theorem stencilLM_eq_iff_foldedCoeff_eq (d N : ℕ) [NeZero N] (S₁ S₂ : ShiftStencil d) :
    stencilLM d N S₁ = stencilLM d N S₂ ↔
      ∀ r : Fin d → ZMod N, S₁.foldedCoeff N r = S₂.foldedCoeff N r := by
  classical
  constructor
  · intro h r
    let e₀ : SystemSpace d N := WithLp.toLp 2 (Pi.single (0 : Fin d → ZMod N) (1 : ℂ))
    have heval := congrArg (fun f : SystemSpace d N →ₗ[ℂ] SystemSpace d N ↦ (f e₀).ofLp r) h
    rw [stencilLM_eq_circulant_mulVec, stencilLM_eq_circulant_mulVec] at heval
    simp only [e₀, Matrix.mulVec, dotProduct, Matrix.circulant_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero] at heval
    exact heval
  · intro h
    have hfun : S₁.foldedCoeff N = S₂.foldedCoeff N := funext h
    ext ψ j
    rw [stencilLM_eq_circulant_mulVec, stencilLM_eq_circulant_mulVec, hfun]

end FourierDiagonalization

section SymbolTaylorExpansion

private lemma iteratedDeriv_cexp_neg_I_mul (n : ℕ) :
    (iteratedDeriv n fun y : ℝ ↦ Complex.exp (-Complex.I * (y : ℂ))) =
      fun y : ℝ ↦ (-Complex.I) ^ n * Complex.exp (-Complex.I * (y : ℂ)) := by
  induction n with
  | zero =>
    ext y
    simp
  | succ n ih =>
    ext y
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun z : ℝ ↦ (-Complex.I) ^ n * Complex.exp (-Complex.I * (z : ℂ)))
        ((-Complex.I) ^ (n + 1) * Complex.exp (-Complex.I * (y : ℂ))) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ -Complex.I * (z : ℂ)) (-Complex.I) y := by
        simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (-Complex.I)
      have h2 : HasDerivAt (fun z : ℝ ↦ (-Complex.I) ^ n * Complex.exp (-Complex.I * (z : ℂ)))
          ((-Complex.I) ^ n * (Complex.exp (-Complex.I * (y : ℂ)) * -Complex.I)) y :=
        ((Complex.hasDerivAt_exp _).comp y h1).const_mul ((-Complex.I) ^ n)
      convert h2 using 1
      ring
    exact hd.deriv

private lemma norm_iteratedDeriv_cexp_neg_I_mul (n : ℕ) (y : ℝ) :
    ‖iteratedDeriv n (fun z : ℝ ↦ Complex.exp (-Complex.I * (z : ℂ))) y‖ = 1 := by
  rw [iteratedDeriv_cexp_neg_I_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have harg : -Complex.I * (y : ℂ) = ((-y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Scalar Taylor remainder bound (`eq:scalar-exp-remainder`): for every $x \in \mathbb{R}$ and
$r \ge 0$,
$$\left|e^{-i x} - \sum_{q=0}^r \frac{(-i x)^q}{q!}\right| \le \frac{|x|^{r+1}}{(r+1)!}.$$ -/
theorem norm_exp_neg_I_sub_taylor_le (x : ℝ) (r : ℕ) :
    ‖Complex.exp (-Complex.I * (x : ℂ)) -
      ∑ q ∈ Finset.range (r + 1), ((-Complex.I * (x : ℂ)) ^ q / (q.factorial : ℂ))‖ ≤
      |x| ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Finset.sum_range_succ']
  let f : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (y : ℂ))
  have hf_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) f :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hud : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) x) := uniqueDiffOn_uIcc hx.symm
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) x := Set.left_mem_uIcc
  have htaylor :
      taylorWithinEval f r (Set.uIcc (0 : ℝ) x) 0 x =
        ∑ q ∈ Finset.range (r + 1), ((-Complex.I * (x : ℂ)) ^ q / (q.factorial : ℂ)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hf_smooth.contDiffAt.of_le le_top) h0_mem,
      iteratedDeriv_cexp_neg_I_mul]
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_pow]
    rw [mul_pow, div_eq_inv_mul]
    ring
  have hrem := taylor_integral_remainder (x₀ := 0) (x := x) (n := r)
    (hf_smooth.contDiffOn.of_le le_top)
  rw [htaylor] at hrem
  change ‖f x - ∑ q ∈ Finset.range (r + 1), ((-Complex.I * (x : ℂ)) ^ q / (q.factorial : ℂ))‖ ≤ _
  rw [hrem]
  have hnorm_le :
      ‖∫ t in (0 : ℝ)..x, ((x - t) ^ r / (r.factorial : ℝ)) •
        iteratedDerivWithin (r + 1) f (Set.uIcc (0 : ℝ) x) t‖ ≤
        |∫ t in (0 : ℝ)..x, |x - t| ^ r / (r.factorial : ℝ)| := by
    refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans_eq ?_
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf_smooth.contDiffAt.of_le le_top) ht,
      norm_iteratedDeriv_cexp_neg_I_mul, mul_one]
  refine hnorm_le.trans_eq ?_
  rw [intervalIntegral.integral_div, abs_div, Nat.abs_cast]
  have habs_int : |∫ t in (0 : ℝ)..x, |x - t| ^ r| = |x| ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hcongr : ∫ t in (0 : ℝ)..x, |x - t| ^ r = ∫ t in (0 : ℝ)..x, (t - x) ^ r := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_ge hneg.le] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ r) x, sub_self,
        zero_sub, integral_pow, zero_pow (Nat.succ_ne_zero r), zero_sub, abs_div, abs_neg,
        abs_pow, abs_neg]
      push_cast
      rw [abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
    · have hcongr : ∫ t in (0 : ℝ)..x, |x - t| ^ r = ∫ t in (0 : ℝ)..x, (x - t) ^ r := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hpos.le] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) x, sub_self,
        sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero r), sub_zero, abs_div, abs_pow]
      push_cast
      rw [abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
  rw [habs_int, div_div, ← Nat.cast_mul, ← Nat.factorial_succ]

/-- Multinomial expansion identity used in `thm:symbol-expansion`: for $q \ge 0$ and
$\theta, t \in \mathbb{C}^d$,
$$\sum_{|\alpha| = q} \frac{q!}{\alpha!} t^\alpha \theta^\alpha = (\theta \cdot t)^q.$$ -/
theorem sum_piAntidiag_monomial_eq_dot_pow {d : ℕ} (q : ℕ) (θ t : Fin d → ℂ) :
    ∑ α ∈ Finset.piAntidiag Finset.univ q,
      ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
        MultiIndex.monomial t α * MultiIndex.monomial θ α =
      (∑ i : Fin d, θ i * t i) ^ q := by
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin d ↦ θ i * t i) q]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_piAntidiag] at hα
  have hspec : Nat.multinomial Finset.univ α * MultiIndex.factorial α = q.factorial := by
    rw [mul_comm, MultiIndex.factorial_def, Nat.multinomial_spec, hα.1]
  have hspecC : (Nat.multinomial Finset.univ α : ℂ) * (MultiIndex.factorial α : ℂ) =
      (q.factorial : ℂ) := by
    exact_mod_cast hspec
  have hmult : (Nat.multinomial Finset.univ α : ℂ) =
      (q.factorial : ℂ) / (MultiIndex.factorial α : ℂ) :=
    eq_div_of_mul_eq (MultiIndex.cast_factorial_ne_zero α) hspecC
  rw [hmult, MultiIndex.monomial_def, MultiIndex.monomial_def, mul_assoc]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  exact mul_comm _ _

/-- Order-$(r+1)$ Taylor remainder $R_{r+1}(\theta) := \sum_{t \in T} c_t
\left(e^{-i \theta \cdot t} - \sum_{q=0}^r \frac{(-i \theta \cdot t)^q}{q!}\right)$ of the
Fourier symbol (`eq:symbol-expansion`). -/
noncomputable def fourierSymbolRemainder {d : ℕ} (S : ShiftStencil d) (r : ℕ)
    (θ : Fin d → ℝ) : ℂ :=
  ∑ t ∈ S.offsets, S.coeff t *
    (Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) -
      ∑ q ∈ Finset.range (r + 1),
        ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ)))

/-- Definitional formula for `fourierSymbolRemainder`. -/
theorem fourierSymbolRemainder_def {d : ℕ} (S : ShiftStencil d) (r : ℕ) (θ : Fin d → ℝ) :
    fourierSymbolRemainder S r θ =
      ∑ t ∈ S.offsets, S.coeff t *
        (Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) -
          ∑ q ∈ Finset.range (r + 1),
            ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q /
              (q.factorial : ℂ))) := by rfl

/-- **Theorem 4.3, Eq. (`eq:symbol-expansion`)**: multivariate Taylor expansion of the Fourier
symbol $\widehat{H}(\theta)$ around $\theta = 0$ in terms of the discrete stencil moments
$\mu_\alpha$. -/
theorem fourierSymbol_taylor_expansion {d : ℕ} (S : ShiftStencil d) (r : ℕ) (θ : Fin d → ℝ) :
    fourierSymbol S θ =
      (∑ q ∈ Finset.range (r + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ q,
          (((-Complex.I) ^ MultiIndex.degree α * discreteMoment S α) /
            (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ (θ i : ℂ)) α) +
        fourierSymbolRemainder S r θ := by
  rw [fourierSymbol_def, fourierSymbolRemainder_def]
  have hsplit :
      (∑ t ∈ S.offsets,
        S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ))) -
      (∑ t ∈ S.offsets, S.coeff t *
        (Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) -
          ∑ q ∈ Finset.range (r + 1),
            ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ)))) =
      ∑ t ∈ S.offsets, S.coeff t *
        ∑ q ∈ Finset.range (r + 1),
          ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [← sub_add_cancel
    (∑ t ∈ S.offsets, S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)))
    (∑ t ∈ S.offsets, S.coeff t *
      (Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) -
        ∑ q ∈ Finset.range (r + 1),
          ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ)))),
    hsplit]
  congr 1
  have hinner : ∀ t ∈ S.offsets,
      S.coeff t * ∑ q ∈ Finset.range (r + 1),
        ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ)) =
      ∑ q ∈ Finset.range (r + 1), ∑ α ∈ Finset.piAntidiag Finset.univ q,
        (((-Complex.I) ^ MultiIndex.degree α *
          (S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α)) /
          (MultiIndex.factorial α : ℂ)) *
          MultiIndex.monomial (fun i ↦ (θ i : ℂ)) α := by
    intro t _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    rw [mul_pow, ← sum_piAntidiag_monomial_eq_dot_pow q (fun i ↦ (θ i : ℂ)) (fun i ↦ (t i : ℂ)),
      Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mem_piAntidiag] at hα
    have hdeg : MultiIndex.degree α = q := hα.1
    have hfac_ne : (MultiIndex.factorial α : ℂ) ≠ 0 := MultiIndex.cast_factorial_ne_zero α
    rw [hdeg]
    field_simp [hq_ne, hfac_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [discreteMoment_def, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]

/-- **Theorem 4.3, Eq. (`eq:symbol-remainder`)**: Euclidean remainder bound
$$|R_{r+1}(\theta)| \le \frac{\|\theta\|_2^{r+1}}{(r+1)!} \sum_{t \in T} |c_t| \|t\|_2^{r+1}.$$ -/
theorem norm_fourierSymbolRemainder_le {d : ℕ} (S : ShiftStencil d) (r : ℕ) (θ : Fin d → ℝ) :
    ‖fourierSymbolRemainder S r θ‖ ≤
      (‖WithLp.toLp 2 θ‖ ^ (r + 1) / ((r + 1).factorial : ℝ)) *
        ∑ t ∈ S.offsets, ‖S.coeff t‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (r + 1) := by
  rw [fourierSymbolRemainder_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul]
  let x : ℝ := ∑ i : Fin d, θ i * (t i : ℝ)
  have hxC : (x : ℂ) = ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ) := by
    simp [x]
  have h1d :
      ‖Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) -
        ∑ q ∈ Finset.range (r + 1),
          ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ))‖ ≤
        |x| ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    rw [← hxC]
    exact norm_exp_neg_I_sub_taylor_le x r
  have hcs : |x| ≤ ‖WithLp.toLp 2 θ‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ := by
    have hinner : inner ℝ (WithLp.toLp 2 θ) (WithLp.toLp 2 (fun i ↦ (t i : ℝ))) = x := by
      simp [x, PiLp.inner_apply, mul_comm]
    rw [← hinner]
    exact abs_real_inner_le_norm _ _
  have hpow :
      |x| ^ (r + 1) ≤
        ‖WithLp.toLp 2 θ‖ ^ (r + 1) * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (r + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) hcs (r + 1)
  have hdiv :
      |x| ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
        (‖WithLp.toLp 2 θ‖ ^ (r + 1) / ((r + 1).factorial : ℝ)) *
          ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (r + 1) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  calc
    ‖S.coeff t‖ *
        ‖Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) -
          ∑ q ∈ Finset.range (r + 1),
            ((-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) ^ q / (q.factorial : ℂ))‖
      ≤ ‖S.coeff t‖ * (|x| ^ (r + 1) / ((r + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h1d (norm_nonneg _)
    _ ≤ ‖S.coeff t‖ * ((‖WithLp.toLp 2 θ‖ ^ (r + 1) / ((r + 1).factorial : ℝ)) *
          ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
    _ = (‖WithLp.toLp 2 θ‖ ^ (r + 1) / ((r + 1).factorial : ℝ)) *
          (‖S.coeff t‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (r + 1)) := by
        ring

/-- **Theorem 4.3, Eq. (`eq:symbol-leading`)**: when the stencil $(T, c)$ has moment order $m$,
all Taylor terms of degree $< m$ vanish and
$$\widehat{H}(\theta) = (-i)^m P_m(\theta) + R_{m+1}(\theta).$$ -/
theorem fourierSymbol_momentOrder_expansion {d m : ℕ} (S : ShiftStencil d)
    (hm : HasMomentOrder S m) (θ : Fin d → ℝ) :
    fourierSymbol S θ =
      (-Complex.I) ^ m * momentPoly S m θ + fourierSymbolRemainder S m θ := by
  rw [fourierSymbol_taylor_expansion S m θ, Finset.sum_range_succ]
  have hlower :
      (∑ q ∈ Finset.range m, ∑ α ∈ Finset.piAntidiag Finset.univ q,
        (((-Complex.I) ^ MultiIndex.degree α * discreteMoment S α) /
          (MultiIndex.factorial α : ℂ)) *
          MultiIndex.monomial (fun i ↦ (θ i : ℂ)) α) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    rw [Finset.mem_piAntidiag] at hα
    have hlt : MultiIndex.degree α < m := hα.1.trans_lt (Finset.mem_range.mp hq)
    simp [hm.1 α hlt]
  have htop :
      (∑ α ∈ Finset.piAntidiag Finset.univ m,
        (((-Complex.I) ^ MultiIndex.degree α * discreteMoment S α) /
          (MultiIndex.factorial α : ℂ)) *
          MultiIndex.monomial (fun i ↦ (θ i : ℂ)) α) =
        (-Complex.I) ^ m * momentPoly S m θ := by
    rw [momentPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mem_piAntidiag] at hα
    have hdeg : MultiIndex.degree α = m := hα.1
    rw [hdeg]
    ring
  rw [hlower, zero_add, htop]

/-- Quantitative leading-order approximation bound (`eq:symbol-leading` + `eq:symbol-remainder`)
for stencils of moment order $m$:
$$\left|\widehat{H}(\theta) - (-i)^m P_m(\theta)\right| \le
\frac{\|\theta\|_2^{m+1}}{(m+1)!} \sum_{t \in T} |c_t| \|t\|_2^{m+1}.$$ -/
theorem norm_fourierSymbol_sub_momentPoly_le {d m : ℕ} (S : ShiftStencil d)
    (hm : HasMomentOrder S m) (θ : Fin d → ℝ) :
    ‖fourierSymbol S θ - (-Complex.I) ^ m * momentPoly S m θ‖ ≤
      (‖WithLp.toLp 2 θ‖ ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∑ t ∈ S.offsets, ‖S.coeff t‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (m + 1) := by
  have hrem : fourierSymbol S θ - (-Complex.I) ^ m * momentPoly S m θ =
      fourierSymbolRemainder S m θ := by
    rw [fourierSymbol_momentOrder_expansion S hm θ, add_sub_cancel_left]
  rw [hrem]
  exact norm_fourierSymbolRemainder_le S m θ

end SymbolTaylorExpansion

end Papers.arxiv_2607_11596
