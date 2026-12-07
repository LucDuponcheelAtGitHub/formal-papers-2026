/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Core Definitions for Even and Odd Integer Values of the Secondary Zeta Function

This module defines the canonical mathematical objects of Artur Kawalec,
*Even and Odd Integer Values of the Secondary Zeta Function* (`arXiv:2610.19175v1`), on top of
upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers (`RiemannHypothesis`, `riemannZeta`,
`riemannXi`, `riemannZetaCriticalLineOrdinate`, `Complex.ZetaZeroIdx`,
`Complex.UpperHalfZetaZeroIdx`, `MeasureTheory.eulerHomogOp`, `DirichletCharacter.LFunction`,
`ZMod.χ₄`):

* `zeroOrdinate`, `distinctZeroOrdinate`, `firstZeroOrdinate`, `distinctZeroMult`: upper-half-plane
  nontrivial zeros of $\zeta(s)$ (`Complex.UpperHalfZetaZeroIdx`, counted with multiplicity) and
  their strictly increasing distinct positive ordinates $0 < \gamma_1 < \gamma_2 < \cdots$.
* `secondaryZeta` and `secondaryZetaReal`: the secondary zeta function
  $Z(s) = \sum_{\gamma > 0} \gamma^{-s}$ for complex and real arguments.
* `xiRatio`, `centeredLogXi`: the centered ratio $\xi(x + \tfrac{1}{2})/\xi(\tfrac{1}{2})$ and
  $L(x) = \log(\xi(x + \tfrac{1}{2})/\xi(\tfrac{1}{2}))$.
* `zetaLogDerivIter`: the central logarithmic derivatives
  $D_{2m} = \left.\frac{\mathrm{d}^{2m}}{\mathrm{d}s^{2m}}\log\zeta(s)\right|_{s=1/2}$.
* `annihilatingOp`: the annihilating operator
  $\mathscr{D}_k = \mathcal{E} \prod_{j=1}^k (\mathcal{E} - 2j)$ built from the canonical
  centered Euler operator $\mathcal{E} = x \frac{\mathrm{d}}{\mathrm{d}x}$
  (`MeasureTheory.eulerHomogOp`).
* `evenTaylorPoly`, `singleZeroLog`, `singleZeroRemainder`, `firstZeroRemainder`: the even Taylor
  polynomial $P_k(x)$, the single-zero logarithm $f_\gamma(x) = \log(1 + x^2/\gamma^2)$, its
  Taylor remainder $r_k(y)$, and the higher-zero tail ratio $R_s$.

All definitions, unconditional lemmas, and `*_of_rh` conditional companions are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), while the unconditionalized
headline theorems `exists_upperHalfZeroEquivSigmaDistinct` and `firstZeroOrdinate_le_zeroOrdinate`
discharge `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2610_19175

/-! ### 1. Positive nontrivial zero ordinates and multiplicities -/

section CoreDefs

public section

/-- The positive imaginary ordinate $\gamma > 0$ of an upper-half-plane nontrivial zero. -/
@[expose] noncomputable def zeroOrdinate (i : Complex.UpperHalfZetaZeroIdx) : ℝ :=
  (Complex.zetaZeroVal i.1).im

/-- Definitional unfolding of `zeroOrdinate`. -/
theorem zeroOrdinate_def (i : Complex.UpperHalfZetaZeroIdx) :
    zeroOrdinate i = (Complex.zetaZeroVal i.1).im := rfl

/-- Every upper-half-plane zero ordinate is strictly positive. -/
theorem zeroOrdinate_pos (i : Complex.UpperHalfZetaZeroIdx) : 0 < zeroOrdinate i := i.2

/-- The $n$-th distinct positive critical-line ordinate ($0$-indexed: `n = 0` is $\gamma_1$). -/
@[expose] noncomputable def distinctZeroOrdinate (n : ℕ) : ℝ :=
  riemannZetaCriticalLineOrdinate n

/-- Definitional unfolding of `distinctZeroOrdinate`. -/
theorem distinctZeroOrdinate_def (n : ℕ) :
    distinctZeroOrdinate n = riemannZetaCriticalLineOrdinate n := rfl

/-- Every distinct positive critical-line ordinate is strictly positive. -/
theorem distinctZeroOrdinate_pos (n : ℕ) : 0 < distinctZeroOrdinate n :=
  riemannZetaCriticalLineOrdinate_pos n

/-- The sequence of distinct positive ordinates is strictly increasing. -/
theorem strictMono_distinctZeroOrdinate : StrictMono distinctZeroOrdinate :=
  strictMono_riemannZetaCriticalLineOrdinate

/-- The first positive critical-line zero ordinate $\gamma_1 > 0$. -/
@[expose] noncomputable def firstZeroOrdinate : ℝ :=
  distinctZeroOrdinate 0

/-- Definitional unfolding of `firstZeroOrdinate`. -/
theorem firstZeroOrdinate_def : firstZeroOrdinate = distinctZeroOrdinate 0 := rfl

/-- The first positive critical-line ordinate is strictly positive. -/
theorem firstZeroOrdinate_pos : 0 < firstZeroOrdinate :=
  distinctZeroOrdinate_pos 0

/-- The vanishing multiplicity $m_n \ge 1$ of the $n$-th distinct critical-line zero. -/
@[expose] noncomputable def distinctZeroMult (n : ℕ) : ℕ :=
  (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
    (riemannZetaCriticalLineZero n)).toNat

/-- Definitional unfolding of `distinctZeroMult`. -/
theorem distinctZeroMult_def (n : ℕ) :
    distinctZeroMult n =
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
        (riemannZetaCriticalLineZero n)).toNat := rfl

/-- The secondary zeta function $Z(s) = \sum_{\gamma > 0} \gamma^{-s}$ for $s \in \mathbb{C}$
($\mathrm{Re}(s) > 1$), summed over all upper-half-plane nontrivial zeros with multiplicity. -/
@[expose] noncomputable def secondaryZeta (s : ℂ) : ℂ :=
  ∑' i : Complex.UpperHalfZetaZeroIdx, ((zeroOrdinate i : ℂ) ^ s)⁻¹

/-- Definitional unfolding of `secondaryZeta`. -/
theorem secondaryZeta_def (s : ℂ) :
    secondaryZeta s = ∑' i : Complex.UpperHalfZetaZeroIdx, ((zeroOrdinate i : ℂ) ^ s)⁻¹ := rfl

/-- Real-valued secondary zeta function $Z(s) = \sum_{\gamma > 0} \gamma^{-s}$ for
$s \in \mathbb{R}$ ($s > 1$). -/
@[expose] noncomputable def secondaryZetaReal (s : ℝ) : ℝ :=
  ∑' i : Complex.UpperHalfZetaZeroIdx, (zeroOrdinate i) ^ (-s)

/-- Definitional unfolding of `secondaryZetaReal`. -/
theorem secondaryZetaReal_def (s : ℝ) :
    secondaryZetaReal s = ∑' i : Complex.UpperHalfZetaZeroIdx, (zeroOrdinate i) ^ (-s) := rfl

/-- The centered ratio $\xi(x + \tfrac{1}{2}) / \xi(\tfrac{1}{2})$ along the real displacement
$x \in \mathbb{R}$ from the central point $s = \tfrac{1}{2}$. -/
@[expose] noncomputable def xiRatio (x : ℝ) : ℝ :=
  (riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re

/-- Definitional unfolding of `xiRatio`. -/
theorem xiRatio_def (x : ℝ) :
    xiRatio x = (riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re := rfl

/-- The centered logarithm $L(x) = \log(\xi(x + \tfrac{1}{2}) / \xi(\tfrac{1}{2}))$. -/
@[expose] noncomputable def centeredLogXi (x : ℝ) : ℝ :=
  Real.log (xiRatio x)

/-- Definitional unfolding of `centeredLogXi`. -/
theorem centeredLogXi_def (x : ℝ) :
    centeredLogXi x = Real.log (xiRatio x) := rfl

/-- The central logarithmic derivative
$D_{2m} = \left.\frac{\mathrm{d}^{2m}}{\mathrm{d}s^{2m}}\log\zeta(s)\right|_{s=1/2}$
($m \ge 1$), defined via the $(2m - 1)$-th derivative of $\zeta'(s)/\zeta(s)$ at
$s = \tfrac{1}{2}$. -/
@[expose] noncomputable def zetaLogDerivIter (m : ℕ) : ℂ :=
  iteratedDeriv (2 * m - 1) (fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s) (1 / 2)

/-- Definitional unfolding of `zetaLogDerivIter`. -/
theorem zetaLogDerivIter_def (m : ℕ) :
    zetaLogDerivIter m =
      iteratedDeriv (2 * m - 1) (fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s) (1 / 2) := rfl

/-- The Dirichlet beta function $\beta(s) = L(s, \chi_4)$, defined via Mathlib's analytic
continuation `DirichletCharacter.LFunction` of the primitive quadratic character $\chi_4$ modulo
$4$; for $\mathrm{Re}(s) > 1$ it agrees with $\sum_{n=0}^{\infty} (-1)^n (2n + 1)^{-s}$. -/
@[expose] noncomputable def dirichletBeta (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s

/-- Definitional unfolding of `dirichletBeta`. -/
theorem dirichletBeta_def (s : ℂ) :
    dirichletBeta s =
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s := rfl

/-- The annihilating differential operator
$\mathscr{D}_k = \mathcal{E} \prod_{j=1}^k (\mathcal{E} - 2j)$
built from `MeasureTheory.eulerHomogOp` (where `k = 0` gives $\mathcal{E}$, and `k ≥ 1`
annihilates $x^2, x^4, \ldots, x^{2k}$). -/
@[expose] noncomputable def annihilatingOp : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => MeasureTheory.eulerHomogOp f
  | k + 1, f => fun x ↦
      MeasureTheory.eulerHomogOp (annihilatingOp k f) x -
        2 * ((k + 1 : ℕ) : ℝ) * annihilatingOp k f x

@[simp]
theorem annihilatingOp_zero (f : ℝ → ℝ) :
    annihilatingOp 0 f = MeasureTheory.eulerHomogOp f := rfl

@[simp]
theorem annihilatingOp_succ_apply (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    annihilatingOp (k + 1) f x =
      MeasureTheory.eulerHomogOp (annihilatingOp k f) x -
        2 * ((k + 1 : ℕ) : ℝ) * annihilatingOp k f x := rfl

/-- The single-zero logarithmic factor $f_\gamma(x) = \log(1 + x^2 / \gamma^2)$. -/
@[expose] noncomputable def singleZeroLog (γ x : ℝ) : ℝ :=
  Real.log (1 + x ^ 2 / γ ^ 2)

/-- Definitional unfolding of `singleZeroLog`. -/
theorem singleZeroLog_def (γ x : ℝ) :
    singleZeroLog γ x = Real.log (1 + x ^ 2 / γ ^ 2) := rfl

/-- The truncated even Taylor polynomial
$P_k(x) = \sum_{m=1}^k (-1)^{m+1} \frac{Z(2m)}{m} x^{2m}$. -/
@[expose] noncomputable def evenTaylorPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (secondaryZetaReal (2 * m) / (m : ℝ)) * x ^ (2 * m)

/-- Definitional unfolding of `evenTaylorPoly`. -/
theorem evenTaylorPoly_def (k : ℕ) (x : ℝ) :
    evenTaylorPoly k x =
      ∑ m ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (m + 1) * (secondaryZetaReal (2 * m) / (m : ℝ)) * x ^ (2 * m) := rfl

/-- The normalized single-zero Taylor remainder
$r_k(y) = \log(1 + y^2) - \sum_{m=1}^k (-1)^{m+1} \frac{y^{2m}}{m}$. -/
@[expose] noncomputable def singleZeroRemainder (k : ℕ) (y : ℝ) : ℝ :=
  Real.log (1 + y ^ 2) -
    ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))

/-- Definitional unfolding of `singleZeroRemainder`. -/
theorem singleZeroRemainder_def (k : ℕ) (y : ℝ) :
    singleZeroRemainder k y =
      Real.log (1 + y ^ 2) -
        ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ)) := rfl

/-- The higher-zero tail ratio
$R_s = \sum_{n \ge 1} \frac{m_{n+1}}{m_1} (\gamma_1 / \gamma_{n+1})^s$
(in $0$-indexed notation: $n \ge 0$ summing over `distinctZeroOrdinate (n + 1)`). -/
@[expose] noncomputable def firstZeroRemainder (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
    (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s

/-- Definitional unfolding of `firstZeroRemainder`. -/
theorem firstZeroRemainder_def (s : ℝ) :
    firstZeroRemainder s =
      ∑' n : ℕ, ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
        (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s := rfl

end

end CoreDefs

/-! ### 2. Multiplicity decomposition and summability properties -/

private lemma zetaEntireCompletion_criticalLineZero (n : ℕ) :
    TauCeti.LFunctions.zetaEntireCompletion (riemannZetaCriticalLineZero n) = 0 := by
  have h := riemannXi_criticalLineZero_eq_zero n
  rw [riemannXi_def] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- Every distinct critical-line zero has strictly positive multiplicity. -/
theorem distinctZeroMult_pos (n : ℕ) : 0 < distinctZeroMult n := by
  have hne := (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr
    (zetaEntireCompletion_criticalLineZero n)
  have hnonneg :
      0 ≤ MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
        (riemannZetaCriticalLineZero n) := by
    have han : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
      fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg han _
  rw [distinctZeroMult_def]
  omega

private noncomputable def criticalLineZeroSupport (n : ℕ) : Complex.ZetaZeroSupport :=
  ⟨riemannZetaCriticalLineZero n,
    (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr
      (zetaEntireCompletion_criticalLineZero n)⟩

private lemma zetaZeroMult_criticalLineZeroSupport (n : ℕ) :
    Complex.zetaZeroMult (criticalLineZeroSupport n) = distinctZeroMult n := by
  rw [Complex.zetaZeroMult_def, distinctZeroMult_def]
  rfl

/-- Canonical index in `Complex.UpperHalfZetaZeroIdx` corresponding to the $n$-th distinct
critical-line zero and multiplicity index `j : Fin (distinctZeroMult n)`. -/
noncomputable def mkUpperHalfZeroIdx (n : ℕ) (j : Fin (distinctZeroMult n)) :
    Complex.UpperHalfZetaZeroIdx :=
  ⟨⟨criticalLineZeroSupport n, Fin.cast (zetaZeroMult_criticalLineZeroSupport n).symm j⟩, by
    rw [Complex.zetaZeroVal_def]
    dsimp only [criticalLineZeroSupport]
    rw [riemannZetaCriticalLineZero_im]
    exact riemannZetaCriticalLineOrdinate_pos n⟩

@[simp]
theorem zeroOrdinate_mkUpperHalfZeroIdx (n : ℕ) (j : Fin (distinctZeroMult n)) :
    zeroOrdinate (mkUpperHalfZeroIdx n j) = distinctZeroOrdinate n := by
  rw [zeroOrdinate_def, mkUpperHalfZeroIdx, Complex.zetaZeroVal_def]
  exact riemannZetaCriticalLineZero_im n

private lemma exists_distinctZeroOrdinate_of_rh (hRH : RiemannHypothesis)
    (i : Complex.UpperHalfZetaZeroIdx) :
    ∃ n : ℕ, distinctZeroOrdinate n = zeroOrdinate i := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i.1
  have hξ0 := Complex.zetaEntireCompletion_zetaZeroVal i.1
  have hne1 : Complex.zetaZeroVal i.1 ≠ 1 := fun h ↦ by simp [h] at hstrip
  have hζ0 : riemannZeta (Complex.zetaZeroVal i.1) = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp hξ0
  have hntriv : ¬∃ n : ℕ, Complex.zetaZeroVal i.1 = -2 * (n + 1 : ℂ) := by
    rintro ⟨n, h⟩
    have hre := congrArg Complex.re h
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, add_re, natCast_re, one_re,
      zero_mul, sub_zero] at hre
    linarith [hstrip.1, Nat.cast_nonneg (α := ℝ) n]
  have hre_half : (Complex.zetaZeroVal i.1).re = 1 / 2 := hRH _ hζ0 hntriv hne1
  have hval_eq : Complex.zetaZeroVal i.1 = 1 / 2 + (zeroOrdinate i : ℂ) * I := by
    apply Complex.ext
    · simp [hre_half]
    · simp [zeroOrdinate_def]
  exact mem_range_riemannZetaCriticalLineOrdinate_iff.mpr ⟨i.2, hval_eq ▸ hζ0⟩

private noncomputable def distinctIdxOfUpperHalfZero (hRH : RiemannHypothesis)
    (i : Complex.UpperHalfZetaZeroIdx) : ℕ :=
  Classical.choose (exists_distinctZeroOrdinate_of_rh hRH i)

private lemma distinctZeroOrdinate_distinctIdxOfUpperHalfZero (hRH : RiemannHypothesis)
    (i : Complex.UpperHalfZetaZeroIdx) :
    distinctZeroOrdinate (distinctIdxOfUpperHalfZero hRH i) = zeroOrdinate i :=
  Classical.choose_spec (exists_distinctZeroOrdinate_of_rh hRH i)

private lemma zetaZeroSupport_eq_criticalLineZeroSupport
    (hRH : RiemannHypothesis) (i : Complex.UpperHalfZetaZeroIdx) :
    i.1.1 = criticalLineZeroSupport (distinctIdxOfUpperHalfZero hRH i) := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i.1
  have hξ0 := Complex.zetaEntireCompletion_zetaZeroVal i.1
  have hne1 : Complex.zetaZeroVal i.1 ≠ 1 := fun h ↦ by simp [h] at hstrip
  have hζ0 : riemannZeta (Complex.zetaZeroVal i.1) = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp hξ0
  have hntriv : ¬∃ n : ℕ, Complex.zetaZeroVal i.1 = -2 * (n + 1 : ℂ) := by
    rintro ⟨n, h⟩
    have hre := congrArg Complex.re h
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, add_re, natCast_re, one_re,
      zero_mul, sub_zero] at hre
    linarith [hstrip.1, Nat.cast_nonneg (α := ℝ) n]
  have hre_half : (Complex.zetaZeroVal i.1).re = 1 / 2 := hRH _ hζ0 hntriv hne1
  ext
  rw [← Complex.zetaZeroVal_def]
  apply Complex.ext
  · simp [criticalLineZeroSupport, hre_half]
  · simp only [criticalLineZeroSupport, riemannZetaCriticalLineZero_def, add_im, one_div, inv_im,
      im_ofNat, neg_zero, zero_div, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add]
    rw [← zeroOrdinate_def, ← distinctZeroOrdinate_distinctIdxOfUpperHalfZero hRH i,
      distinctZeroOrdinate_def]

/-- Under the Riemann hypothesis (explicit hypothesis form), `Complex.UpperHalfZetaZeroIdx`
decomposes into the disjoint union over `n : ℕ` of `Fin (distinctZeroMult n)` with ordinate
`distinctZeroOrdinate n`. -/
noncomputable def upperHalfZeroEquivSigmaDistinct (hRH : RiemannHypothesis) :
    Complex.UpperHalfZetaZeroIdx ≃ Σ n : ℕ, Fin (distinctZeroMult n) where
  toFun i :=
    ⟨distinctIdxOfUpperHalfZero hRH i,
      Fin.cast ((congrArg Complex.zetaZeroMult
        (zetaZeroSupport_eq_criticalLineZeroSupport hRH i)).trans
        (zetaZeroMult_criticalLineZeroSupport _)) i.1.2⟩
  invFun p := mkUpperHalfZeroIdx p.1 p.2
  left_inv i := by
    ext : 1
    rcases i with ⟨⟨ρ, j⟩, hi⟩
    have hsupp : ρ = criticalLineZeroSupport (distinctIdxOfUpperHalfZero hRH ⟨⟨ρ, j⟩, hi⟩) :=
      zetaZeroSupport_eq_criticalLineZeroSupport hRH ⟨⟨ρ, j⟩, hi⟩
    dsimp only [mkUpperHalfZeroIdx]
    ext : 1
    · exact hsupp.symm
    · dsimp only
      rw [Fin.heq_ext_iff]
      · simp
      · exact congrArg Complex.zetaZeroMult hsupp.symm
  right_inv p := by
    rcases p with ⟨n, j⟩
    have hn_eq : distinctIdxOfUpperHalfZero hRH (mkUpperHalfZeroIdx n j) = n := by
      apply strictMono_distinctZeroOrdinate.injective
      rw [distinctZeroOrdinate_distinctIdxOfUpperHalfZero, zeroOrdinate_mkUpperHalfZeroIdx]
    dsimp only [mkUpperHalfZeroIdx]
    ext
    · exact hn_eq
    · dsimp only
      rw [Fin.heq_ext_iff]
      · simp
      · exact congrArg distinctZeroMult hn_eq

@[simp]
theorem zeroOrdinate_upperHalfZeroEquivSigmaDistinct_symm (hRH : RiemannHypothesis)
    (p : Σ n : ℕ, Fin (distinctZeroMult n)) :
    zeroOrdinate ((upperHalfZeroEquivSigmaDistinct hRH).symm p) = distinctZeroOrdinate p.1 :=
  zeroOrdinate_mkUpperHalfZeroIdx p.1 p.2

/-- Under the Riemann hypothesis (explicit hypothesis form), `Complex.UpperHalfZetaZeroIdx`
admits a bijection to `Σ n : ℕ, Fin (distinctZeroMult n)` preserving zero ordinates. -/
theorem exists_upperHalfZeroEquivSigmaDistinct_of_rh (hRH : RiemannHypothesis) :
    ∃ e : Complex.UpperHalfZetaZeroIdx ≃ Σ n : ℕ, Fin (distinctZeroMult n),
      ∀ p, zeroOrdinate (e.symm p) = distinctZeroOrdinate p.1 :=
  ⟨upperHalfZeroEquivSigmaDistinct hRH,
    zeroOrdinate_upperHalfZeroEquivSigmaDistinct_symm hRH⟩

/-- `Complex.UpperHalfZetaZeroIdx` admits a bijection to `Σ n : ℕ, Fin (distinctZeroMult n)`
preserving zero ordinates (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem exists_upperHalfZeroEquivSigmaDistinct :
    ∃ e : Complex.UpperHalfZetaZeroIdx ≃ Σ n : ℕ, Fin (distinctZeroMult n),
      ∀ p, zeroOrdinate (e.symm p) = distinctZeroOrdinate p.1 :=
  exists_upperHalfZeroEquivSigmaDistinct_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Under the Riemann hypothesis (explicit hypothesis form), every positive zero ordinate is at
least $\gamma_1$. -/
theorem firstZeroOrdinate_le_zeroOrdinate_of_rh (hRH : RiemannHypothesis)
    (i : Complex.UpperHalfZetaZeroIdx) :
    firstZeroOrdinate ≤ zeroOrdinate i := by
  have h := zeroOrdinate_upperHalfZeroEquivSigmaDistinct_symm hRH
    (upperHalfZeroEquivSigmaDistinct hRH i)
  rw [Equiv.symm_apply_apply] at h
  rw [h, firstZeroOrdinate_def]
  exact strictMono_distinctZeroOrdinate.monotone (Nat.zero_le _)

/-- Every positive zero ordinate is at least $\gamma_1$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem firstZeroOrdinate_le_zeroOrdinate (i : Complex.UpperHalfZetaZeroIdx) :
    firstZeroOrdinate ≤ zeroOrdinate i :=
  firstZeroOrdinate_le_zeroOrdinate_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero i

/-- Unconditional summability of $\gamma^{-p}$ over all upper-half-plane nontrivial zeros
(counted with multiplicity) for every $p > 1$. -/
theorem summable_zeroOrdinate_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ (zeroOrdinate i) ^ (-p)) := by
  let S : Set Complex.UpperHalfZetaZeroIdx :=
    {i : Complex.UpperHalfZetaZeroIdx | zeroOrdinate i < 1}
  have hS_fin : S.Finite := by
    have hsub : Subtype.val '' S ⊆ {j : Complex.ZetaZeroIdx | ‖Complex.zetaZeroVal j‖ ≤ 2} := by
      rintro _ ⟨i, hi, rfl⟩
      have hstrip := Complex.zetaZeroVal_mem_criticalStrip i.1
      calc ‖Complex.zetaZeroVal i.1‖
          ≤ |(Complex.zetaZeroVal i.1).re| + |(Complex.zetaZeroVal i.1).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 := by
            rw [abs_of_pos hstrip.1, abs_of_pos i.2, ← zeroOrdinate_def]
            have : zeroOrdinate i < 1 := hi
            linarith [hstrip.2.1]
    exact ((Complex.finite_zetaZeroIdx_norm_le 2).subset hsub).of_finite_image
      Subtype.val_injective.injOn
  refine (summable_subtype_and_compl (s := S)).mp
    ⟨hS_fin.summable (f := fun i ↦ (zeroOrdinate i) ^ (-p)), ?_⟩
  have hsum_all := Complex.summable_zetaZeroVal_norm_rpow hp
  have hsum_pos :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ ‖Complex.zetaZeroVal i.1‖ ^ (-p)) :=
    hsum_all.subtype _
  have hsum_sub :
      Summable (fun i : (Sᶜ : Set Complex.UpperHalfZetaZeroIdx) ↦
        ‖Complex.zetaZeroVal i.1.1‖ ^ (-p)) :=
    hsum_pos.subtype _
  refine (hsum_sub.mul_left (2 ^ p)).of_nonneg_of_le
    (fun i ↦ Real.rpow_nonneg (zeroOrdinate_pos i.1).le _) (fun i ↦ ?_)
  have him_ge : 1 ≤ zeroOrdinate i.1 := not_lt.mp i.2
  have him_pos : 0 < zeroOrdinate i.1 := zero_lt_one.trans_le him_ge
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i.1.1
  have hnorm_le : ‖Complex.zetaZeroVal i.1.1‖ ≤ 2 * zeroOrdinate i.1 := by
    calc ‖Complex.zetaZeroVal i.1.1‖
        ≤ |(Complex.zetaZeroVal i.1.1).re| + |(Complex.zetaZeroVal i.1.1).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * zeroOrdinate i.1 := by
          rw [abs_of_pos hstrip.1, abs_of_pos i.1.2, ← zeroOrdinate_def]
          linarith [hstrip.2.1]
  have hnorm_pos : 0 < ‖Complex.zetaZeroVal i.1.1‖ :=
    norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i.1.1)
  have hnorm_rpow : (2 * zeroOrdinate i.1) ^ (-p) ≤ ‖Complex.zetaZeroVal i.1.1‖ ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by linarith)
  have h2_eq : (zeroOrdinate i.1) ^ (-p) = 2 ^ p * (2 * zeroOrdinate i.1) ^ (-p) := by
    rw [Real.mul_rpow zero_le_two him_pos.le, Real.rpow_neg zero_le_two, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two p).ne', one_mul]
  rw [h2_eq]
  exact mul_le_mul_of_nonneg_left hnorm_rpow (Real.rpow_nonneg zero_le_two p)

/-- Unconditional absolute convergence of the complex secondary zeta series for
$\mathrm{Re}(s) > 1$. -/
theorem summable_secondaryZeta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ ((zeroOrdinate i : ℂ) ^ s)⁻¹) := by
  refine (summable_zeroOrdinate_rpow hs).of_norm_bounded fun i ↦ ?_
  rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos (zeroOrdinate_pos i),
    Real.rpow_neg (zeroOrdinate_pos i).le]

/-- Compatibility of `secondaryZeta` and `secondaryZetaReal` along the real axis. -/
theorem secondaryZeta_ofReal (s : ℝ) :
    secondaryZeta (s : ℂ) = (secondaryZetaReal s : ℂ) := by
  rw [secondaryZeta_def, secondaryZetaReal_def, Complex.ofReal_tsum]
  congr 1
  ext i
  rw [← Complex.ofReal_cpow (zeroOrdinate_pos i).le, ← Complex.ofReal_inv,
    Real.rpow_neg (zeroOrdinate_pos i).le]

end Papers.arxiv_2610_19175
