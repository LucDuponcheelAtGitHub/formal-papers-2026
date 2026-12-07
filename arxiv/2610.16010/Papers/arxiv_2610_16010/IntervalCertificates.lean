module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian
   Zuniga-Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
import Papers.arxiv_2610_16010.WeightExpansions
import Papers.arxiv_2610_16010.PrimeKernelCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Certified Interval Arithmetic Evaluators and Soundness Theorems

This module provides computable `ScaledInterval` evaluators and adaptive subdivision checkers
using pure integer fixed-point arithmetic (for fast kernel reduction via `decide`), together with
real-analysis soundness proofs under standard Lean axioms, for the numerical verifications in
Section 6 of Trudgian and Zuniga-Alterman (`arXiv:2610.16010v2`):

1. Certified enclosures of $\exp(-x)$ (`expNegPointSI`, `expNegIntervalSI`).
2. Certified enclosures of $\log(1 + u)$ and $\log(1 + u) - u$ (`log1pAtanhSI`, `log1pSubSI`,
   `log_two_mem_SI`).
3. Certified positivity of $\Delta_{\mathbb{C}}$ and $\Delta_{\mathbb{R}}$
   (`checkDeltaCPos`, `checkDeltaRPos`, `deltaC_pos_of_cert`, `deltaR_pos_of_cert`).
4. Certified positivity of $W_\theta(x)$ (`checkWThetaPos`, `wTheta_pos_of_cert`) and
   nonnegativity of $S_N(t)$ on compact intervals via adaptive second-order secant bisection
   (`checkPartialPrimeSumAdaptive`, `partialPrimeSum_nonneg_of_adaptive_cert`).
5. Certified nonpositivity of $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$ on compact
   rectangles $[b_0, b_1] \times [\gamma_0, \gamma_1]$ via adaptive 2D monotonicity/MVT
   bisection in $(\beta, y = \gamma^2)$ (`checkOmegaAdaptive`,
   `omegaWeightSq_nonpos_of_adaptive_cert`, `omegaWeight_nonpos_of_adaptive_cert`).

## Main declarations

* `Papers.arxiv_2610_16010.siOfFrac`, `Papers.arxiv_2610_16010.expNegSI`,
  `Papers.arxiv_2610_16010.expNegPointSI`, `Papers.arxiv_2610_16010.expNegIntervalSI`,
  `Papers.arxiv_2610_16010.mem_expNegSI`, `Papers.arxiv_2610_16010.mem_expNegIntervalSI`.
* `Papers.arxiv_2610_16010.log1pAtanhSI`, `Papers.arxiv_2610_16010.log1pSubSI`,
  `Papers.arxiv_2610_16010.mem_log1pAtanhSI`, `Papers.arxiv_2610_16010.mem_log1pSubSI`,
  `Papers.arxiv_2610_16010.log_two_mem_SI`.
* `Papers.arxiv_2610_16010.deltaCFiniteSumSI`, `Papers.arxiv_2610_16010.checkDeltaCPos`,
  `Papers.arxiv_2610_16010.checkDeltaRPos`, `Papers.arxiv_2610_16010.deltaC_pos_of_cert`,
  `Papers.arxiv_2610_16010.deltaR_pos_of_cert`.
* `Papers.arxiv_2610_16010.wThetaPointSI`, `Papers.arxiv_2610_16010.checkWThetaPos`,
  `Papers.arxiv_2610_16010.wTheta_pos_of_cert`,
  `Papers.arxiv_2610_16010.partialPrimeSumPointSI`,
  `Papers.arxiv_2610_16010.partialPrimeSumDeriv2SI`,
  `Papers.arxiv_2610_16010.checkPartialPrimeSumAdaptive`,
  `Papers.arxiv_2610_16010.partialPrimeSum_nonneg_of_adaptive_cert`.
* `Papers.arxiv_2610_16010.phiWeight0Sq`, `Papers.arxiv_2610_16010.phiWeightSq`,
  `Papers.arxiv_2610_16010.omegaWeightSq`, `Papers.arxiv_2610_16010.omegaWeightSqPointSI`,
  `Papers.arxiv_2610_16010.checkOmegaAdaptive`,
  `Papers.arxiv_2610_16010.omegaWeightSq_nonpos_of_adaptive_cert`,
  `Papers.arxiv_2610_16010.omegaWeight_nonpos_of_adaptive_cert`.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v5.tex`), Section 6
and Section 7: rigorous interval-arithmetic verification engines for
$\Delta_{\mathbb{C}}$, $\Delta_{\mathbb{R}}$, $W_\theta$, $S_{Kv}$, and
$\Omega_{\boldsymbol{\sigma}}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

/-! ### Computable `ScaledInterval` primitives (pure `ℤ`/`ℕ` kernel arithmetic) -/

/-- Outward-rounded scaled interval enclosing an integer fraction `p / q` (`q > 0`). -/
@[expose] def siOfFrac (S : ℕ) (p : ℤ) (q : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (p * S) q, ScaledInterval.ceilDiv (p * S) q⟩

/-- Exact scaled singleton interval enclosing `k / S`. -/
@[expose] def siPoint (k : ℤ) : ScaledInterval := ⟨k, k⟩

/-- Outward-rounded division of a scaled interval by a positive natural number. -/
@[expose] def siDivNat (I : ScaledInterval) (n : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv I.lo n, ScaledInterval.ceilDiv I.hi n⟩

/-- Exact multiplication of a scaled interval by an integer constant. -/
@[expose] def siScaleInt (k : ℤ) (I : ScaledInterval) : ScaledInterval :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- Repeated squaring `I ^ (2 ^ p)` of a scaled interval. -/
@[expose] def siPow2Pow (S : ℕ) (I : ScaledInterval) : ℕ → ScaledInterval
  | 0 => I
  | p + 1 => siPow2Pow S (I.sq S) p

/-- Horner evaluation of a polynomial with scaled-interval coefficients (constant term first). -/
@[expose] def siPolyHorner (S : ℕ) (X : ScaledInterval) : List ScaledInterval → ScaledInterval
  | [] => ScaledInterval.ofInt S 0
  | [c] => c
  | c :: rest => c.add (X.mul S (siPolyHorner S X rest))

/-- Auxiliary coefficient shift for formal differentiation of a scaled-interval polynomial. -/
@[expose] def siPolyDerivAux (k : ℕ) : List ScaledInterval → List ScaledInterval
  | [] => []
  | c :: rest => siScaleInt (k : ℤ) c :: siPolyDerivAux (k + 1) rest

/-- Formal derivative of a scaled-interval polynomial (constant term first). -/
@[expose] def siPolyDeriv : List ScaledInterval → List ScaledInterval
  | [] => []
  | _ :: rest => siPolyDerivAux 1 rest

/-! ### Computable certified `exp(-x)` -/

/-- Horner evaluator for the alternating Taylor sum
$\sum_{k=0}^{d} \frac{(j-1)!}{(j-1+k)!}(-r)^k$ of $\exp(-r)$. -/
@[expose] def expNegHorner (S : ℕ) (R : ScaledInterval) : ℕ → ℕ → ScaledInterval
  | 0, _ => ScaledInterval.ofInt S 1
  | d + 1, j =>
    (ScaledInterval.ofInt S 1).sub (siDivNat (R.mul S (expNegHorner S R d (j + 1))) j)

/-- Certified scaled-interval enclosure of $\exp(-x)$ for a scaled interval $X$ enclosing a
nonnegative real $x \ge 0$, using range reduction $x / 64$ (6 squarings) and degree-12/13
alternating Taylor bounds. -/
@[expose] def expNegSI (S : ℕ) (X : ScaledInterval) : ScaledInterval :=
  let R := siDivNat X 64
  let loIv := expNegHorner S R 13 1
  let hiIv := expNegHorner S R 12 1
  let base : ScaledInterval := ⟨Max.max 0 loIv.lo, hiIv.hi⟩
  siPow2Pow S base 6

/-- Certified scaled-interval enclosure of $\exp(-p / q)$ for $p \ge 0, q > 0$. -/
@[expose] def expNegPointSI (S : ℕ) (p : ℤ) (q : ℕ) : ScaledInterval :=
  expNegSI S (siOfFrac S p q)

/-- Certified scaled-interval enclosure of $\exp(-x)$ for $x$ in the scaled interval
$[X.\mathrm{lo}/S, X.\mathrm{hi}/S]$ with $X.\mathrm{lo} \ge 0$, exploiting antitonicity of
$x \mapsto \exp(-x)$. -/
@[expose] def expNegIntervalSI (S : ℕ) (X : ScaledInterval) : ScaledInterval :=
  ⟨(expNegSI S (siPoint X.hi)).lo, (expNegSI S (siPoint X.lo)).hi⟩

/-! ### Computable certified `log(1 + u)` and `log(1 + u) - u` -/

/-- Horner evaluator for $\sum_{k=0}^{m-1} (v^2)^k / (2(k + \mathrm{shift}) + 1)$. -/
@[expose] def atanhSeriesSI (S : ℕ) (V2 : ScaledInterval) : ℕ → ℕ → ScaledInterval
  | 0, _ => ScaledInterval.ofInt S 0
  | m + 1, shift =>
    let term := siDivNat (ScaledInterval.ofInt S 1) (2 * shift + 1)
    term.add (V2.mul S (atanhSeriesSI S V2 m (shift + 1)))

/-- Certified scaled-interval enclosure of $\log(1 + u)$ for a scaled interval $U$ enclosing
$u > -1$, using $m$ terms of the $\mathrm{atanh}$ series at $v = u / (2 + u)$. -/
@[expose] def log1pAtanhSI (S m : ℕ) (U : ScaledInterval) : Option ScaledInterval := do
  let V ← U.div? S ((ScaledInterval.ofInt S 2).add U)
  let V2 := V.sq S
  let denom := (ScaledInterval.ofInt S 1).sub V2
  if denom.lo ≤ 0 then none
  else
    let main := siScaleInt 2 (V.mul S (atanhSeriesSI S V2 m 0))
    let Vabs := V.abs
    let errNum := siDivNat (siScaleInt 2 (Vabs.pow S (2 * m + 1))) (2 * m + 1)
    let err ← errNum.div? S denom
    some ⟨main.lo - err.hi, main.hi + err.hi⟩

/-- Certified scaled-interval enclosure of $\log(1 + u) - u$ for a scaled interval $U$ enclosing
$u > -1$, eliminating $O(u)$ cancellation via $v = u / (2 + u)$ and $2v - u = -uv$. -/
@[expose] def log1pSubSI (S m : ℕ) (U : ScaledInterval) : Option ScaledInterval := do
  let V ← U.div? S ((ScaledInterval.ofInt S 2).add U)
  let V2 := V.sq S
  let denom := (ScaledInterval.ofInt S 1).sub V2
  if denom.lo ≤ 0 then none
  else
    let series := siScaleInt 2 ((V.mul S V2).mul S (atanhSeriesSI S V2 m 1))
    let main := (U.mul S V).neg.add series
    let Vabs := V.abs
    let errNum := siDivNat (siScaleInt 2 (Vabs.pow S (2 * m + 3))) (2 * m + 3)
    let err ← errNum.div? S denom
    some ⟨main.lo - err.hi, main.hi + err.hi⟩

/-! ### Computable certified `deltaC` and `deltaR` -/

/-- Certified scaled-interval enclosure of the $n$-th unshifted summand
`deltaCUnshiftedTerm a₀ a₁ a₂ n` given scaled enclosures `a₀I, a₁I, a₂I`. -/
@[expose] def deltaCUnshiftedTermSI (S m : ℕ) (a₀I dI d2I a₂I : ScaledInterval) (n : ℕ) :
    Option ScaledInterval := do
  let nI := ScaledInterval.ofInt S (n : ℤ)
  let uI ← dI.div? S (a₀I.add nI)
  let logSub ← log1pSubSI S m uI
  let a2nSq := (a₂I.add nI).sq S
  let quad ← d2I.div? S (siScaleInt 2 a2nSq)
  some (logSub.neg.sub quad)

/-- Recursive accumulation of the first `N` shifted summands of $\Delta_{\mathbb{C}}$. -/
@[expose]
def deltaCSumAux (S m : ℕ) (σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI : ScaledInterval) (etaZero : Bool) :
    ℕ → ScaledInterval → Option ScaledInterval
  | 0, acc => some acc
  | n + 1, acc => do
    let t1 ← deltaCUnshiftedTermSI S m σ₀I dI d2I σ₂I n
    let term ←
      if etaZero then some t1
      else do
        let t2 ← deltaCUnshiftedTermSI S m σ₀hI dI d2I σ₂hI n
        some (t1.sub (ηI.mul S t2))
    deltaCSumAux S m σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI etaZero n (acc.add term)

/-- Certified scaled-interval enclosure of the truncated `deltaC` lower bound from
`deltaC_tail_lower_bound` with `N` terms and `atanh` degree `m`. -/
@[expose] def deltaCFiniteSumSI (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N : ℕ) :
    Option ScaledInterval := do
  let dI := σ₁I.sub σ₀I
  let d2I := dI.sq S
  let d3I := d2I.mul S dI
  let σ₀hI := σ₀I.add hI
  let σ₂hI := σ₂I.add hI
  let etaZero := decide (ηI.lo = 0 ∧ ηI.hi = 0)
  let sumIv ← deltaCSumAux S m σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI etaZero N (ScaledInterval.ofInt S 0)
  let aI := σ₀I.add (ScaledInterval.ofInt S ((N : ℤ) - 1))
  let a2I := aI.sq S
  let a3I := a2I.mul S aI
  let omEta := (ScaledInterval.ofInt S 1).sub ηI
  let tail1 ← (omEta.mul S d3I).div? S (siScaleInt 6 a2I)
  let tail2 ← ((ηI.mul S d3I).mul S hI).div? S (siScaleInt 3 a3I)
  some ((sumIv.sub tail1).sub tail2)

/-- Decidable certificate checking $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
@[expose] def checkDeltaCPos (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N : ℕ) : Bool :=
  match deltaCFiniteSumSI S m σ₀I σ₁I σ₂I hI ηI N with
  | some I => I.isPos
  | none => false

/-- Decidable certificate checking $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$ via
$\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) =
\Delta_{\mathbb{C}}(\boldsymbol{\sigma}/2; h/2, \eta)$. -/
@[expose] def checkDeltaRPos (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N : ℕ) : Bool :=
  checkDeltaCPos S m (siDivNat σ₀I 2) (siDivNat σ₁I 2) (siDivNat σ₂I 2) (siDivNat hI 2) ηI N

/-! ### Computable certified `wTheta` and `partialPrimeSum` -/

/-- Certified scaled-interval enclosure of $W_\theta(x)$ given scaled enclosures `θI, xI`. -/
@[expose] def wThetaPointSI (S : ℕ) (θI xI : ScaledInterval) : ScaledInterval :=
  let one := ScaledInterval.ofInt S 1
  let e1 := expNegSI S xI
  let e2 := expNegSI S (θI.mul S xI)
  let halfX2 := siDivNat (xI.sq S) 2
  ((xI.sub one).add e1).sub (halfX2.mul S e2)

/-- Decidable certificate checking $W_\theta(x) > 0$. -/
@[expose] def checkWThetaPos (S : ℕ) (θI xI : ScaledInterval) : Bool :=
  (wThetaPointSI S θI xI).isPos

/-- Inner accumulator for `partialPrimeSumPointSI` using multiplicative exponential powers
$(e^{-at})^{m+1}$ so only four exponential evaluations are performed per point $t$. -/
@[expose] def partialPrimeSumPointAux (S : ℕ) (dI tI ηI ea0B ehB edB ethdB : ScaledInterval)
    (hZero : Bool) : ℕ → ℕ → ScaledInterval → ScaledInterval → ScaledInterval → ScaledInterval →
      ScaledInterval → ScaledInterval
  | 0, _, _, _, _, _, acc => acc
  | rem + 1, k, ea0, eh, ed, ethd, acc =>
    let one := ScaledInterval.ofInt S 1
    let ea0' := ea0.mul S ea0B
    let eh' := if hZero then one else eh.mul S ehB
    let ed' := ed.mul S edB
    let ethd' := ethd.mul S ethdB
    let pm := siDivNat (ea0'.mul S (one.sub (ηI.mul S eh'))) k
    let xSI := (siScaleInt (k : ℤ) dI).mul S tI
    let halfX2 := siDivNat (xSI.sq S) 2
    let w0 := ((xSI.sub one).add ed').sub (halfX2.mul S ethd')
    partialPrimeSumPointAux S dI tI ηI ea0B ehB edB ethdB hZero rem (k + 1)
      ea0' eh' ed' ethd' (acc.add (pm.mul S w0))

/-- Certified scaled-interval enclosure of `partialPrimeSum σ h η N t` at a scaled interval
`tI` enclosing $t \ge 0$. -/
@[expose] def partialPrimeSumPointSI (S : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N : ℕ)
    (tI : ScaledInterval) : ScaledInterval :=
  let one := ScaledInterval.ofInt S 1
  let dI := σ₁I.sub σ₀I
  let tdI := σ₂I.sub σ₀I
  let hZero := decide (hI.lo = 0 ∧ hI.hi = 0)
  let ea0B := expNegIntervalSI S (σ₀I.mul S tI)
  let ehB := if hZero then one else expNegIntervalSI S (hI.mul S tI)
  let edB := expNegIntervalSI S (dI.mul S tI)
  let ethdB := expNegIntervalSI S (tdI.mul S tI)
  partialPrimeSumPointAux S dI tI ηI ea0B ehB edB ethdB hZero N 1
    one one one one (ScaledInterval.ofInt S 0)

/-- Inner accumulator for the second derivative enclosure of `partialPrimeSum` on `tI`. -/
@[expose] def partialPrimeSumDeriv2Aux (S : ℕ) (dI tI thetaI s0I s02I ηI etahI twoS0hI
    ea0B ehB edB ethdB : ScaledInterval) (hZero : Bool) :
    ℕ → ℕ → ScaledInterval → ScaledInterval → ScaledInterval → ScaledInterval →
      ScaledInterval → ScaledInterval
  | 0, _, _, _, _, _, acc => acc
  | rem + 1, k, ea0, eh, ed, ethd, acc =>
    let one := ScaledInterval.ofInt S 1
    let ea0' := ea0.mul S ea0B
    let eh' := if hZero then one else eh.mul S ehB
    let ed' := ed.mul S edB
    let ethd' := ethd.mul S ethdB
    let oneSubEh := one.sub (ηI.mul S eh')
    let ea0h := ea0'.mul S eh'
    let ea0OneSub := ea0'.mul S oneSubEh
    let pm := siDivNat ea0OneSub k
    let pm1 := (s0I.mul S ea0OneSub).neg.add (etahI.mul S ea0h)
    let pm2 := siScaleInt (k : ℤ)
      ((s02I.mul S ea0OneSub).sub (etahI.mul S (twoS0hI.mul S ea0h)))
    let dkI := siScaleInt (k : ℤ) dI
    let xSI := dkI.mul S tI
    let thx := thetaI.mul S xSI
    let w0 := ((xSI.sub one).add ed').sub ((siDivNat (xSI.sq S) 2).mul S ethd')
    let w1 := (one.sub ed').sub ((xSI.mul S (one.sub (siDivNat thx 2))).mul S ethd')
    let w2 := ed'.sub (((one.sub (siScaleInt 2 thx)).add (siDivNat (thx.sq S) 2)).mul S ethd')
    let qm1 := dkI.mul S w1
    let qm2 := (dkI.sq S).mul S w2
    let term := ((pm2.mul S w0).add (siScaleInt 2 (pm1.mul S qm1))).add (pm.mul S qm2)
    partialPrimeSumDeriv2Aux S dI tI thetaI s0I s02I ηI etahI twoS0hI
      ea0B ehB edB ethdB hZero rem (k + 1) ea0' eh' ed' ethd' (acc.add term)

/-- Certified scaled-interval enclosure of the second derivative of `partialPrimeSum σ h η N`
over $t$ in `tI` (`tI.lo ≥ 0`). -/
@[expose] def partialPrimeSumDeriv2SI (S : ℕ) (σ₀I σ₁I σ₂I hI ηI thetaI : ScaledInterval) (N : ℕ)
    (tI : ScaledInterval) : ScaledInterval :=
  let one := ScaledInterval.ofInt S 1
  let dI := σ₁I.sub σ₀I
  let tdI := σ₂I.sub σ₀I
  let hZero := decide (hI.lo = 0 ∧ hI.hi = 0)
  let s02I := σ₀I.sq S
  let etahI := ηI.mul S hI
  let twoS0hI := (siScaleInt 2 σ₀I).add hI
  let ea0B := expNegIntervalSI S (σ₀I.mul S tI)
  let ehB := if hZero then one else expNegIntervalSI S (hI.mul S tI)
  let edB := expNegIntervalSI S (dI.mul S tI)
  let ethdB := expNegIntervalSI S (tdI.mul S tI)
  partialPrimeSumDeriv2Aux S dI tI thetaI σ₀I s02I ηI etahI twoS0hI
    ea0B ehB edB ethdB hZero N 1 one one one one (ScaledInterval.ofInt S 0)

/-- Single-subinterval second-order secant check for `partialPrimeSum ≥ 0` on `[a / S, b / S]`. -/
@[expose] def checkPartialPrimeSumSub (S : ℕ) (σ₀I σ₁I σ₂I hI ηI thetaI : ScaledInterval) (N : ℕ)
    (a b : ℤ) (va vb : ScaledInterval) : Bool :=
  let d2 := partialPrimeSumDeriv2SI S σ₀I σ₁I σ₂I hI ηI thetaI N ⟨a, b⟩
  let mPos := d2.posPart
  let wI := siPoint (b - a)
  let err := siDivNat (mPos.mul S (wI.sq S)) 8
  ((va.min vb).sub err).isNonneg

/-- Recursive adaptive bisection helper for `partialPrimeSum ≥ 0` on `[a / S, b / S]`. -/
@[expose]
def checkPartialPrimeSumAdaptiveAux (S : ℕ) (σ₀I σ₁I σ₂I hI ηI thetaI : ScaledInterval) (N : ℕ) :
    ℕ → ℤ → ℤ → ScaledInterval → ScaledInterval → Bool
  | 0, a, b, va, vb => checkPartialPrimeSumSub S σ₀I σ₁I σ₂I hI ηI thetaI N a b va vb
  | fuel + 1, a, b, va, vb =>
    if checkPartialPrimeSumSub S σ₀I σ₁I σ₂I hI ηI thetaI N a b va vb then true
    else
      let mid := (a + b) / 2
      let vm := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint mid)
      checkPartialPrimeSumAdaptiveAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a mid va vm &&
        checkPartialPrimeSumAdaptiveAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel mid b vm vb

/-- Decidable adaptive checker verifying `partialPrimeSum σ h η N t ≥ 0` for all
$t \in [a / S, b / S]$. -/
@[expose] def checkPartialPrimeSumAdaptive (S : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N fuel : ℕ)
    (a b : ℤ) : Bool :=
  match (σ₂I.sub σ₀I).div? S (σ₁I.sub σ₀I) with
  | none => false
  | some thetaI =>
    let va := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint a)
    let vb := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint b)
    checkPartialPrimeSumAdaptiveAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a b va vb

/-- Inner accumulator for the cancellation-free Taylor enclosure of the second derivative of
`partialPrimeSum` on `tI`, eliminating small-$x$ cancellation in $W_\theta, W_\theta', W_\theta''$
via alternating Taylor bounds for $\exp(-x)$ and $\exp(-\theta x)$. -/
@[expose]
def partialPrimeSumDeriv2TaylorAux (S : ℕ) (dI tI thetaI th3m1 c1 c2 c3 s0I s02I ηI etahI twoS0hI
    ea0B ehB : ScaledInterval) (hZero : Bool) :
    ℕ → ℕ → ScaledInterval → ScaledInterval → ScaledInterval → ScaledInterval
  | 0, _, _, _, acc => acc
  | rem + 1, k, ea0, eh, acc =>
    let one := ScaledInterval.ofInt S 1
    let ea0' := ea0.mul S ea0B
    let eh' := if hZero then one else eh.mul S ehB
    let oneSubEh := one.sub (ηI.mul S eh')
    let ea0h := ea0'.mul S eh'
    let ea0OneSub := ea0'.mul S oneSubEh
    let pm := siDivNat ea0OneSub k
    let pm1 := (s0I.mul S ea0OneSub).neg.add (etahI.mul S ea0h)
    let pm2 := siScaleInt (k : ℤ)
      ((s02I.mul S ea0OneSub).sub (etahI.mul S (twoS0hI.mul S ea0h)))
    let dkI := siScaleInt (k : ℤ) dI
    let xSI := dkI.mul S tI
    let x2 := xSI.sq S
    let x3 := x2.mul S xSI
    let x4 := x2.sq S
    let u := thetaI.mul S xSI
    let u2 := u.sq S
    let u3 := u2.mul S u
    let u4 := u2.sq S
    let r4 : ScaledInterval := ⟨0, (siDivNat x4 24).hi⟩
    let r2u : ScaledInterval := ⟨0, (siDivNat u2 2).hi⟩
    let r3u : ScaledInterval := ⟨0, (siDivNat u3 6).hi⟩
    let w0 := ((siDivNat (x3.mul S th3m1) 6).add r4).sub ((siDivNat x2 2).mul S r2u)
    let w1 := ((((siDivNat (x2.mul S th3m1) 2).add (x3.mul S c1)).add
      (siDivNat (xSI.mul S u3) 4)).sub r4).add
      ((xSI.mul S (one.sub (siDivNat u 2))).mul S r3u)
    let w2 := (((((xSI.mul S th3m1).add (x2.mul S c2)).add (x3.mul S c3)).sub
      (siDivNat u4 4)).add r4).add
      ((((one.sub (siScaleInt 2 u)).add (siDivNat u2 2))).mul S r3u)
    let qm1 := dkI.mul S w1
    let qm2 := (dkI.sq S).mul S w2
    let term := ((pm2.mul S w0).add (siScaleInt 2 (pm1.mul S qm1))).add (pm.mul S qm2)
    partialPrimeSumDeriv2TaylorAux S dI tI thetaI th3m1 c1 c2 c3 s0I s02I ηI etahI twoS0hI
      ea0B ehB hZero rem (k + 1) ea0' eh' (acc.add term)

/-- Certified cancellation-free Taylor scaled-interval enclosure of the second derivative of
`partialPrimeSum σ h η N` over $t$ in `tI` (`tI.lo ≥ 0`). -/
@[expose] def partialPrimeSumDeriv2TaylorSI (S : ℕ) (σ₀I σ₁I hI ηI thetaI : ScaledInterval) (N : ℕ)
    (tI : ScaledInterval) : ScaledInterval :=
  let one := ScaledInterval.ofInt S 1
  let dI := σ₁I.sub σ₀I
  let hZero := decide (hI.lo = 0 ∧ hI.hi = 0)
  let s02I := σ₀I.sq S
  let etahI := ηI.mul S hI
  let twoS0hI := (siScaleInt 2 σ₀I).add hI
  let ea0B := expNegIntervalSI S (σ₀I.mul S tI)
  let ehB := if hZero then one else expNegIntervalSI S (hI.mul S tI)
  let th3m1 := (siScaleInt 3 thetaI).sub one
  let th2 := thetaI.sq S
  let th3 := th2.mul S thetaI
  let c1 := (siDivNat one 6).sub th2
  let c2 := (siDivNat one 2).sub (siScaleInt 3 th2)
  let c3 := (siDivNat (siScaleInt 3 th3) 2).sub (siDivNat one 6)
  partialPrimeSumDeriv2TaylorAux S dI tI thetaI th3m1 c1 c2 c3 σ₀I s02I ηI etahI twoS0hI
    ea0B ehB hZero N 1 one one (ScaledInterval.ofInt S 0)

/-- Single-subinterval second-order secant check for `partialPrimeSum ≥ 0` on `[a / S, b / S]`
using the cancellation-free Taylor second-derivative enclosure. -/
@[expose] def checkPartialPrimeSumTaylorSub (S : ℕ) (σ₀I σ₁I hI ηI thetaI : ScaledInterval) (N : ℕ)
    (a b : ℤ) (va vb : ScaledInterval) : Bool :=
  let d2 := partialPrimeSumDeriv2TaylorSI S σ₀I σ₁I hI ηI thetaI N ⟨a, b⟩
  let mPos := d2.posPart
  let wI := siPoint (b - a)
  let err := siDivNat (mPos.mul S (wI.sq S)) 8
  ((va.min vb).sub err).isNonneg

/-- Recursive adaptive bisection helper for `partialPrimeSum ≥ 0` on `[a / S, b / S]` using the
cancellation-free Taylor second-derivative enclosure. -/
@[expose]
def checkPartialPrimeSumAdaptiveTaylorAux (S : ℕ) (σ₀I σ₁I σ₂I hI ηI thetaI : ScaledInterval)
    (N : ℕ) : ℕ → ℤ → ℤ → ScaledInterval → ScaledInterval → Bool
  | 0, a, b, va, vb => checkPartialPrimeSumTaylorSub S σ₀I σ₁I hI ηI thetaI N a b va vb
  | fuel + 1, a, b, va, vb =>
    if checkPartialPrimeSumTaylorSub S σ₀I σ₁I hI ηI thetaI N a b va vb then true
    else
      let mid := (a + b) / 2
      let vm := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint mid)
      checkPartialPrimeSumAdaptiveTaylorAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a mid va vm &&
        checkPartialPrimeSumAdaptiveTaylorAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel mid b vm vb

/-- Decidable adaptive checker verifying `partialPrimeSum σ h η N t ≥ 0` for all
$t \in [a / S, b / S]$ using the cancellation-free Taylor second-derivative enclosure. -/
@[expose]
def checkPartialPrimeSumAdaptiveTaylor (S : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N fuel : ℕ)
    (a b : ℤ) : Bool :=
  match (σ₂I.sub σ₀I).div? S (σ₁I.sub σ₀I) with
  | none => false
  | some thetaI =>
    let va := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint a)
    let vb := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint b)
    checkPartialPrimeSumAdaptiveTaylorAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a b va vb

/-! ### Computable certified 2D `omegaWeightSq ≤ 0` -/

/-- Monotone scaled-interval enclosure of $1 / (a^2 + y)$ on $A \times Y$ ($A.\mathrm{lo} \ge 0$,
$Y.\mathrm{lo} > 0$). -/
@[expose] def siMonR? (S : ℕ) (A Y : ScaledInterval) : Option ScaledInterval :=
  (ScaledInterval.ofInt S 1).div? S ((A.sq S).add Y)

/-- Monotone scaled-interval enclosure of $y / (a^2 + y) = 1 / (1 + a^2 / y)$ on $A \times Y$
($A.\mathrm{lo} \ge 0$, $Y.\mathrm{lo} > 0$). -/
@[expose] def siMonQ? (S : ℕ) (A Y : ScaledInterval) : Option ScaledInterval := do
  let a2DivY ← (A.sq S).div? S Y
  (ScaledInterval.ofInt S 1).div? S ((ScaledInterval.ofInt S 1).add a2DivY)

/-- Cancellation-free point enclosure of $\Phi_0(\beta, y)$ at scaled intervals `bI, yI`. -/
@[expose]
def phiWeight0SqPointSI (S m : ℕ) (σ₀I σ₁I σ₂I bI yI : ScaledInterval) : Option ScaledInterval := do
  let aI := σ₀I.sub bI
  let cI := σ₂I.sub bI
  let DI := σ₁I.sub σ₀I
  let a2 := aI.sq S
  let c2 := cI.sq S
  let D2 := DI.sq S
  let Da := a2.add yI
  let Dc := c2.add yI
  let u₀ ← ((siScaleInt 2 (aI.mul S DI)).add D2).div? S Da
  let t1 ← log1pSubSI S m u₀
  let num2 := D2.mul S ((((siScaleInt 3 c2).sub a2).mul S yI).add (c2.mul S (a2.add c2)))
  let t2 ← num2.div? S (Da.mul S (Dc.sq S))
  some (t1.add t2)

/-- Cancellation-free point enclosure of $\Phi_0(\beta, y) - \Phi_0(\beta - h, y)$ with $h$
factored out explicitly. -/
@[expose] def phiWeight0DiffPointSI (S m : ℕ) (σ₀I σ₁I σ₂I hI bI yI : ScaledInterval) :
    Option ScaledInterval :=
  if hI.lo = 0 ∧ hI.hi = 0 then some (ScaledInterval.ofInt S 0)
  else do
    let aI := σ₀I.sub bI
    let cI := σ₂I.sub bI
    let DI := σ₁I.sub σ₀I
    let ahI := aI.add hI
    let chI := cI.add hI
    let a2 := aI.sq S; let ah2 := ahI.sq S; let c2 := cI.sq S; let ch2 := chI.sq S
    let Da := a2.add yI; let Dah := ah2.add yI; let DahD := ((ahI.add DI).sq S).add yI
    let Dc := c2.add yI; let Dch := ch2.add yI
    let aah := aI.mul S ahI
    let aSum := aI.add ahI
    let udNum := (hI.mul S DI).mul S
      (((siScaleInt 2 aah).add (DI.mul S aSum)).sub (siScaleInt 2 yI))
    let ud ← udNum.div? S (Da.mul S DahD)
    let t1 ← log1pSubSI S m ud
    let hD2 := hI.mul S (DI.sq S)
    let num2 := hD2.mul S
      ((aSum.mul S Dah).sub (((siScaleInt 2 aah).sub (siScaleInt 2 yI)).mul S
        ((siScaleInt 2 ahI).add DI)))
    let t2 ← num2.div? S ((Da.mul S Dah).mul S DahD)
    let num3 := (hD2.mul S (cI.add chI)).mul S
      (((c2.mul S ch2).sub ((c2.add ch2).mul S yI)).sub (siScaleInt 3 (yI.sq S)))
    let t3 ← num3.div? S ((Dc.sq S).mul S (Dch.sq S))
    some ((t1.add t2).add t3)

/-- Cancellation-free point enclosure of `phiWeightSq σ b y h η`. -/
@[expose] def phiWeightSqPointSI (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI bI yI : ScaledInterval) :
    Option ScaledInterval := do
  let p0 ← phiWeight0SqPointSI S m σ₀I σ₁I σ₂I bI yI
  if ηI.lo = 0 ∧ ηI.hi = 0 then some p0
  else do
    let pd ← phiWeight0DiffPointSI S m σ₀I σ₁I σ₂I hI bI yI
    let omEta := (ScaledInterval.ofInt S 1).sub ηI
    some ((omEta.mul S p0).add (ηI.mul S pd))

/-- Cancellation-free point enclosure of `omegaWeightSq σ b y h η`. -/
@[expose] def omegaWeightSqPointSI (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI bI yI : ScaledInterval) :
    Option ScaledInterval := do
  let p1 ← phiWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI bI yI
  let p2 ← phiWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI ((ScaledInterval.ofInt S 1).sub bI) yI
  some (p1.add p2)

/-- Precomputed scaled-interval polynomial rows `[Pb₄, Pb₃, Pb₂, Pb₁, Pb₀]` for the combined
numerator $P_b(a, y)$ of $\partial_\beta \Phi_0 / (2 \Delta^2) = P_b / Q$. -/
@[expose] def omegaPbRowsSI (S : ℕ) (d DI : ScaledInterval) : List (List ScaledInterval) :=
  let sc := siScaleInt; let mul := ScaledInterval.mul S
  let add := ScaledInterval.add; let sub := ScaledInterval.sub; let z := ScaledInterval.ofInt S 0
  let d2 := d.sq S; let d3 := mul d2 d; let d4 := d2.sq S; let d5 := mul d4 d; let d6 := mul d4 d2
  let D2 := DI.sq S
  let e := sub DI (sc 3 d)
  let r4 := [e]
  let r3 := [sub (add d3 (sc 3 (mul d2 DI))) (sc 3 (mul d D2)),
    sub (sc 12 d2) (sc 3 D2), sc (-4) e]
  let r2 := [add (sc 3 (mul d4 DI)) (mul d3 D2),
    add (add (sc 9 d4) (sc 14 (mul d3 DI))) (sc 3 (mul d2 D2)),
    sub (add (sc 39 d3) (sc 21 (mul d2 DI))) (sc 3 (mul d D2)),
    sub (sc 60 d2) (sc 5 D2), sc (-10) e]
  let r1 := [mul d6 DI, add (sc 3 d6) (sc 6 (mul d5 DI)),
    add (add (sc 18 d5) (sc 12 (mul d4 DI))) (sc 2 (mul d3 D2)),
    add (add (sc 42 d4) (sc 12 (mul d3 DI))) (sc 6 (mul d2 D2)),
    add (add (sc 51 d3) (sc 9 (mul d2 DI))) (sc 3 (mul d D2)),
    sub (sc 36 d2) D2, sc (-4) e]
  let r0 := [z, z, (mul d6 DI).neg, (add d6 (sc 6 (mul d5 DI))).neg,
    sub (mul d3 D2) (add (sc 6 d5) (sc 15 (mul d4 DI))),
    sub (sc 3 (mul d2 D2)) (add (sc 15 d4) (sc 18 (mul d3 DI))),
    sub (sc 3 (mul d D2)) (add (sc 19 d3) (sc 9 (mul d2 DI))),
    sub D2 (sc 12 d2), e]
  [r4, r3, r2, r1, r0]

/-- Precomputed scaled-interval polynomial rows `[Py₃, Py₂, Py₁, Py₀]` for the combined numerator
$P_y(a, y)$ of $\partial_y \Phi_0 / \Delta^2 = P_y / Q$. -/
@[expose] def omegaPyRowsSI (S : ℕ) (d DI : ScaledInterval) : List (List ScaledInterval) :=
  let sc := siScaleInt; let mul := ScaledInterval.mul S
  let add := ScaledInterval.add; let sub := ScaledInterval.sub; let z := ScaledInterval.ofInt S 0
  let d2 := d.sq S; let d3 := mul d2 d; let d4 := d2.sq S; let d5 := mul d4 d; let d6 := mul d4 d2
  let D2 := DI.sq S
  let e := sub DI (sc 3 d)
  let r3 := [sub D2 (sc 6 d2), sc 4 e]
  let r2 := [(add (sc 3 d4) (sc 3 (mul d2 D2))).neg,
    (add (sc 12 d3) (sc 6 (mul d D2))).neg,
    (add (sc 18 d2) D2).neg, sc 4 e]
  let r1 := [d6.neg, sub (sc 6 (mul d4 DI)) (sc 6 d5),
    sub (sub (sc 24 (mul d3 DI)) (sc 6 d4)) (sc 6 (mul d2 D2)),
    sub (add (sc 16 d3) (sc 24 (mul d2 DI))) (sc 12 (mul d D2)),
    sub (sc 30 d2) (sc 5 D2), sc (-4) e]
  let r0 := [z, sc 2 (mul d6 DI), add (sc 3 d6) (sc 12 (mul d5 DI)),
    add (sc 18 d5) (sc 30 (mul d4 DI)),
    sub (add (sc 45 d4) (sc 40 (mul d3 DI))) (sc 3 (mul d2 D2)),
    sub (add (sc 60 d3) (sc 24 (mul d2 DI))) (sc 6 (mul d D2)),
    sub (sc 42 d2) (sc 3 D2), sc (-4) e]
  [r3, r2, r1, r0]

/-- Horner evaluation in $r_y = 1 / y$ of a list of row polynomials (highest $y$-power first). -/
@[expose]
def siHornerRows (S : ℕ) (A ry : ScaledInterval) : List (List ScaledInterval) → ScaledInterval
  | [] => ScaledInterval.ofInt S 0
  | [row] => siPolyHorner S A row
  | row :: rest => (siPolyHorner S A row).add (ry.mul S (siHornerRows S A ry rest))

/-- Scaled-interval enclosure of $P_b(a, y) / Q(a, y)$ on $A \times Y$. -/
@[expose]
def evalPbDivQSI? (S : ℕ) (pbSI : List (List ScaledInterval)) (dI DI A Y : ScaledInterval) :
    Option ScaledInterval := do
  let ry ← (ScaledInterval.ofInt S 1).div? S Y
  let C := A.add dI
  let AD := A.add DI
  let rC ← siMonR? S C Y
  let qA ← siMonQ? S A Y
  let qAD ← siMonQ? S AD Y
  let qC ← siMonQ? S C Y
  let num := siHornerRows S A ry pbSI
  let fac := ((qA.sq S).mul S qAD).mul S (qC.mul S (rC.sq S))
  some (num.mul S fac)

/-- Scaled-interval enclosure of $P_y(a, y) / Q(a, y)$ on $A \times Y$. -/
@[expose]
def evalPyDivQSI? (S : ℕ) (pySI : List (List ScaledInterval)) (dI DI A Y : ScaledInterval) :
    Option ScaledInterval := do
  let ry ← (ScaledInterval.ofInt S 1).div? S Y
  let C := A.add dI
  let AD := A.add DI
  let rC ← siMonR? S C Y
  let qA ← siMonQ? S A Y
  let qAD ← siMonQ? S AD Y
  let num := siHornerRows S A ry pySI
  let fac := ((qA.sq S).mul S qAD).mul S ((rC.sq S).mul S rC)
  some (num.mul S fac)

/-- Scaled-interval enclosure of $Q'(a, y) / Q(a, y)$ on $A \times Y$. -/
@[expose] def evalQLogDerivSI? (S : ℕ) (dI DI A Y : ScaledInterval) : Option ScaledInterval := do
  let C := A.add dI
  let AD := A.add DI
  let rA ← siMonR? S A Y
  let rAD ← siMonR? S AD Y
  let rC ← siMonR? S C Y
  let t1 := (siScaleInt 4 A).mul S rA
  let t2 := (siScaleInt 2 AD).mul S rAD
  let t3 := (siScaleInt 6 C).mul S rC
  some ((t1.add t2).add t3)

/-- Scaled-interval enclosure of $-\partial_a (P_b / Q) = (P_b/Q)(Q'/Q) - P_b'/Q$. -/
@[expose] def evalNegDPbDivQSI? (S : ℕ) (pbSI pbpSI : List (List ScaledInterval))
    (dI DI A Y : ScaledInterval) : Option ScaledInterval := do
  let pq ← evalPbDivQSI? S pbSI dI DI A Y
  let qlog ← evalQLogDerivSI? S dI DI A Y
  let pq' ← evalPyDivQSI? S pbpSI dI DI A Y
  some ((pq.mul S qlog).sub pq')

/-- Scaled-interval enclosure of $-\partial_a (P_y / Q) = (P_y/Q)(Q'/Q) - P_y'/Q$. -/
@[expose] def evalNegDPyDivQSI? (S : ℕ) (pySI pypSI : List (List ScaledInterval))
    (dI DI A Y : ScaledInterval) : Option ScaledInterval := do
  let pq ← evalPyDivQSI? S pySI dI DI A Y
  let qlog ← evalQLogDerivSI? S dI DI A Y
  let pq' ← evalPyDivQSI? S pypSI dI DI A Y
  some ((pq.mul S qlog).sub pq')

/-- Scaled-interval enclosures `(dOb, dOy)` of $\partial_\beta \Omega_{\mathrm{sq}}$ and
$\partial_y \Omega_{\mathrm{sq}}$ over $[b_0/S, b_1/S] \times [y_0/S, y_1/S]$. -/
@[expose] def dOmegaSqBoxSI? (S : ℕ) (pbSI pbpSI pySI pypSI : List (List ScaledInterval))
    (σ₀I dI DI hI ηI : ScaledInterval) (b₀ b₁ y₀ y₁ : ℤ) :
    Option (ScaledInterval × ScaledInterval) := do
  let B : ScaledInterval := ⟨b₀, b₁⟩
  let Y : ScaledInterval := ⟨y₀, y₁⟩
  let one := ScaledInterval.ofInt S 1
  let A := σ₀I.sub B
  let At := σ₀I.sub (one.sub B)
  let omEta := one.sub ηI
  let etah := ηI.mul S hI
  let D2 := DI.sq S
  let noShift := decide ((ηI.lo = 0 ∧ ηI.hi = 0) ∨ (hI.lo = 0 ∧ hI.hi = 0))
  let pb1 ← evalPbDivQSI? S pbSI dI DI A Y
  let pb2 ← evalPbDivQSI? S pbSI dI DI At Y
  let db1 := omEta.mul S (pb1.sub pb2)
  let dbRaw ←
    if noShift then some db1
    else do
      let Ah : ScaledInterval := ⟨A.lo, (A.add hI).hi⟩
      let Ath : ScaledInterval := ⟨At.lo, (At.add hI).hi⟩
      let dpb1 ← evalNegDPbDivQSI? S pbSI pbpSI dI DI Ah Y
      let dpb2 ← evalNegDPbDivQSI? S pbSI pbpSI dI DI Ath Y
      some (db1.add (etah.mul S (dpb1.sub dpb2)))
  let dOb := (siScaleInt 2 D2).mul S dbRaw
  let py1 ← evalPyDivQSI? S pySI dI DI A Y
  let py2 ← evalPyDivQSI? S pySI dI DI At Y
  let dy1 := omEta.mul S (py1.add py2)
  let dyRaw ←
    if noShift then some dy1
    else do
      let Ah : ScaledInterval := ⟨A.lo, (A.add hI).hi⟩
      let Ath : ScaledInterval := ⟨At.lo, (At.add hI).hi⟩
      let dpy1 ← evalNegDPyDivQSI? S pySI pypSI dI DI Ah Y
      let dpy2 ← evalNegDPyDivQSI? S pySI pypSI dI DI Ath Y
      some (dy1.add (etah.mul S (dpy1.add dpy2)))
  let dOy := D2.mul S dyRaw
  some (dOb, dOy)

/-- Recursive adaptive 2D bisection helper verifying $\Omega_{\mathrm{sq}} \le 0$ on
$[b_0/S, b_1/S] \times [y_0/S, y_1/S]$ using signed monotonicity and 2D MVT bounds. -/
@[expose] def checkOmegaAdaptiveAux (S m : ℕ) (pbSI pbpSI pySI pypSI : List (List ScaledInterval))
    (σ₀I σ₁I σ₂I dI DI hI ηI : ScaledInterval) : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | fuel, b₀, b₁, y₀, y₁ =>
    match dOmegaSqBoxSI? S pbSI pbpSI pySI pypSI σ₀I dI DI hI ηI b₀ b₁ y₀ y₁ with
    | none => false
    | some (dOb, dOy) =>
      let bm := (b₀ + b₁) / 2
      let ym := (y₀ + y₁) / 2
      let (bRef, eb) :=
        if dOb.hi ≤ 0 then (b₀, ScaledInterval.ofInt S 0)
        else if 0 ≤ dOb.lo then (b₁, ScaledInterval.ofInt S 0)
        else (bm, dOb.abs.mul S (siPoint (Max.max (bm - b₀) (b₁ - bm))))
      let (yRef, ey) :=
        if dOy.hi ≤ 0 then (y₀, ScaledInterval.ofInt S 0)
        else if 0 ≤ dOy.lo then (y₁, ScaledInterval.ofInt S 0)
        else (ym, dOy.abs.mul S (siPoint (Max.max (ym - y₀) (y₁ - ym))))
      match omegaWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI (siPoint bRef) (siPoint yRef) with
      | none => false
      | some val =>
        let ub := val.add (eb.add ey)
        if ub.hi ≤ 0 then true
        else
          match fuel with
          | 0 => false
          | fuel' + 1 =>
            if ey.hi ≤ eb.hi then
              checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI
                fuel' b₀ bm y₀ y₁ &&
              checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI
                fuel' bm b₁ y₀ y₁
            else
              checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI
                fuel' b₀ b₁ y₀ ym &&
              checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI
                fuel' b₀ b₁ ym y₁

/-- Decidable adaptive 2D checker verifying
$\Omega_{\boldsymbol{\sigma}}(\beta, \sqrt{y}; h, \eta) \le 0$ on
$[b_0/S, b_1/S] \times [y_0/S, y_1/S]$. Precomputes the scaled-interval polynomial tables once
before bisecting. -/
@[expose] def checkOmegaAdaptive (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (fuel : ℕ)
    (b₀ b₁ y₀ y₁ : ℤ) : Bool :=
  let dI := σ₂I.sub σ₀I
  let DI := σ₁I.sub σ₀I
  let pbSI := omegaPbRowsSI S dI DI
  let pbpSI := pbSI.tail.map siPolyDeriv
  let pySI := omegaPyRowsSI S dI DI
  let pypSI := pySI.map siPolyDeriv
  checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI fuel b₀ b₁ y₀ y₁

end Papers.arxiv_2610_16010

end
