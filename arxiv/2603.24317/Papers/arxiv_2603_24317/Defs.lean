module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aris Filos-Ratsikas, Yiannis
   Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis, "Efficient Equilibrium
   Computation in Symmetric First-Price Auctions", arXiv:2603.24317,
   https://arxiv.org/abs/2603.24317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import PaperLib.Computability.Circuit.WellBehavedArithmetic
public import PaperLib.Optimization.GameTheory.DiscreteBidAuction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric First-Price Auction Models, Equilibria, and Access Interfaces

This module formalizes the Section 2 definitions and access models of Filos-Ratsikas,
Giannakopoulos, Hollender, and Kokkalis (`arXiv:2603.24317`):

* Value space `V = [0, 1]` and continuous/discrete bidding spaces `B ⊆ [0, 1]`.
* Ex-post uniform random tie-breaking utilities, interim utilities, and symmetric `ε`-approximate
  Bayes–Nash equilibria (`Definition 1`, `def:BNE`), including no-overbidding and monotonicity.
* Continuous prior CDFs `F : [0, 1] → [0, 1]` and their induced atomless Borel probability measures.
* The three input access models of Section 2.1:
  1. **Black-box value-query oracle** (`CDFOracleSpec`, `runCDFOracle`, `cdfQueries`) over
     `Cslib.OracleComp` with adaptive query-count budgets `Cslib.OracleComp.IsQueryBounded`.
  2. **White-box well-behaved arithmetic circuits** (`IsWellBehavedCDFCircuit`) over
     `{+, -, ×, max, min, >}` with logarithmic multiplication depth.
  3. **Explicit piecewise-polynomial CDFs** (`PiecewisePolyCDF`) over rational breakpoints and
     coefficient vectors.
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction PaperLib.WellBehavedArithmetic
open ProbabilityTheory Set

namespace Papers.arxiv_2603_24317

/-! ### 1. Auction spaces, utilities, and Definition 1 (`def:BNE`) -/

/-- Canonical valuation space `V = [0, 1]` (§2, p. 5). -/
abbrev ValSpace : Set ℝ :=
  Icc 0 1

/-- Bidding space `B = [0, 1]` of the continuous-bid first-price auction (CCFPA). -/
abbrev ContinuousBidSpace : Set ℝ :=
  Icc 0 1

/-- Recall of highest-bidder winner set `W(b) = argmax_j b_j` (§2, p. 5). -/
abbrev winners {ι : Type*} (b : ι → ℝ) : Set ι :=
  PaperLib.FirstPriceAuction.winners b

/-- Recall of ex-post utility `ũ_i(b; v)` under uniform random tie-breaking (§2, p. 5). -/
noncomputable abbrev exPostUtility {ι : Type*} (b : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  PaperLib.FirstPriceAuction.exPostUtility b i v

/-- Recall of interim winning probability against `n - 1` i.i.d. opponents (§2, p. 5). -/
noncomputable abbrev interimWinProb (n : ℕ) (μ : Measure ℝ) (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  PaperLib.FirstPriceAuction.interimWinProb n μ β b

/-- Recall of interim expected utility `u(b, β_{-i}; v)` (§2, p. 5). -/
noncomputable abbrev interimUtility (n : ℕ) (μ : Measure ℝ) (β : ℝ → ℝ) (b v : ℝ) : ℝ :=
  PaperLib.FirstPriceAuction.interimUtility n μ β b v

/-- Recall of bidder-indexed interim utility `u_i(b_i, β_{-i}; v_i)` (§2, p. 5). -/
noncomputable abbrev playerInterimUtility {ι : Type*} [Fintype ι] (μ : Measure ℝ) (β : ℝ → ℝ)
    (i : ι) (b v : ℝ) : ℝ :=
  PaperLib.FirstPriceAuction.playerInterimUtility μ β i b v

/-- Coordinate symmetry of interim utilities across all `n` bidders (`1 ≤ n`). -/
theorem playerInterimUtility_eq {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β : ℝ → ℝ) (i : Fin n) (b v : ℝ) :
    playerInterimUtility μ β i b v = interimUtility n μ β b v :=
  PaperLib.FirstPriceAuction.playerInterimUtility_eq_interimUtility hn μ β i b v

/-- Recall of strategy validity `β : [0, 1] → B`. -/
abbrev IsBiddingStrategy (B : Set ℝ) (β : ℝ → ℝ) : Prop :=
  PaperLib.FirstPriceAuction.IsBiddingStrategy B β

/-- Recall of the no-overbidding condition `β(v) ≤ v` on `[0, 1]` (§2, p. 6). -/
abbrev IsNoOverbidding (β : ℝ → ℝ) : Prop :=
  PaperLib.FirstPriceAuction.IsNoOverbidding β

/-- **Definition 1 (`def:BNE`)**: `ε`-approximate symmetric Bayes–Nash equilibrium (`ε`-BNE) of an
`n`-bidder first-price auction with prior `μ` and bidding space `B`. -/
abbrev IsSymmetricApproxBNE (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) (ε : ℝ) (β : ℝ → ℝ) : Prop :=
  PaperLib.FirstPriceAuction.IsSymmetricApproxBNE n μ B ε β

/-- Exact (`0`-approximate) symmetric Bayes–Nash equilibrium (`Definition 1` at `ε = 0`). -/
abbrev IsSymmetricBNE (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) (β : ℝ → ℝ) : Prop :=
  PaperLib.FirstPriceAuction.IsSymmetricBNE n μ B β

/-- Monotone, no-overbidding `ε`-BNE (§2, p. 6): combines `Definition 1` with no-overbidding and
monotonicity on `[0, 1]`. -/
@[expose]
def IsMonotoneNoOverbiddingApproxBNE (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) (ε : ℝ)
    (β : ℝ → ℝ) : Prop :=
  IsSymmetricApproxBNE n μ B ε β ∧ IsNoOverbidding β ∧ MonotoneOn β (Icc 0 1)

/-- Exact monotone, no-overbidding symmetric BNE. -/
abbrev IsMonotoneNoOverbiddingBNE (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) (β : ℝ → ℝ) : Prop :=
  IsMonotoneNoOverbiddingApproxBNE n μ B 0 β

/-- Recall of `v̲ = inf supp(μ)` (§3, p. 8). -/
noncomputable abbrev supportInf (μ : Measure ℝ) : ℝ :=
  PaperLib.FirstPriceAuction.supportInf μ

/-- Recall of the canonical CCFPA equilibrium strategy `β*` (`eq:CCFPA-IID-BNE-beta`, §3, p. 8). -/
noncomputable abbrev canonicalStrategy (n : ℕ) (μ : Measure ℝ) (v : ℝ) : ℝ :=
  PaperLib.FirstPriceAuction.canonicalStrategy n μ v

/-- Canonical CCFPA equilibrium theorem (`eq:CCFPA-IID-BNE-beta`, §3, p. 8): for `n ≥ 2` and any
atomless probability prior supported in `[0, 1]`, `canonicalStrategy n μ` is a continuous,
monotone, no-overbidding exact symmetric BNE. -/
theorem isMonotoneNoOverbiddingBNE_canonicalStrategy {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    IsMonotoneNoOverbiddingBNE n μ ContinuousBidSpace (canonicalStrategy n μ) :=
  ⟨PaperLib.FirstPriceAuction.isSymmetricBNE_canonicalStrategy hn hsupp,
    PaperLib.FirstPriceAuction.isNoOverbidding_canonicalStrategy n hsupp,
    (PaperLib.FirstPriceAuction.monotone_canonicalStrategy n hsupp).monotoneOn (Icc 0 1)⟩

/-! ### 2. Continuous CDFs and strong monotonicity -/

/-- A function `f : ℝ → ℝ` is `ε`-strongly increasing on `D` if `f x + ε * (y - x) ≤ f y` for all
`x, y ∈ D` with `x ≤ y` (§4.1, Lemma 4.3 & Appendix A, Lemma A.4). -/
@[expose]
def IsStronglyIncreasingOn (ε : ℝ) (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≤ y → f x + ε * (y - x) ≤ f y

/-- Continuous cumulative distribution function on `[0, 1]` (§2, p. 5): continuous and
nondecreasing on `[0, 1]` with `F(0) = 0` and `F(1) = 1`. -/
@[ext]
structure ContinuousCDF where
  /-- Underlying CDF `F : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Left endpoint `F(0) = 0`. -/
  zero_eq : toFun 0 = 0
  /-- Right endpoint `F(1) = 1`. -/
  one_eq : toFun 1 = 1
  /-- Monotonicity on `[0, 1]`. -/
  mono : MonotoneOn toFun (Icc 0 1)
  /-- Continuity on `[0, 1]`. -/
  cont : ContinuousOn toFun (Icc 0 1)

namespace ContinuousCDF

instance instCoeFun : CoeFun ContinuousCDF (fun _ ↦ ℝ → ℝ) where
  coe := ContinuousCDF.toFun

/-- Atomless Borel probability measure on `[0, 1]` induced by `F : ContinuousCDF`. -/
noncomputable def measure (F : ContinuousCDF) : Measure ℝ :=
  measureOfContinuousCDF F.toFun F.mono F.cont

instance instIsProbabilityMeasure (F : ContinuousCDF) : IsProbabilityMeasure F.measure :=
  (measureOfContinuousCDF_spec F.mono F.cont F.zero_eq F.one_eq).1

instance instNullSingletonClass (F : ContinuousCDF) : NullSingletonClass F.measure :=
  (measureOfContinuousCDF_spec F.mono F.cont F.zero_eq F.one_eq).2.1

/-- Support of `F.measure` lies inside `[0, 1]`. -/
theorem support_subset (F : ContinuousCDF) : F.measure.support ⊆ Icc (0 : ℝ) 1 :=
  (measureOfContinuousCDF_spec F.mono F.cont F.zero_eq F.one_eq).2.2.1

/-- On `[0, 1]`, `ProbabilityTheory.cdf F.measure` coincides with `F`. -/
theorem cdf_eq (F : ContinuousCDF) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cdf F.measure x = F x :=
  (measureOfContinuousCDF_spec F.mono F.cont F.zero_eq F.one_eq).2.2.2.2 x hx

/-- `F` takes values in `[0, 1]` on `[0, 1]`. -/
theorem mem_Icc (F : ContinuousCDF) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    F x ∈ Icc (0 : ℝ) 1 :=
  ⟨F.zero_eq ▸ F.mono ⟨le_rfl, zero_le_one⟩ hx hx.1,
    F.one_eq ▸ F.mono hx ⟨zero_le_one, le_rfl⟩ hx.2⟩

end ContinuousCDF

/-! ### 3. Black-box value-query oracle interface (§2.1.1) -/

/-- Value-query oracle specification for a real-valued CDF `F : ℝ → ℝ`: a query `q : ℝ` returns
`F(q) : ℝ` (§2.1.1). -/
abbrev CDFOracleSpec : Cslib.OracleSpec ℝ :=
  fun _ : ℝ ↦ ℝ

/-- Issue a single CDF value query at `q : ℝ`. -/
def queryCDF (q : ℝ) : Cslib.OracleComp CDFOracleSpec ℝ :=
  Cslib.OracleComp.query (spec := CDFOracleSpec) q

/-- A single `queryCDF q` call uses at most `1` oracle query. -/
theorem isQueryBounded_queryCDF (q : ℝ) : (queryCDF q).IsQueryBounded 1 :=
  Cslib.OracleComp.IsCostBounded.query q

/-- Run an adaptive oracle computation `prog : Cslib.OracleComp CDFOracleSpec α` against a concrete
function `F : ℝ → ℝ` (§2.1.1). -/
def runCDFOracle (F : ℝ → ℝ) {α : Type} : Cslib.OracleComp CDFOracleSpec α → α
  | .pure a => a
  | .liftBind q cont => runCDFOracle F (cont (F q))

@[simp]
theorem runCDFOracle_pure (F : ℝ → ℝ) {α : Type} (a : α) :
    runCDFOracle F (pure a) = a := by
  rfl

@[simp]
theorem runCDFOracle_bind (F : ℝ → ℝ) {α β : Type}
    (m : Cslib.OracleComp CDFOracleSpec α) (k : α → Cslib.OracleComp CDFOracleSpec β) :
    runCDFOracle F (m >>= k) = runCDFOracle F (k (runCDFOracle F m)) := by
  induction m with
  | pure _ => rfl
  | liftBind q _ ih => exact ih (F q)

@[simp]
theorem runCDFOracle_queryCDF (F : ℝ → ℝ) (q : ℝ) :
    runCDFOracle F (queryCDF q) = F q := by
  rfl

/-- Record the list of query points issued by `prog` when run against `F`. -/
def cdfQueries (F : ℝ → ℝ) {α : Type} : Cslib.OracleComp CDFOracleSpec α → List ℝ
  | .pure _ => []
  | .liftBind q cont => q :: cdfQueries F (cont (F q))

/-- Every adaptive program `prog` satisfying `prog.IsQueryBounded k` makes at most `k` value
queries against any oracle `F`. -/
theorem length_cdfQueries_le {α : Type} {prog : Cslib.OracleComp CDFOracleSpec α} {k : ℕ}
    (hk : prog.IsQueryBounded k) (F : ℝ → ℝ) :
    (cdfQueries F prog).length ≤ k := by
  induction hk with
  | pure _ _ => exact Nat.zero_le _
  | liftBind q cont n _ ih =>
    have hstep := ih (F q)
    change (q :: cdfQueries F (cont (F q))).length ≤ n + 1
    simp only [List.length_cons]
    omega

/-- **Indistinguishability of Adaptive CDF Oracles**: If `F₁` and `F₂` agree at every query point
in `cdfQueries F₁ prog`, then `prog` produces the exact same output under `F₁` and `F₂`. -/
theorem runCDFOracle_eq_of_eq_on_cdfQueries {α : Type}
    (prog : Cslib.OracleComp CDFOracleSpec α) {F₁ F₂ : ℝ → ℝ}
    (heq : ∀ q ∈ cdfQueries F₁ prog, F₁ q = F₂ q) :
    runCDFOracle F₁ prog = runCDFOracle F₂ prog := by
  induction prog with
  | pure _ => rfl
  | liftBind q cont ih =>
    have hq : F₁ q = F₂ q := heq q (List.mem_cons_self ..)
    change runCDFOracle F₁ (cont (F₁ q)) = runCDFOracle F₂ (cont (F₂ q))
    rw [← hq]
    exact ih (F₁ q) fun r hr ↦ heq r (List.mem_cons_of_mem q hr)

/-! ### 4. White-box well-behaved circuit CDFs and explicit piecewise-polynomial CDFs -/

/-- A 1-input, 1-output rational linear arithmetic circuit `C` represents a continuous CDF `F` in
the `c₀`-well-behaved white-box model (§2.1.2) if `C` is `c₀`-well-behaved and `C`'s real
evaluation agrees with `F` on `[0, 1]`. -/
@[expose]
def IsWellBehavedCDFCircuit (c₀ : ℕ)
    (C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1) (F : ContinuousCDF) : Prop :=
  IsWellBehaved c₀ C ∧
    ∀ x ∈ Icc (0 : ℝ) 1, C.eval realInterpretation (fun _ ↦ x) 0 = F x

/-- Evaluate a univariate polynomial given by its low-to-high rational coefficient list
`[c_0, c_1, ..., c_d]` at `x : R` via Horner's rule. -/
def evalPolyCoeffs {R : Type*} [Field R] (coeffs : List ℚ) (x : R) : R :=
  coeffs.foldr (fun (c : ℚ) acc ↦ (c : R) + x * acc) 0

@[simp]
theorem evalPolyCoeffs_nil {R : Type*} [Field R] (x : R) :
    evalPolyCoeffs [] x = 0 := by
  rfl

@[simp]
theorem evalPolyCoeffs_cons {R : Type*} [Field R] (c : ℚ) (cs : List ℚ) (x : R) :
    evalPolyCoeffs (c :: cs) x = (c : R) + x * evalPolyCoeffs cs x := by
  rfl

/-- Explicit piecewise-polynomial cumulative distribution function over `k + 1` intervals
`0 = v_0 < v_1 < ⋯ < v_{k+1} = 1` with rational breakpoints and rational polynomial coefficients of
degree at most `d` (§2.1.3, eqs. (1)–(2)). -/
structure PiecewisePolyCDF (k d : ℕ) where
  /-- Strictly increasing rational breakpoints `0 = v_0 < v_1 < ⋯ < v_{k+1} = 1`. -/
  pts : Fin (k + 2) → ℚ
  /-- Rational coefficient lists `coeffs j` of length at most `d + 1` on `[pts j, pts (j + 1)]`. -/
  coeffs : Fin (k + 1) → List ℚ
  /-- Left endpoint `v_0 = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint `v_{k+1} = 1`. -/
  pts_last : pts (Fin.last (k + 1)) = 1
  /-- Breakpoints are strictly increasing. -/
  pts_strictMono : StrictMono pts
  /-- Each piece has degree at most `d` (`(coeffs j).length ≤ d + 1`). -/
  coeffs_len : ∀ j : Fin (k + 1), (coeffs j).length ≤ d + 1
  /-- Continuity across internal breakpoints `pts j.castSucc.succ`. -/
  continuous_at_knots : ∀ j : Fin k,
    evalPolyCoeffs (coeffs j.castSucc) (pts j.castSucc.succ) =
      evalPolyCoeffs (coeffs j.succ) (pts j.castSucc.succ)
  /-- Left boundary condition `F(0) = 0`. -/
  eval_zero : evalPolyCoeffs (coeffs 0) (0 : ℚ) = 0
  /-- Right boundary condition `F(1) = 1`. -/
  eval_one : evalPolyCoeffs (coeffs (Fin.last k)) (1 : ℚ) = 1
  /-- Nondecreasing on each piece `[pts j, pts (j + 1)]`. -/
  mono_pieces : ∀ j : Fin (k + 1),
    MonotoneOn (fun x : ℝ ↦ evalPolyCoeffs (coeffs j) x)
      (Icc (pts j.castSucc : ℝ) (pts j.succ : ℝ))

end Papers.arxiv_2603_24317
