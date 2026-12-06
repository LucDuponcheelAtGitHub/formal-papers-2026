module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuwei Xie, "A Linear-Time Residue Bound for
   a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp Heavy-Base Threshold for its
   Exactness", arXiv:2607.23460, https://arxiv.org/abs/2607.23460. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the One-Dimensional `(L, V, W)` Block-Cover Problem

This module formalizes the problem model, Algorithm 1 (`ResidueBound`), class sums, the
heavy-base threshold `B(L, V, W)`, and basic semantic API lemmas for `arXiv:2607.23460`
(*A Linear-Time Residue Bound for a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp
Heavy-Base Threshold for its Exactness*, Sections 2–5).

## Main definitions

* `Papers.arxiv_2607_23460.horizCover`: total horizontal-block coverage `T_c` at column `c`.
* `Papers.arxiv_2607_23460.BlockCover`: a feasible `(L, V, W)` exact cover `(t, s, f)` of a
  profile `a : Fin n → ℕ` (Eq. (1)).
* `Papers.arxiv_2607_23460.optCost`: optimal `W`-block count `K⋆` in `ENat` (Problem 1).
* `Papers.arxiv_2607_23460.colCost`: per-column numerical-semigroup cost `g(R)` (Eq. (2)).
* `Papers.arxiv_2607_23460.wPeriod`: period `lcm(V, W) / W` of `W * f mod V`.
* `Papers.arxiv_2607_23460.foldArray`, `Papers.arxiv_2607_23460.foldArraySub`: fold loop of
  Algorithm 1 and its Remark 1 modular-subtraction variant.
* `Papers.arxiv_2607_23460.residueBound`, `Papers.arxiv_2607_23460.residueBoundSub`: output
  `K̂` of Algorithm 1 and its Remark 1 variant.
* `Papers.arxiv_2607_23460.classSum`, `Papers.arxiv_2607_23460.minClassWCost`,
  `Papers.arxiv_2607_23460.classResidueBound`: mod-`L` class sums `Σ_r`, per-class minimal
  `W`-block counts `F_r^{min}(τ)`, and residue lower bound `min_τ ∑_r F_r^{min}(τ)`.
* `Papers.arxiv_2607_23460.heavyBaseB1`, `Papers.arxiv_2607_23460.heavyBaseB2`,
  `Papers.arxiv_2607_23460.heavyBaseThreshold`, `Papers.arxiv_2607_23460.HasHeavyBase`:
  heavy-base reserves `B₁`, `B₂`, threshold `B(L, V, W)` (Definition 1), and heavy-base predicate.
* `Papers.arxiv_2607_23460.generalHeavyBaseThreshold`: adjusted threshold `B'(L, V, W)` that
  suffices for arbitrary `W ≥ 1` (agreeing with `B(L, V, W)` whenever `L ∤ lcm(V, W) / W`).
-/

public section

namespace Papers.arxiv_2607_23460

/-! ### Exact-cover model (Section 2, Eqs. (1)–(2), Problem 1) -/

/-- Total horizontal-block coverage `T_c = ∑_{j=0}^{L-1} t_{c-j}` at column `c`, summing over
all valid horizontal-block start positions `j` with `j + L ≤ n` and `j ≤ c < j + L`. -/
def horizCover (L : ℕ) {n : ℕ} (t : Fin n → ℕ) (c : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L), t j

/-- Number of valid horizontal-block start positions `j` (with `j + L ≤ n`) covering column `c`. -/
def coverCount (L n : ℕ) (c : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L)).card

/-- A feasible `(L, V, W)` exact block cover of a profile `a : Fin n → ℕ`, consisting of
nonnegative integer counts `t` of length-`L` horizontal blocks (supported on `c + L ≤ n`),
`s` of value-`V` vertical blocks, and `f` of value-`W` blocks satisfying Eq. (1). -/
@[ext]
structure BlockCover (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) where
  /-- Horizontal block starts `t_c` (leftmost cell `c`). -/
  t : Fin n → ℕ
  /-- Vertical block counts `s_c` (value `V`). -/
  s : Fin n → ℕ
  /-- `W`-block counts `f_c` (value `W`). -/
  f : Fin n → ℕ
  /-- Horizontal blocks only start where all `L` cells fit inside `[0, n)`. -/
  t_support : ∀ c : Fin n, n < c.1 + L → t c = 0
  /-- Column-wise exact-cover equation `a_c = T_c + V * s_c + W * f_c` (Eq. (1)). -/
  cover : ∀ c : Fin n, a c = horizCover L t c + V * s c + W * f c

/-- Total number of `W`-blocks `∑ c, cov.f c` used by a block cover. -/
def BlockCover.wCost {L V W n : ℕ} {a : Fin n → ℕ} (cov : BlockCover L V W a) : ℕ :=
  ∑ c : Fin n, cov.f c

/-- Total number of horizontal blocks `T = ∑ c, cov.t c` used by a block cover. -/
def BlockCover.totalHoriz {L V W n : ℕ} {a : Fin n → ℕ} (cov : BlockCover L V W a) : ℕ :=
  ∑ c : Fin n, cov.t c

/-- Minimum total `W`-block count `K⋆ = min ∑_c f_c` over all feasible `(L, V, W)` block
covers of `a` (Problem 1), taking value `⊤` (`∞`) when no cover exists. -/
noncomputable def optCost (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) : ENat :=
  ⨅ cov : BlockCover L V W a, (cov.wCost : ENat)

/-- Per-column numerical-semigroup cost `g(R)` (Eq. (2)): the minimum `f : ℕ` such that
`R = V * s + W * f` for some `s : ℕ` (equivalently `R - W * f ≥ 0` and `V ∣ R - W * f`),
taking value `⊤` (`∞`) when no such `f` exists (in particular whenever `R < 0`). -/
noncomputable def colCost (V W : ℕ) (R : ℤ) : ENat :=
  ⨅ (f : ℕ) (_ : ∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f), (f : ENat)

/-- Period `lcm(V, W) / W` of `W * f mod V` (equal to `V / gcd(V, W)` for `W ≥ 1`). -/
def wPeriod (V W : ℕ) : ℕ :=
  Nat.lcm V W / W

/-! ### Algorithm 1 (`ResidueBound`) and Remark 1 (Section 3) -/

/-- Single iteration `i` of Algorithm 1's fold loop with optional modular offset `b` (Remark 1):
updates `y[i + L] ← y[i + L] + y[i] - b`. -/
def foldStep (L : ℕ) (b : ℤ) {n : ℕ} (y : Fin n → ℤ) (i : ℕ) : Fin n → ℤ :=
  fun j ↦ if h : i + L = j.1 ∧ i < n then y j + y ⟨i, h.2⟩ - b else y j

/-- Array `y` after running the fold loop `for i ← 0 to n - L - 1` of Algorithm 1
(with `b = 0` for Algorithm 1 verbatim, and any `b` divisible by `V` for Remark 1). -/
def foldArraySub (L : ℕ) (b : ℤ) {n : ℕ} (a : Fin n → ℕ) : Fin n → ℤ :=
  (List.range (n - L)).foldl (foldStep L b) (fun j ↦ (a j : ℤ))

/-- Array `y` after Algorithm 1's unmodified fold loop (`b = 0`). -/
def foldArray (L : ℕ) {n : ℕ} (a : Fin n → ℕ) : Fin n → ℤ :=
  foldArraySub L 0 a

/-- Residue shift `σ = (V - W) mod V` of adding one `W`-block (Algorithm 1, line 6). -/
def residueShift (V W : ℕ) : ℤ :=
  ((V : ℤ) - (W : ℤ)) % (V : ℤ)

/-- Tail residue table `reach_c[r]` of Algorithm 1 (lines 7–13) for tail column `n - (c + 1)`,
with optional Remark-1 offset `b`. -/
noncomputable def tailReachSub (L V W : ℕ) (b : ℤ) {n : ℕ} (hn : L ≤ n)
    (a : Fin n → ℕ) (c : Fin L) (r : Fin V) : ENat :=
  ⨅ (m : Fin V)
    (_ : (foldArraySub L b a ⟨n - (c.1 + 1), by omega⟩ + residueShift V W * (m.1 : ℤ)) %
      (V : ℤ) = (r.1 : ℤ)), (m.1 : ENat)

/-- Output of Algorithm 1 (`ResidueBound`) with optional Remark-1 offset `b`. -/
noncomputable def residueBoundSub (L V W : ℕ) (b : ℤ) {n : ℕ} (hn : L ≤ n)
    (a : Fin n → ℕ) : ENat :=
  ⨅ r : Fin V, ∑ c : Fin L, tailReachSub L V W b hn a c r

/-- Output `K̂` of Algorithm 1 (`ResidueBound`, `b = 0`). -/
noncomputable def residueBound (L V W : ℕ) {n : ℕ} (hn : L ≤ n) (a : Fin n → ℕ) : ENat :=
  residueBoundSub L V W 0 hn a

/-! ### Mod-`L` class sums and residue lower bound (Section 4) -/

/-- Class sum `Σ_r = ∑_{c ≡ r (mod L)} a_c` along the mod-`L` arithmetic progression. -/
def classSum (L : ℕ) {n : ℕ} (a : Fin n → ℕ) (r : Fin L) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1), a c

/-- Least `W`-block count `F_r^{min}(τ)` in class `r` solving `Σ_r - τ ≡ W * F_r (mod V)`
(Proposition 1), taking value `⊤` (`∞`) when no solution exists. -/
noncomputable def minClassWCost (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) (r : Fin L)
    (τ : ZMod V) : ENat :=
  ⨅ (f : ℕ) (_ : (classSum L a r : ZMod V) - τ = (W : ZMod V) * (f : ZMod V)), (f : ENat)

/-- Class-sum residue lower bound `K̂ = min_{τ ∈ ZMod V} ∑_{r=0}^{L-1} F_r^{min}(τ)`
(Proposition 1). -/
noncomputable def classResidueBound (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) : ENat :=
  ⨅ τ : ZMod V, ∑ r : Fin L, minClassWCost L V W a r τ

/-! ### Heavy-base threshold `B(L, V, W)` (Section 5, Definition 1) -/

/-- Horizontal-exchange reserve `B₁(L, V) = (L - 1) * (V - 1)` (Definition 1). -/
def heavyBaseB1 (L V : ℕ) : ℕ :=
  (L - 1) * (V - 1)

/-- Vertical-reduction reserve `B₂(L, V, W) = ⌈(L - 1) * lcm(V, W) / (L * W) - 1⌉ * W`
(Definition 1). -/
def heavyBaseB2 (L V W : ℕ) : ℕ :=
  Int.toNat ⌈(((L - 1 : ℕ) * Nat.lcm V W : ℚ) / ((L * W : ℕ) : ℚ) - 1)⌉ * W

/-- Heavy-base threshold `B(L, V, W) = B₂(L, V, W) + B₁(L, V)` (Definition 1, Eq. (3)). -/
def heavyBaseThreshold (L V W : ℕ) : ℕ :=
  heavyBaseB2 L V W + heavyBaseB1 L V

/-- Adjusted heavy-base threshold `B'(L, V, W) = ⌊(L - 1) * lcm(V, W) / (L * W)⌋ * W + B₁(L, V)`,
which agrees with `B(L, V, W)` whenever `L ∤ lcm(V, W) / W` and equals `B(L, V, W) + W` when
`L ∣ lcm(V, W) / W`. -/
def generalHeavyBaseThreshold (L V W : ℕ) : ℕ :=
  ((L - 1) * wPeriod V W / L) * W + heavyBaseB1 L V

/-- A profile `a : Fin n → ℕ` has heavy base `B` if every column satisfies `B ≤ a c`
(Definition 1). -/
def HasHeavyBase {n : ℕ} (B : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ c : Fin n, B ≤ a c

attribute [nolint defsWithUnderscore] horizCover coverCount BlockCover.t BlockCover.s BlockCover.f
  BlockCover.wCost BlockCover.totalHoriz optCost colCost wPeriod foldStep foldArraySub foldArray
  residueShift tailReachSub residueBoundSub residueBound classSum minClassWCost classResidueBound
  heavyBaseB1 heavyBaseB2 heavyBaseThreshold generalHeavyBaseThreshold HasHeavyBase

/-! ### Semantic API lemmas -/

/-- Horizontal coverage as a filtered finite sum. -/
theorem horizCover_eq_sum (L : ℕ) {n : ℕ} (t : Fin n → ℕ) (c : Fin n) :
    horizCover L t c =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L), t j := by
  rfl

/-- Total `W`-block cost as a sum over columns. -/
theorem BlockCover.wCost_eq_sum {L V W n : ℕ} {a : Fin n → ℕ} (cov : BlockCover L V W a) :
    cov.wCost = ∑ c : Fin n, cov.f c := by
  rfl

/-- Total horizontal count as a sum over columns. -/
theorem BlockCover.totalHoriz_eq_sum {L V W n : ℕ} {a : Fin n → ℕ} (cov : BlockCover L V W a) :
    cov.totalHoriz = ∑ c : Fin n, cov.t c := by
  rfl

/-- Lower-bound characterization of `optCost`. -/
theorem le_optCost_iff {L V W n : ℕ} {a : Fin n → ℕ} {x : ENat} :
    x ≤ optCost L V W a ↔ ∀ cov : BlockCover L V W a, x ≤ (cov.wCost : ENat) := by
  exact le_iInf_iff

/-- Lower-bound characterization of `colCost`. -/
theorem le_colCost_iff {V W : ℕ} {R : ℤ} {x : ENat} :
    x ≤ colCost V W R ↔ ∀ f : ℕ, (∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f) → x ≤ (f : ENat) := by
  unfold colCost
  simp only [le_iInf_iff]

/-- Infeasibility characterization of `colCost`. -/
theorem colCost_eq_top_iff {V W : ℕ} {R : ℤ} :
    colCost V W R = ⊤ ↔ ∀ s f : ℕ, R ≠ (V : ℤ) * s + (W : ℤ) * f := by
  rw [eq_top_iff, le_colCost_iff]
  constructor
  · intro h s f heq
    have hle := h f ⟨s, heq⟩
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top f)
  · intro h f ⟨s, hs⟩
    exact absurd hs (h s f)

/-- Single fold-step equation. -/
theorem foldStep_apply (L : ℕ) (b : ℤ) {n : ℕ} (y : Fin n → ℤ) (i : ℕ) (j : Fin n) :
    foldStep L b y i j = if h : i + L = j.1 ∧ i < n then y j + y ⟨i, h.2⟩ - b else y j := by
  rfl

/-- Fold array as a `List.foldl` over `0, ..., n - L - 1`. -/
theorem foldArraySub_eq_foldl (L : ℕ) (b : ℤ) {n : ℕ} (a : Fin n → ℕ) :
    foldArraySub L b a = (List.range (n - L)).foldl (foldStep L b) (fun j ↦ (a j : ℤ)) := by
  rfl

/-- Unmodified fold array equals `foldArraySub` with offset `0`. -/
theorem foldArray_eq_foldArraySub (L : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    foldArray L a = foldArraySub L 0 a := by
  rfl

/-- In `ZMod V`, the residue shift `σ = (V - W) mod V` equals `-W`. -/
theorem residueShift_zmod (V W : ℕ) :
    (residueShift V W : ZMod V) = - (W : ZMod V) := by
  unfold residueShift
  have hmod : (((V : ℤ) - (W : ℤ)) % (V : ℤ) : ZMod V) = (((V : ℤ) - (W : ℤ) : ℤ) : ZMod V) := by
    rw [ZMod.intCast_eq_intCast_iff]
    exact Int.mod_modEq _ _
  rw [hmod]
  simp

/-- Upper-bound characterization of `tailReachSub`. -/
theorem tailReachSub_le_of_eq {L V W n : ℕ} (b : ℤ) (hn : L ≤ n) (a : Fin n → ℕ)
    (c : Fin L) (r m : Fin V)
    (h : (foldArraySub L b a ⟨n - (c.1 + 1), by omega⟩ + residueShift V W * (m.1 : ℤ)) %
      (V : ℤ) = (r.1 : ℤ)) :
    tailReachSub L V W b hn a c r ≤ (m.1 : ENat) := by
  exact iInf₂_le m h

/-- Lower-bound characterization of `tailReachSub`. -/
theorem le_tailReachSub_iff {L V W n : ℕ} (b : ℤ) (hn : L ≤ n) (a : Fin n → ℕ)
    (c : Fin L) (r : Fin V) {x : ENat} :
    x ≤ tailReachSub L V W b hn a c r ↔
      ∀ m : Fin V,
        (foldArraySub L b a ⟨n - (c.1 + 1), by omega⟩ + residueShift V W * (m.1 : ℤ)) %
          (V : ℤ) = (r.1 : ℤ) → x ≤ (m.1 : ENat) := by
  unfold tailReachSub
  simp only [le_iInf_iff]

/-- `residueBoundSub` as an infimum over target residues `r : Fin V`. -/
theorem residueBoundSub_eq_iInf (L V W : ℕ) (b : ℤ) {n : ℕ} (hn : L ≤ n) (a : Fin n → ℕ) :
    residueBoundSub L V W b hn a = ⨅ r : Fin V, ∑ c : Fin L, tailReachSub L V W b hn a c r := by
  rfl

/-- `residueBound` equals `residueBoundSub` with offset `0`. -/
theorem residueBound_eq_residueBoundSub (L V W : ℕ) {n : ℕ} (hn : L ≤ n) (a : Fin n → ℕ) :
    residueBound L V W hn a = residueBoundSub L V W 0 hn a := by
  rfl

/-- Class sum as a filtered finite sum. -/
theorem classSum_eq_sum (L : ℕ) {n : ℕ} (a : Fin n → ℕ) (r : Fin L) :
    classSum L a r = ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1), a c := by
  rfl

/-- Any valid `W`-block count `f` for `(classSum L a r, τ)` bounds `minClassWCost` from above. -/
theorem minClassWCost_le_of_eq {L V W n : ℕ} {a : Fin n → ℕ} {r : Fin L} {τ : ZMod V} {f : ℕ}
    (h : (classSum L a r : ZMod V) - τ = (W : ZMod V) * (f : ZMod V)) :
    minClassWCost L V W a r τ ≤ (f : ENat) := by
  exact iInf₂_le f h

/-- Lower-bound characterization of `minClassWCost`. -/
theorem le_minClassWCost_iff {L V W n : ℕ} {a : Fin n → ℕ} {r : Fin L} {τ : ZMod V} {x : ENat} :
    x ≤ minClassWCost L V W a r τ ↔
      ∀ f : ℕ, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (f : ZMod V) → x ≤ (f : ENat) := by
  unfold minClassWCost
  simp only [le_iInf_iff]

/-- Any target residue `τ : ZMod V` bounds `classResidueBound` from above. -/
theorem classResidueBound_le_sum {L V W n : ℕ} (a : Fin n → ℕ) (τ : ZMod V) :
    classResidueBound L V W a ≤ ∑ r : Fin L, minClassWCost L V W a r τ := by
  exact iInf_le (fun t : ZMod V ↦ ∑ r : Fin L, minClassWCost L V W a r t) τ

/-- Lower-bound characterization of `classResidueBound`. -/
theorem le_classResidueBound_iff {L V W n : ℕ} {a : Fin n → ℕ} {x : ENat} :
    x ≤ classResidueBound L V W a ↔
      ∀ τ : ZMod V, x ≤ ∑ r : Fin L, minClassWCost L V W a r τ := by
  exact le_iInf_iff

/-- `classResidueBound` as `sInf` of its range over `ZMod V`. -/
theorem classResidueBound_eq_sInf_range (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    classResidueBound L V W a =
      sInf (Set.range (fun τ : ZMod V ↦ ∑ r : Fin L, minClassWCost L V W a r τ)) := by
  rfl

/-- Formula for `heavyBaseB1`. -/
theorem heavyBaseB1_eq (L V : ℕ) :
    heavyBaseB1 L V = (L - 1) * (V - 1) := by
  rfl

/-- Formula for `generalHeavyBaseThreshold`. -/
theorem generalHeavyBaseThreshold_eq (L V W : ℕ) :
    generalHeavyBaseThreshold L V W = ((L - 1) * wPeriod V W / L) * W + (L - 1) * (V - 1) := by
  rfl

/-- Column-wise elimination for `HasHeavyBase`. -/
theorem HasHeavyBase.le {n : ℕ} {B : ℕ} {a : Fin n → ℕ} (h : HasHeavyBase B a) (c : Fin n) :
    B ≤ a c := by
  exact h c

/-- Construction of `HasHeavyBase` from column-wise lower bounds. -/
theorem hasHeavyBase_of_forall {n : ℕ} {B : ℕ} {a : Fin n → ℕ} (h : ∀ c : Fin n, B ≤ a c) :
    HasHeavyBase B a := by
  exact h

/-- `minClassWCost` depends on the profile only through `classSum L a r` modulo `V`. -/
theorem minClassWCost_congr_classSum {L V W n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}
    {r : Fin L} {τ : ZMod V} (h : (classSum L a r : ZMod V) = (classSum L b r : ZMod V)) :
    minClassWCost L V W a r τ = minClassWCost L V W b r τ := by
  unfold minClassWCost
  simp only [h]

/-- `classResidueBound` depends on the profile only through `minClassWCost`. -/
theorem classResidueBound_congr {L V W n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}
    (h : ∀ r : Fin L, ∀ τ : ZMod V, minClassWCost L V W a r τ = minClassWCost L V W b r τ) :
    classResidueBound L V W a = classResidueBound L V W b := by
  unfold classResidueBound
  refine iInf_congr fun τ ↦ Finset.sum_congr rfl fun r _ ↦ h r τ

/-- `wPeriod` as `Nat.lcm V W / W`. -/
theorem wPeriod_eq_lcm_div (V W : ℕ) :
    wPeriod V W = Nat.lcm V W / W := by
  rfl

/-- `wPeriod V W = V / gcd(V, W)` for `W ≥ 1`. -/
theorem wPeriod_eq_div_gcd {V W : ℕ} (hW : 1 ≤ W) :
    wPeriod V W = V / Nat.gcd V W := by
  unfold wPeriod
  rw [Nat.lcm]
  have hd : Nat.gcd V W ∣ V := Nat.gcd_dvd_left V W
  rw [Nat.mul_comm V W, Nat.mul_div_assoc W hd, Nat.mul_div_cancel_left _ (by omega)]

/-- `W * wPeriod V W = lcm(V, W)`. -/
theorem mul_wPeriod_eq_lcm (V W : ℕ) :
    W * wPeriod V W = Nat.lcm V W := by
  unfold wPeriod
  exact Nat.mul_div_cancel' (Nat.dvd_lcm_right V W)

/-- `V ∣ W * wPeriod V W`. -/
theorem dvd_mul_wPeriod (V W : ℕ) :
    V ∣ W * wPeriod V W := by
  rw [mul_wPeriod_eq_lcm V W]
  exact Nat.dvd_lcm_left V W

/-- `wPeriod V W ≥ 1` for `V ≥ 1` and `W ≥ 1`. -/
theorem wPeriod_pos {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) :
    1 ≤ wPeriod V W := by
  rw [wPeriod_eq_div_gcd hW]
  have hg : Nat.gcd V W ≤ V := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left V W)
  have hgpos : 0 < Nat.gcd V W := Nat.gcd_pos_of_pos_left W (by omega)
  exact Nat.div_pos hg hgpos

/-- `wPeriod V W ≤ V` for `W ≥ 1`. -/
theorem wPeriod_le {V W : ℕ} (hW : 1 ≤ W) :
    wPeriod V W ≤ V := by
  rw [wPeriod_eq_div_gcd hW]
  exact Nat.div_le_self V _

/-- Exact `ℕ` formula for the ceiling multiplier in `B₂(L, V, W)`:
`⌈(L - 1) * lcm(V, W) / (L * W) - 1⌉ = wPeriod V W - 1 - wPeriod V W / L`. -/
theorem ceil_heavyBaseB2_eq {L V W : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W) :
    ⌈(((L - 1 : ℕ) * Nat.lcm V W : ℚ) / ((L * W : ℕ) : ℚ) - 1)⌉ =
      ((wPeriod V W - 1 - wPeriod V W / L : ℕ) : ℤ) := by
  set p := wPeriod V W with hp_def
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  have hlcm : (Nat.lcm V W : ℚ) = (p : ℚ) * (W : ℚ) := by
    have h := mul_wPeriod_eq_lcm V W
    exact_mod_cast (by rw [mul_comm]; exact h.symm : Nat.lcm V W = p * W)
  have hWne : (W : ℚ) ≠ 0 := by positivity
  have hLpos : (0 : ℚ) < (L : ℚ) := by positivity
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLpos
  have hqle : p / L ≤ p - 1 := by
    have h1 : p / L ≤ p / 2 := Nat.div_le_div_left hL (by omega)
    omega
  have hnat_eq : ((p - 1 - p / L : ℕ) : ℚ) = (p : ℚ) - 1 - ((p / L : ℕ) : ℚ) := by
    have h1 : 1 ≤ p := hp1
    have h2 : p / L ≤ p - 1 := hqle
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
  have hdiv_mod : (p : ℚ) = (L : ℚ) * ((p / L : ℕ) : ℚ) + ((p % L : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod p L).symm
  have hmod_lt : ((p % L : ℕ) : ℚ) < (L : ℚ) := by
    exact_mod_cast Nat.mod_lt p (by omega)
  have hmod_nonneg : (0 : ℚ) ≤ ((p % L : ℕ) : ℚ) := Nat.cast_nonneg _
  have hLsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hval :
      (((L - 1 : ℕ) * Nat.lcm V W : ℚ) / ((L * W : ℕ) : ℚ) - 1) =
        ((p - 1 - p / L : ℕ) : ℚ) - ((p % L : ℕ) : ℚ) / (L : ℚ) := by
    rw [hlcm, Nat.cast_mul, hLsub, hnat_eq]
    have h1 : (((L : ℚ) - 1) * ((p : ℚ) * (W : ℚ))) / ((L : ℚ) * (W : ℚ)) =
        ((L : ℚ) - 1) * (p : ℚ) / (L : ℚ) := by
      field_simp [hWne, hLne]
    rw [h1]
    have h2 : ((L : ℚ) - 1) * (p : ℚ) / (L : ℚ) = (p : ℚ) - (p : ℚ) / (L : ℚ) := by
      field_simp [hLne]
    rw [h2, hdiv_mod]
    field_simp [hLne]
    ring
  rw [hval, Int.ceil_eq_iff]
  have hfrac_nonneg : (0 : ℚ) ≤ ((p % L : ℕ) : ℚ) / (L : ℚ) := div_nonneg hmod_nonneg hLpos.le
  have hfrac_lt_one : ((p % L : ℕ) : ℚ) / (L : ℚ) < 1 := (div_lt_one hLpos).2 hmod_lt
  push_cast
  constructor <;> linarith

/-- Exact `ℕ` formula for `heavyBaseB2`:
`B₂(L, V, W) = (wPeriod V W - 1 - wPeriod V W / L) * W`. -/
theorem heavyBaseB2_eq {L V W : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W) :
    heavyBaseB2 L V W = (wPeriod V W - 1 - wPeriod V W / L) * W := by
  unfold heavyBaseB2
  rw [ceil_heavyBaseB2_eq hL hV hW, Int.toNat_natCast]

/-- Exact `ℕ` formula for `heavyBaseThreshold`. -/
theorem heavyBaseThreshold_eq {L V W : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W) :
    heavyBaseThreshold L V W =
      (wPeriod V W - 1 - wPeriod V W / L) * W + (L - 1) * (V - 1) := by
  unfold heavyBaseThreshold heavyBaseB1
  rw [heavyBaseB2_eq hL hV hW]

/-- When `L ∤ wPeriod V W`, `generalHeavyBaseThreshold` equals `heavyBaseThreshold`. -/
theorem generalHeavyBaseThreshold_eq_of_not_dvd {L V W : ℕ}
    (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W) (hnd : ¬ L ∣ wPeriod V W) :
    generalHeavyBaseThreshold L V W = heavyBaseThreshold L V W := by
  unfold generalHeavyBaseThreshold
  rw [heavyBaseThreshold_eq hL hV hW]
  unfold heavyBaseB1
  congr 2
  set p := wPeriod V W
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  have hrem_pos : 0 < p % L := Nat.pos_of_ne_zero (fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h))
  have hrem_lt : p % L < L := Nat.mod_lt p (by omega)
  have hdm := Nat.div_add_mod p L
  -- (L - 1) * p = L * (p - 1 - p / L) + (L - p % L)
  have hq : p / L ≤ p - 1 := by
    have : p / L ≤ p / 2 := Nat.div_le_div_left hL (by omega)
    omega
  have hdecomp : (L - 1) * p = (L - p % L) + L * (p - 1 - p / L) := by
    zify [hL, hp1, hq, (by omega : p % L ≤ L), (by omega : 1 ≤ L)]
    have hdmZ : (L : ℤ) * (p / L : ℕ) + (p % L : ℕ) = (p : ℕ) := by exact_mod_cast hdm
    linarith
  rw [hdecomp, Nat.add_mul_div_left _ _ (by omega : 0 < L)]
  have hsmall : (L - p % L) / L = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- When `L ∣ wPeriod V W`, `generalHeavyBaseThreshold = heavyBaseThreshold + W`. -/
theorem generalHeavyBaseThreshold_eq_add_of_dvd {L V W : ℕ}
    (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W) (hd : L ∣ wPeriod V W) :
    generalHeavyBaseThreshold L V W = heavyBaseThreshold L V W + W := by
  unfold generalHeavyBaseThreshold
  rw [heavyBaseThreshold_eq hL hV hW]
  unfold heavyBaseB1
  rcases hd with ⟨q, hq⟩
  have hp1 : 1 ≤ wPeriod V W := wPeriod_pos hV hW
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  have hdiv1 : wPeriod V W / L = q := by
    rw [hq, Nat.mul_div_right q (by omega)]
  have hdiv2 : (L - 1) * wPeriod V W / L = (L - 1) * q := by
    rw [hq, show (L - 1) * (L * q) = L * ((L - 1) * q) by ring,
      Nat.mul_div_right _ (by omega)]
  rw [hdiv1, hdiv2]
  have hsub : wPeriod V W - 1 - q + 1 = (L - 1) * q := by
    zify [hp1, (by omega : 1 ≤ L)] at hq ⊢
    have hle : q ≤ wPeriod V W - 1 := by
      have : L * q ≥ 2 * q := Nat.mul_le_mul_right q hL
      omega
    zify [hle, hp1]
    nlinarith
  calc ((L - 1) * q) * W + (L - 1) * (V - 1)
      = (wPeriod V W - 1 - q + 1) * W + (L - 1) * (V - 1) := by rw [hsub]
    _ = (wPeriod V W - 1 - q) * W + (L - 1) * (V - 1) + W := by ring

/-- Every nonempty subset of `ENat` attains its infimum. -/
theorem enat_sInf_mem {s : Set ENat} (hs : s.Nonempty) : sInf s ∈ s := by
  classical
  by_cases hfin : ∃ n : ℕ, (n : ENat) ∈ s
  · let m := Nat.find hfin
    have hm : (m : ENat) ∈ s := Nat.find_spec hfin
    have heq : sInf s = (m : ENat) := by
      apply le_antisymm (sInf_le hm)
      refine le_sInf fun x hx ↦ ?_
      cases x with
      | top => exact le_top
      | coe k => exact Nat.cast_le.2 (Nat.find_min' hfin hx)
    rw [heq]
    exact hm
  · rcases hs with ⟨x, hx⟩
    cases x with
    | top =>
      have heq : sInf s = ⊤ := eq_top_iff.2 (le_sInf fun y hy ↦ by
        cases y with
        | top => exact le_rfl
        | coe k => exact absurd ⟨k, hy⟩ hfin)
      rw [heq]
      exact hx
    | coe k => exact absurd ⟨k, hx⟩ hfin

/-- Casting a finite `ℕ`-valued sum into `ENat` distributes over `Finset.sum`. -/
theorem enat_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ENat) = ∑ i ∈ s, (f i : ENat) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- Casting a finite `ℕ`-valued sum into `ℤ` distributes over `Finset.sum`. -/
theorem int_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- Casting a finite `ℕ`-valued sum into `ZMod V` distributes over `Finset.sum`. -/
theorem zmod_cast_sum {ι : Type*} (V : ℕ) (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ZMod V) = ∑ i ∈ s, (f i : ZMod V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- Two natural numbers with the same residue modulo `L` whose difference is strictly less than `L`
must be equal. -/
theorem eq_of_mod_eq_of_dist_lt {x y L : ℕ} (hmod : x % L = y % L)
    (h1 : x < y + L) (h2 : y < x + L) : x = y := by
  have hdm1 := Nat.div_add_mod x L
  have hdm2 := Nat.div_add_mod y L
  have hdiv : x / L = y / L := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : L * (x / L + 1) ≤ L * (y / L) := Nat.mul_le_mul_left L hlt
      have hexp : L * (x / L + 1) = L * (x / L) + L := by ring
      omega
    · have hle : L * (y / L + 1) ≤ L * (x / L) := Nat.mul_le_mul_left L hgt
      have hexp : L * (y / L + 1) = L * (y / L) + L := by ring
      omega
  rw [hdiv, hmod] at hdm1
  omega

/-- If `minClassWCost L V W a r τ ≠ ⊤`, its infimum is attained by some `f : ℕ`. -/
theorem exists_eq_of_minClassWCost_ne_top {L V W n : ℕ} {a : Fin n → ℕ} {r : Fin L} {τ : ZMod V}
    (h : minClassWCost L V W a r τ ≠ ⊤) :
    ∃ f : ℕ, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (f : ZMod V) ∧
      (f : ENat) = minClassWCost L V W a r τ := by
  classical
  let S := Set.range
    (fun p : {f : ℕ // (classSum L a r : ZMod V) - τ = (W : ZMod V) * (f : ZMod V)} ↦ (p.1 : ENat))
  have hEq : minClassWCost L V W a r τ = sInf S := by
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨⟨f, hf⟩, rfl⟩
      exact minClassWCost_le_of_eq hf
    · rw [le_minClassWCost_iff]
      intro f hf
      exact sInf_le ⟨⟨f, hf⟩, rfl⟩
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply h
    rw [hEq, hempty, sInf_empty]
  rcases enat_sInf_mem hne with ⟨⟨f, hf⟩, hmin⟩
  exact ⟨f, hf, hmin.trans hEq.symm⟩

/-- Equivalence between `∃ s : ℕ, R = V * s + W * f` and the paper's condition
`0 ≤ R - W * f ∧ (R - W * f) % V = 0` in Eq. (2) for `V ≥ 1`. -/
theorem exists_vert_iff_nonneg_mod {V W : ℕ} (hV : 1 ≤ V) (R : ℤ) (f : ℕ) :
    (∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f) ↔
      0 ≤ R - (W : ℤ) * f ∧ (R - (W : ℤ) * f) % (V : ℤ) = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    have hsub : (V : ℤ) * s + (W : ℤ) * f - (W : ℤ) * f = (V : ℤ) * s := by ring
    refine ⟨?_, ?_⟩
    · rw [hsub]; positivity
    · rw [hsub, Int.mul_emod_right]
  · rintro ⟨hnn, hmod⟩
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
    have hk_nn : 0 ≤ k := by nlinarith
    refine ⟨k.toNat, ?_⟩
    have hkt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
    rw [hkt]
    linarith

/-- Any feasible block cover yields an upper bound on `optCost`. -/
theorem optCost_le_wCost {L V W n : ℕ} {a : Fin n → ℕ} (cov : BlockCover L V W a) :
    optCost L V W a ≤ (cov.wCost : ENat) :=
  iInf_le (fun c : BlockCover L V W a ↦ (c.wCost : ENat)) cov

/-- If `optCost L V W a ≠ ⊤`, it is attained by some feasible `BlockCover`. -/
theorem exists_blockCover_of_optCost_ne_top {L V W n : ℕ} {a : Fin n → ℕ}
    (h : optCost L V W a ≠ ⊤) :
    ∃ cov : BlockCover L V W a, (cov.wCost : ENat) = optCost L V W a := by
  classical
  have hne : Nonempty (BlockCover L V W a) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact h (by unfold optCost; simp)
  have hmem : optCost L V W a ∈ Set.range (fun cov : BlockCover L V W a ↦ (cov.wCost : ENat)) :=
    enat_sInf_mem (Set.range_nonempty _)
  rcases hmem with ⟨cov, hcov⟩
  exact ⟨cov, hcov⟩

/-- `optCost L V W a = ⊤` iff there is no feasible `BlockCover`. -/
theorem optCost_eq_top_iff {L V W n : ℕ} {a : Fin n → ℕ} :
    optCost L V W a = ⊤ ↔ IsEmpty (BlockCover L V W a) := by
  constructor
  · intro h
    refine ⟨fun cov ↦ ?_⟩
    have hle := optCost_le_wCost cov
    rw [h] at hle
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
  · intro h
    unfold optCost
    simp

/-- `colCost V W R ≤ f` whenever `R = V * s + W * f` for some `s : ℕ`. -/
theorem colCost_le_of_eq {V W : ℕ} {R : ℤ} {s f : ℕ} (h : R = (V : ℤ) * s + (W : ℤ) * f) :
    colCost V W R ≤ (f : ENat) := by
  unfold colCost
  exact iInf₂_le f ⟨s, h⟩

/-- If `colCost V W R ≠ ⊤`, it is attained by some `s, f : ℕ` with `R = V * s + W * f`. -/
theorem exists_eq_of_colCost_ne_top {V W : ℕ} {R : ℤ} (h : colCost V W R ≠ ⊤) :
    ∃ s f : ℕ, R = (V : ℤ) * s + (W : ℤ) * f ∧ (f : ENat) = colCost V W R := by
  classical
  have hne : (Set.range (fun p : {f : ℕ // ∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f} ↦
      (p.1 : ENat))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply h
    unfold colCost
    refine eq_top_iff.2 (le_iInf₂ fun f hf ↦ ?_)
    have : (f : ENat) ∈ Set.range (fun p : {f : ℕ // ∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f} ↦
        (p.1 : ENat)) := ⟨⟨f, hf⟩, rfl⟩
    rw [hempty] at this
    exact this.elim
  have hEq : colCost V W R =
      sInf (Set.range (fun p : {f : ℕ // ∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f} ↦
        (p.1 : ENat))) := by
    unfold colCost
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨⟨f, hf⟩, rfl⟩
      exact iInf₂_le f hf
    · refine le_iInf₂ fun f hf ↦ sInf_le ⟨⟨f, hf⟩, rfl⟩
  rw [hEq]
  rcases enat_sInf_mem hne with ⟨⟨f, s, hs⟩, hf⟩
  exact ⟨s, f, hs, hf⟩

/-- `colCost V W R = ⊤` for any negative residual `R < 0`. -/
theorem colCost_eq_top_of_neg {V W : ℕ} {R : ℤ} (hR : R < 0) :
    colCost V W R = ⊤ := by
  unfold colCost
  refine eq_top_iff.2 (le_iInf₂ fun f ⟨s, hs⟩ ↦ ?_)
  have : (0 : ℤ) ≤ (V : ℤ) * s + (W : ℤ) * f := by positivity
  omega

/-- `coverCount` is at most `L`. -/
theorem coverCount_le_L (L n : ℕ) (c : Fin n) :
    coverCount L n c ≤ L := by
  unfold coverCount
  let S := Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L)
  have hsub : S.image Fin.val ⊆ Finset.Ico (c.1 + 1 - L) (c.1 + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    omega
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.Ico (c.1 + 1 - L) (c.1 + 1)).card := Finset.card_le_card hsub
    _ = (c.1 + 1) - (c.1 + 1 - L) := Nat.card_Ico _ _
    _ ≤ L := by omega

/-- `coverCount` is at most `n - L + 1` (total number of valid horizontal starts). -/
theorem coverCount_le_starts (L n : ℕ) (c : Fin n) :
    coverCount L n c ≤ n - L + 1 := by
  unfold coverCount
  let S := Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L)
  have hsub : S.image Fin.val ⊆ Finset.range (n - L + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_range]
    omega
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range (n - L + 1)).card := Finset.card_le_card hsub
    _ = n - L + 1 := Finset.card_range _

/-- `coverCount` is at most `c + 1` (in particular, `coverCount L n 0 ≤ 1`). -/
theorem coverCount_le_succ (L n : ℕ) (c : Fin n) :
    coverCount L n c ≤ c.1 + 1 := by
  unfold coverCount
  let S := Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L)
  have hsub : S.image Fin.val ⊆ Finset.range (c.1 + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_range]
    omega
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range (c.1 + 1)).card := Finset.card_le_card hsub
    _ = c.1 + 1 := Finset.card_range _

/-- When `1 ≤ L` and `L ≤ n`, every column is covered by at least one valid horizontal start. -/
theorem one_le_coverCount {L n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) (c : Fin n) :
    1 ≤ coverCount L n c := by
  unfold coverCount
  apply Finset.card_pos.2
  refine ⟨⟨min c.1 (n - L), by omega⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- If `∀ j, t j < V`, then `horizCover L t c ≤ coverCount L n c * (V - 1)`. -/
theorem horizCover_le_coverCount_mul {L V n : ℕ} {t : Fin n → ℕ}
    (ht : ∀ j : Fin n, t j < V) (c : Fin n) :
    horizCover L t c ≤ coverCount L n c * (V - 1) := by
  unfold horizCover coverCount
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L), t j
      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L),
          (V - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := ht j
        omega
    _ = _ * (V - 1) := Finset.sum_const_nat fun _ _ ↦ rfl

/-- If `∀ j, t j < V`, then `horizCover L t c ≤ L * (V - 1)`. -/
theorem horizCover_le_L_mul {L V n : ℕ} {t : Fin n → ℕ}
    (ht : ∀ j : Fin n, t j < V) (c : Fin n) :
    horizCover L t c ≤ L * (V - 1) :=
  (horizCover_le_coverCount_mul ht c).trans (Nat.mul_le_mul_right _ (coverCount_le_L L n c))

/-- Equivalent per-column-cost characterization of `optCost` (Section 2, unnumbered equation
after Eq. (2)): `K⋆ = min { ∑_c g(a_c - T_c) : t_c ≥ 0, supported on c + L ≤ n }`. -/
theorem optCost_eq_iInf_colCost (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    optCost L V W a =
      ⨅ (t : Fin n → ℕ) (_ : ∀ c : Fin n, n < c.1 + L → t c = 0),
        ∑ c : Fin n, colCost V W ((a c : ℤ) - (horizCover L t c : ℤ)) := by
  apply le_antisymm
  · refine le_iInf₂ fun t ht ↦ ?_
    by_cases htop : ∑ c : Fin n, colCost V W ((a c : ℤ) - (horizCover L t c : ℤ)) = ⊤
    · rw [htop]; exact le_top
    · have hcol : ∀ c : Fin n, colCost V W ((a c : ℤ) - (horizCover L t c : ℤ)) ≠ ⊤ := by
        intro c hc
        apply htop
        exact eq_top_iff.2 (hc ▸ Finset.single_le_sum
          (f := fun i : Fin n ↦ colCost V W ((a i : ℤ) - (horizCover L t i : ℤ)))
          (fun _ _ ↦ bot_le) (Finset.mem_univ c))
      choose s f hsf hfeq using fun c ↦ exists_eq_of_colCost_ne_top (hcol c)
      let cov : BlockCover L V W a :=
        { t := t
          s := s
          f := f
          t_support := ht
          cover := fun c ↦ by
            have h := hsf c
            zify
            linarith }
      calc optCost L V W a ≤ (cov.wCost : ENat) := optCost_le_wCost cov
        _ = ∑ c : Fin n, (f c : ENat) := by
          unfold BlockCover.wCost
          exact enat_cast_sum Finset.univ f
        _ = ∑ c : Fin n, colCost V W ((a c : ℤ) - (horizCover L t c : ℤ)) := by
          refine Finset.sum_congr rfl fun c _ ↦ hfeq c
  · refine le_iInf fun cov ↦ ?_
    refine le_trans (iInf₂_le cov.t cov.t_support) ?_
    unfold BlockCover.wCost
    rw [enat_cast_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    refine colCost_le_of_eq (s := cov.s c) ?_
    have h := cov.cover c
    zify at h
    linarith

end Papers.arxiv_2607_23460
