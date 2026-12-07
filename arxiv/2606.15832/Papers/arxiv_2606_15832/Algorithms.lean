module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2606_15832.Defs

/-!
# SILAGE Algorithms, Equivalent Shifted Form, and Boundary Reductions

Algorithmic recursions for SILAGE in both shape regimes (`m ≥ n` and `n > m`), exact pathwise
equivalence with the implementation-efficient shifted accumulator recursion, and boundary
reductions (`n = 1`, `b_grp = 1`, and `b_grp = n`) for `arXiv:2606.15832v2` under standard Lean
axioms.

## Main declarations

* SILAGE (`m ≥ n` regime): `tableAvg`, `Alg1StepDraw`, `alg1NextTable`, `alg1Run`, `alg1IterX`,
  `alg1IterTable`, `alg1IterEst`, `alg1Run_depend_prefix`.
* SILAGE (`n > m` regime) and implementation-efficient form: `AnchoredSubset`, `Alg2StepDraw`,
  `activeGroups`, `alg2Drift`, `alg2NextTable`, `alg2Run`, `alg2IterX`, `alg2IterTable`,
  `alg2IterEst`, `alg2Run_depend_prefix`, `alg3Run`, `alg3_implicit_eq_alg2`,
  `alg3_iterX_eq_alg2`.
* Boundary reductions: `alg1NextTable_single_group`, `alg2NextTable_unit_batch`,
  `alg2NextTable_full_batch_eq_alg1`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{algsilage1}`: `Alg1StepDraw`, `alg1NextTable`, `alg1Run`, `alg1IterX`, `alg1IterTable`,
  `alg1IterEst`, `alg1Run_depend_prefix`, `alg1NextTable_single_group`.
* `\label{algsilage2a}`: `AnchoredSubset`, `Alg2StepDraw`, `activeGroups`, `alg2Drift`,
  `alg2NextTable`, `alg2Run`, `alg2IterX`, `alg2IterTable`, `alg2IterEst`,
  `alg2Run_depend_prefix`, `alg2NextTable_unit_batch`, `alg2NextTable_full_batch_eq_alg1`.
* `\label{algsilage2}`, `\label{eq:implicit-g-from-hq}`:
  `alg3Run`, `alg3_implicit_eq_alg2`, `alg3_iterX_eq_alg2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset Set
open scoped RealInnerProductSpace

/-! ### SILAGE in the `m ≥ n` regime -/

/-- Uniform average `(n : ℝ)⁻¹ • ∑ i, g i` of an `n`-entry gradient table on `ℝ^d`. -/
def tableAvg {d n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i

theorem tableAvg_def {d n : ℕ} :
    @tableAvg d n = fun g ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i := by
  rfl

@[simp]
theorem tableAvg_apply {d n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    tableAvg g = (n : ℝ)⁻¹ • ∑ i : Fin n, g i := by
  rfl

/-- Single-step draw type `(θ, i_anc, j)` for SILAGE in the `m ≥ n` regime. -/
abbrev Alg1StepDraw (n m : ℕ) : Type :=
  Bool × Fin n × (Fin n → Fin m)

/-- Table update of SILAGE in the `m ≥ n` regime at new iterate `xNext = x - γ • tableAvg g`. -/
def alg1NextTable {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg1StepDraw n m) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if s.1 = true ∧ i = s.2.1 then
    gradient (groupObj fij i) xNext
  else
    g i + (gradient (fij i (s.2.2 i)) xNext - gradient (fij i (s.2.2 i)) x)

theorem alg1NextTable_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg1StepDraw n m) :
    alg1NextTable fij x xNext g s = fun i ↦
      if s.1 = true ∧ i = s.2.1 then
        gradient (groupObj fij i) xNext
      else
        g i + (gradient (fij i (s.2.2 i)) xNext - gradient (fij i (s.2.2 i)) x) := by
  rfl

@[simp]
theorem alg1NextTable_apply {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg1StepDraw n m) (i : Fin n) :
    alg1NextTable fij x xNext g s i =
      if s.1 = true ∧ i = s.2.1 then
        gradient (groupObj fij i) xNext
      else
        g i + (gradient (fij i (s.2.2 i)) xNext - gradient (fij i (s.2.2 i)) x) := by
  rfl

/-- Trajectory recursion `(x^t, g^t_table)` of SILAGE (`m ≥ n` regime) along a draw sequence `ξ`. -/
def alg1Run {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => (x₀, g₀)
  | t + 1 =>
    let cur := alg1Run fij γ x₀ g₀ ξ t
    let xNext := cur.1 - γ • tableAvg cur.2
    (xNext, alg1NextTable fij cur.1 xNext cur.2 (ξ t))

/-- Iterate `x^t` of SILAGE in the `m ≥ n` regime. -/
def alg1IterX {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (alg1Run fij γ x₀ g₀ ξ t).1

/-- Table `(g_i^t)_i` of SILAGE in the `m ≥ n` regime. -/
def alg1IterTable {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) : Fin n → EuclideanSpace ℝ (Fin d) :=
  (alg1Run fij γ x₀ g₀ ξ t).2

/-- Aggregated descent estimator `g^t = (1 / n) • ∑ i, g_i^t` of SILAGE in the `m ≥ n` regime. -/
def alg1IterEst {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  tableAvg (alg1IterTable fij γ x₀ g₀ ξ t)

/-- Pairs the iterate `alg1IterX` and gradient table `alg1IterTable` into `alg1Run`. -/
theorem alg1Run_eq_pair {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    alg1Run fij γ x₀ g₀ ξ t = (alg1IterX fij γ x₀ g₀ ξ t, alg1IterTable fij γ x₀ g₀ ξ t) := by
  rfl

@[simp]
theorem alg1IterX_zero {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) :
    alg1IterX fij γ x₀ g₀ ξ 0 = x₀ := by
  rfl

@[simp]
theorem alg1IterTable_zero {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) :
    alg1IterTable fij γ x₀ g₀ ξ 0 = g₀ := by
  rfl

@[simp]
theorem alg1IterEst_zero {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) :
    alg1IterEst fij γ x₀ g₀ ξ 0 = tableAvg g₀ := by
  rfl

@[simp]
theorem alg1IterX_succ {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    alg1IterX fij γ x₀ g₀ ξ (t + 1) =
      alg1IterX fij γ x₀ g₀ ξ t - γ • alg1IterEst fij γ x₀ g₀ ξ t := by
  rfl

@[simp]
theorem alg1IterTable_succ {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    alg1IterTable fij γ x₀ g₀ ξ (t + 1) =
      alg1NextTable fij (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterX fij γ x₀ g₀ ξ (t + 1))
        (alg1IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
  rfl

/-- Unfolds the aggregated estimator `alg1IterEst` as `tableAvg` of `alg1IterTable`. -/
theorem alg1IterEst_eq_tableAvg {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    alg1IterEst fij γ x₀ g₀ ξ t = tableAvg (alg1IterTable fij γ x₀ g₀ ξ t) := by
  rfl

/-- Causality of `alg1Run`: the state `(x^t, g^t)` depends only on draws strictly before `t`. -/
theorem alg1Run_depend_prefix {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) {ξ₁ ξ₂ : ℕ → Alg1StepDraw n m} (h : ∀ k < t, ξ₁ k = ξ₂ k) :
    alg1Run fij γ x₀ g₀ ξ₁ t = alg1Run fij γ x₀ g₀ ξ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [alg1Run, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h t (Nat.lt_succ_self t)]

/-- Identifies `alg1IterX` as the first projection of `alg1Run`. -/
theorem alg1IterX_eq_fst {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    alg1IterX fij γ x₀ g₀ ξ t = (alg1Run fij γ x₀ g₀ ξ t).1 := by
  rfl

/-- Identifies `alg1IterTable` as the second projection of `alg1Run`. -/
theorem alg1IterTable_eq_snd {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    alg1IterTable fij γ x₀ g₀ ξ t = (alg1Run fij γ x₀ g₀ ξ t).2 := by
  rfl

/-! ### SILAGE in the `n > m` regime and implementation-efficient shifted form -/

/-- Valid anchored subset pair `(i_anc, Ω)` for SILAGE in the `n > m` regime: `Ω` is a subset of
`Finset.univ.erase i_anc` of cardinality `b_grp - 1`. -/
abbrev AnchoredSubset (n b_grp : ℕ) : Type :=
  { p : Fin n × Finset (Fin n) // p.2 ∈ (Finset.univ.erase p.1).powersetCard (b_grp - 1) }

/-- Single-step draw type `((i_anc, Ω), j)` for SILAGE in the `n > m` regime. -/
abbrev Alg2StepDraw (n m b_grp : ℕ) : Type :=
  AnchoredSubset n b_grp × (Fin n → Fin m)

/-- Active group set `Ω̃ = insert i_anc Ω` of cardinality `b_grp` in the `n > m` regime. -/
def activeGroups {n b_grp : ℕ} (s : AnchoredSubset n b_grp) : Finset (Fin n) :=
  insert s.1.1 s.1.2

theorem activeGroups_def {n b_grp : ℕ} :
    @activeGroups n b_grp = fun s ↦ insert s.1.1 s.1.2 := by
  rfl

@[simp]
theorem activeGroups_apply {n b_grp : ℕ} (s : AnchoredSubset n b_grp) :
    activeGroups s = insert s.1.1 s.1.2 := by
  rfl

/-- The anchor group `s.1.1` does not belong to the auxiliary recursive subset `s.1.2`. -/
theorem anchor_notMem_recSubset {n b_grp : ℕ} (s : AnchoredSubset n b_grp) :
    s.1.1 ∉ s.1.2 := by
  have hmem := (Finset.mem_powersetCard.mp s.2).1
  intro h
  exact (Finset.mem_erase.mp (hmem h)).1 rfl

@[simp]
theorem card_recSubset {n b_grp : ℕ} (s : AnchoredSubset n b_grp) :
    #s.1.2 = b_grp - 1 :=
  (Finset.mem_powersetCard.mp s.2).2

/-- The active group set `activeGroups s` has cardinality `b_grp` whenever `1 ≤ b_grp`. -/
theorem card_activeGroups {n b_grp : ℕ} (hb : 1 ≤ b_grp) (s : AnchoredSubset n b_grp) :
    #(activeGroups s) = b_grp := by
  rw [activeGroups_apply, Finset.card_insert_of_notMem (anchor_notMem_recSubset s),
    card_recSubset]
  omega

/-- Shared drift `d^t = (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups s.1, Δ_i^t` in the `n > m` regime. -/
def alg2Drift {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) (s : Alg2StepDraw n m b_grp) :
    EuclideanSpace ℝ (Fin d) :=
  (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups s.1,
    (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x)

theorem alg2Drift_def {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    alg2Drift fij x xNext = fun s : Alg2StepDraw n m b_grp ↦
      (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups s.1,
        (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x) := by
  rfl

@[simp]
theorem alg2Drift_apply {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) (s : Alg2StepDraw n m b_grp) :
    alg2Drift fij x xNext s =
      (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups s.1,
        (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x) := by
  rfl

/-- Analysis-friendly table update of SILAGE in the `n > m` regime: anchor reset on `s.1.1.1`,
recursive update on `s.1.1.2`, and shared drift `alg2Drift` outside `activeGroups s.1`. -/
def alg2NextTable {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg2StepDraw n m b_grp) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if i = s.1.1.1 then
    gradient (groupObj fij i) xNext
  else if i ∈ s.1.1.2 then
    g i + (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x)
  else
    g i + alg2Drift fij x xNext s

theorem alg2NextTable_def {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg2StepDraw n m b_grp) :
    alg2NextTable fij x xNext g s = fun i ↦
      if i = s.1.1.1 then
        gradient (groupObj fij i) xNext
      else if i ∈ s.1.1.2 then
        g i + (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x)
      else
        g i + alg2Drift fij x xNext s := by
  rfl

@[simp]
theorem alg2NextTable_apply {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg2StepDraw n m b_grp) (i : Fin n) :
    alg2NextTable fij x xNext g s i =
      if i = s.1.1.1 then
        gradient (groupObj fij i) xNext
      else if i ∈ s.1.1.2 then
        g i + (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x)
      else
        g i + alg2Drift fij x xNext s := by
  rfl

/-- Trajectory recursion `(x^t, g^t_table)` of SILAGE (`n > m` regime) along `ξ`. -/
def alg2Run {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => (x₀, g₀)
  | t + 1 =>
    let cur := alg2Run fij γ x₀ g₀ ξ t
    let xNext := cur.1 - γ • tableAvg cur.2
    (xNext, alg2NextTable fij cur.1 xNext cur.2 (ξ t))

/-- Iterate `x^t` of SILAGE in the `n > m` regime. -/
def alg2IterX {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (alg2Run fij γ x₀ g₀ ξ t).1

/-- Table `(g_i^t)_i` of SILAGE in the `n > m` regime. -/
def alg2IterTable {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) : Fin n → EuclideanSpace ℝ (Fin d) :=
  (alg2Run fij γ x₀ g₀ ξ t).2

/-- Aggregated descent estimator `g^t = (1 / n) • ∑ i, g_i^t` of SILAGE in the `n > m` regime. -/
def alg2IterEst {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  tableAvg (alg2IterTable fij γ x₀ g₀ ξ t)

/-- Pairs the iterate `alg2IterX` and gradient table `alg2IterTable` into `alg2Run`. -/
theorem alg2Run_eq_pair {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    alg2Run fij γ x₀ g₀ ξ t = (alg2IterX fij γ x₀ g₀ ξ t, alg2IterTable fij γ x₀ g₀ ξ t) := by
  rfl

@[simp]
theorem alg2IterX_zero {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) :
    alg2IterX fij γ x₀ g₀ ξ 0 = x₀ := by
  rfl

@[simp]
theorem alg2IterTable_zero {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) :
    alg2IterTable fij γ x₀ g₀ ξ 0 = g₀ := by
  rfl

@[simp]
theorem alg2IterEst_zero {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) :
    alg2IterEst fij γ x₀ g₀ ξ 0 = tableAvg g₀ := by
  rfl

@[simp]
theorem alg2IterX_succ {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    alg2IterX fij γ x₀ g₀ ξ (t + 1) =
      alg2IterX fij γ x₀ g₀ ξ t - γ • alg2IterEst fij γ x₀ g₀ ξ t := by
  rfl

@[simp]
theorem alg2IterTable_succ {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    alg2IterTable fij γ x₀ g₀ ξ (t + 1) =
      alg2NextTable fij (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterX fij γ x₀ g₀ ξ (t + 1))
        (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
  rfl

/-- Unfolds the aggregated estimator `alg2IterEst` as `tableAvg` of `alg2IterTable`. -/
theorem alg2IterEst_eq_tableAvg {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    alg2IterEst fij γ x₀ g₀ ξ t = tableAvg (alg2IterTable fij γ x₀ g₀ ξ t) := by
  rfl

/-- Causality of `alg2Run`: the state `(x^t, g^t)` depends only on draws strictly before `t`. -/
theorem alg2Run_depend_prefix {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) {ξ₁ ξ₂ : ℕ → Alg2StepDraw n m b_grp} (h : ∀ k < t, ξ₁ k = ξ₂ k) :
    alg2Run fij γ x₀ g₀ ξ₁ t = alg2Run fij γ x₀ g₀ ξ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [alg2Run, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h t (Nat.lt_succ_self t)]

/-- Identifies `alg2IterX` as the first projection of `alg2Run`. -/
theorem alg2IterX_eq_fst {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    alg2IterX fij γ x₀ g₀ ξ t = (alg2Run fij γ x₀ g₀ ξ t).1 := by
  rfl

/-- Identifies `alg2IterTable` as the second projection of `alg2Run`. -/
theorem alg2IterTable_eq_snd {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    alg2IterTable fij γ x₀ g₀ ξ t = (alg2Run fij γ x₀ g₀ ξ t).2 := by
  rfl

/-- Implementation-efficient shifted recursion `(x^t, h^t_table, q^t, h^t_agg)` for SILAGE in the
`n > m` regime, updating only entries in `activeGroups` and accumulating shared drift in `q^t`. -/
def alg3Run {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (h₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, h₀, 0, tableAvg h₀)
  | t + 1 =>
    let cur := alg3Run fij γ x₀ h₀ ξ t
    let x := cur.1
    let hTbl := cur.2.1
    let q := cur.2.2.1
    let hAgg := cur.2.2.2
    let xNext := x - γ • (hAgg + q)
    let s := ξ t
    let iAnc := s.1.1.1
    let Ω := s.1.1.2
    let dDrift := alg2Drift fij x xNext s
    let ΔAnc := gradient (fij iAnc (s.2 iAnc)) xNext - gradient (fij iAnc (s.2 iAnc)) x
    let qNext := q + dDrift
    let hAggNext :=
      hAgg + (n : ℝ)⁻¹ • (gradient (groupObj fij iAnc) xNext - hTbl iAnc - q - ΔAnc)
    let hNext : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
      if i = iAnc then
        gradient (groupObj fij i) xNext - qNext
      else if i ∈ Ω then
        hTbl i + (gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x) - dDrift
      else
        hTbl i
    (xNext, hNext, qNext, hAggNext)

/-- Exact pathwise equivalence between the implementation-efficient shifted recursion `alg3Run`
and the analysis-friendly recursion `alg2Run`: for all `t ≥ 0`, `h_i^t + q^t = g_i^t`,
`h^t_agg = tableAvg h^t`, `h^t_agg + q^t = g^t`, and both generate the identical iterate `x^t`. -/
theorem alg3_implicit_eq_alg2 {d n m b_grp : ℕ} (hn : 0 < n) (hb : 1 ≤ b_grp)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    (alg3Run fij γ x₀ g₀ ξ t).1 = alg2IterX fij γ x₀ g₀ ξ t ∧
      (∀ i : Fin n,
        (alg3Run fij γ x₀ g₀ ξ t).2.1 i + (alg3Run fij γ x₀ g₀ ξ t).2.2.1 =
          alg2IterTable fij γ x₀ g₀ ξ t i) ∧
      (alg3Run fij γ x₀ g₀ ξ t).2.2.2 = tableAvg (alg3Run fij γ x₀ g₀ ξ t).2.1 ∧
      (alg3Run fij γ x₀ g₀ ξ t).2.2.2 + (alg3Run fij γ x₀ g₀ ξ t).2.2.1 =
        alg2IterEst fij γ x₀ g₀ ξ t := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb0 : (b_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction t with
  | zero =>
    refine ⟨rfl, fun i ↦ by simp [alg3Run], rfl, ?_⟩
    simp [alg3Run, alg2IterEst_zero]
  | succ t ih =>
    rcases ih with ⟨hx, htbl, hhagg, hest⟩
    have hx_next : (alg3Run fij γ x₀ g₀ ξ (t + 1)).1 = alg2IterX fij γ x₀ g₀ ξ (t + 1) := by
      simp only [alg3Run, hx, hest, alg2IterX_succ]
    have htbl_next : ∀ i : Fin n,
        (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 i + (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.2.1 =
          alg2IterTable fij γ x₀ g₀ ξ (t + 1) i := by
      intro i
      simp only [alg3Run, alg2IterTable_succ, alg2NextTable_apply]
      rw [show (alg3Run fij γ x₀ g₀ ξ t).1 -
          γ • ((alg3Run fij γ x₀ g₀ ξ t).2.2.2 + (alg3Run fij γ x₀ g₀ ξ t).2.2.1) =
          alg2IterX fij γ x₀ g₀ ξ (t + 1) by rw [hx, hest, alg2IterX_succ]]
      rw [hx]
      by_cases hi1 : i = (ξ t).1.1.1
      · simp [hi1]
      · by_cases hi2 : i ∈ (ξ t).1.1.2
        · simp only [hi1, ↓reduceIte, hi2]
          calc (alg3Run fij γ x₀ g₀ ξ t).2.1 i +
                (gradient (fij i ((ξ t).2 i)) (alg2IterX fij γ x₀ g₀ ξ (t + 1)) -
                  gradient (fij i ((ξ t).2 i)) (alg2IterX fij γ x₀ g₀ ξ t)) -
                alg2Drift fij (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterX fij γ x₀ g₀ ξ (t + 1)) (ξ t) +
                ((alg3Run fij γ x₀ g₀ ξ t).2.2.1 +
                  alg2Drift fij (alg2IterX fij γ x₀ g₀ ξ t)
                    (alg2IterX fij γ x₀ g₀ ξ (t + 1)) (ξ t))
              = ((alg3Run fij γ x₀ g₀ ξ t).2.1 i + (alg3Run fij γ x₀ g₀ ξ t).2.2.1) +
                (gradient (fij i ((ξ t).2 i)) (alg2IterX fij γ x₀ g₀ ξ (t + 1)) -
                  gradient (fij i ((ξ t).2 i)) (alg2IterX fij γ x₀ g₀ ξ t)) := by abel
            _ = alg2IterTable fij γ x₀ g₀ ξ t i +
                (gradient (fij i ((ξ t).2 i)) (alg2IterX fij γ x₀ g₀ ξ (t + 1)) -
                  gradient (fij i ((ξ t).2 i)) (alg2IterX fij γ x₀ g₀ ξ t)) := by rw [htbl i]
        · simp only [hi1, ↓reduceIte, hi2]
          rw [← add_assoc, htbl i]
    have hhagg_next :
        (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.2.2 =
          tableAvg (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 := by
      set s := ξ t
      set iAnc := s.1.1.1
      set Ω := s.1.1.2
      set xCur := alg2IterX fij γ x₀ g₀ ξ t
      set xNxt := alg2IterX fij γ x₀ g₀ ξ (t + 1)
      set hTbl := (alg3Run fij γ x₀ g₀ ξ t).2.1
      set q := (alg3Run fij γ x₀ g₀ ξ t).2.2.1
      set dDrift := alg2Drift fij xCur xNxt s
      let Δ : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ gradient (fij i (s.2 i)) xNxt - gradient (fij i (s.2 i)) xCur
      have hnotMem : iAnc ∉ Ω := anchor_notMem_recSubset s.1
      have hb_sum : (b_grp : ℝ) • dDrift = Δ iAnc + ∑ i ∈ Ω, Δ i := by
        simp only [dDrift, alg2Drift_apply, activeGroups_apply,
          Finset.sum_insert hnotMem, smul_smul, mul_inv_cancel₀ hb0, one_smul, Δ, iAnc, Ω]
      have hstep_x : (alg3Run fij γ x₀ g₀ ξ t).1 -
          γ • ((alg3Run fij γ x₀ g₀ ξ t).2.2.2 + q) = xNxt := by
        simpa [alg3Run, q] using hx_next
      have hNext_diff : ∀ i : Fin n,
          (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 i - hTbl i =
            if i = iAnc then
              gradient (groupObj fij iAnc) xNxt - (q + dDrift) - hTbl iAnc
            else if i ∈ Ω then
              Δ i - dDrift
            else 0 := by
        intro i
        dsimp only [alg3Run]
        rw [show (alg3Run fij γ x₀ g₀ ξ t).2.2.1 = q from rfl, hstep_x, hx]
        by_cases h1 : i = iAnc
        · subst h1; simp [hTbl, q, dDrift, s, iAnc]
        · by_cases h2 : i ∈ Ω
          · simp only [h1, ↓reduceIte, h2, Δ, hTbl, dDrift, s, iAnc, Ω]; abel
          · simp [h1, h2, hTbl, s, iAnc, Ω]
      have hsum_diff : ∑ i : Fin n, ((alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 i - hTbl i) =
          gradient (groupObj fij iAnc) xNxt - hTbl iAnc - q - Δ iAnc := by
        rw [sum_congr rfl fun i _ ↦ hNext_diff i]
        have hsplit : ∑ i : Fin n,
            (if i = iAnc then gradient (groupObj fij iAnc) xNxt - (q + dDrift) - hTbl iAnc
              else if i ∈ Ω then Δ i - dDrift else 0) =
            (gradient (groupObj fij iAnc) xNxt - (q + dDrift) - hTbl iAnc) +
              ∑ i ∈ Ω, (Δ i - dDrift) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iAnc)]
          simp only [↓reduceIte]
          congr 1
          have hsub_Ω : Ω ⊆ Finset.univ.erase iAnc := (Finset.mem_powersetCard.mp s.1.2).1
          rw [← Finset.sum_subset hsub_Ω]
          · refine sum_congr rfl fun i hi ↦ ?_
            have hne : i ≠ iAnc := fun heq ↦ hnotMem (heq ▸ hi)
            simp [hne, hi]
          · intro i hi hni
            have hne : i ≠ iAnc := (Finset.mem_erase.mp hi).1
            simp [hne, hni]
        rw [hsplit, sum_sub_distrib, sum_const, card_recSubset, ← Nat.cast_smul_eq_nsmul ℝ,
          Nat.cast_sub hb, Nat.cast_one]
        have h1 : (gradient (groupObj fij iAnc) xNxt - (q + dDrift) - hTbl iAnc) +
            ((∑ i ∈ Ω, Δ i) - ((b_grp : ℝ) - 1) • dDrift) =
            gradient (groupObj fij iAnc) xNxt - hTbl iAnc - q +
              ((∑ i ∈ Ω, Δ i) - (b_grp : ℝ) • dDrift) := by
          rw [sub_smul, one_smul]; abel
        rw [h1, hb_sum]; abel
      have htable_eq :
          tableAvg (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 =
            tableAvg hTbl +
              (n : ℝ)⁻¹ • (gradient (groupObj fij iAnc) xNxt - hTbl iAnc - q - Δ iAnc) := by
        rw [tableAvg_apply, tableAvg_apply, ← smul_add, ← hsum_diff, ← sum_add_distrib]
        congr 1; ext i; abel
      rw [htable_eq]
      dsimp only [alg3Run]
      rw [show (alg3Run fij γ x₀ g₀ ξ t).2.2.1 = q from rfl, hstep_x, hx, hhagg]
    refine ⟨hx_next, htbl_next, hhagg_next, ?_⟩
    rw [hhagg_next, alg2IterEst_eq_tableAvg, tableAvg_apply, tableAvg_apply]
    have hsum_q : ∑ i : Fin n,
        ((alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 i + (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.2.1) =
        (∑ i : Fin n, (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.1 i) +
          (n : ℝ) • (alg3Run fij γ x₀ g₀ ξ (t + 1)).2.2.1 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    simp_rw [← htbl_next]
    rw [hsum_q, smul_add, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- Both `alg3Run` and `alg2Run` generate the exact same iterate sequence `x^t` for all `t ≥ 0`. -/
theorem alg3_iterX_eq_alg2 {d n m b_grp : ℕ} (hn : 0 < n) (hb : 1 ≤ b_grp)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    (alg3Run fij γ x₀ g₀ ξ t).1 = alg2IterX fij γ x₀ g₀ ξ t :=
  (alg3_implicit_eq_alg2 hn hb fij γ x₀ g₀ ξ t).1

/-! ### Boundary reductions (`n = 1`, `b_grp = 1`, and `b_grp = n`) -/

/-- Single-group (`n = 1`) PAGE reduction: `alg1NextTable` either refreshes to the exact full
gradient `gradient (avgObj fij) xNext` or takes a single-sample recursive gradient increment. -/
theorem alg1NextTable_single_group {d m : ℕ}
    (fij : Fin 1 → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin 1 → EuclideanSpace ℝ (Fin d))
    (s : Alg1StepDraw 1 m) :
    alg1NextTable fij x xNext g s 0 =
      if s.1 = true then
        gradient (avgObj fij) xNext
      else
        g 0 + (gradient (fij 0 (s.2.2 0)) xNext - gradient (fij 0 (s.2.2 0)) x) := by
  have h0 : s.2.1 = 0 := Subsingleton.elim _ _
  have havg : avgObj fij = groupObj fij 0 := by ext y; simp [avgObj_apply]
  rw [alg1NextTable_apply]
  by_cases hs : s.1 = true <;> simp [hs, h0, havg]

/-- Unit-batch (`b_grp = 1`) SILVER-type reduction: the recursive subset is empty, so
`alg2NextTable` resets the single anchor `s.1.1.1` and shifts every other entry by that anchor's
increment. -/
theorem alg2NextTable_unit_batch {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg2StepDraw n m 1) (i : Fin n) :
    alg2NextTable fij x xNext g s i =
      if i = s.1.1.1 then
        gradient (groupObj fij i) xNext
      else
        g i + (gradient (fij s.1.1.1 (s.2 s.1.1.1)) xNext -
          gradient (fij s.1.1.1 (s.2 s.1.1.1)) x) := by
  have hempty : s.1.1.2 = ∅ := Finset.card_eq_zero.mp (card_recSubset s.1)
  simp [alg2NextTable_apply, alg2Drift_apply, activeGroups_apply, hempty]

/-- Full-group-batch (`b_grp = n`) boundary coincidence: every non-anchor group lies in the
recursive subset, so `alg2NextTable` coincides pathwise with `alg1NextTable` at `θ = true` (and
in particular the `m ≥ n` and `n > m` algorithms coincide at `n = m` with `p = 1`, `b_grp = m`). -/
theorem alg2NextTable_full_batch_eq_alg1 {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg2StepDraw n m n) (i : Fin n) :
    alg2NextTable fij x xNext g s i = alg1NextTable fij x xNext g (true, s.1.1.1, s.2) i := by
  have herase : s.1.1.2 = Finset.univ.erase s.1.1.1 := by
    have hmem := Finset.mem_powersetCard.mp s.1.2
    refine Finset.eq_of_subset_of_card_le hmem.1 ?_
    rw [hmem.2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [alg2NextTable_apply, alg1NextTable_apply, true_and, herase, Finset.mem_erase,
    Finset.mem_univ, and_true]
  by_cases hi : i = s.1.1.1 <;> simp [hi]

end Papers.arxiv_2606_15832
