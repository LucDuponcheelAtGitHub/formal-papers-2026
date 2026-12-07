module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Nonexistence of
   Whirling-Knight Tours at Half Coil Count for $n \equiv 4, 6 \pmod 8$", arXiv:2605.04603,
   https://arxiv.org/abs/2605.04603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04603.Defs
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cycle-Cover LP Relaxation, Farkas Infeasibility, Reduction Lemma, and $n = 3$ Example

Formalization of the cycle-cover LP relaxation $(\mathrm{LP}_{n,c})$, its standard-form LP bridge
to `LinearProgramming`, the Farkas infeasibility theorem, the Reduction Lemma `\label{lem:red}`,
the `TauCeti.ArrowWalk` Hamiltonian-cycle bridge, and the illustrative $n = 3, c = 2$ punctured
board example. All proofs use only standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_04603.sum_farkasLHS_mul_eq_farkasRHS`: algebraic Farkas identity
  $\sum_e \mathrm{LHS}_e x_e = \mathrm{RHS}$.
- `Papers.arxiv_2605_04603.CycleCoverRow`,
  `Papers.arxiv_2605_04603.cycleCoverLPMatrix`,
  `Papers.arxiv_2605_04603.cycleCoverLPRhs`,
  `Papers.arxiv_2605_04603.cycleCoverDualVec`,
  `Papers.arxiv_2605_04603.isCycleCoverLPFeasible_iff_isPrimalFeasible`,
  `Papers.arxiv_2605_04603.isFarkasCertificate_iff_isDualFeasible`: standard-form LP bridge to
  `LinearProgramming.IsPrimalFeasible` and `LinearProgramming.IsDualFeasible`.
- `Papers.arxiv_2605_04603.not_isCycleCoverLPFeasible_of_farkasCertificate`: infeasibility from a
  Farkas certificate (`\eqref{eq:LHS}`, `\eqref{eq:RHS}`) via `LinearProgramming.weak_duality`.
- `Papers.arxiv_2605_04603.tourArcIndicator`,
  `Papers.arxiv_2605_04603.isCycleCoverLPFeasible_tourArcIndicator`,
  `Papers.arxiv_2605_04603.lpFeasible_of_hasWhirlingTourWithCoils`,
  `Papers.arxiv_2605_04603.not_hasWhirlingTourWithCoils_of_lpInfeasible`,
  `Papers.arxiv_2605_04603.not_hasWhirlingTourWithCoils_of_farkasCertificate`: Reduction Lemma
  `\label{lem:red}`.
- `Papers.arxiv_2605_04603.arrowWalkCoilCount`,
  `Papers.arxiv_2605_04603.HasArrowWhirlingTourWithCoils`,
  `Papers.arxiv_2605_04603.hasWhirlingTourWithCoils_of_hasArrowWhirlingTourWithCoils`,
  `Papers.arxiv_2605_04603.not_hasArrowWhirlingTourWithCoils_of_not_hasWhirlingTourWithCoils`,
  `Papers.arxiv_2605_04603.hasWhirlingTourWithCoils_iff_hasArrowWhirlingTourWithCoils`:
  `TauCeti.ArrowWalk` cycle bridge.
- `Papers.arxiv_2605_04603.PuncturedBoard3`,
  `Papers.arxiv_2605_04603.whirlingKnightDigraph3`,
  `Papers.arxiv_2605_04603.n3CrossesNorth`,
  `Papers.arxiv_2605_04603.n3PlumbWeight`,
  `Papers.arxiv_2605_04603.tour3`,
  `Papers.arxiv_2605_04603.isCycleCoverLPFeasible_tour3`,
  `Papers.arxiv_2605_04603.eq_tour3ArcIndicator_of_isCycleCoverLPFeasible_n3`,
  `Papers.arxiv_2605_04603.eq_three_of_isCycleCoverLPFeasible_n3`,
  `Papers.arxiv_2605_04603.isFarkasCertificate_n3_two`,
  `Papers.arxiv_2605_04603.not_exists_isCycleCoverLPFeasible_n3_two`: $n = 3, c = 2$ example.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04603`):
  Section `\label{sec:setup}` (`\label{lem:red}`, `\eqref{eq:LHS}`, `\eqref{eq:RHS}`, and
  `figs/fig_n3_cycle_mp.pdf`,
  `figs/fig_n3_cert_mp.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_04603

open Finset
open scoped Matrix

/-- Canonical `Fintype` instance on `(whirlingKnightDigraph n).arcSet`. -/
instance instFintypeArcSetWhirlingKnightDigraph (n : ℕ) :
    Fintype (whirlingKnightDigraph n).arcSet :=
  @Subtype.fintype ((Fin n × Fin n) × (Fin n × Fin n)) _
    (fun p ↦ decidable_of_iff ((whirlingKnightDigraph n).Adj p.1 p.2)
      (Digraph.mem_arcSet_iff (D := whirlingKnightDigraph n)).symm)
    inferInstance

/-! ### Farkas Infeasibility and Standard-Form LP Bridge -/

section FarkasLPBridge

/-- Multiplying the cycle-cover LP constraints by `(α, β, γ)` and summing over all arcs yields
the algebraic Farkas identity $\sum_e \mathrm{LHS}_e \, x_e = \mathrm{RHS}$. -/
theorem sum_farkasLHS_mul_eq_farkasRHS {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ}
    (hx : IsCycleCoverLPFeasible D w c x) (α β : V → ℝ) (γ : ℝ) :
    ∑ e : D.arcSet, farkasLHS α β γ w e * x e = farkasRHS α β γ c := by
  have h_in : ∑ e : D.arcSet, α e.1.2 * x e = ∑ v : V, α v := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset D.arcSet) (fun e ↦ e.1.2)
      (fun e ↦ α e.1.2 * x e)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc ∑ e : D.arcSet with e.1.2 = v, α e.1.2 * x e
        = ∑ e : D.arcSet with e.1.2 = v, α v * x e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [(Finset.mem_filter.mp he).2]
      _ = α v * ∑ e : D.arcSet with e.1.2 = v, x e := (Finset.mul_sum _ _ _).symm
      _ = α v := by rw [hx.sum_in_eq v, mul_one]
  have h_out : ∑ e : D.arcSet, β e.1.1 * x e = ∑ v : V, β v := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset D.arcSet) (fun e ↦ e.1.1)
      (fun e ↦ β e.1.1 * x e)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc ∑ e : D.arcSet with e.1.1 = v, β e.1.1 * x e
        = ∑ e : D.arcSet with e.1.1 = v, β v * x e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [(Finset.mem_filter.mp he).2]
      _ = β v * ∑ e : D.arcSet with e.1.1 = v, x e := (Finset.mul_sum _ _ _).symm
      _ = β v := by rw [hx.sum_out_eq v, mul_one]
  have h_wt : ∑ e : D.arcSet, γ * w e * x e = c * γ := by
    calc ∑ e : D.arcSet, γ * w e * x e
        = ∑ e : D.arcSet, γ * (w e * x e) := by
          refine Finset.sum_congr rfl fun e _ ↦ by ring
      _ = γ * ∑ e : D.arcSet, w e * x e := (Finset.mul_sum _ _ _).symm
      _ = c * γ := by rw [hx.sum_weight_eq, mul_comm]
  calc ∑ e : D.arcSet, farkasLHS α β γ w e * x e
      = ∑ e : D.arcSet, (α e.1.2 * x e + β e.1.1 * x e + γ * w e * x e) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [farkasLHS_apply]; ring
    _ = (∑ e : D.arcSet, α e.1.2 * x e) + (∑ e : D.arcSet, β e.1.1 * x e) +
          (∑ e : D.arcSet, γ * w e * x e) := by
        simp only [Finset.sum_add_distrib]
    _ = farkasRHS α β γ c := by rw [h_in, h_out, h_wt, farkasRHS_apply]

/-- Row index type for the standard-form LP representation of the cycle-cover LP:
`Sum.inl v` indexes the in-degree equality at `v`, `Sum.inr (Sum.inl v)` indexes the out-degree
equality at `v`, and `Sum.inr (Sum.inr ())` indexes the coil-count equality. -/
abbrev CycleCoverRow (V : Type*) := V ⊕ V ⊕ Unit

/-- Standard-form constraint matrix `A` for the cycle-cover LP on `D` with arc weights `w`. -/
def cycleCoverLPMatrix {V : Type*} [DecidableEq V] (D : Digraph V) (w : D.arcSet → ℝ) :
    Matrix (CycleCoverRow V) D.arcSet ℝ :=
  Matrix.of fun r e ↦ match r with
    | .inl v => if e.1.2 = v then 1 else 0
    | .inr (.inl v) => if e.1.1 = v then 1 else 0
    | .inr (.inr ()) => w e

/-- Definitional unfolding of `cycleCoverLPMatrix`. -/
lemma cycleCoverLPMatrix_def {V : Type*} [DecidableEq V] (D : Digraph V) (w : D.arcSet → ℝ) :
    cycleCoverLPMatrix D w = Matrix.of fun r e ↦ match r with
      | .inl v => if e.1.2 = v then 1 else 0
      | .inr (.inl v) => if e.1.1 = v then 1 else 0
      | .inr (.inr ()) => w e := by rfl

/-- Evaluation of `cycleCoverLPMatrix` on an in-degree row. -/
@[simp, grind =] theorem cycleCoverLPMatrix_inl {V : Type*} [DecidableEq V] (D : Digraph V)
    (w : D.arcSet → ℝ) (v : V) (e : D.arcSet) :
    cycleCoverLPMatrix D w (Sum.inl v) e = if e.1.2 = v then 1 else 0 := by rfl

/-- Evaluation of `cycleCoverLPMatrix` on an out-degree row. -/
@[simp, grind =] theorem cycleCoverLPMatrix_inr_inl {V : Type*} [DecidableEq V] (D : Digraph V)
    (w : D.arcSet → ℝ) (v : V) (e : D.arcSet) :
    cycleCoverLPMatrix D w (Sum.inr (Sum.inl v)) e = if e.1.1 = v then 1 else 0 := by rfl

/-- Evaluation of `cycleCoverLPMatrix` on the coil-count row. -/
@[simp, grind =] theorem cycleCoverLPMatrix_inr_inr {V : Type*} [DecidableEq V] (D : Digraph V)
    (w : D.arcSet → ℝ) (e : D.arcSet) :
    cycleCoverLPMatrix D w (Sum.inr (Sum.inr ())) e = w e := by rfl

/-- Right-hand side vector `b` for the standard-form cycle-cover LP. -/
def cycleCoverLPRhs {V : Type*} (c : ℝ) : CycleCoverRow V → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr ()) => c

/-- Definitional unfolding of `cycleCoverLPRhs`. -/
lemma cycleCoverLPRhs_def {V : Type*} (c : ℝ) :
    cycleCoverLPRhs (V := V) c = fun r ↦ match r with
      | .inl _ => 1
      | .inr (.inl _) => 1
      | .inr (.inr ()) => c := by rfl

/-- Evaluation of `cycleCoverLPRhs` on an in-degree row. -/
@[simp, grind =] theorem cycleCoverLPRhs_inl {V : Type*} (c : ℝ) (v : V) :
    cycleCoverLPRhs c (Sum.inl v) = 1 := by rfl

/-- Evaluation of `cycleCoverLPRhs` on an out-degree row. -/
@[simp, grind =] theorem cycleCoverLPRhs_inr_inl {V : Type*} (c : ℝ) (v : V) :
    cycleCoverLPRhs c (Sum.inr (Sum.inl v)) = 1 := by rfl

/-- Evaluation of `cycleCoverLPRhs` on the coil-count row. -/
@[simp, grind =] theorem cycleCoverLPRhs_inr_inr {V : Type*} (c : ℝ) :
    cycleCoverLPRhs (V := V) c (Sum.inr (Sum.inr ())) = c := by rfl

/-- Dual multiplier vector `(α, β, γ)` packed along `CycleCoverRow V`. -/
def cycleCoverDualVec {V : Type*} (α β : V → ℝ) (γ : ℝ) : CycleCoverRow V → ℝ
  | .inl v => α v
  | .inr (.inl v) => β v
  | .inr (.inr ()) => γ

/-- Definitional unfolding of `cycleCoverDualVec`. -/
lemma cycleCoverDualVec_def {V : Type*} (α β : V → ℝ) (γ : ℝ) :
    cycleCoverDualVec α β γ = fun r ↦ match r with
      | .inl v => α v
      | .inr (.inl v) => β v
      | .inr (.inr ()) => γ := by rfl

/-- Evaluation of `cycleCoverDualVec` on an in-degree row. -/
@[simp, grind =] theorem cycleCoverDualVec_inl {V : Type*} (α β : V → ℝ) (γ : ℝ) (v : V) :
    cycleCoverDualVec α β γ (Sum.inl v) = α v := by rfl

/-- Evaluation of `cycleCoverDualVec` on an out-degree row. -/
@[simp, grind =] theorem cycleCoverDualVec_inr_inl {V : Type*} (α β : V → ℝ) (γ : ℝ) (v : V) :
    cycleCoverDualVec α β γ (Sum.inr (Sum.inl v)) = β v := by rfl

/-- Evaluation of `cycleCoverDualVec` on the coil-count row. -/
@[simp, grind =] theorem cycleCoverDualVec_inr_inr {V : Type*} (α β : V → ℝ) (γ : ℝ) :
    cycleCoverDualVec α β γ (Sum.inr (Sum.inr ())) = γ := by rfl

private lemma cycleCoverLPMatrix_mulVec_inl {V : Type*} [DecidableEq V] (D : Digraph V)
    [Fintype D.arcSet] (w : D.arcSet → ℝ) (x : D.arcSet → ℝ) (v : V) :
    (cycleCoverLPMatrix D w *ᵥ x) (Sum.inl v) = ∑ e : D.arcSet with e.1.2 = v, x e := by
  simp only [Matrix.mulVec, dotProduct, cycleCoverLPMatrix_inl, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

private lemma cycleCoverLPMatrix_mulVec_inr_inl {V : Type*} [DecidableEq V] (D : Digraph V)
    [Fintype D.arcSet] (w : D.arcSet → ℝ) (x : D.arcSet → ℝ) (v : V) :
    (cycleCoverLPMatrix D w *ᵥ x) (Sum.inr (Sum.inl v)) =
      ∑ e : D.arcSet with e.1.1 = v, x e := by
  simp only [Matrix.mulVec, dotProduct, cycleCoverLPMatrix_inr_inl, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

private lemma cycleCoverLPMatrix_mulVec_inr_inr {V : Type*} [DecidableEq V] (D : Digraph V)
    [Fintype D.arcSet] (w : D.arcSet → ℝ) (x : D.arcSet → ℝ) :
    (cycleCoverLPMatrix D w *ᵥ x) (Sum.inr (Sum.inr ())) = ∑ e : D.arcSet, w e * x e := by
  simp [Matrix.mulVec, dotProduct]

/-- Every entry of `(cycleCoverLPMatrix D w)ᵀ *ᵥ cycleCoverDualVec α β γ` equals `farkasLHS`. -/
theorem cycleCoverLPMatrix_transpose_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : D.arcSet → ℝ) (α β : V → ℝ) (γ : ℝ) (e : D.arcSet) :
    ((cycleCoverLPMatrix D w)ᵀ *ᵥ cycleCoverDualVec α β γ) e = farkasLHS α β γ w e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, PUnit.default_eq_unit, cycleCoverLPMatrix_inl, cycleCoverLPMatrix_inr_inl,
    cycleCoverLPMatrix_inr_inr, cycleCoverDualVec_inl, cycleCoverDualVec_inr_inl,
    cycleCoverDualVec_inr_inr, ite_mul, one_mul, zero_mul, farkasLHS_apply]
  have h1 : (∑ v : V, if e.1.2 = v then α v else 0) = α e.1.2 := by
    simp [eq_comm]
  have h2 : (∑ v : V, if e.1.1 = v then β v else 0) = β e.1.1 := by
    simp [eq_comm]
  rw [h1, h2, mul_comm (w e) γ, add_assoc]

/-- The dual inner product `cycleCoverLPRhs c ⬝ᵥ cycleCoverDualVec α β γ` equals `farkasRHS`. -/
theorem cycleCoverLPRhs_dotProduct_cycleCoverDualVec {V : Type*} [Fintype V]
    (c : ℝ) (α β : V → ℝ) (γ : ℝ) :
    cycleCoverLPRhs c ⬝ᵥ cycleCoverDualVec α β γ = farkasRHS α β γ c := by
  simp [dotProduct, Fintype.sum_sum_type, farkasRHS_apply, add_assoc]

/-- Equivalence between `IsCycleCoverLPFeasible` and standard-form LP primal feasibility
`LinearProgramming.IsPrimalFeasible` (the box upper bound `x e ≤ 1` follows automatically from
nonnegativity and unit degree sums). -/
theorem isCycleCoverLPFeasible_iff_isPrimalFeasible {V : Type*} [DecidableEq V]
    (D : Digraph V) [Fintype D.arcSet] (w : D.arcSet → ℝ) (c : ℝ) (x : D.arcSet → ℝ) :
    IsCycleCoverLPFeasible D w c x ↔
      LinearProgramming.IsPrimalFeasible (cycleCoverLPMatrix D w) (cycleCoverLPRhs c) x := by
  rw [isCycleCoverLPFeasible_iff, LinearProgramming.isPrimalFeasible_iff]
  constructor
  · rintro ⟨hin, hout, hwt, hbox⟩
    refine ⟨funext fun r ↦ ?_, fun e ↦ (hbox e).1⟩
    rcases r with v | v | ⟨⟩
    · rw [cycleCoverLPMatrix_mulVec_inl, cycleCoverLPRhs_inl]; exact hin v
    · rw [cycleCoverLPMatrix_mulVec_inr_inl, cycleCoverLPRhs_inr_inl]; exact hout v
    · rw [cycleCoverLPMatrix_mulVec_inr_inr, cycleCoverLPRhs_inr_inr]; exact hwt
  · rintro ⟨hmul, hnn⟩
    have hin : ∀ v : V, (∑ e : D.arcSet with e.1.2 = v, x e) = 1 := fun v ↦ by
      have h := congrFun hmul (Sum.inl v)
      rwa [cycleCoverLPMatrix_mulVec_inl, cycleCoverLPRhs_inl] at h
    have hout : ∀ v : V, (∑ e : D.arcSet with e.1.1 = v, x e) = 1 := fun v ↦ by
      have h := congrFun hmul (Sum.inr (Sum.inl v))
      rwa [cycleCoverLPMatrix_mulVec_inr_inl, cycleCoverLPRhs_inr_inl] at h
    have hwt : (∑ e : D.arcSet, w e * x e) = c := by
      have h := congrFun hmul (Sum.inr (Sum.inr ()))
      rwa [cycleCoverLPMatrix_mulVec_inr_inr, cycleCoverLPRhs_inr_inr] at h
    refine ⟨hin, hout, hwt, fun e ↦ ⟨hnn e, ?_⟩⟩
    calc x e
        ≤ ∑ e' : D.arcSet with e'.1.2 = e.1.2, x e' :=
          Finset.single_le_sum (fun e' _ ↦ hnn e') (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
      _ = 1 := hin e.1.2

/-- Equivalence between a Farkas certificate `(α, β, γ)` and dual feasibility for the zero-cost
standard-form cycle-cover LP together with strict positivity of the dual objective. -/
theorem isFarkasCertificate_iff_isDualFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : D.arcSet → ℝ) (c : ℝ) (α β : V → ℝ) (γ : ℝ) :
    IsFarkasCertificate w c α β γ ↔
      LinearProgramming.IsDualFeasible (cycleCoverLPMatrix D w) 0 (cycleCoverDualVec α β γ) ∧
        0 < cycleCoverLPRhs c ⬝ᵥ cycleCoverDualVec α β γ := by
  rw [isFarkasCertificate_iff, LinearProgramming.isDualFeasible_iff,
    cycleCoverLPRhs_dotProduct_cycleCoverDualVec]
  refine and_congr (forall_congr' fun e ↦ ?_) Iff.rfl
  rw [cycleCoverLPMatrix_transpose_mulVec]
  rfl

/-- Existence of a Farkas certificate (`farkasLHS ≤ 0` and `0 < farkasRHS`) proves infeasibility
of the cycle-cover LP relaxation via `LinearProgramming.weak_duality`. -/
theorem not_isCycleCoverLPFeasible_of_farkasCertificate {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ}
    {α β : V → ℝ} {γ : ℝ} (hcert : IsFarkasCertificate w c α β γ) :
    ¬ ∃ x : D.arcSet → ℝ, IsCycleCoverLPFeasible D w c x := by
  rintro ⟨x, hx⟩
  have hp := (isCycleCoverLPFeasible_iff_isPrimalFeasible D w c x).mp hx
  obtain ⟨hd, hpos⟩ := (isFarkasCertificate_iff_isDualFeasible D w c α β γ).mp hcert
  have hweak := LinearProgramming.weak_duality hp hd
  rw [zero_dotProduct] at hweak
  linarith

end FarkasLPBridge

/-! ### Reduction Lemma (`lem:red`) -/

section ReductionLemma

private lemma pos_of_equiv_zmod {n : ℕ}
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) : 0 < n := by
  by_contra hle
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hle
  subst hn0
  have hfin : Finite (ZMod (Fintype.card (Fin 0 × Fin 0))) := Finite.of_equiv _ ψ.symm
  have hcard : Fintype.card (Fin 0 × Fin 0) = 0 := by simp
  rw [hcard] at hfin
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfin

/-- Arc indicator vector `x_e ∈ {0, 1}` of a cyclic permutation `ψ` on `Fin n × Fin n`:
`x_e = 1` if `e` is a tour step `(ψ t, ψ (t + 1))`, and `0` otherwise. -/
def tourArcIndicator (n : ℕ) (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n)
    (e : (whirlingKnightDigraph n).arcSet) : ℝ :=
  if ψ (ψ.symm e.1.1 + 1) = e.1.2 then 1 else 0

/-- Definitional unfolding of `tourArcIndicator`. -/
lemma tourArcIndicator_def (n : ℕ) (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n)
    (e : (whirlingKnightDigraph n).arcSet) :
    tourArcIndicator n ψ e = if ψ (ψ.symm e.1.1 + 1) = e.1.2 then 1 else 0 := by rfl

/-- Evaluation of `tourArcIndicator`. -/
@[simp, grind =] theorem tourArcIndicator_apply (n : ℕ)
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n)
    (e : (whirlingKnightDigraph n).arcSet) :
    tourArcIndicator n ψ e = if ψ (ψ.symm e.1.1 + 1) = e.1.2 then 1 else 0 := by rfl

/-- `tourArcIndicator` is nonnegative. -/
theorem tourArcIndicator_nonneg (n : ℕ) (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n)
    (e : (whirlingKnightDigraph n).arcSet) : 0 ≤ tourArcIndicator n ψ e := by
  rw [tourArcIndicator_apply]
  split_ifs <;> norm_num

/-- `tourArcIndicator` is at most `1`. -/
theorem tourArcIndicator_le_one (n : ℕ) (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n)
    (e : (whirlingKnightDigraph n).arcSet) : tourArcIndicator n ψ e ≤ 1 := by
  rw [tourArcIndicator_apply]
  split_ifs <;> norm_num

/-- **Reduction Lemma** (indicator construction): for `0 < n`, the indicator vector of a whirling
tour `ψ` with coil count `c` is feasible for the cycle-cover LP at `(n, c)`. -/
theorem isCycleCoverLPFeasible_tourArcIndicator {n : ℕ} (hn : 0 < n)
    {ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n}
    (hψ : IsWhirlingTour n ψ) {c : ℕ} (hc : tourCoilCount n ψ = c) :
    IsCycleCoverLPFeasible (whirlingKnightDigraph n) (arcPlumbWeight n) (c : ℝ)
      (tourArcIndicator n ψ) := by
  have hneZero : NeZero (Fintype.card (Fin n × Fin n)) := by
    refine ⟨?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.ne_of_gt (Nat.mul_pos hn hn)
  rw [isWhirlingTour_iff] at hψ
  rw [isCycleCoverLPFeasible_iff]
  refine ⟨fun v ↦ ?_, fun u ↦ ?_, ?_, fun e ↦
    ⟨tourArcIndicator_nonneg n ψ e, tourArcIndicator_le_one n ψ e⟩⟩
  · let t : ZMod (Fintype.card (Fin n × Fin n)) := ψ.symm v - 1
    have hv_eq : ψ (t + 1) = v := by simp [t]
    let e₀ : (whirlingKnightDigraph n).arcSet :=
      ⟨(ψ t, v), hv_eq ▸ hψ t⟩
    have he₀_mem : e₀ ∈ Finset.univ.filter (fun e : (whirlingKnightDigraph n).arcSet ↦
        e.1.2 = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have he₀_val : tourArcIndicator n ψ e₀ = 1 := by
      rw [tourArcIndicator_apply, ite_eq_left_iff]
      intro hne
      exfalso
      apply hne
      simpa [e₀] using hv_eq
    rw [Finset.sum_eq_single e₀]
    · exact he₀_val
    · intro e he hne
      rw [Finset.mem_filter] at he
      rw [tourArcIndicator_apply, ite_eq_right_iff]
      intro heq
      exfalso
      apply hne
      have hsub : ψ.symm e.1.1 + 1 = t + 1 := ψ.injective (heq.trans (he.2.trans hv_eq.symm))
      have hsymm : ψ.symm e.1.1 = t := add_right_cancel hsub
      have hfst : e.1.1 = ψ t := ψ.symm.injective (by simpa using hsymm)
      exact Subtype.ext (Prod.ext hfst he.2)
    · intro hnot; exact absurd he₀_mem hnot
  · let t : ZMod (Fintype.card (Fin n × Fin n)) := ψ.symm u
    have hu_eq : ψ t = u := ψ.apply_symm_apply u
    let e₀ : (whirlingKnightDigraph n).arcSet :=
      ⟨(u, ψ (t + 1)), hu_eq ▸ hψ t⟩
    have he₀_mem : e₀ ∈ Finset.univ.filter (fun e : (whirlingKnightDigraph n).arcSet ↦
        e.1.1 = u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have he₀_val : tourArcIndicator n ψ e₀ = 1 := by
      rw [tourArcIndicator_apply, ite_eq_left_iff]
      intro hne
      exfalso
      exact hne rfl
    rw [Finset.sum_eq_single e₀]
    · exact he₀_val
    · intro e he hne
      rw [Finset.mem_filter] at he
      rw [tourArcIndicator_apply, ite_eq_right_iff]
      intro heq
      exfalso
      apply hne
      have hsnd : e.1.2 = ψ (t + 1) := by simpa [he.2, t] using heq.symm
      exact Subtype.ext (Prod.ext he.2 hsnd)
    · intro hnot; exact absurd he₀_mem hnot
  · let f : ZMod (Fintype.card (Fin n × Fin n)) → (whirlingKnightDigraph n).arcSet :=
      fun t ↦ ⟨(ψ t, ψ (t + 1)), hψ t⟩
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
      have h1 : ψ t₁ = ψ t₂ := congrArg (fun a ↦ a.1.1) h
      exact ψ.injective h1
    have hsum_filter :
        ∑ e : (whirlingKnightDigraph n).arcSet, arcPlumbWeight n e * tourArcIndicator n ψ e =
          ∑ e ∈ Finset.univ.filter (fun e : (whirlingKnightDigraph n).arcSet ↦
            ψ (ψ.symm e.1.1 + 1) = e.1.2), arcPlumbWeight n e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [tourArcIndicator_apply]
      split_ifs <;> simp
    rw [hsum_filter]
    have hbij :
        ∑ e ∈ Finset.univ.filter (fun e : (whirlingKnightDigraph n).arcSet ↦
            ψ (ψ.symm e.1.1 + 1) = e.1.2), arcPlumbWeight n e =
          ∑ t : ZMod (Fintype.card (Fin n × Fin n)), plumbWeight n (ψ t) (ψ (t + 1)) := by
      symm
      refine Finset.sum_bij (fun t _ ↦ f t) (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ hf_inj h)
        (fun e he ↦ ?_) (fun t _ ↦ by simp [f])
      · simp [f]
      · rw [Finset.mem_filter] at he
        refine ⟨ψ.symm e.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext (ψ.apply_symm_apply _) he.2)⟩
    rw [hbij, ← tourCoilCount_cast_eq_sum ψ, hc]

/-- **Reduction Lemma** (forward direction): existence of a whirling tour with `c` coils implies
feasibility of the cycle-cover LP at `(n, c)`. -/
theorem lpFeasible_of_hasWhirlingTourWithCoils {n c : ℕ}
    (h : HasWhirlingTourWithCoils n c) :
    ∃ x : (whirlingKnightDigraph n).arcSet → ℝ,
      IsCycleCoverLPFeasible (whirlingKnightDigraph n) (arcPlumbWeight n) (c : ℝ) x := by
  rw [hasWhirlingTourWithCoils_iff] at h
  obtain ⟨ψ, hψ, hc⟩ := h
  exact ⟨tourArcIndicator n ψ,
    isCycleCoverLPFeasible_tourArcIndicator (pos_of_equiv_zmod ψ) hψ hc⟩

/-- **Reduction Lemma** (contrapositive): infeasibility of the cycle-cover LP at `(n, c)` implies
no $n \times n$ whirling tour with `c` coils exists. -/
theorem not_hasWhirlingTourWithCoils_of_lpInfeasible {n c : ℕ}
    (h : ¬ ∃ x : (whirlingKnightDigraph n).arcSet → ℝ,
      IsCycleCoverLPFeasible (whirlingKnightDigraph n) (arcPlumbWeight n) (c : ℝ) x) :
    ¬ HasWhirlingTourWithCoils n c :=
  fun htour ↦ h (lpFeasible_of_hasWhirlingTourWithCoils htour)

/-- Combining the Reduction Lemma and Farkas infeasibility: existence of a Farkas certificate for
$(\mathrm{LP}_{n,c})$ implies no $n \times n$ whirling tour with `c` coils exists. -/
theorem not_hasWhirlingTourWithCoils_of_farkasCertificate {n c : ℕ}
    {α β : (Fin n × Fin n) → ℝ} {γ : ℝ}
    (hcert : IsFarkasCertificate (arcPlumbWeight n) (c : ℝ) α β γ) :
    ¬ HasWhirlingTourWithCoils n c :=
  not_hasWhirlingTourWithCoils_of_lpInfeasible
    (not_isCycleCoverLPFeasible_of_farkasCertificate hcert)

end ReductionLemma

/-! ### `TauCeti.ArrowWalk` Cycle Bridge -/

section ArrowWalkBridge

/-- Number of arrows along a `TauCeti.ArrowWalk` on `whirlingKnightDigraph n` that cross the north
plumb-line. -/
noncomputable def arrowWalkCoilCount (n : ℕ) {s t : Fin n × Fin n}
    (w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom s t) : ℕ :=
  @List.countP (Σ x y, (whirlingKnightDigraph n).AdjHom x y)
    (fun a ↦ @decide (CrossesNorthPlumbLine n a.1 a.2.1) (Classical.propDecidable _))
    w.arrows

/-- Definitional unfolding of `arrowWalkCoilCount`. -/
lemma arrowWalkCoilCount_def (n : ℕ) {s t : Fin n × Fin n}
    (w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom s t) :
    arrowWalkCoilCount n w =
      @List.countP (Σ x y, (whirlingKnightDigraph n).AdjHom x y)
        (fun a ↦ @decide (CrossesNorthPlumbLine n a.1 a.2.1) (Classical.propDecidable _))
        w.arrows := by rfl

/-- Existence of a whirling knight's tour with `c` coils expressed natively via `TauCeti.ArrowWalk`
as a directed cycle of length `n * n` and arrow coil count `c`. -/
def HasArrowWhirlingTourWithCoils (n c : ℕ) : Prop :=
  ∃ (v : Fin n × Fin n)
    (w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom v v),
    w.IsCycle ∧ w.length = n * n ∧ arrowWalkCoilCount n w = c

/-- Definitional unfolding of `HasArrowWhirlingTourWithCoils`. -/
lemma hasArrowWhirlingTourWithCoils_def (n c : ℕ) :
    HasArrowWhirlingTourWithCoils n c =
      ∃ (v : Fin n × Fin n)
        (w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom v v),
        w.IsCycle ∧ w.length = n * n ∧ arrowWalkCoilCount n w = c := by rfl

/-- Characterization of `HasArrowWhirlingTourWithCoils`. -/
@[simp, grind =] theorem hasArrowWhirlingTourWithCoils_iff {n c : ℕ} :
    HasArrowWhirlingTourWithCoils n c ↔
      ∃ (v : Fin n × Fin n)
        (w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom v v),
        w.IsCycle ∧ w.length = n * n ∧ arrowWalkCoilCount n w = c := by rfl

private lemma length_vertices_eq_length_add_one {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) : w.vertices.length = w.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
    TauCeti.ArrowWalk.length_arrows]

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length) :
    l₁[k]'h₁ = l₂[k]'h₂ := by
  subst h; rfl

private lemma arrow_endpoints_eq_vertices {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) (k : ℕ) (hk : k < w.length) :
    (w.arrows[k]'(by simpa [TauCeti.ArrowWalk.length_arrows] using hk)).1 =
        w.vertices[k]'(by rw [length_vertices_eq_length_add_one]; omega) ∧
      (w.arrows[k]'(by simpa [TauCeti.ArrowWalk.length_arrows] using hk)).2.1 =
        w.vertices[k + 1]'(by rw [length_vertices_eq_length_add_one]; omega) := by
  induction w with
  | nil => simp [TauCeti.ArrowWalk.length] at hk
  | @cons z x p e ih =>
    change TauCeti.ArrowWalk Q s z at p
    change Q z x at e
    have hlen_cons : TauCeti.ArrowWalk.length (p.cons e) = p.length + 1 := rfl
    have hk_cons : k < p.length + 1 := by simpa [hlen_cons] using hk
    have hplen : p.arrows.length = p.length := TauCeti.ArrowWalk.length_arrows p
    have hvlen : p.vertices.length = p.length + 1 := length_vertices_eq_length_add_one p
    have hv_cons : (p.cons e).vertices = p.vertices ++ [x] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    have ha_cons : (p.cons e).arrows = p.arrows ++ [⟨_, _, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons p e
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_cons) with hlt | heq
    · obtain ⟨h1, h2⟩ := ih hlt
      constructor
      · rw [list_getElem_of_eq ha_cons _ (by rw [List.length_append, hplen]; omega),
          List.getElem_append_left (by omega),
          list_getElem_of_eq hv_cons _ (by rw [List.length_append, hvlen]; omega),
          List.getElem_append_left (by omega)]
        exact h1
      · rw [list_getElem_of_eq ha_cons _ (by rw [List.length_append, hplen]; omega),
          List.getElem_append_left (by omega),
          list_getElem_of_eq hv_cons _ (by rw [List.length_append, hvlen]; omega),
          List.getElem_append_left (by omega)]
        exact h2
    · subst heq
      constructor
      · rw [list_getElem_of_eq ha_cons _ (by rw [List.length_append, hplen]; omega),
          List.getElem_append_right (by omega),
          list_getElem_of_eq hv_cons _ (by rw [List.length_append, hvlen]; omega),
          List.getElem_append_left (by omega)]
        have hlast : p.vertices[p.length]'(by omega) = z := by
          have hget : p.vertices.getLast? = some z := p.vertices_getLast?
          rw [List.getLast?_eq_getElem?] at hget
          have hidx : p.vertices.length - 1 = p.length := by omega
          rw [hidx] at hget
          simpa [List.getElem?_eq_getElem (by omega : p.length < p.vertices.length)] using hget
        simpa [hplen] using hlast.symm
      · rw [list_getElem_of_eq (k := p.length) ha_cons
            (by rw [ha_cons, List.length_append, hplen, List.length_singleton]; omega)
            (by rw [List.length_append, hplen, List.length_singleton]; omega),
          List.getElem_append_right (by omega),
          list_getElem_of_eq (k := p.length + 1) hv_cons
            (by rw [hv_cons, List.length_append, hvlen, List.length_singleton]; omega)
            (by rw [List.length_append, hvlen, List.length_singleton]; omega),
          List.getElem_append_right (by omega)]
        have hsing : ∀ (i : ℕ) (hi : i < ([⟨z, x, e⟩] : List (Σ u v, Q u v)).length),
            (([⟨z, x, e⟩] : List (Σ u v, Q u v))[i]'hi).2.1 = x := fun i hi ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
          rfl
        have hsub2 : p.length + 1 - p.vertices.length = 0 := by omega
        rw [hsing]
        simp only [hsub2, List.getElem_cons_zero]

private lemma countP_eq_sum_fin {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = ∑ i : Fin l.length, if p l[i.val] then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [List.countP_cons, Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    rw [ih, add_comm]
    rfl

private lemma arrowWalkCoilCount_eq_tourCoilCount {n : ℕ}
    [NeZero (Fintype.card (Fin n × Fin n))]
    {v : Fin n × Fin n} (w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom v v)
    (hwlen : w.length = Fintype.card (Fin n × Fin n))
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n)
    (hstep : ∀ t : ZMod (Fintype.card (Fin n × Fin n)),
      ψ t = (w.arrows[t.val]'(by
        rw [TauCeti.ArrowWalk.length_arrows, hwlen]; exact ZMod.val_lt t)).1 ∧
      ψ (t + 1) = (w.arrows[t.val]'(by
        rw [TauCeti.ArrowWalk.length_arrows, hwlen]; exact ZMod.val_lt t)).2.1) :
    arrowWalkCoilCount n w = tourCoilCount n ψ := by
  classical
  have harlen : w.arrows.length = Fintype.card (Fin n × Fin n) := by
    rw [TauCeti.ArrowWalk.length_arrows, hwlen]
  rw [arrowWalkCoilCount_def, tourCoilCount_eq_card_filter, Finset.card_filter, countP_eq_sum_fin]
  let e : Fin w.arrows.length ≃ ZMod (Fintype.card (Fin n × Fin n)) :=
    { toFun := fun i ↦ (i.val : ZMod (Fintype.card (Fin n × Fin n)))
      invFun := fun t ↦ ⟨t.val, by rw [harlen]; exact ZMod.val_lt t⟩
      left_inv := fun i ↦ by
        ext; exact ZMod.val_natCast_of_lt (by omega : i.val < Fintype.card (Fin n × Fin n))
      right_inv := fun t ↦ ZMod.natCast_zmod_val t }
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  have hi : i.val < Fintype.card (Fin n × Fin n) := by omega
  have hei : (e i).val = i.val := ZMod.val_natCast_of_lt hi
  have hget : ∀ {a b : ℕ} (ha : a < w.arrows.length) (hb : b < w.arrows.length),
      a = b → w.arrows[a]'ha = w.arrows[b]'hb := by
    rintro a _ ha hb rfl; rfl
  obtain ⟨h1, h2⟩ := hstep (e i)
  have h1' : ψ (e i) = w.arrows[i.val].1 :=
    h1.trans (congrArg Sigma.fst (hget _ _ hei))
  have h2' : ψ (e i + 1) = w.arrows[i.val].2.1 :=
    h2.trans (congrArg (fun a ↦ a.2.1) (hget _ _ hei))
  have hcross : CrossesNorthPlumbLine n w.arrows[i.val].1 w.arrows[i.val].2.1 ↔
      CrossesNorthPlumbLine n (ψ (e i)) (ψ (e i + 1)) :=
    (congrArg₂ (CrossesNorthPlumbLine n) h1' h2').to_iff.symm
  simp only [decide_eq_true_eq, hcross]

/-- Converting a `TauCeti.ArrowWalk` Hamiltonian cycle on `whirlingKnightDigraph n` to an `Equiv`
tour `HasWhirlingTourWithCoils n c`. -/
theorem hasWhirlingTourWithCoils_of_hasArrowWhirlingTourWithCoils {n c : ℕ}
    (h : HasArrowWhirlingTourWithCoils n c) : HasWhirlingTourWithCoils n c := by
  rw [hasArrowWhirlingTourWithCoils_iff] at h
  obtain ⟨v, w, hwcyc, hwlen, hcoil⟩ := h
  rw [TauCeti.ArrowWalk.isCycle_def] at hwcyc
  have hn : 0 < n := Fin.pos v.1
  let N : ℕ := Fintype.card (Fin n × Fin n)
  have hN : N = n * n := by simp [N]
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hn hn
  have hneZero : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hwlenN : w.length = N := hwlen.trans hN.symm
  have hvlen : w.vertices.length = N + 1 := by
    rw [length_vertices_eq_length_add_one, hwlenN]
  let L : List (Fin n × Fin n) := w.vertices.dropLast
  have hLlen : L.length = N := by
    simp [L, List.length_dropLast, hvlen]
  have hvne : w.vertices ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hvhead : w.vertices = v :: w.vertices.tail := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    rfl
  have hvlast : w.vertices = L ++ [v] := by
    have hlast : w.vertices.getLast hvne = v := by
      have h' := w.vertices_getLast?
      rw [List.getLast?_eq_some_getLast hvne, Option.some_inj] at h'
      exact h'
    conv_lhs => rw [← List.dropLast_append_getLast hvne]
    simp [L, hlast]
  have hperm : w.vertices.tail.Perm L := by
    have hp : (v :: w.vertices.tail).Perm (v :: L) := by
      rw [← hvhead, hvlast]
      exact List.perm_append_singleton v L
    exact List.Perm.cons_inv hp
  have hLnodup : L.Nodup := (hperm.nodup_iff).mp hwcyc.2
  let f : ZMod N → Fin n × Fin n := fun t ↦ L[t.val]'(by rw [hLlen]; exact ZMod.val_lt t)
  have hf_inj : Function.Injective f := fun t₁ t₂ ht ↦ by
    have hval : t₁.val = t₂.val := (hLnodup.getElem_inj_iff).mp ht
    exact ZMod.val_injective N hval
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [ZMod.card]⟩
  let ψ : ZMod N ≃ Fin n × Fin n := Equiv.ofBijective f hf_bij
  have hψ_val : ∀ k (hk : k < N), ψ (k : ZMod N) = w.vertices[k]'(by omega) := fun k hk ↦ by
    have hkval : ((k : ZMod N)).val = k := ZMod.val_natCast_of_lt hk
    change L[((k : ZMod N)).val]'_ = _
    have hLget : L[k]'(by rw [hLlen]; exact hk) = w.vertices[k]'(by omega) := by
      conv_rhs => simp only [hvlast]
      rw [List.getElem_append_left (by omega)]
    simpa [hkval] using hLget
  have hψ_step : ∀ t : ZMod N,
      ψ t = (w.arrows[t.val]'(by
        rw [TauCeti.ArrowWalk.length_arrows, hwlenN]; exact ZMod.val_lt t)).1 ∧
      ψ (t + 1) = (w.arrows[t.val]'(by
        rw [TauCeti.ArrowWalk.length_arrows, hwlenN]; exact ZMod.val_lt t)).2.1 := fun t ↦ by
    have hk : t.val < N := ZMod.val_lt t
    have hkt : ((t.val : ℕ) : ZMod N) = t := ZMod.natCast_zmod_val t
    have hend := arrow_endpoints_eq_vertices w t.val (by omega)
    refine ⟨?_, ?_⟩
    · have h1 := hψ_val t.val hk
      rw [hkt] at h1
      exact h1.trans hend.1.symm
    · have hsucc : w.vertices[t.val + 1]'(by omega) = ψ (t + 1) := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
        · have hcast : ((t.val + 1 : ℕ) : ZMod N) = t + 1 := by
            push_cast; rw [hkt]
          rw [← hcast]
          exact (hψ_val (t.val + 1) hlt).symm
        · have heq' : t.val + 1 = N := heq
          have hNmod : t + 1 = 0 := by
            rw [← hkt, ← Nat.cast_add_one, heq', ZMod.natCast_self]
          rw [hNmod]
          have h0 : ψ 0 = v := by
            have h0' := hψ_val 0 hNpos
            simp only [Nat.cast_zero] at h0'
            have hv0 : w.vertices[0]'(by omega) = v := by
              simp only [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows,
                List.getElem_cons_zero]
            exact h0'.trans hv0
          have hNlast : w.vertices[t.val + 1]'(by omega) = v := by
            simp only [hvlast, heq']
            rw [List.getElem_append_right (by omega)]
            simp [hLlen]
          exact hNlast.trans h0.symm
      exact hsucc.symm.trans hend.2.symm
  have htour : IsWhirlingTour n ψ := isWhirlingTour_iff.mpr fun t ↦ by
    obtain ⟨h1, h2⟩ := hψ_step t
    rw [h1, h2]
    exact (w.arrows[t.val]'(by
      rw [TauCeti.ArrowWalk.length_arrows, hwlenN]; exact ZMod.val_lt t)).2.2.down
  have hcoil' : tourCoilCount n ψ = c :=
    (arrowWalkCoilCount_eq_tourCoilCount w hwlenN ψ hψ_step).symm.trans hcoil
  exact hasWhirlingTourWithCoils_iff.mpr ⟨ψ, htour, hcoil'⟩

/-- Contrapositive of `hasWhirlingTourWithCoils_of_hasArrowWhirlingTourWithCoils`: nonexistence of
an `Equiv`-based whirling tour implies nonexistence of an `ArrowWalk` whirling tour. -/
theorem not_hasArrowWhirlingTourWithCoils_of_not_hasWhirlingTourWithCoils {n c : ℕ}
    (h : ¬ HasWhirlingTourWithCoils n c) : ¬ HasArrowWhirlingTourWithCoils n c :=
  fun ha ↦ h (hasWhirlingTourWithCoils_of_hasArrowWhirlingTourWithCoils ha)

/-- Full equivalence between `HasWhirlingTourWithCoils` and `HasArrowWhirlingTourWithCoils`. -/
theorem hasWhirlingTourWithCoils_iff_hasArrowWhirlingTourWithCoils (n c : ℕ) :
    HasWhirlingTourWithCoils n c ↔ HasArrowWhirlingTourWithCoils n c := by
  refine ⟨fun h ↦ ?_, hasWhirlingTourWithCoils_of_hasArrowWhirlingTourWithCoils⟩
  rw [hasWhirlingTourWithCoils_iff] at h
  obtain ⟨ψ, hψ, hcoil⟩ := h
  have hn : 0 < n := pos_of_equiv_zmod ψ
  let N : ℕ := Fintype.card (Fin n × Fin n)
  have hN : N = n * n := by simp [N]
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hn hn
  have hneZero : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  rw [isWhirlingTour_iff] at hψ
  let l : List (Fin n × Fin n) := List.ofFn fun i : Fin (N + 1) ↦ ψ (i.val : ZMod N)
  have hl_head : l.head? = some (ψ 0) := by
    rw [List.head?_eq_getElem?]
    simp [l]
  have hl_last : l.getLast? = some (ψ 0) := by
    rw [List.getLast?_eq_getElem?]
    simp only [l, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn, lt_add_iff_pos_right,
      zero_lt_one, ↓reduceDIte, Option.some.injEq]
    rw [ZMod.natCast_self]
  have hl_chain : l.IsChain (whirlingKnightDigraph n).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [l, List.length_ofFn] at hi
    simp only [l, List.getElem_ofFn]
    have hstep : ((i + 1 : ℕ) : ZMod N) = (i : ZMod N) + 1 := by push_cast; rfl
    rw [hstep]
    exact hψ (i : ZMod N)
  let w : TauCeti.ArrowWalk (whirlingKnightDigraph n).AdjHom (ψ 0) (ψ 0) :=
    (Digraph.arrowWalkEquiv (whirlingKnightDigraph n) (ψ 0) (ψ 0)).symm
      ⟨l, hl_chain, hl_head, hl_last⟩
  have hw_vert : w.vertices = l :=
    Digraph.vertices_arrowWalkEquiv_symm_apply ⟨l, hl_chain, hl_head, hl_last⟩
  have hw_len : w.length = n * n := by
    have hv : w.vertices.length = w.length + 1 := length_vertices_eq_length_add_one w
    rw [hw_vert] at hv
    simp only [l, List.length_ofFn] at hv
    omega
  have hw_cyc : w.IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def]
    refine ⟨by omega, ?_⟩
    have htail : w.vertices.tail = List.ofFn fun i : Fin N ↦ ψ ((i.val + 1 : ℕ) : ZMod N) := by
      rw [hw_vert]
      change (List.ofFn fun i : Fin (N + 1) ↦ ψ (i.val : ZMod N)).tail = _
      rw [List.ofFn_succ, List.tail_cons]
      simp only [Fin.val_succ]
    rw [htail, List.nodup_ofFn]
    intro i j hij
    have hmod : ((i.val + 1 : ℕ) : ZMod N) = ((j.val + 1 : ℕ) : ZMod N) := ψ.injective hij
    have heq : (i.val : ZMod N) = (j.val : ZMod N) :=
      add_right_cancel (b := (1 : ZMod N)) (by simpa using hmod)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
    exact Fin.ext hval
  have hwlenN : w.length = N := hw_len.trans hN.symm
  have hstep : ∀ t : ZMod N,
      ψ t = (w.arrows[t.val]'(by
        rw [TauCeti.ArrowWalk.length_arrows, hwlenN]; exact ZMod.val_lt t)).1 ∧
      ψ (t + 1) = (w.arrows[t.val]'(by
        rw [TauCeti.ArrowWalk.length_arrows, hwlenN]; exact ZMod.val_lt t)).2.1 := fun t ↦ by
    have hk : t.val < N := ZMod.val_lt t
    have hkt : ((t.val : ℕ) : ZMod N) = t := ZMod.natCast_zmod_val t
    have hend := arrow_endpoints_eq_vertices w t.val (by omega)
    have hv1 : w.vertices[t.val]'(by rw [length_vertices_eq_length_add_one, hwlenN]; omega) =
        ψ t := by
      simp only [hw_vert, l, List.getElem_ofFn, hkt]
    have hv2 : w.vertices[t.val + 1]'(by rw [length_vertices_eq_length_add_one, hwlenN]; omega) =
        ψ (t + 1) := by
      simp only [hw_vert, l, List.getElem_ofFn]
      congr 1; push_cast; rw [hkt]
    exact ⟨hv1.symm.trans hend.1.symm, hv2.symm.trans hend.2.symm⟩
  have hw_coil : arrowWalkCoilCount n w = c :=
    (arrowWalkCoilCount_eq_tourCoilCount w hwlenN ψ hstep).trans hcoil
  exact ⟨ψ 0, w, hw_cyc, hw_len, hw_coil⟩

end ArrowWalkBridge

/-! ### Illustrative Example $n = 3, c = 2$ (`fig:n3cycle`, `fig:n3cert`) -/

section ExampleN3

/-- The punctured $3 \times 3$ board excluding the center pivot cell `(1, 1)`. -/
abbrev PuncturedBoard3 : Type := {v : Fin 3 × Fin 3 // v ≠ (1, 1)}

/-- Induced whirling-knight digraph on the 8-cell punctured $3 \times 3$ board. -/
def whirlingKnightDigraph3 : Digraph PuncturedBoard3 :=
  (whirlingKnightDigraph 3).induce {v : Fin 3 × Fin 3 | v ≠ (1, 1)}

/-- Definitional unfolding of `whirlingKnightDigraph3`. -/
lemma whirlingKnightDigraph3_def :
    whirlingKnightDigraph3 =
      (whirlingKnightDigraph 3).induce {v : Fin 3 × Fin 3 | v ≠ (1, 1)} := by rfl

/-- Adjacency characterization for `whirlingKnightDigraph3`. -/
@[simp, grind =] theorem whirlingKnightDigraph3_adj (u v : PuncturedBoard3) :
    whirlingKnightDigraph3.Adj u v ↔ (whirlingKnightDigraph 3).Adj u.1 v.1 := by
  rw [whirlingKnightDigraph3_def, Digraph.induce_adj]

/-- Decidable adjacency instance for `whirlingKnightDigraph3`. -/
instance instDecidableRelWhirlingKnightDigraph3 : DecidableRel whirlingKnightDigraph3.Adj :=
  fun u v ↦ decidable_of_iff ((whirlingKnightDigraph 3).Adj u.1 v.1)
    (whirlingKnightDigraph3_adj u v).symm

/-- Canonical `Fintype` instance on `whirlingKnightDigraph3.arcSet`. -/
instance instFintypeArcSetWhirlingKnightDigraph3 : Fintype whirlingKnightDigraph3.arcSet :=
  @Subtype.fintype (PuncturedBoard3 × PuncturedBoard3) _
    (fun p ↦ decidable_of_iff (whirlingKnightDigraph3.Adj p.1 p.2)
      (Digraph.mem_arcSet_iff (D := whirlingKnightDigraph3)).symm)
    inferInstance

/-- Half-open north plumb-line crossing predicate `0 ≤ t ∧ t < 1` for $n = 3$, matching
`fig_n3_cert_mp.pdf` where `(0, 1) → (2, 0)` exits `(0, 1)` on the plumb-line at `t = 0`. -/
def n3CrossesNorth (u v : Fin 3 × Fin 3) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
    (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) < pivotCoord 3 ∧
    (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord 3

/-- Definitional unfolding of `n3CrossesNorth`. -/
lemma n3CrossesNorth_def (u v : Fin 3 × Fin 3) :
    n3CrossesNorth u v =
      (∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
        (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) < pivotCoord 3 ∧
        (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord 3) := by rfl

/-- Characterization of `n3CrossesNorth`. -/
@[simp, grind =] theorem n3CrossesNorth_iff {u v : Fin 3 × Fin 3} :
    n3CrossesNorth u v ↔
      ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
        (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) < pivotCoord 3 ∧
        (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord 3 := by rfl

/-- Indicator arc weight `w_e ∈ {0, 1}` on `whirlingKnightDigraph3.arcSet` for `n3CrossesNorth`. -/
noncomputable def n3PlumbWeight (e : whirlingKnightDigraph3.arcSet) : ℝ :=
  @ite ℝ (n3CrossesNorth e.1.1.1 e.1.2.1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `n3PlumbWeight`. -/
lemma n3PlumbWeight_def (e : whirlingKnightDigraph3.arcSet) :
    n3PlumbWeight e = @ite ℝ (n3CrossesNorth e.1.1.1 e.1.2.1) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Characterization of `n3PlumbWeight e = 1`. -/
@[simp, grind =] theorem n3PlumbWeight_eq_one_iff {e : whirlingKnightDigraph3.arcSet} :
    n3PlumbWeight e = 1 ↔ n3CrossesNorth e.1.1.1 e.1.2.1 := by
  rw [n3PlumbWeight_def]
  split_ifs with hp
  · exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun h ↦ absurd h hp⟩

/-- Characterization of `n3PlumbWeight e = 0`. -/
@[simp, grind =] theorem n3PlumbWeight_eq_zero_iff {e : whirlingKnightDigraph3.arcSet} :
    n3PlumbWeight e = 0 ↔ ¬ n3CrossesNorth e.1.1.1 e.1.2.1 := by
  rw [n3PlumbWeight_def]
  split_ifs with hp
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hn ↦ absurd hp hn⟩
  · exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩

private def tour3Fun (k : Fin 8) : Fin 3 × Fin 3 :=
  match k with
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (0, 0)
  | ⟨4, _⟩ => (2, 1)
  | ⟨5, _⟩ => (0, 2)
  | ⟨6, _⟩ => (1, 0)
  | ⟨7, _⟩ => (2, 2)

private lemma tour3Fun_ne_center (k : Fin 8) : tour3Fun k ≠ (1, 1) := by
  fin_cases k <;> decide

private def tour3InvFun (v : Fin 3 × Fin 3) : ZMod 8 :=
  match v with
  | (0, 1) => 0
  | (2, 0) => 1
  | (1, 2) => 2
  | (0, 0) => 3
  | (2, 1) => 4
  | (0, 2) => 5
  | (1, 0) => 6
  | (2, 2) => 7
  | (1, 1) => 0

/-- The unique Hamiltonian whirling tour `tour3 : ZMod 8 ≃ PuncturedBoard3` on the punctured
$3 \times 3$ board: `(0,1) → (2,0) → (1,2) → (0,0) → (2,1) → (0,2) → (1,0) → (2,2)`. -/
def tour3 : ZMod 8 ≃ PuncturedBoard3 where
  toFun t := ⟨tour3Fun ⟨t.val, ZMod.val_lt t⟩, tour3Fun_ne_center _⟩
  invFun v := tour3InvFun v.1
  left_inv t := by fin_cases t <;> rfl
  right_inv v := by
    rcases v with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij

/-- Image of `0` under `tour3`. -/
@[simp] theorem tour3_zero : (tour3 0).1 = (0, 1) := by rfl
/-- Image of `1` under `tour3`. -/
@[simp] theorem tour3_one : (tour3 1).1 = (2, 0) := by rfl
/-- Image of `2` under `tour3`. -/
@[simp] theorem tour3_two : (tour3 2).1 = (1, 2) := by rfl
/-- Image of `3` under `tour3`. -/
@[simp] theorem tour3_three : (tour3 3).1 = (0, 0) := by rfl
/-- Image of `4` under `tour3`. -/
@[simp] theorem tour3_four : (tour3 4).1 = (2, 1) := by rfl
/-- Image of `5` under `tour3`. -/
@[simp] theorem tour3_five : (tour3 5).1 = (0, 2) := by rfl
/-- Image of `6` under `tour3`. -/
@[simp] theorem tour3_six : (tour3 6).1 = (1, 0) := by rfl
/-- Image of `7` under `tour3`. -/
@[simp] theorem tour3_seven : (tour3 7).1 = (2, 2) := by rfl

private lemma zmod8_cases :
    ∀ t : ZMod 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by
  decide

/-- Characterization of all arcs in `whirlingKnightDigraph3`: `u → v` is an arc iff `v` is the
successor of `u` along `tour3`. -/
theorem whirlingKnightDigraph3_adj_iff_tour3 (u v : PuncturedBoard3) :
    whirlingKnightDigraph3.Adj u v ↔ v = tour3 (tour3.symm u + 1) := by
  have h : ∀ a b : PuncturedBoard3,
      (((a.1.1 : ℤ) - b.1.1) ^ 2 + ((a.1.2 : ℤ) - b.1.2) ^ 2 = 5 ∧
        (2 * (a.1.1 : ℤ) - ((3 : ℤ) - 1)) * (2 * (b.1.2 : ℤ) - ((3 : ℤ) - 1)) >
          (2 * (b.1.1 : ℤ) - ((3 : ℤ) - 1)) * (2 * (a.1.2 : ℤ) - ((3 : ℤ) - 1))) ↔
        b = tour3 (tour3.symm a + 1) := by
    decide
  rw [whirlingKnightDigraph3_adj, whirlingKnightDigraph_adj, isKnightStep_iff, isCCWArc_iff_int]
  exact h u v

/-- Every consecutive step `(tour3 t, tour3 (t + 1))` is a directed arc of
`whirlingKnightDigraph3`. -/
theorem tour3_adj (t : ZMod 8) : whirlingKnightDigraph3.Adj (tour3 t) (tour3 (t + 1)) := by
  rw [whirlingKnightDigraph3_adj_iff_tour3]
  simp

/-- Characterization of `n3CrossesNorth` along the 8 steps of `tour3`: precisely `t ∈ {0, 2, 5}`
(i.e. `(0,1) → (2,0)`, `(1,2) → (0,0)`, and `(0,2) → (1,0)`) cross the north plumb-line. -/
theorem n3CrossesNorth_tour3_iff (t : ZMod 8) :
    n3CrossesNorth (tour3 t).1 (tour3 (t + 1)).1 ↔ t = 0 ∨ t = 2 ∨ t = 5 := by
  rcases zmod8_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦
      ⟨0, by rw [show (0 : ZMod 8) + 1 = 1 from rfl]; simp [pivotCoord_def]; norm_num⟩⟩
  · exact ⟨fun ⟨s, hs0, hs1, hi, hj⟩ ↦ False.elim (by
      rw [show (1 : ZMod 8) + 1 = 2 from rfl, pivotCoord_def] at hi hj
      simp at hi hj; norm_num at hi hj; linarith), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦
      ⟨1 / 2, by rw [show (2 : ZMod 8) + 1 = 3 from rfl]; simp [pivotCoord_def]; norm_num⟩⟩
  · exact ⟨fun ⟨s, hs0, hs1, hi, hj⟩ ↦ False.elim (by
      rw [show (3 : ZMod 8) + 1 = 4 from rfl, pivotCoord_def] at hi hj
      simp at hi hj; norm_num at hi hj; linarith), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun ⟨s, hs0, hs1, hi, hj⟩ ↦ False.elim (by
      rw [show (4 : ZMod 8) + 1 = 5 from rfl, pivotCoord_def] at hi hj
      simp at hi hj; norm_num at hi hj; linarith), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦
      ⟨1 / 2, by rw [show (5 : ZMod 8) + 1 = 6 from rfl]; simp [pivotCoord_def]; norm_num⟩⟩
  · exact ⟨fun ⟨s, hs0, hs1, hi, hj⟩ ↦ False.elim (by
      rw [show (6 : ZMod 8) + 1 = 7 from rfl, pivotCoord_def] at hi hj
      simp at hi hj; norm_num at hi hj; linarith), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun ⟨s, hs0, hs1, hi, hj⟩ ↦ False.elim (by
      rw [show (7 : ZMod 8) + 1 = 0 from rfl, pivotCoord_def] at hi hj
      simp at hi hj; norm_num at hi hj; linarith), fun h ↦ absurd h (by decide)⟩

/-- The coil count of `tour3` under `n3CrossesNorth` is `3`. -/
theorem tour3_coilCount :
    (let : DecidablePred (fun t : ZMod 8 ↦ n3CrossesNorth (tour3 t).1 (tour3 (t + 1)).1) :=
      Classical.decPred _
    #{t : ZMod 8 | n3CrossesNorth (tour3 t).1 (tour3 (t + 1)).1}) = 3 := by
  classical
  dsimp only
  have hfilter :
      Finset.univ.filter (fun t : ZMod 8 ↦ n3CrossesNorth (tour3 t).1 (tour3 (t + 1)).1) =
        {0, 2, 5} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, n3CrossesNorth_tour3_iff]
  have hcard :
      (Finset.univ.filter (fun t : ZMod 8 ↦ n3CrossesNorth (tour3 t).1 (tour3 (t + 1)).1)).card =
        ({0, 2, 5} : Finset (ZMod 8)).card := by
    convert congrArg Finset.card hfilter
  rw [hcard]
  decide

/-- Arc indicator `x_e ∈ {0, 1}` of `tour3` on `whirlingKnightDigraph3.arcSet`. -/
def tour3ArcIndicator (e : whirlingKnightDigraph3.arcSet) : ℝ :=
  if tour3 (tour3.symm e.1.1 + 1) = e.1.2 then 1 else 0

/-- Definitional unfolding of `tour3ArcIndicator`. -/
lemma tour3ArcIndicator_def (e : whirlingKnightDigraph3.arcSet) :
    tour3ArcIndicator e = if tour3 (tour3.symm e.1.1 + 1) = e.1.2 then 1 else 0 := by rfl

/-- Every arc of `whirlingKnightDigraph3` belongs to `tour3`, so `tour3ArcIndicator e = 1`. -/
@[simp, grind =] theorem tour3ArcIndicator_apply (e : whirlingKnightDigraph3.arcSet) :
    tour3ArcIndicator e = 1 := by
  rw [tour3ArcIndicator_def, ite_eq_left_iff]
  intro hne
  exfalso
  exact hne ((whirlingKnightDigraph3_adj_iff_tour3 e.1.1 e.1.2).mp e.2).symm

private lemma sum_zmod8 (f : ZMod 8 → ℝ) :
    ∑ t : ZMod 8, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 :=
  Fin.sum_univ_eight f

/-- Positive LP non-vacuity witness at `(n = 3, c = 3)`: `tour3ArcIndicator` is feasible for
`IsCycleCoverLPFeasible whirlingKnightDigraph3 n3PlumbWeight 3`. -/
theorem isCycleCoverLPFeasible_tour3 :
    IsCycleCoverLPFeasible whirlingKnightDigraph3 n3PlumbWeight 3 tour3ArcIndicator := by
  rw [isCycleCoverLPFeasible_iff]
  have h_in : ∀ v : PuncturedBoard3,
      (∑ e : whirlingKnightDigraph3.arcSet with e.1.2 = v, tour3ArcIndicator e) = 1 := fun v ↦ by
    let t : ZMod 8 := tour3.symm v - 1
    have hv : tour3 (t + 1) = v := by simp [t]
    let e₀ : whirlingKnightDigraph3.arcSet := ⟨(tour3 t, v), hv ▸ tour3_adj t⟩
    rw [Finset.sum_eq_single e₀]
    · exact tour3ArcIndicator_apply e₀
    · intro e he hne
      exfalso
      apply hne
      rw [Finset.mem_filter] at he
      have hadj : e.1.2 = tour3 (tour3.symm e.1.1 + 1) :=
        (whirlingKnightDigraph3_adj_iff_tour3 e.1.1 e.1.2).mp e.2
      have hsymm : tour3.symm e.1.1 + 1 = t + 1 :=
        tour3.injective (hadj.symm.trans (he.2.trans hv.symm))
      have hfst : e.1.1 = tour3 t :=
        tour3.symm.injective ((add_right_cancel hsymm).trans (tour3.symm_apply_apply t).symm)
      exact Subtype.ext (Prod.ext hfst he.2)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have h_out : ∀ v : PuncturedBoard3,
      (∑ e : whirlingKnightDigraph3.arcSet with e.1.1 = v, tour3ArcIndicator e) = 1 := fun v ↦ by
    let e₀ : whirlingKnightDigraph3.arcSet :=
      ⟨(v, tour3 (tour3.symm v + 1)), (whirlingKnightDigraph3_adj_iff_tour3 _ _).mpr rfl⟩
    rw [Finset.sum_eq_single e₀]
    · exact tour3ArcIndicator_apply e₀
    · intro e he hne
      exfalso
      apply hne
      rw [Finset.mem_filter] at he
      have hsnd : e.1.2 = tour3 (tour3.symm v + 1) := by
        simpa [he.2] using (whirlingKnightDigraph3_adj_iff_tour3 e.1.1 e.1.2).mp e.2
      exact Subtype.ext (Prod.ext he.2 hsnd)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have h_wt :
      (∑ e : whirlingKnightDigraph3.arcSet, n3PlumbWeight e * tour3ArcIndicator e) = 3 := by
    let f : ZMod 8 → whirlingKnightDigraph3.arcSet :=
      fun t ↦ ⟨(tour3 t, tour3 (t + 1)), tour3_adj t⟩
    have hbij :
        ∑ e : whirlingKnightDigraph3.arcSet, n3PlumbWeight e * tour3ArcIndicator e =
          ∑ t : ZMod 8, n3PlumbWeight (f t) := by
      symm
      refine Finset.sum_bij (fun t _ ↦ f t) (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ _ t₂ _ h ↦ tour3.injective (congrArg (fun a ↦ a.1.1) h))
        (fun e _ ↦ ⟨tour3.symm e.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext
          (tour3.apply_symm_apply e.1.1)
          ((whirlingKnightDigraph3_adj_iff_tour3 e.1.1 e.1.2).mp e.2).symm)⟩)
        (fun t _ ↦ by simp [tour3ArcIndicator_apply])
    rw [hbij]
    have hsum : ∑ t : ZMod 8, n3PlumbWeight (f t) =
        ∑ t : ZMod 8, (if t ∈ ({0, 2, 5} : Finset (ZMod 8)) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with ht
      · rw [n3PlumbWeight_eq_one_iff]
        exact (n3CrossesNorth_tour3_iff t).mpr (by simpa using ht)
      · rw [n3PlumbWeight_eq_zero_iff]
        exact mt (n3CrossesNorth_tour3_iff t).mp (by simpa using ht)
    rw [hsum, Finset.sum_boole]
    norm_cast
  refine ⟨h_in, h_out, h_wt, fun e ↦ ?_⟩
  rw [tour3ArcIndicator_apply]
  exact ⟨zero_le_one, le_rfl⟩

/-- Uniqueness of the cycle-cover LP solution vector on `whirlingKnightDigraph3`: every feasible
`x` equals `tour3ArcIndicator`. -/
theorem eq_tour3ArcIndicator_of_isCycleCoverLPFeasible_n3 (c : ℝ)
    (x : whirlingKnightDigraph3.arcSet → ℝ)
    (hx : IsCycleCoverLPFeasible whirlingKnightDigraph3 n3PlumbWeight c x) :
    x = tour3ArcIndicator := by
  funext e
  rw [tour3ArcIndicator_apply]
  have hsum := hx.sum_out_eq e.1.1
  rw [Finset.sum_eq_single e] at hsum
  · exact hsum
  · intro e' he' hne
    exfalso
    apply hne
    rw [Finset.mem_filter] at he'
    have h1 := (whirlingKnightDigraph3_adj_iff_tour3 e.1.1 e.1.2).mp e.2
    have h2 := (whirlingKnightDigraph3_adj_iff_tour3 e'.1.1 e'.1.2).mp e'.2
    rw [← he'.2] at h1
    exact Subtype.ext (Prod.ext he'.2 (h2.trans h1.symm))
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Uniqueness of the cycle-cover coil count on `whirlingKnightDigraph3`: every feasible solution
has `c = 3`. -/
theorem eq_three_of_isCycleCoverLPFeasible_n3 (c : ℝ) (x : whirlingKnightDigraph3.arcSet → ℝ)
    (hx : IsCycleCoverLPFeasible whirlingKnightDigraph3 n3PlumbWeight c x) : c = 3 := by
  have hx_eq := eq_tour3ArcIndicator_of_isCycleCoverLPFeasible_n3 c x hx
  calc c = ∑ e : whirlingKnightDigraph3.arcSet, n3PlumbWeight e * x e := hx.sum_weight_eq.symm
    _ = ∑ e : whirlingKnightDigraph3.arcSet, n3PlumbWeight e * tour3ArcIndicator e := by
        rw [hx_eq]
    _ = 3 := isCycleCoverLPFeasible_tour3.sum_weight_eq

/-- Indicator `α = 1_H` on `H = {(0,0), (1,0), (2,0)}` for the `n = 3, c = 2` Farkas certificate. -/
def cert3Alpha (v : PuncturedBoard3) : ℝ :=
  if v.1 = (0, 0) ∨ v.1 = (1, 0) ∨ v.1 = (2, 0) then 1 else 0

/-- Definitional unfolding of `cert3Alpha`. -/
lemma cert3Alpha_def (v : PuncturedBoard3) :
    cert3Alpha v = if v.1 = (0, 0) ∨ v.1 = (1, 0) ∨ v.1 = (2, 0) then 1 else 0 := by rfl

/-- Evaluation of `cert3Alpha`. -/
@[simp, grind =] theorem cert3Alpha_apply (v : PuncturedBoard3) :
    cert3Alpha v = if v.1 = (0, 0) ∨ v.1 = (1, 0) ∨ v.1 = (2, 0) then 1 else 0 := by rfl

/-- `cert3Alpha v = 1` iff `v` lies in column `0`. -/
theorem cert3Alpha_eq_ite_col_zero (v : PuncturedBoard3) :
    cert3Alpha v = if v.1.2 = 0 then 1 else 0 := by
  rw [cert3Alpha_apply]
  rcases v with ⟨⟨i, j⟩, hv⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Verification of the Farkas certificate `(α = 1_H, β = 0, γ = -1)` with
`H = {(0,0), (1,0), (2,0)}` for the punctured $3 \times 3$ board at `c = 2`. -/
theorem isFarkasCertificate_n3_two :
    IsFarkasCertificate n3PlumbWeight 2 cert3Alpha (fun _ ↦ 0) (-1) := by
  rw [isFarkasCertificate_iff]
  constructor
  · intro e
    obtain ⟨t, ht⟩ : ∃ t : ZMod 8, e.1 = (tour3 t, tour3 (t + 1)) :=
      ⟨tour3.symm e.1.1, Prod.ext (tour3.apply_symm_apply e.1.1).symm
        ((whirlingKnightDigraph3_adj_iff_tour3 e.1.1 e.1.2).mp e.2)⟩
    have hf : e.1.1 = tour3 t := congrArg Prod.fst ht
    have hs : e.1.2 = tour3 (t + 1) := congrArg Prod.snd ht
    have hw : n3PlumbWeight e = if t.val = 0 ∨ t.val = 2 ∨ t.val = 5 then 1 else 0 := by
      have ht_iff : (t = 0 ∨ t = 2 ∨ t = 5) ↔ (t.val = 0 ∨ t.val = 2 ∨ t.val = 5) := by
        rcases zmod8_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      split_ifs with hcross
      · exact n3PlumbWeight_eq_one_iff.mpr (by
          rw [hf, hs]; exact (n3CrossesNorth_tour3_iff t).mpr (ht_iff.mpr hcross))
      · exact n3PlumbWeight_eq_zero_iff.mpr (by
          rw [hf, hs]; exact mt (n3CrossesNorth_tour3_iff t).mp (mt ht_iff.mp hcross))
    rw [farkasLHS_apply, hs, hw, cert3Alpha_eq_ite_col_zero]
    rcases zmod8_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [
        show (0 : ZMod 8) + 1 = 1 from rfl, show (1 : ZMod 8) + 1 = 2 from rfl,
        show (2 : ZMod 8) + 1 = 3 from rfl, show (3 : ZMod 8) + 1 = 4 from rfl,
        show (4 : ZMod 8) + 1 = 5 from rfl, show (5 : ZMod 8) + 1 = 6 from rfl,
        show (6 : ZMod 8) + 1 = 7 from rfl, show (7 : ZMod 8) + 1 = 0 from rfl,
        tour3_zero, tour3_one, tour3_two, tour3_three, tour3_four, tour3_five,
        tour3_six, tour3_seven, Fin.ext_iff,
        show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
        show (2 : Fin 3).val = 2 from rfl,
        show (0 : ZMod 8).val = 0 from rfl, show (1 : ZMod 8).val = 1 from rfl,
        show (2 : ZMod 8).val = 2 from rfl, show (3 : ZMod 8).val = 3 from rfl,
        show (4 : ZMod 8).val = 4 from rfl, show (5 : ZMod 8).val = 5 from rfl,
        show (6 : ZMod 8).val = 6 from rfl, show (7 : ZMod 8).val = 7 from rfl] <;>
      norm_num
  · rw [farkasRHS_apply]
    have hsum : ∑ v : PuncturedBoard3, cert3Alpha v = 3 := by
      rw [← Equiv.sum_comp tour3, sum_zmod8]
      simp only [cert3Alpha_apply, tour3_zero, tour3_one, tour3_two, tour3_three,
        tour3_four, tour3_five, tour3_six, tour3_seven]
      norm_num
    rw [hsum]
    norm_num

/-- Infeasibility of `(LP_{3,2})` on `whirlingKnightDigraph3`, deduced from the Farkas certificate
`isFarkasCertificate_n3_two`. -/
theorem not_exists_isCycleCoverLPFeasible_n3_two :
    ¬ ∃ x : whirlingKnightDigraph3.arcSet → ℝ,
      IsCycleCoverLPFeasible whirlingKnightDigraph3 n3PlumbWeight 2 x :=
  not_isCycleCoverLPFeasible_of_farkasCertificate isFarkasCertificate_n3_two

end ExampleN3

end Papers.arxiv_2605_04603
