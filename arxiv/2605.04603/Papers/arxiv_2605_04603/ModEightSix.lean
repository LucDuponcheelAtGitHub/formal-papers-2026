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
public import Papers.arxiv_2605_04603.CycleCoverLP
public import Papers.arxiv_2605_04603.GeometricLemma
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Nonexistence of Half-Coil Whirling Tours for $n \equiv 6 \pmod 8$

Formalization of Section `\label{sec:T1}` and Theorem 1 of `arXiv:2605.04603`,
proving under standard Lean axioms that for every natural number $n \equiv 6 \pmod 8$
(automatically satisfying $n \ge 6$ on $\mathbb{N}$), no $n \times n$ whirling knight's tour with
$c = n / 2$ coils exists. Both the Farkas certificate proof (via `\label{lem:red}`) and the direct
combinatorial counting proof via structural properties (A)--(C) are formalized.

## Main declarations

- `Papers.arxiv_2605_04603.t1Nin`, `Papers.arxiv_2605_04603.t1Nout`:
  certificate support blocks `N^{in}` and `N^{out}` (`\eqref{eq:T1support}`) of size
  `2 * (m + 1)`.
- `Papers.arxiv_2605_04603.t1_prop_A`, `Papers.arxiv_2605_04603.t1_prop_B`,
  `Papers.arxiv_2605_04603.t1_prop_C`: structural facts (A)--(C) about CCW knight arcs incident
  to `t1Nin m` and `t1Nout m`.
- `Papers.arxiv_2605_04603.t1Alpha`, `Papers.arxiv_2605_04603.t1Beta`,
  `Papers.arxiv_2605_04603.farkasRHS_t1`, `Papers.arxiv_2605_04603.farkasLHS_t1_nonpos`,
  `Papers.arxiv_2605_04603.isFarkasCertificate_t1`:
  the closed-form Farkas certificate (`\eqref{eq:T1cert}`) and verification of all four cases
  (i)--(iv) and `RHS = 1`.
- `Papers.arxiv_2605_04603.thm_T1_of_param`, `Papers.arxiv_2605_04603.thm_T1_combinatorial`,
  `Papers.arxiv_2605_04603.thm_T1`,
  `Papers.arxiv_2605_04603.not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_six`:
  Theorem 1 via Farkas duality, via direct counting, and in the `ArrowWalk`
  formulation.
- `Papers.arxiv_2605_04603.t1Nin_zero`, `Papers.arxiv_2605_04603.t1Nout_zero`,
  `Papers.arxiv_2605_04603.isFarkasCertificate_t1_zero`, `Papers.arxiv_2605_04603.thm_T1_six`:
  concrete specialization at $m = 0$ ($n = 6$, $c = 3$).

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04603`):
  Theorem `\label{thm:T1}` (lines 79--82) and Section `\label{sec:T1}` (lines 328--408,
  including `\eqref{eq:T1support}`, `\eqref{eq:T1cert}`, cases
  (i)--(iv), and the direct combinatorial proof via (A)--(C)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_04603

open Finset

/-! ### Board Transport Helpers -/

section BoardCast

private def boardCast {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₁ × Fin n₁) : Fin n₂ × Fin n₂ :=
  (u.1.cast h, u.2.cast h)

private lemma boardCast_fst_val {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₁ × Fin n₁) :
    (boardCast h u).1.val = u.1.val := by rfl

private lemma boardCast_snd_val {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₁ × Fin n₁) :
    (boardCast h u).2.val = u.2.val := by rfl

private lemma whirlingKnightDigraph_adj_boardCast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {u v : Fin n₁ × Fin n₁} :
    (whirlingKnightDigraph n₂).Adj (boardCast h u) (boardCast h v) ↔
      (whirlingKnightDigraph n₁).Adj u v := by
  subst h
  rfl

private lemma crossesNorthPlumbLine_boardCast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {u v : Fin n₁ × Fin n₁} :
    CrossesNorthPlumbLine n₂ (boardCast h u) (boardCast h v) ↔
      CrossesNorthPlumbLine n₁ u v := by
  subst h
  rfl

end BoardCast

/-! ### Certificate Support Sets (`\eqref{eq:T1support}`) -/

section SupportSets

/-- The incoming-weight certificate support block
`N^{in} = {(4k + d, 4m + 2) | 0 ≤ k ≤ m, d ∈ {0, 1}}` on the `(8m + 6) × (8m + 6)` board. -/
def t1Nin (m : ℕ) : Finset (Fin (8 * m + 6) × Fin (8 * m + 6)) :=
  (Finset.univ : Finset (Fin (m + 1) × Fin 2)).image
    (fun p ↦ (⟨4 * p.1.val + p.2.val, by omega⟩, ⟨4 * m + 2, by omega⟩))

/-- Definitional unfolding of `t1Nin`. -/
lemma t1Nin_def (m : ℕ) :
    t1Nin m = (Finset.univ : Finset (Fin (m + 1) × Fin 2)).image
      (fun p ↦ (⟨4 * p.1.val + p.2.val, by omega⟩, ⟨4 * m + 2, by omega⟩)) := by rfl

/-- The outgoing-weight certificate support block
`N^{out} = {(4k + d, 4m + 3) | 0 ≤ k ≤ m, d ∈ {0, 1}}` on the `(8m + 6) × (8m + 6)` board. -/
def t1Nout (m : ℕ) : Finset (Fin (8 * m + 6) × Fin (8 * m + 6)) :=
  (Finset.univ : Finset (Fin (m + 1) × Fin 2)).image
    (fun p ↦ (⟨4 * p.1.val + p.2.val, by omega⟩, ⟨4 * m + 3, by omega⟩))

/-- Definitional unfolding of `t1Nout`. -/
lemma t1Nout_def (m : ℕ) :
    t1Nout m = (Finset.univ : Finset (Fin (m + 1) × Fin 2)).image
      (fun p ↦ (⟨4 * p.1.val + p.2.val, by omega⟩, ⟨4 * m + 3, by omega⟩)) := by rfl

/-- Characterization of membership in `t1Nin m`. -/
theorem mem_t1Nin_iff (m : ℕ) (v : Fin (8 * m + 6) × Fin (8 * m + 6)) :
    v ∈ t1Nin m ↔
      (∃ k d : ℕ, k ≤ m ∧ d < 2 ∧ v.1.val = 4 * k + d) ∧ v.2.val = 4 * m + 2 := by
  rw [t1Nin_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, d⟩, -, rfl⟩
    exact ⟨⟨k.val, d.val, Nat.lt_succ_iff.mp k.isLt, d.isLt, rfl⟩, rfl⟩
  · rintro ⟨⟨k, d, hk, hd, hv1⟩, hv2⟩
    refine ⟨(⟨k, Nat.lt_succ_of_le hk⟩, ⟨d, hd⟩), Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext hv1.symm) (Fin.ext hv2.symm)

/-- Characterization of membership in `t1Nout m`. -/
theorem mem_t1Nout_iff (m : ℕ) (u : Fin (8 * m + 6) × Fin (8 * m + 6)) :
    u ∈ t1Nout m ↔
      (∃ k d : ℕ, k ≤ m ∧ d < 2 ∧ u.1.val = 4 * k + d) ∧ u.2.val = 4 * m + 3 := by
  rw [t1Nout_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, d⟩, -, rfl⟩
    exact ⟨⟨k.val, d.val, Nat.lt_succ_iff.mp k.isLt, d.isLt, rfl⟩, rfl⟩
  · rintro ⟨⟨k, d, hk, hd, hu1⟩, hu2⟩
    refine ⟨(⟨k, Nat.lt_succ_of_le hk⟩, ⟨d, hd⟩), Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext hu1.symm) (Fin.ext hu2.symm)

/-- Cardinality of `t1Nin m` is `2 * (m + 1)`. -/
theorem card_t1Nin (m : ℕ) : #(t1Nin m) = 2 * (m + 1) := by
  rw [t1Nin_def, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · intro p q hpq
    have hfst : (⟨4 * p.1.val + p.2.val, by omega⟩ : Fin (8 * m + 6)).val =
        (⟨4 * q.1.val + q.2.val, by omega⟩ : Fin (8 * m + 6)).val :=
      congrArg (fun a ↦ a.1.val) hpq
    dsimp only at hfst
    have hp2 : p.2.val < 2 := p.2.isLt
    have hq2 : q.2.val < 2 := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Cardinality of `t1Nout m` is `2 * (m + 1)`. -/
theorem card_t1Nout (m : ℕ) : #(t1Nout m) = 2 * (m + 1) := by
  rw [t1Nout_def, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · intro p q hpq
    have hfst : (⟨4 * p.1.val + p.2.val, by omega⟩ : Fin (8 * m + 6)).val =
        (⟨4 * q.1.val + q.2.val, by omega⟩ : Fin (8 * m + 6)).val :=
      congrArg (fun a ↦ a.1.val) hpq
    dsimp only at hfst
    have hp2 : p.2.val < 2 := p.2.isLt
    have hq2 : q.2.val < 2 := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every cell in `t1Nin m` satisfies `v.1.val + 2 ≤ 4 * m + 3`. -/
theorem t1Nin_row_le {m : ℕ} {v : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hv : v ∈ t1Nin m) : v.1.val + 2 ≤ 4 * m + 3 := by
  obtain ⟨⟨k, d, hk, hd, hv1⟩, -⟩ := (mem_t1Nin_iff m v).mp hv
  omega

/-- Every cell in `t1Nout m` satisfies `u.1.val + 2 ≤ 4 * m + 3`. -/
theorem t1Nout_row_le {m : ℕ} {u : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hu : u ∈ t1Nout m) : u.1.val + 2 ≤ 4 * m + 3 := by
  obtain ⟨⟨k, d, hk, hd, hu1⟩, -⟩ := (mem_t1Nout_iff m u).mp hu
  omega

/-- Every cell in `t1Nin m` lies in column `4 * m + 2`. -/
theorem t1Nin_col_eq {m : ℕ} {v : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hv : v ∈ t1Nin m) : v.2.val = 4 * m + 2 :=
  ((mem_t1Nin_iff m v).mp hv).2

/-- Every cell in `t1Nout m` lies in column `4 * m + 3`. -/
theorem t1Nout_col_eq {m : ℕ} {u : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hu : u ∈ t1Nout m) : u.2.val = 4 * m + 3 :=
  ((mem_t1Nout_iff m u).mp hu).2

/-- `t1Nin m` and `t1Nout m` are disjoint because they occupy adjacent columns. -/
theorem t1Nin_disjoint_t1Nout (m : ℕ) : Disjoint (t1Nin m) (t1Nout m) := by
  rw [Finset.disjoint_left]
  intro v hvin hvout
  have h1 := t1Nin_col_eq hvin
  have h2 := t1Nout_col_eq hvout
  omega

end SupportSets

/-! ### Structural Properties (A), (B), and (C) -/

section StructuralProperties

/-- **Property (A)**: every CCW knight arc ending in `t1Nin m` crosses the north plumb-line. -/
theorem t1_prop_A {m : ℕ} {u v : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hadj : (whirlingKnightDigraph (8 * m + 6)).Adj u v) (hv : v ∈ t1Nin m) :
    CrossesNorthPlumbLine (8 * m + 6) u v := by
  have hdim : 8 * m + 6 = 2 * (4 * m + 3) := by omega
  have hadj' : (whirlingKnightDigraph (2 * (4 * m + 3))).Adj
      (boardCast hdim u) (boardCast hdim v) :=
    (whirlingKnightDigraph_adj_boardCast hdim).mpr hadj
  have hi : (boardCast hdim v).1.val + 2 ≤ 4 * m + 3 := by
    rw [boardCast_fst_val]
    exact t1Nin_row_le hv
  have hj : (boardCast hdim v).2.val + 1 = 4 * m + 3 := by
    rw [boardCast_snd_val, t1Nin_col_eq hv]
  exact (crossesNorthPlumbLine_boardCast hdim).mp
    (geometric_lemma_a_crosses hi hj hadj')

/-- **Property (B)**: every CCW knight arc starting in `t1Nout m` crosses the north plumb-line. -/
theorem t1_prop_B {m : ℕ} {u v : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hadj : (whirlingKnightDigraph (8 * m + 6)).Adj u v) (hu : u ∈ t1Nout m) :
    CrossesNorthPlumbLine (8 * m + 6) u v := by
  have hdim : 8 * m + 6 = 2 * (4 * m + 3) := by omega
  have hadj' : (whirlingKnightDigraph (2 * (4 * m + 3))).Adj
      (boardCast hdim u) (boardCast hdim v) :=
    (whirlingKnightDigraph_adj_boardCast hdim).mpr hadj
  have hi : (boardCast hdim u).1.val + 2 ≤ 4 * m + 3 := by
    rw [boardCast_fst_val]
    exact t1Nout_row_le hu
  have hj : (boardCast hdim u).2.val = 4 * m + 3 := by
    rw [boardCast_snd_val, t1Nout_col_eq hu]
  exact (crossesNorthPlumbLine_boardCast hdim).mp
    (geometric_lemma_b_crosses hi hj hadj')

/-- **Property (C)**: no arc of `whirlingKnightDigraph (8 * m + 6)` joins `t1Nout m` to
`t1Nin m`, since `Δj = -1` forces `|Δi| = 2`, impossible for row indices of the form
`4 * k + d` with `d < 2`. -/
theorem t1_prop_C {m : ℕ} {u v : Fin (8 * m + 6) × Fin (8 * m + 6)}
    (hu : u ∈ t1Nout m) (hv : v ∈ t1Nin m) :
    ¬ (whirlingKnightDigraph (8 * m + 6)).Adj u v := by
  intro hadj
  rw [whirlingKnightDigraph_adj] at hadj
  obtain ⟨⟨k, d₁, -, hd₁, hu1⟩, hu2⟩ := (mem_t1Nout_iff m u).mp hu
  obtain ⟨⟨l, d₂, -, hd₂, hv1⟩, hv2⟩ := (mem_t1Nin_iff m v).mp hv
  rcases hadj.1.delta_cases with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

end StructuralProperties

/-! ### Farkas Certificate (`\eqref{eq:T1cert}`) -/

section FarkasCertificate

/-- Dual multiplier `α_v = 1_{v ∈ N^{in}}` for the `n ≡ 6 [MOD 8]` Farkas certificate. -/
def t1Alpha (m : ℕ) (v : Fin (8 * m + 6) × Fin (8 * m + 6)) : ℝ :=
  if v ∈ t1Nin m then 1 else 0

/-- Definitional unfolding of `t1Alpha`. -/
lemma t1Alpha_def (m : ℕ) (v : Fin (8 * m + 6) × Fin (8 * m + 6)) :
    t1Alpha m v = if v ∈ t1Nin m then 1 else 0 := by rfl

/-- Evaluation of `t1Alpha`. -/
@[simp, grind =] theorem t1Alpha_apply (m : ℕ) (v : Fin (8 * m + 6) × Fin (8 * m + 6)) :
    t1Alpha m v = if v ∈ t1Nin m then 1 else 0 := by rfl

/-- Dual multiplier `β_u = 1_{u ∈ N^{out}}` for the `n ≡ 6 [MOD 8]` Farkas certificate. -/
def t1Beta (m : ℕ) (u : Fin (8 * m + 6) × Fin (8 * m + 6)) : ℝ :=
  if u ∈ t1Nout m then 1 else 0

/-- Definitional unfolding of `t1Beta`. -/
lemma t1Beta_def (m : ℕ) (u : Fin (8 * m + 6) × Fin (8 * m + 6)) :
    t1Beta m u = if u ∈ t1Nout m then 1 else 0 := by rfl

/-- Evaluation of `t1Beta`. -/
@[simp, grind =] theorem t1Beta_apply (m : ℕ) (u : Fin (8 * m + 6) × Fin (8 * m + 6)) :
    t1Beta m u = if u ∈ t1Nout m then 1 else 0 := by rfl

/-- Evaluation of `farkasRHS` for the `n ≡ 6 [MOD 8]` certificate at `c = 4 * m + 3`:
`|N^{in}| + |N^{out}| - c = 2(m + 1) + 2(m + 1) - (4m + 3) = 1`. -/
theorem farkasRHS_t1 (m : ℕ) :
    farkasRHS (t1Alpha m) (t1Beta m) (-1) ((4 * m + 3 : ℕ) : ℝ) = 1 := by
  rw [farkasRHS_apply]
  have hsum_alpha :
      ∑ v : Fin (8 * m + 6) × Fin (8 * m + 6), t1Alpha m v = ((2 * (m + 1) : ℕ) : ℝ) := by
    simp_rw [t1Alpha_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_t1Nin]
  have hsum_beta :
      ∑ u : Fin (8 * m + 6) × Fin (8 * m + 6), t1Beta m u = ((2 * (m + 1) : ℕ) : ℝ) := by
    simp_rw [t1Beta_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_t1Nout]
  rw [hsum_alpha, hsum_beta]
  push_cast
  ring

/-- Verification of `farkasLHS ≤ 0` on every arc of `whirlingKnightDigraph (8 * m + 6)` via
the four-case analysis (i)--(iv). -/
theorem farkasLHS_t1_nonpos (m : ℕ) (e : (whirlingKnightDigraph (8 * m + 6)).arcSet) :
    farkasLHS (t1Alpha m) (t1Beta m) (-1) (arcPlumbWeight (8 * m + 6)) e ≤ 0 := by
  rw [farkasLHS_apply, t1Alpha_apply, t1Beta_apply, arcPlumbWeight_apply]
  by_cases hv : e.1.2 ∈ t1Nin m <;> by_cases hu : e.1.1 ∈ t1Nout m
  · -- Case (iii): `v ∈ N^{in}` and `u ∈ N^{out}` is impossible by (C).
    exact absurd e.2 (t1_prop_C hu hv)
  · -- Case (i): `v ∈ N^{in}` and `u ∉ N^{out}`, so `LHS_e = 1 + 0 - 1 = 0` by (A).
    have hw : plumbWeight (8 * m + 6) e.1.1 e.1.2 = 1 :=
      plumbWeight_of_crosses (t1_prop_A e.2 hv)
    simp only [hv, hu, hw, ↓reduceIte]
    norm_num
  · -- Case (ii): `u ∈ N^{out}` and `v ∉ N^{in}`, so `LHS_e = 0 + 1 - 1 = 0` by (B).
    have hw : plumbWeight (8 * m + 6) e.1.1 e.1.2 = 1 :=
      plumbWeight_of_crosses (t1_prop_B e.2 hu)
    simp only [hv, hu, hw, ↓reduceIte]
    norm_num
  · -- Case (iv): `v ∉ N^{in}` and `u ∉ N^{out}`, so `LHS_e = -w_e ≤ 0`.
    have hwnn : 0 ≤ plumbWeight (8 * m + 6) e.1.1 e.1.2 :=
      plumbWeight_nonneg (8 * m + 6) e.1.1 e.1.2
    simp only [hv, hu, ↓reduceIte]
    linarith

/-- The triple `(t1Alpha m, t1Beta m, -1)` is a valid Farkas certificate for infeasibility of
the cycle-cover LP at `n = 8 * m + 6`, `c = 4 * m + 3`. -/
theorem isFarkasCertificate_t1 (m : ℕ) :
    IsFarkasCertificate (arcPlumbWeight (8 * m + 6)) ((4 * m + 3 : ℕ) : ℝ)
      (t1Alpha m) (t1Beta m) (-1) := by
  rw [isFarkasCertificate_iff]
  refine ⟨farkasLHS_t1_nonpos m, ?_⟩
  rw [farkasRHS_t1]
  norm_num

/-- Infeasibility of the cycle-cover LP relaxation `(LP_{8m+6, 4m+3})`. -/
theorem not_isCycleCoverLPFeasible_t1 (m : ℕ) :
    ¬ ∃ x : (whirlingKnightDigraph (8 * m + 6)).arcSet → ℝ,
      IsCycleCoverLPFeasible (whirlingKnightDigraph (8 * m + 6)) (arcPlumbWeight (8 * m + 6))
        ((4 * m + 3 : ℕ) : ℝ) x :=
  not_isCycleCoverLPFeasible_of_farkasCertificate (isFarkasCertificate_t1 m)

end FarkasCertificate

/-! ### Theorem 1 and Combinatorial Proof -/

section MainTheorems

/-- Parametric nonexistence theorem for `n = 8 * m + 6`, `c = 4 * m + 3` via the Farkas
certificate `isFarkasCertificate_t1` and `not_hasWhirlingTourWithCoils_of_farkasCertificate`. -/
theorem thm_T1_of_param (m : ℕ) :
    ¬ HasWhirlingTourWithCoils (8 * m + 6) (4 * m + 3) :=
  not_hasWhirlingTourWithCoils_of_farkasCertificate (isFarkasCertificate_t1 m)

/-- Direct combinatorial counting proof of nonexistence for `n = 8 * m + 6`, `c = 4 * m + 3`:
a whirling tour contains `|N^{in}|` distinct arcs entering `t1Nin m` and `|N^{out}|` distinct
arcs leaving `t1Nout m`; by (A)--(B) all cross the north plumb-line, and by (C) the two
collections are disjoint, yielding at least `4 * m + 4` crossings against coil count `4 * m + 3`.
-/
theorem thm_T1_combinatorial (m : ℕ) :
    ¬ HasWhirlingTourWithCoils (8 * m + 6) (4 * m + 3) := by
  classical
  rw [hasWhirlingTourWithCoils_iff]
  rintro ⟨ψ, hψ, hcoil⟩
  rw [isWhirlingTour_iff] at hψ
  let N : ℕ := Fintype.card (Fin (8 * m + 6) × Fin (8 * m + 6))
  have hNpos : 0 < N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (by omega) (by omega)
  have hneZero : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let sIn : Finset (ZMod N) := (t1Nin m).image (fun v ↦ ψ.symm v - 1)
  let sOut : Finset (ZMod N) := (t1Nout m).image (fun u ↦ ψ.symm u)
  let sCross : Finset (ZMod N) :=
    Finset.univ.filter (fun t ↦ CrossesNorthPlumbLine (8 * m + 6) (ψ t) (ψ (t + 1)))
  have hsIn_card : #sIn = 2 * (m + 1) := by
    rw [Finset.card_image_of_injective]
    · exact card_t1Nin m
    · intro a b hab
      have hab' : ψ.symm a - 1 + 1 = ψ.symm b - 1 + 1 := congrArg (· + 1) hab
      simp only [sub_add_cancel] at hab'
      exact ψ.symm.injective hab'
  have hsOut_card : #sOut = 2 * (m + 1) := by
    rw [Finset.card_image_of_injective _ ψ.symm.injective]
    exact card_t1Nout m
  have hsIn_sub : sIn ⊆ sCross := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    have hsucc : ψ (ψ.symm v - 1 + 1) = v := by simp
    have hadj : (whirlingKnightDigraph (8 * m + 6)).Adj (ψ (ψ.symm v - 1)) v := by
      simpa [hsucc] using hψ (ψ.symm v - 1)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hsucc] using t1_prop_A hadj hv
  have hsOut_sub : sOut ⊆ sCross := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have hadj : (whirlingKnightDigraph (8 * m + 6)).Adj u (ψ (ψ.symm u + 1)) := by
      simpa using hψ (ψ.symm u)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa using t1_prop_B hadj hu
  have hdisj : Disjoint sIn sOut := by
    rw [Finset.disjoint_left]
    intro t htin htout
    rw [Finset.mem_image] at htin htout
    obtain ⟨v, hv, htv⟩ := htin
    obtain ⟨u, hu, htu⟩ := htout
    have hu_eq : ψ t = u := by rw [← htu, ψ.apply_symm_apply]
    have hv_eq : ψ (t + 1) = v := by rw [← htv]; simp
    have hadj : (whirlingKnightDigraph (8 * m + 6)).Adj u v := by
      rw [← hu_eq, ← hv_eq]
      exact hψ t
    exact t1_prop_C hu hv hadj
  have hcard_le : #(sIn ∪ sOut) ≤ #sCross :=
    Finset.card_le_card (Finset.union_subset hsIn_sub hsOut_sub)
  have hcross_eq : #sCross = 4 * m + 3 := by
    rw [← hcoil, tourCoilCount_eq_card_filter]
  rw [Finset.card_union_of_disjoint hdisj, hsIn_card, hsOut_card, hcross_eq] at hcard_le
  omega

/-- A natural number `n` satisfies `n ≡ 6 [MOD 8]` iff `n = 8 * m + 6` for some `m : ℕ`. -/
theorem nat_mod_eight_eq_six_iff {n : ℕ} : n ≡ 6 [MOD 8] ↔ ∃ m : ℕ, n = 8 * m + 6 := by
  rw [Nat.ModEq]
  constructor
  · intro h
    refine ⟨n / 8, ?_⟩
    have h6 : 6 % 8 = 6 := by norm_num
    omega
  · rintro ⟨m, rfl⟩
    omega

/-- Every natural number `n ≡ 6 [MOD 8]` automatically satisfies `6 ≤ n`. -/
theorem six_le_of_mod_eight_eq_six {n : ℕ} (hn : n ≡ 6 [MOD 8]) : 6 ≤ n := by
  obtain ⟨m, rfl⟩ := nat_mod_eight_eq_six_iff.mp hn
  omega

/-- Nonexistence of half-coil whirling tours for `n ≡ 6 [MOD 8]`: for every `n ≡ 6 [MOD 8]`
(automatically `6 ≤ n` on `ℕ`), no `n × n` whirling knight's tour with `c = n / 2` coils exists. -/
theorem thm_T1 {n : ℕ} (hn : n ≡ 6 [MOD 8]) : ¬ HasWhirlingTourWithCoils n (n / 2) := by
  obtain ⟨m, rfl⟩ := nat_mod_eight_eq_six_iff.mp hn
  have hdiv : (8 * m + 6) / 2 = 4 * m + 3 := by omega
  rw [hdiv]
  exact thm_T1_of_param m

/-- `TauCeti.ArrowWalk` formulation for `n ≡ 6 [MOD 8]`: no `n × n` whirling knight's tour with
`n / 2` coils exists as a `TauCeti.ArrowWalk` Hamiltonian cycle. -/
theorem not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_six {n : ℕ} (hn : n ≡ 6 [MOD 8]) :
    ¬ HasArrowWhirlingTourWithCoils n (n / 2) :=
  not_hasArrowWhirlingTourWithCoils_of_not_hasWhirlingTourWithCoils (thm_T1 hn)

end MainTheorems

/-! ### Concrete $n = 6$ ($m = 0$) Specialization -/

section SixSpecialization

/-- At `m = 0` (`n = 6`), `t1Nin 0` reduces to the two-cell block `{(0, 2), (1, 2)}`. -/
theorem t1Nin_zero :
    t1Nin 0 = {((0 : Fin 6), (2 : Fin 6)), ((1 : Fin 6), (2 : Fin 6))} := by
  rw [t1Nin_def]
  decide

/-- At `m = 0` (`n = 6`), `t1Nout 0` reduces to the two-cell block `{(0, 3), (1, 3)}`. -/
theorem t1Nout_zero :
    t1Nout 0 = {((0 : Fin 6), (3 : Fin 6)), ((1 : Fin 6), (3 : Fin 6))} := by
  rw [t1Nout_def]
  decide

/-- Specialization of the Farkas certificate `isFarkasCertificate_t1` at `m = 0` (`n = 6, c = 3`).
-/
theorem isFarkasCertificate_t1_zero :
    IsFarkasCertificate (arcPlumbWeight 6) 3 (t1Alpha 0) (t1Beta 0) (-1) := by
  have h := isFarkasCertificate_t1 0
  rwa [show ((4 * 0 + 3 : ℕ) : ℝ) = 3 by norm_num] at h

/-- Nonexistence of a $6 \times 6$ whirling knight's tour with `3` coils (`m = 0`
specialization). -/
theorem thm_T1_six : ¬ HasWhirlingTourWithCoils 6 3 :=
  thm_T1_of_param 0

/-- Nonexistence of a $6 \times 6$ `TauCeti.ArrowWalk` whirling tour with `3` coils. -/
theorem not_hasArrowWhirlingTourWithCoils_six : ¬ HasArrowWhirlingTourWithCoils 6 3 :=
  not_hasArrowWhirlingTourWithCoils_of_not_hasWhirlingTourWithCoils thm_T1_six

end SixSpecialization

end Papers.arxiv_2605_04603
