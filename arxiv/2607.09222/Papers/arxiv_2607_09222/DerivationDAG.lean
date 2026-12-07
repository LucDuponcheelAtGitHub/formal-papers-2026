module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09222.Averaging

/-!
# Chvátal–Gomory Derivation DAGs and Path Decomposition

This module formalizes Chvátal–Gomory derivation directed acyclic graphs (DAGs) and path-weight
decompositions of fractional inequalities:

- **Derivation DAG structure and fractional inequalities**:
  `DerivationDAG`, `DerivationDAG.nodeVec`, `DerivationDAG.fracC`, `DerivationDAG.fracDelta`,
  inequality bounds `DerivationDAG.c_le_fracC` and `DerivationDAG.δ_le_fracDelta`, and the
  out-weight bound `DerivationDAG.sum_wt_lt_of_not_heavy` for non-heavy nodes.
- **Path decomposition**:
  `pathWeight`, `DerivationDAG.pathsTo`, `DerivationDAG.fracC_eq_sum_pathsTo`, and
  `DerivationDAG.fracDelta_eq_sum_pathsTo`.

## Main declarations

- `Papers.«arxiv-2607.09222».DerivationDAG`, `Papers.«arxiv-2607.09222».DerivationDAG.nodeVec`,
  `Papers.«arxiv-2607.09222».DerivationDAG.fracC`,
  `Papers.«arxiv-2607.09222».DerivationDAG.fracDelta`,
  `Papers.«arxiv-2607.09222».DerivationDAG.c_le_fracC`,
  `Papers.«arxiv-2607.09222».DerivationDAG.δ_le_fracDelta`,
  `Papers.«arxiv-2607.09222».DerivationDAG.sum_wt_lt_of_not_heavy`
- `Papers.«arxiv-2607.09222».pathWeight`, `Papers.«arxiv-2607.09222».DerivationDAG.pathsTo`,
  `Papers.«arxiv-2607.09222».DerivationDAG.fracC_eq_sum_pathsTo`,
  `Papers.«arxiv-2607.09222».DerivationDAG.fracDelta_eq_sum_pathsTo`

## Source correspondence

Formalizes Section 3.3 (`main/sampling_distributions.tex`,
lines 30–86) of `arXiv:2607.09222v1`:

- Derivation DAG structure and fractional inequalities (lines 33–63):
  `DerivationDAG`, `DerivationDAG.nodeVec`, `DerivationDAG.fracC`, `DerivationDAG.fracDelta`,
  `DerivationDAG.c_le_fracC`, `DerivationDAG.δ_le_fracDelta`,
  `DerivationDAG.sum_wt_lt_of_not_heavy`.
- Path decomposition of fractional cuts (Lemma 9, lines 65–86):
  `pathWeight`, `DerivationDAG.pathsTo`, `DerivationDAG.fracC_eq_sum_pathsTo`,
  `DerivationDAG.fracDelta_eq_sum_pathsTo`.
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Derivation DAG structure and fractional inequalities -/

section DerivationDAGDefs

universe u v w in
/-- A rank-`t` Chvátal–Gomory derivation DAG `(D = (V, E), d, λ)` for a constraint matrix
`A : Matrix m n ℝ` (`[Fintype m] [Fintype n]`). Positive-weight arcs `(u, w)` (`0 < wt u w`)
strictly decrease rank (`rank w < rank u`), rank-`0` vertices correspond bijectively via `sink` to
rows `i : m` of `A x ≤ 1`, and `root` has rank `t`. -/
structure DerivationDAG {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (t : ℕ) where
  /-- Finite vertex set representing derived inequalities and original packing rows. -/
  V : Type w
  /-- Finiteness of the vertex set `V`. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on the vertex set `V`. -/
  [decidableEqV : DecidableEq V]
  /-- Nonnegative Chvátal–Gomory multiplier weight on directed arcs `(u, v)`. -/
  wt : V → V → ℝ
  /-- Rank function `V → ℕ` strictly decreasing along positive-weight arcs. -/
  rank : V → ℕ
  /-- Embedding mapping constraint row indices `i : m` onto rank-`0` sink vertices. -/
  sink : m ↪ V
  /-- Distinguished root vertex of rank `t` representing the final derived cut. -/
  root : V
  /-- Integer normal vector of the inequality associated with each vertex. -/
  c : V → (n → ℤ)
  /-- Integer right-hand side of the inequality associated with each vertex. -/
  δ : V → ℤ
  wt_nonneg : ∀ u v, 0 ≤ wt u v
  rank_lt_of_wt_pos : ∀ {u v}, 0 < wt u v → rank v < rank u
  rank_le : ∀ v, rank v ≤ t
  rank_eq_zero_iff : ∀ v, rank v = 0 ↔ v ∈ Set.range sink
  rank_root : rank root = t
  c_nonneg : ∀ v, 0 ≤ c v
  δ_pos : ∀ v, 1 ≤ δ v
  δ_sink : ∀ i, δ (sink i) = 1
  c_step : ∀ {v}, 0 < rank v → ∀ j : n,
    (c v j : ℝ) ≤ ∑ w : V, wt v w *
      (if h0 : rank w = 0 then A (Classical.choose ((rank_eq_zero_iff w).mp h0)) j
        else (c w j : ℝ))
  δ_step : ∀ {v}, 0 < rank v → δ v = ⌊∑ w : V, wt v w * (δ w : ℝ)⌋

instance DerivationDAG.instFintypeV {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {t : ℕ} (D : DerivationDAG A t) : Fintype D.V :=
  D.fintypeV

instance DerivationDAG.instDecidableEqV {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {t : ℕ} (D : DerivationDAG A t) : DecidableEq D.V :=
  D.decidableEqV

namespace DerivationDAG

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {t : ℕ}

/-- The inequality normal vector associated with vertex `v : D.V`: `A i` at `v = D.sink i` and
`fun j ↦ (D.c v j : ℝ)` when `0 < D.rank v`. -/
noncomputable def nodeVec (D : DerivationDAG A t) (v : D.V) : n → ℝ :=
  if h0 : D.rank v = 0 then
    A (Classical.choose ((D.rank_eq_zero_iff v).mp h0))
  else
    fun j ↦ (D.c v j : ℝ)

/-- At a sink `D.sink i`, `D.nodeVec (D.sink i) = A i`. -/
@[simp]
lemma nodeVec_sink (D : DerivationDAG A t) (i : m) :
    D.nodeVec (D.sink i) = A i := by
  have h0 : D.rank (D.sink i) = 0 := (D.rank_eq_zero_iff (D.sink i)).mpr ⟨i, rfl⟩
  simp only [nodeVec, dite_eq_left h0]
  congr 1
  exact D.sink.injective (Classical.choose_spec ((D.rank_eq_zero_iff (D.sink i)).mp h0))

/-- At a non-sink node `0 < D.rank v`, `D.nodeVec v j = (D.c v j : ℝ)`. -/
lemma nodeVec_of_rank_pos (D : DerivationDAG A t) {v : D.V} (hv : 0 < D.rank v) :
    D.nodeVec v = fun j ↦ (D.c v j : ℝ) :=
  dite_eq_right (hv.ne' : D.rank v ≠ 0)

/-- Componentwise derivation bound rewritten in terms of `D.nodeVec`. -/
lemma c_le_sum_nodeVec (D : DerivationDAG A t) {v : D.V} (hv : 0 < D.rank v) (j : n) :
    (D.c v j : ℝ) ≤ ∑ w : D.V, D.wt v w * D.nodeVec w j := by
  refine (D.c_step hv j).trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
  by_cases h0 : D.rank w = 0
  · simp [nodeVec, dite_eq_left h0]
  · simp [nodeVec, dite_eq_right h0]

/-- Fractional normal vector `c^*_v : n → ℝ` obtained by omitting rounding in the derivation. -/
noncomputable def fracC (D : DerivationDAG A t) : D.V → (n → ℝ) :=
  WellFounded.fix (InvImage.wf D.rank Nat.lt_wfRel.wf) fun v rec ↦
    if h0 : D.rank v = 0 then
      A (Classical.choose ((D.rank_eq_zero_iff v).mp h0))
    else
      ∑ w : D.V, if hw : D.rank w < D.rank v then D.wt v w • rec w hw else 0

/-- At a sink `D.sink i`, `D.fracC (D.sink i) = A i`. -/
@[simp]
lemma fracC_sink (D : DerivationDAG A t) (i : m) :
    D.fracC (D.sink i) = A i := by
  have h0 : D.rank (D.sink i) = 0 := (D.rank_eq_zero_iff (D.sink i)).mpr ⟨i, rfl⟩
  rw [fracC, WellFounded.fix_eq, dite_eq_left h0]
  congr 1
  exact D.sink.injective (Classical.choose_spec ((D.rank_eq_zero_iff (D.sink i)).mp h0))

/-- For `0 < D.rank v`, `D.fracC v = ∑ w : D.V, D.wt v w • D.fracC w`. -/
lemma fracC_of_rank_pos (D : DerivationDAG A t) {v : D.V} (hv : 0 < D.rank v) :
    D.fracC v = ∑ w : D.V, D.wt v w • D.fracC w := by
  rw [fracC, WellFounded.fix_eq, dite_eq_right hv.ne']
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : D.rank w < D.rank v
  · exact dite_eq_left hw
  · rw [dite_eq_right hw]
    have hwt0 : D.wt v w = 0 := by
      by_contra hne
      exact hw (D.rank_lt_of_wt_pos (lt_of_le_of_ne (D.wt_nonneg v w) (Ne.symm hne)))
    rw [hwt0, zero_smul]

/-- Fractional right-hand side `δ^*_v : ℝ` obtained by omitting rounding in the derivation. -/
noncomputable def fracDelta (D : DerivationDAG A t) : D.V → ℝ :=
  WellFounded.fix (InvImage.wf D.rank Nat.lt_wfRel.wf) fun v rec ↦
    if D.rank v = 0 then
      1
    else
      ∑ w : D.V, if hw : D.rank w < D.rank v then D.wt v w * rec w hw else 0

/-- At a sink `D.sink i`, `D.fracDelta (D.sink i) = 1`. -/
@[simp]
lemma fracDelta_sink (D : DerivationDAG A t) (i : m) :
    D.fracDelta (D.sink i) = 1 := by
  have h0 : D.rank (D.sink i) = 0 := (D.rank_eq_zero_iff (D.sink i)).mpr ⟨i, rfl⟩
  rw [fracDelta, WellFounded.fix_eq, ite_eq_left h0]

/-- For `0 < D.rank v`, `D.fracDelta v = ∑ w : D.V, D.wt v w * D.fracDelta w`. -/
lemma fracDelta_of_rank_pos (D : DerivationDAG A t) {v : D.V} (hv : 0 < D.rank v) :
    D.fracDelta v = ∑ w : D.V, D.wt v w * D.fracDelta w := by
  rw [fracDelta, WellFounded.fix_eq, ite_eq_right hv.ne']
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : D.rank w < D.rank v
  · exact dite_eq_left hw
  · rw [dite_eq_right hw]
    have hwt0 : D.wt v w = 0 := by
      by_contra hne
      exact hw (D.rank_lt_of_wt_pos (lt_of_le_of_ne (D.wt_nonneg v w) (Ne.symm hne)))
    rw [hwt0, zero_mul]

/-- When `A` has nonnegative entries, `D.fracC v` is coordinatewise nonnegative for every `v`. -/
lemma fracC_nonneg (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j) (v : D.V) :
    0 ≤ D.fracC v := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → 0 ≤ D.fracC u from h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.fracC_sink]
      exact fun j ↦ hA i j
    · rw [D.fracC_of_rank_pos (hu ▸ hr_pos)]
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun w _ ↦ ?_
      by_cases hwt : 0 < D.wt u w
      · exact mul_nonneg hwt.le (ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl j)
      · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [hwt0]

/-- `D.fracDelta v` is nonnegative for every `v : D.V`. -/
lemma fracDelta_nonneg (D : DerivationDAG A t) (v : D.V) : 0 ≤ D.fracDelta v := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → 0 ≤ D.fracDelta u from h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.fracDelta_sink]
      exact zero_le_one
    · rw [D.fracDelta_of_rank_pos (hu ▸ hr_pos)]
      refine Finset.sum_nonneg fun w _ ↦ ?_
      by_cases hwt : 0 < D.wt u w
      · exact mul_nonneg hwt.le (ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl)
      · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [hwt0]

/-- Every node's inequality normal `D.nodeVec v` is bounded above by `D.fracC v`. -/
theorem nodeVec_le_fracC (D : DerivationDAG A t) (v : D.V) :
    D.nodeVec v ≤ D.fracC v := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → D.nodeVec u ≤ D.fracC u from
    h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.nodeVec_sink, D.fracC_sink]
    · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
      rw [D.nodeVec_of_rank_pos hu_pos, D.fracC_of_rank_pos hu_pos]
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (D.c_le_sum_nodeVec hu_pos j).trans (Finset.sum_le_sum fun w _ ↦ ?_)
      by_cases hwt : 0 < D.wt u w
      · exact mul_le_mul_of_nonneg_left
          (ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl j) hwt.le
      · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [hwt0]

/-- At every non-sink node `0 < D.rank v`, `(c v j : ℝ) ≤ D.fracC v j`. -/
theorem c_le_fracC (D : DerivationDAG A t) {v : D.V} (hv : 0 < D.rank v) :
    (fun j ↦ (D.c v j : ℝ)) ≤ D.fracC v := by
  rw [← D.nodeVec_of_rank_pos hv]
  exact D.nodeVec_le_fracC v

/-- At every node `v : D.V`, `(D.δ v : ℝ) ≤ D.fracDelta v`. -/
theorem δ_le_fracDelta (D : DerivationDAG A t) (v : D.V) :
    (D.δ v : ℝ) ≤ D.fracDelta v := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → (D.δ u : ℝ) ≤ D.fracDelta u from
    h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.δ_sink, D.fracDelta_sink, Int.cast_one]
    · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
      rw [D.fracDelta_of_rank_pos hu_pos]
      have hfloor : (D.δ u : ℝ) ≤ ∑ w : D.V, D.wt u w * (D.δ w : ℝ) := by
        rw [D.δ_step hu_pos]
        exact Int.floor_le _
      refine hfloor.trans (Finset.sum_le_sum fun w _ ↦ ?_)
      by_cases hwt : 0 < D.wt u w
      · exact mul_le_mul_of_nonneg_left
          (ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl) hwt.le
      · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [hwt0]

/-- At every non-heavy non-sink node (`0 < D.rank v`, `(D.δ v : ℝ) < 1 / ε`), the outgoing arc
weights satisfy `0 < ∑ w, D.wt v w` and `∑ w, D.wt v w < (1 + ε) / ε`. -/
theorem sum_wt_lt_of_not_heavy (D : DerivationDAG A t) {ε : ℝ} (hε : 0 < ε)
    {v : D.V} (hv : 0 < D.rank v) (hnot : (D.δ v : ℝ) < 1 / ε) :
    0 < (∑ w : D.V, D.wt v w) ∧ (∑ w : D.V, D.wt v w) < (1 + ε) / ε := by
  have hsum_le_δ : ∑ w : D.V, D.wt v w ≤ ∑ w : D.V, D.wt v w * (D.δ w : ℝ) := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hδw : (1 : ℝ) ≤ (D.δ w : ℝ) := by exact_mod_cast D.δ_pos w
    calc
      D.wt v w = D.wt v w * 1 := (mul_one _).symm
      _ ≤ D.wt v w * (D.δ w : ℝ) := mul_le_mul_of_nonneg_left hδw (D.wt_nonneg v w)
  have hfloor_le : (D.δ v : ℝ) ≤ ∑ w : D.V, D.wt v w * (D.δ w : ℝ) := by
    rw [D.δ_step hv]
    exact Int.floor_le _
  have hlt_add : ∑ w : D.V, D.wt v w * (D.δ w : ℝ) < (D.δ v : ℝ) + 1 := by
    rw [D.δ_step hv]
    exact Int.lt_floor_add_one _
  have hpos : 0 < ∑ w : D.V, D.wt v w := by
    by_contra hle
    have hsum0 : ∑ w : D.V, D.wt v w = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun w _ ↦ D.wt_nonneg v w)
    have hall0 : ∀ w ∈ (Finset.univ : Finset D.V), D.wt v w = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ D.wt_nonneg v w).mp hsum0
    have hδsum0 : ∑ w : D.V, D.wt v w * (D.δ w : ℝ) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by simp [hall0 w hw]
    have hδv1 : (1 : ℝ) ≤ (D.δ v : ℝ) := by exact_mod_cast D.δ_pos v
    linarith
  have hdiv : 1 / ε + 1 = (1 + ε) / ε := by field_simp [hε.ne']
  exact ⟨hpos, by linarith⟩

end DerivationDAG

end DerivationDAGDefs

/-! ### Path decomposition of fractional inequalities -/

section PathDecomposition

/-- Multiplicative weight `∏_{(u, w) ∈ π} wt u w` of a vertex list `π : List V`. -/
@[expose] def pathWeight {V : Type*} (wt : V → V → ℝ) : List V → ℝ
  | [] => 1
  | [_] => 1
  | u :: w :: rest => wt u w * pathWeight wt (w :: rest)

@[simp]
lemma pathWeight_nil {V : Type*} (wt : V → V → ℝ) : pathWeight wt [] = 1 := rfl

@[simp]
lemma pathWeight_singleton {V : Type*} (wt : V → V → ℝ) (u : V) :
    pathWeight wt [u] = 1 := rfl

@[simp]
lemma pathWeight_cons_cons {V : Type*} (wt : V → V → ℝ) (u w : V) (rest : List V) :
    pathWeight wt (u :: w :: rest) = wt u w * pathWeight wt (w :: rest) := rfl

lemma pathWeight_nonneg {V : Type*} {wt : V → V → ℝ} (hwt : ∀ u w, 0 ≤ wt u w) :
    ∀ π : List V, 0 ≤ pathWeight wt π
  | [] => zero_le_one
  | [_] => zero_le_one
  | u :: w :: rest => mul_nonneg (hwt u w) (pathWeight_nonneg hwt (w :: rest))

namespace DerivationDAG

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {t : ℕ}

/-- The finite set `𝒫(u, v)` of directed paths in `D` from `u` to `v`. -/
noncomputable def pathsTo (D : DerivationDAG A t) : D.V → D.V → Finset (List D.V) :=
  WellFounded.fix (InvImage.wf D.rank Nat.lt_wfRel.wf) fun u rec v ↦
    (if u = v then {[u]} else ∅) ∪
      (Finset.univ.filter (fun w : D.V ↦ 0 < D.wt u w)).biUnion fun w ↦
        if hw : D.rank w < D.rank u then
          (rec w hw v).image (u :: ·)
        else ∅

lemma mem_pathsTo_head_eq (D : DerivationDAG A t) (u v : D.V) {π : List D.V}
    (hπ : π ∈ D.pathsTo u v) : ∃ rest : List D.V, π = u :: rest := by
  rw [pathsTo, WellFounded.fix_eq, Finset.mem_union] at hπ
  rcases hπ with hbase | hstep
  · split_ifs at hbase with huv
    · rw [Finset.mem_singleton] at hbase
      exact ⟨[], hbase⟩
    · simp at hbase
  · rw [Finset.mem_biUnion] at hstep
    rcases hstep with ⟨w, _, hmem⟩
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      rcases hmem with ⟨π', _, rfl⟩
      exact ⟨π', rfl⟩
    · simp at hmem

private lemma pathsTo_sink_eq (D : DerivationDAG A t) (j i : m) :
    D.pathsTo (D.sink j) (D.sink i) = if D.sink j = D.sink i then {[D.sink j]} else ∅ := by
  rw [pathsTo, WellFounded.fix_eq]
  have hrank0 : D.rank (D.sink j) = 0 := (D.rank_eq_zero_iff (D.sink j)).mpr ⟨j, rfl⟩
  have hemp : Finset.univ.filter (fun w : D.V ↦ 0 < D.wt (D.sink j) w) = ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hwt
    have hlt := D.rank_lt_of_wt_pos hwt
    omega
  rw [hemp]
  simp

/-- From a sink `D.sink j` to itself, `pathsTo` contains only the singleton path `[D.sink j]`. -/
@[simp]
lemma pathsTo_sink_self (D : DerivationDAG A t) (j : m) :
    D.pathsTo (D.sink j) (D.sink j) = {[D.sink j]} := by
  simp [D.pathsTo_sink_eq j j]

/-- Between distinct sinks `D.sink j` and `D.sink i` (`j ≠ i`), `pathsTo` is empty. -/
@[simp]
lemma pathsTo_sink_of_ne (D : DerivationDAG A t) {j i : m} (hji : j ≠ i) :
    D.pathsTo (D.sink j) (D.sink i) = ∅ := by
  have hsne : D.sink j ≠ D.sink i := fun h ↦ hji (D.sink.injective h)
  simp [D.pathsTo_sink_eq j i, hsne]

/-- General path-weight decomposition from a non-sink node `0 < D.rank u` to a sink `D.sink i`
for any edge-weight function `wt' : D.V → D.V → ℝ` vanishing whenever `D.wt u w = 0`. -/
lemma sum_pathWeight_of_pathsTo_sink_of_rank_pos (D : DerivationDAG A t) (wt' : D.V → D.V → ℝ)
    (hzero : ∀ u w, D.wt u w = 0 → wt' u w = 0) {u : D.V} (hu : 0 < D.rank u) (i : m) :
    (∑ π ∈ D.pathsTo u (D.sink i), pathWeight wt' π) =
      ∑ w : D.V, wt' u w * ∑ π' ∈ D.pathsTo w (D.sink i), pathWeight wt' π' := by
  have hrank_sink : D.rank (D.sink i) = 0 := (D.rank_eq_zero_iff (D.sink i)).mpr ⟨i, rfl⟩
  have hune : u ≠ D.sink i := fun h ↦ by rw [h, hrank_sink] at hu; exact Nat.lt_irrefl 0 hu
  have hunfold :
      D.pathsTo u (D.sink i) =
        (Finset.univ.filter (fun w : D.V ↦ 0 < D.wt u w)).biUnion fun w ↦
          (D.pathsTo w (D.sink i)).image (u :: ·) := by
    rw [pathsTo, WellFounded.fix_eq, ite_eq_right hune, Finset.empty_union]
    refine Finset.biUnion_congr rfl fun w hw ↦ ?_
    have hwt : 0 < D.wt u w := (Finset.mem_filter.mp hw).2
    rw [dite_eq_left (D.rank_lt_of_wt_pos hwt)]
  rw [hunfold, Finset.sum_biUnion]
  · have hterm (w : D.V) :
        (∑ π ∈ (D.pathsTo w (D.sink i)).image (u :: ·), pathWeight wt' π) =
          wt' u w * ∑ π' ∈ D.pathsTo w (D.sink i), pathWeight wt' π' := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun π' hπ' ↦ ?_
      obtain ⟨rest, rfl⟩ := D.mem_pathsTo_head_eq w (D.sink i) hπ'
      rfl
    simp_rw [hterm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hwt
    · rfl
    · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
      simp [hzero u w hwt0]
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro π h₁ h₂
    rw [Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨π₁, hπ₁, rfl⟩
    rcases h₂ with ⟨π₂, hπ₂, hcons⟩
    have hπeq : π₁ = π₂ := List.cons_injective hcons.symm
    obtain ⟨r₁, rfl⟩ := D.mem_pathsTo_head_eq w₁ (D.sink i) hπ₁
    obtain ⟨r₂, rfl⟩ := D.mem_pathsTo_head_eq w₂ (D.sink i) hπ₂
    exact hne (List.cons.inj hπeq).1

/-- From a non-sink node `0 < D.rank u` to a sink `D.sink i`, every directed path decomposes
uniquely as `u :: π'` for an out-neighbor `w` with `0 < D.wt u w` and
`π' ∈ D.pathsTo w (D.sink i)`. -/
lemma sum_pathWeight_pathsTo_sink_of_rank_pos (D : DerivationDAG A t) {u : D.V}
    (hu : 0 < D.rank u) (i : m) :
    (∑ π ∈ D.pathsTo u (D.sink i), pathWeight D.wt π) =
      ∑ w : D.V, D.wt u w * ∑ π' ∈ D.pathsTo w (D.sink i), pathWeight D.wt π' :=
  D.sum_pathWeight_of_pathsTo_sink_of_rank_pos D.wt (fun _ _ h ↦ h) hu i

/-- **Path decomposition of fractional cuts (coordinate weights).** For every vertex `v : D.V`,
the fractional normal vector `D.fracC v` equals the path-weighted sum of rows `A i` over all
directed paths from `v` to sinks `D.sink i`. -/
theorem fracC_eq_sum_pathsTo (D : DerivationDAG A t) (v : D.V) :
    D.fracC v = ∑ i : m, (∑ π ∈ D.pathsTo v (D.sink i), pathWeight D.wt π) • A i := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r →
      D.fracC u = ∑ i : m, (∑ π ∈ D.pathsTo u (D.sink i), pathWeight D.wt π) • A i from
    h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨j, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.fracC_sink]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [D.pathsTo_sink_of_ne hij.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
      rw [D.fracC_of_rank_pos hu_pos]
      simp_rw [D.sum_pathWeight_pathsTo_sink_of_rank_pos hu_pos, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwt : 0 < D.wt u w
      · rw [ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
      · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [hwt0]

/-- **Path decomposition of fractional cuts (right-hand side).** For every vertex `v : D.V`, the
fractional right-hand side `D.fracDelta v` equals the total path weight from `v` to all sinks. -/
theorem fracDelta_eq_sum_pathsTo (D : DerivationDAG A t) (v : D.V) :
    D.fracDelta v = ∑ i : m, ∑ π ∈ D.pathsTo v (D.sink i), pathWeight D.wt π := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r →
      D.fracDelta u = ∑ i : m, ∑ π ∈ D.pathsTo u (D.sink i), pathWeight D.wt π from
    h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨j, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.fracDelta_sink]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [D.pathsTo_sink_of_ne hij.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
      rw [D.fracDelta_of_rank_pos hu_pos]
      simp_rw [D.sum_pathWeight_pathsTo_sink_of_rank_pos hu_pos]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwt : 0 < D.wt u w
      · rw [ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl, Finset.mul_sum]
      · have hwt0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [hwt0]

end DerivationDAG

end PathDecomposition


end Papers.arxiv_2607_09222
