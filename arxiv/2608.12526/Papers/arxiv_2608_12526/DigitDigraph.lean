module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

/-!
# Universal Digit Digraph `D_{k,t}`: Strong Connectivity, Self-Loop, and Diameter Bound

This module formalizes the universal digit digraph `D_{k,t}` on the nonzero residue classes
`V_k = {1, …, k - 1} ⊂ ℤ/kℤ` and its metric and walk-synchronization properties:

1. **Nonzero residue carrier (`DigitVertex`)**:
   the subtype `{ z : ZMod k // z ≠ 0 }` of nonzero modulo-`k` digits, canonical vertices
   `oneVertex` (`1`) and `topVertex` (`k - 1 ≡ -1`), natural-number constructor
   `digitVertexOfNat`, bijection `digitVertexEquivFin` with `Fin (k - 1)`, cardinality `k - 1`,
   and finiteness/nonemptiness for `k ≥ 2`.
2. **Universal digit digraph (`digitDigraph`)**:
   directed arcs `u → v` whenever `v ≡ t * u + j (mod k)` for some residual digit `0 ≤ j < t`,
   together with the canonical self-loop at `k - 1` (`digitDigraph_adj_top_self`).
3. **Strong connectivity, distance bounds, and diameter (`digitDigraph_diam_le`)**:
   explicit base-`t` prefix walks of length `M = Nat.clog t k = ⌈log_t k⌉` between every vertex and
   `k - 1`, strong connectivity for all `k ≥ 2` and `t ≥ 2`, directed distance and simple-path
   bounds, and the diameter bound `(digitDigraph k t).diam ≤ 3 * Nat.clog t k - 1` (via the sharper
   bound `2 * Nat.clog t k`).
4. **Uniform-length walks from `1` through `k - 1`**:
   loop-padded synchronized walks (`exists_walk_from_one_of_le`,
   `exists_common_length_walk_from_one`, and `exists_common_length_seq_from_one`) from `1` to
   every nonzero digit passing through `k - 1`, plus concrete non-vacuity (`k = 3, t = 2`) and
   sharpness (`t = 1`) witnesses.

## Main declarations

- `Papers.arxiv_2608_12526.DigitVertex`, `Papers.arxiv_2608_12526.digitVertexOfNat`,
  `Papers.arxiv_2608_12526.oneVertex`, `Papers.arxiv_2608_12526.topVertex`,
  `Papers.arxiv_2608_12526.digitVertexEquivFin`, `Papers.arxiv_2608_12526.card_digitVertex`
- `Papers.arxiv_2608_12526.digitDigraph`, `Papers.arxiv_2608_12526.digitDigraph_adj`,
  `Papers.arxiv_2608_12526.digitDigraph_adj_top_self`
- `Papers.arxiv_2608_12526.digitDigraph_exists_walk_from_top`,
  `Papers.arxiv_2608_12526.digitDigraph_exists_walk_to_top`,
  `Papers.arxiv_2608_12526.digitDigraph_stronglyConnected`,
  `Papers.arxiv_2608_12526.digitDigraph_dist_from_top_le`,
  `Papers.arxiv_2608_12526.digitDigraph_dist_to_top_le`,
  `Papers.arxiv_2608_12526.digitDigraph_dist_to_top_le_two_mul_clog_sub_one`,
  `Papers.arxiv_2608_12526.digitDigraph_exists_walk_through_top`,
  `Papers.arxiv_2608_12526.digitDigraph_exists_isPath_length_le`,
  `Papers.arxiv_2608_12526.digitDigraph_diam_le_two_mul_clog`,
  `Papers.arxiv_2608_12526.digitDigraph_diam_le`
- `Papers.arxiv_2608_12526.exists_walk_from_one_of_le`,
  `Papers.arxiv_2608_12526.exists_common_length_walk_from_one`,
  `Papers.arxiv_2608_12526.exists_common_length_seq_from_one`
- `Papers.arxiv_2608_12526.digitDigraph_three_two_diam`,
  `Papers.arxiv_2608_12526.not_stronglyConnected_digitDigraph_three_one`

## Source correspondence

- `main.tex` (`arXiv:2608.12526`), Section 4:
  - Definition (`lines 387–397`): `DigitVertex`, `digitDigraph`, `digitDigraph_adj`.
  - `\label{lem:digit-connectivity}` (`lines 399–432`):
    `digitDigraph_stronglyConnected`, `digitDigraph_adj_top_self`,
    `digitDigraph_dist_from_top_le`, `digitDigraph_dist_to_top_le`, `digitDigraph_diam_le`.
  - Synchronized paths from `1` through `k - 1` used in `\label{prop:full-gate}` (`lines 473–478`):
    `exists_walk_from_one_of_le`, `exists_common_length_walk_from_one`,
    `exists_common_length_seq_from_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

open Function Relation

section VertexCarrier

/-- The vertex set `V_k = {1, …, k - 1} ⊂ ℤ/kℤ` of nonzero residue classes modulo `k`. -/
abbrev DigitVertex (k : ℕ) : Type := { z : ZMod k // z ≠ 0 }

private lemma natCast_ne_zero_of_pos_of_lt {k a : ℕ} (ha1 : 1 ≤ a) (hak : a < k) :
    (a : ZMod k) ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  intro h
  have hval : (a : ZMod k).val = (0 : ZMod k).val := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hak, ZMod.val_zero] at hval
  omega

private lemma one_ne_zero_zmod {k : ℕ} (hk : 2 ≤ k) : (1 : ZMod k) ≠ 0 := by
  simpa using natCast_ne_zero_of_pos_of_lt (k := k) (a := 1) le_rfl hk

private lemma neg_one_ne_zero_zmod {k : ℕ} (hk : 2 ≤ k) : (-1 : ZMod k) ≠ 0 :=
  neg_ne_zero.mpr (one_ne_zero_zmod hk)

private lemma natCast_sub_one_eq_neg_one {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : ZMod k) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  have hcast : ((k - 1 : ℕ) : ZMod k) + 1 = ((k - 1 + 1 : ℕ) : ZMod k) := by
    push_cast
    rfl
  rw [hcast, Nat.sub_add_cancel hk, ZMod.natCast_self]

/-- Construct a vertex in `DigitVertex k` from a natural number `a` satisfying `1 ≤ a < k`. -/
def digitVertexOfNat {k : ℕ} (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) : DigitVertex k :=
  ⟨(a : ZMod k), natCast_ne_zero_of_pos_of_lt ha1 hak⟩

private lemma digitVertexOfNat_def {k : ℕ} (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) :
    digitVertexOfNat a ha1 hak = ⟨(a : ZMod k), natCast_ne_zero_of_pos_of_lt ha1 hak⟩ := by
  unfold digitVertexOfNat; rfl

@[simp, grind =]
theorem coe_digitVertexOfNat {k : ℕ} (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) :
    ((digitVertexOfNat a ha1 hak : DigitVertex k) : ZMod k) = (a : ZMod k) := by
  unfold digitVertexOfNat; rfl

/-- Representative value of `digitVertexOfNat a ha1 hak` in `ℕ`. -/
@[grind =]
theorem val_digitVertexOfNat {k : ℕ} (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) :
    ((digitVertexOfNat a ha1 hak : DigitVertex k) : ZMod k).val = a := by
  have : NeZero k := ⟨by omega⟩
  exact ZMod.val_natCast_of_lt hak

/-- The canonical digit vertex `1 ∈ V_k` for `k ≥ 2`. -/
def oneVertex {k : ℕ} (hk : 2 ≤ k) : DigitVertex k :=
  ⟨1, one_ne_zero_zmod hk⟩

private lemma oneVertex_def {k : ℕ} (hk : 2 ≤ k) :
    oneVertex hk = ⟨1, one_ne_zero_zmod hk⟩ := by
  unfold oneVertex; rfl

@[simp, grind =]
theorem coe_oneVertex {k : ℕ} (hk : 2 ≤ k) :
    ((oneVertex hk : DigitVertex k) : ZMod k) = 1 := by
  unfold oneVertex; rfl

/-- Representative value of `oneVertex hk` in `ℕ`. -/
@[grind =]
theorem val_oneVertex {k : ℕ} (hk : 2 ≤ k) :
    ((oneVertex hk : DigitVertex k) : ZMod k).val = 1 := by
  have : NeZero k := ⟨by omega⟩
  simpa using ZMod.val_natCast_of_lt (n := k) (a := 1) hk

@[simp]
theorem digitVertexOfNat_one {k : ℕ} (hk : 2 ≤ k) :
    digitVertexOfNat 1 le_rfl hk = oneVertex hk := by
  ext
  simp

/-- The canonical top digit vertex `k - 1 ≡ -1 (mod k)` in `V_k` for `k ≥ 2`. -/
def topVertex {k : ℕ} (hk : 2 ≤ k) : DigitVertex k :=
  ⟨-1, neg_one_ne_zero_zmod hk⟩

private lemma topVertex_def {k : ℕ} (hk : 2 ≤ k) :
    topVertex hk = ⟨-1, neg_one_ne_zero_zmod hk⟩ := by
  unfold topVertex; rfl

@[simp, grind =]
theorem coe_topVertex {k : ℕ} (hk : 2 ≤ k) :
    ((topVertex hk : DigitVertex k) : ZMod k) = -1 := by
  unfold topVertex; rfl

/-- The residue of `topVertex hk` in `ZMod k` equals `(k - 1 : ℕ)`. -/
theorem coe_topVertex_eq_natCast_sub_one {k : ℕ} (hk : 2 ≤ k) :
    ((topVertex hk : DigitVertex k) : ZMod k) = ((k - 1 : ℕ) : ZMod k) :=
  (natCast_sub_one_eq_neg_one (by omega)).symm

/-- Representative value of `topVertex hk` in `ℕ`. -/
@[grind =]
theorem val_topVertex {k : ℕ} (hk : 2 ≤ k) :
    ((topVertex hk : DigitVertex k) : ZMod k).val = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [coe_topVertex_eq_natCast_sub_one hk]
  exact ZMod.val_natCast_of_lt (by omega)

@[simp]
theorem digitVertexOfNat_sub_one {k : ℕ} (hk : 2 ≤ k) :
    digitVertexOfNat (k - 1) (by omega) (by omega) = topVertex hk := by
  ext
  exact natCast_sub_one_eq_neg_one (by omega)

/-- Every vertex `v : DigitVertex k` has representative value `1 ≤ v.1.val`. -/
theorem one_le_val_digitVertex {k : ℕ} (v : DigitVertex k) : 1 ≤ v.1.val := by
  have hne : v.1.val ≠ 0 := (ZMod.val_eq_zero v.1).not.mpr v.2
  omega

/-- Every vertex `v : DigitVertex k` (with `k ≠ 0`) has representative value `v.1.val < k`. -/
theorem val_digitVertex_lt {k : ℕ} [NeZero k] (v : DigitVertex k) : v.1.val < k :=
  ZMod.val_lt v.1

@[simp]
theorem digitVertexOfNat_val {k : ℕ} [NeZero k] (v : DigitVertex k) :
    digitVertexOfNat v.1.val (one_le_val_digitVertex v) (val_digitVertex_lt v) = v := by
  ext
  exact ZMod.natCast_zmod_val v.1

/-- Canonical bijection between `DigitVertex k` and `Fin (k - 1)` sending `v` to `v.1.val - 1`. -/
def digitVertexEquivFin (k : ℕ) [NeZero k] : DigitVertex k ≃ Fin (k - 1) where
  toFun v := ⟨v.1.val - 1, by
    have h1 := one_le_val_digitVertex v
    have h2 := val_digitVertex_lt v
    omega⟩
  invFun i := digitVertexOfNat (i.1 + 1) (by omega) (by omega)
  left_inv v := by
    ext
    have h1 := one_le_val_digitVertex v
    simp only [coe_digitVertexOfNat, Nat.sub_add_cancel h1, ZMod.natCast_zmod_val]
  right_inv i := by
    ext
    simp only [val_digitVertexOfNat, Nat.add_sub_cancel]

@[simp]
theorem digitVertexEquivFin_apply {k : ℕ} [NeZero k] (v : DigitVertex k) :
    (digitVertexEquivFin k v).1 = v.1.val - 1 := by
  unfold digitVertexEquivFin; rfl

@[simp]
theorem digitVertexEquivFin_symm_apply {k : ℕ} [NeZero k] (i : Fin (k - 1)) :
    ((digitVertexEquivFin k).symm i : ZMod k) = ((i.1 + 1 : ℕ) : ZMod k) := by
  unfold digitVertexEquivFin digitVertexOfNat; rfl

/-- For `k ≠ 0`, `DigitVertex k` has `k - 1` vertices. -/
theorem card_digitVertex (k : ℕ) [NeZero k] : Fintype.card (DigitVertex k) = k - 1 := by
  rw [Fintype.card_congr (digitVertexEquivFin k), Fintype.card_fin]

/-- Finiteness of `DigitVertex k` when `2 ≤ k`. -/
theorem finite_digitVertex {k : ℕ} (hk : 2 ≤ k) : Finite (DigitVertex k) := by
  have : NeZero k := ⟨by omega⟩
  infer_instance

/-- Nonemptiness of `DigitVertex k` when `2 ≤ k`, witnessed by `oneVertex hk`. -/
theorem nonempty_digitVertex {k : ℕ} (hk : 2 ≤ k) : Nonempty (DigitVertex k) :=
  ⟨oneVertex hk⟩

end VertexCarrier

section DigraphDef

/-- The universal digit digraph `D_{k,t}` on `DigitVertex k`, with an arc `u → v` whenever
`v ≡ t * u + j (mod k)` for some digit `0 ≤ j < t`. -/
def digitDigraph (k t : ℕ) : Digraph (DigitVertex k) where
  Adj u v := ∃ j : ℕ, j < t ∧ (v.1 : ZMod k) = (t : ZMod k) * u.1 + (j : ZMod k)

lemma digitDigraph_def (k t : ℕ) :
    digitDigraph k t =
      ⟨fun u v ↦ ∃ j : ℕ, j < t ∧ (v.1 : ZMod k) = (t : ZMod k) * u.1 + (j : ZMod k)⟩ := by
  unfold digitDigraph; rfl

@[simp, grind =]
theorem digitDigraph_adj {k t : ℕ} (u v : DigitVertex k) :
    (digitDigraph k t).Adj u v ↔
      ∃ j : ℕ, j < t ∧ (v.1 : ZMod k) = (t : ZMod k) * u.1 + (j : ZMod k) := by
  unfold digitDigraph; rfl

/-- Constructor for an arc in `digitDigraph k t` from a digit witness `j < t`. -/
theorem digitDigraph_adj_of_lt {k t : ℕ} {u v : DigitVertex k} {j : ℕ} (hj : j < t)
    (hv : (v.1 : ZMod k) = (t : ZMod k) * u.1 + (j : ZMod k)) :
    (digitDigraph k t).Adj u v :=
  ⟨j, hj, hv⟩

/-- For `k ≥ 2` and `t ≥ 2`, the vertex `k - 1` (`topVertex hk`) has a self-loop in `D_{k,t}`,
witnessed by the digit `j = t - 1`. -/
theorem digitDigraph_adj_top_self {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (digitDigraph k t).Adj (topVertex hk) (topVertex hk) := by
  refine ⟨t - 1, by omega, ?_⟩
  have ht1 : ((t - 1 : ℕ) : ZMod k) + 1 = (t : ZMod k) := by
    have hsub : t - 1 + 1 = t := Nat.sub_add_cancel (by omega : 1 ≤ t)
    have hcast := congrArg (Nat.cast : ℕ → ZMod k) hsub
    push_cast at hcast
    exact hcast
  have ht_eq : ((t - 1 : ℕ) : ZMod k) = (t : ZMod k) - 1 := eq_sub_of_add_eq ht1
  rw [coe_topVertex, ht_eq]
  ring

end DigraphDef

section WalkHelpers

private def arrowWalkOfSeq {V : Type*} {D : Digraph V} (γ : ℕ → V) :
    ∀ (m : ℕ), (∀ i < m, D.Adj (γ i) (γ (i + 1))) → TauCeti.ArrowWalk D.AdjHom (γ 0) (γ m)
  | 0, _ => TauCeti.ArrowWalk.nil (γ 0)
  | m + 1, h =>
    (arrowWalkOfSeq γ m (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))).cons
      ⟨h m (Nat.lt_succ_self m)⟩

private lemma length_arrowWalkOfSeq {V : Type*} {D : Digraph V} (γ : ℕ → V) (m : ℕ)
    (h : ∀ i < m, D.Adj (γ i) (γ (i + 1))) :
    (arrowWalkOfSeq γ m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (arrowWalkOfSeq γ m _).length + 1 = m + 1
    rw [ih]

private lemma exists_arrowWalk_of_seq {V : Type*} {D : Digraph V} {u v : V} (γ : ℕ → V) (m : ℕ)
    (h0 : γ 0 = u) (hm : γ m = v) (hadj : ∀ i < m, D.Adj (γ i) (γ (i + 1))) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = m := by
  subst h0; subst hm
  exact ⟨arrowWalkOfSeq γ m hadj, length_arrowWalkOfSeq γ m hadj⟩

private lemma mem_vertices_arrowWalkOfSeq {V : Type*} {D : Digraph V} (γ : ℕ → V) (m : ℕ)
    (h : ∀ i < m, D.Adj (γ i) (γ (i + 1))) {i : ℕ} (hi : i ≤ m) :
    γ i ∈ (arrowWalkOfSeq γ m h).vertices := by
  induction m with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [arrowWalkOfSeq]
  | succ m ih =>
    change γ i ∈ ((arrowWalkOfSeq γ m _).cons _).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact .inr rfl
    · exact .inl (ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) (Nat.lt_succ_iff.mp hlt))

private def loopArrowWalk {V : Type*} {D : Digraph V} {v : V} (hloop : D.Adj v v) :
    ℕ → TauCeti.ArrowWalk D.AdjHom v v
  | 0 => TauCeti.ArrowWalk.nil v
  | r + 1 => (loopArrowWalk hloop r).cons ⟨hloop⟩

private lemma length_loopArrowWalk {V : Type*} {D : Digraph V} {v : V} (hloop : D.Adj v v)
    (r : ℕ) : (loopArrowWalk hloop r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (loopArrowWalk hloop r).length + 1 = r + 1
    rw [ih]

private lemma mem_vertices_comp_left {V : Type*} {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (q : TauCeti.ArrowWalk D.AdjHom v w) {x : V}
    (hx : x ∈ p.vertices) : x ∈ (p.comp q).vertices := by
  induction q with
  | nil => exact hx
  | cons q' e ih =>
    change x ∈ ((p.comp q').cons e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact .inl ih

private lemma one_le_clog {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) : 1 ≤ Nat.clog t k := by
  by_contra h
  have h0 : Nat.clog t k = 0 := by omega
  have hle : k ≤ t ^ Nat.clog t k := Nat.le_pow_clog ht k
  rw [h0, pow_zero] at hle
  omega

private lemma pow_lt_of_lt_clog {k t i : ℕ} (ht : 2 ≤ t) (hi : i < Nat.clog t k) :
    t ^ i < k := by
  by_contra! hle
  have hclog : Nat.clog t k ≤ i := (Nat.clog_le_iff_le_pow ht).mpr hle
  omega

private def prefixVal (t M z i : ℕ) : ℕ := z / t ^ (M - i)

private lemma prefixVal_zero {t M z : ℕ} (hz : z < t ^ M) : prefixVal t M z 0 = 0 := by
  simpa [prefixVal] using Nat.div_eq_of_lt hz

private lemma prefixVal_self (t M z : ℕ) : prefixVal t M z M = z := by
  simp [prefixVal]

private lemma prefixVal_lt_pow {t M z i : ℕ} (hz : z < t ^ M) (hi : i ≤ M) :
    prefixVal t M z i < t ^ i := by
  have hpow : t ^ (M - i) * t ^ i = t ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  exact Nat.div_lt_of_lt_mul (hpow.symm ▸ hz)

private lemma prefixVal_succ_eq {t M z i : ℕ} (hi : i < M) :
    t * prefixVal t M z i + prefixVal t M z (i + 1) % t = prefixVal t M z (i + 1) := by
  have hsub : M - i = (M - (i + 1)) + 1 := by omega
  have hdiv : prefixVal t M z i = prefixVal t M z (i + 1) / t := by
    dsimp only [prefixVal]
    rw [hsub, pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv]
  exact Nat.div_add_mod (prefixVal t M z (i + 1)) t

private lemma pow_mul_prefixVal_add_mod (t M z i : ℕ) :
    t ^ (M - i) * prefixVal t M z i + z % t ^ (M - i) = z :=
  Nat.div_add_mod z (t ^ (M - i))

end WalkHelpers

section ConnectivityAndDiameter

/-- From `topVertex hk` (`k - 1`), every vertex `y : DigitVertex k` is reachable in
`digitDigraph k t` by a directed walk of exact length `Nat.clog t k`. -/
theorem digitDigraph_exists_walk_from_top {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (y : DigitVertex k) :
    ∃ p : TauCeti.ArrowWalk (digitDigraph k t).AdjHom (topVertex hk) y,
      p.length = Nat.clog t k := by
  have : NeZero k := ⟨by omega⟩
  let M : ℕ := Nat.clog t k
  have hM1 : 1 ≤ M := one_le_clog hk ht
  have hk_le : k ≤ t ^ M := Nat.le_pow_clog ht k
  have hy1 : 1 ≤ y.1.val := one_le_val_digitVertex y
  have hyk : y.1.val < k := val_digitVertex_lt y
  let z : ℕ := t ^ M - k + y.1.val
  have hz_lt : z < t ^ M := by omega
  have hz_eq : z + k = t ^ M + y.1.val := by omega
  let s : ℕ → ZMod k := fun i ↦ (prefixVal t M z i : ZMod k) - (t : ZMod k) ^ i
  have hs0 : s 0 = (topVertex hk).1 := by
    simp [s, prefixVal_zero hz_lt, coe_topVertex]
  have hsM : s M = y.1 := by
    have hcast : (z : ZMod k) + (k : ZMod k) = (t : ZMod k) ^ M + (y.1.val : ZMod k) := by
      have := congrArg (Nat.cast : ℕ → ZMod k) hz_eq
      push_cast at this
      exact this
    rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val] at hcast
    dsimp only [s]
    rw [prefixVal_self, hcast, add_sub_cancel_left]
  have hs_ne : ∀ i < M, s i ≠ 0 := by
    intro i hi hzero
    have hlt_pow : prefixVal t M z i < t ^ i := prefixVal_lt_pow hz_lt (by omega)
    have hpow_lt : t ^ i < k := pow_lt_of_lt_clog ht hi
    have heq : (prefixVal t M z i : ZMod k) = ((t ^ i : ℕ) : ZMod k) := by
      rw [Nat.cast_pow]
      exact sub_eq_zero.mp hzero
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_trans hlt_pow hpow_lt), ZMod.val_natCast_of_lt hpow_lt] at hval
    omega
  let γ : ℕ → DigitVertex k := fun i ↦ if hi : i < M then ⟨s i, hs_ne i hi⟩ else y
  have hγ_coe : ∀ i ≤ M, (γ i).1 = s i := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp [γ, hsM]
    · simp [γ, hlt]
  have hγ0 : γ 0 = topVertex hk := by
    ext
    rw [hγ_coe 0 (by omega), hs0]
  have hγM : γ M = y := by simp [γ]
  have hadj : ∀ i < M, (digitDigraph k t).Adj (γ i) (γ (i + 1)) := by
    intro i hi
    refine ⟨prefixVal t M z (i + 1) % t, Nat.mod_lt _ (by omega), ?_⟩
    rw [hγ_coe (i + 1) (by omega), hγ_coe i (by omega)]
    have hstep : ((t * prefixVal t M z i + prefixVal t M z (i + 1) % t : ℕ) : ZMod k) =
        (prefixVal t M z (i + 1) : ZMod k) :=
      congrArg (Nat.cast : ℕ → ZMod k) (prefixVal_succ_eq hi)
    dsimp only [s]
    rw [← hstep]
    push_cast
    ring
  exact exists_arrowWalk_of_seq γ M hγ0 hγM hadj

/-- Every vertex `x : DigitVertex k` reaches `topVertex hk` (`k - 1`) in `digitDigraph k t` by a
directed walk of exact length `Nat.clog t k`. -/
theorem digitDigraph_exists_walk_to_top {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (x : DigitVertex k) :
    ∃ p : TauCeti.ArrowWalk (digitDigraph k t).AdjHom x (topVertex hk),
      p.length = Nat.clog t k := by
  have : NeZero k := ⟨by omega⟩
  let M : ℕ := Nat.clog t k
  have hk_le : k ≤ t ^ M := Nat.le_pow_clog ht k
  let w : ZMod k := (-1 : ZMod k) - (t : ZMod k) ^ M * x.1
  let z : ℕ := w.val
  have hz_lt_k : z < k := ZMod.val_lt w
  have hz_lt : z < t ^ M := lt_of_lt_of_le hz_lt_k hk_le
  let r : ℕ → ZMod k := fun i ↦ (t : ZMod k) ^ i * x.1 + (prefixVal t M z i : ZMod k)
  have hr0 : r 0 = x.1 := by
    simp [r, prefixVal_zero hz_lt]
  have hrM : r M = (topVertex hk).1 := by
    dsimp only [r]
    rw [prefixVal_self]
    have hzw : (z : ZMod k) = w := ZMod.natCast_zmod_val w
    rw [hzw]
    dsimp only [w]
    rw [coe_topVertex]
    ring
  have hr_ne : ∀ i < M, r i ≠ 0 := by
    intro i hi hzero
    rcases eq_or_ne i 0 with rfl | hi_pos
    · exact x.2 (hr0 ▸ hzero)
    · have hq_lt : M - i < M := by omega
      have hpow_lt : t ^ (M - i) < k := pow_lt_of_lt_clog ht hq_lt
      have hpow_pos : 0 < t ^ (M - i) := pow_pos (by omega) (M - i)
      let rem : ℕ := z % t ^ (M - i)
      have hrem_lt_pow : rem < t ^ (M - i) := Nat.mod_lt z hpow_pos
      have hrem_lt_k : rem < k := lt_trans hrem_lt_pow hpow_lt
      have hdecomp :
          ((t ^ (M - i) * prefixVal t M z i + rem : ℕ) : ZMod k) = (z : ZMod k) := by
        simpa [rem] using congrArg (Nat.cast : ℕ → ZMod k) (pow_mul_prefixVal_add_mod t M z i)
      have hpow_split : (t : ZMod k) ^ M = (t : ZMod k) ^ (M - i) * (t : ZMod k) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hrM_eq : r M = (t : ZMod k) ^ (M - i) * r i + (rem : ZMod k) := by
        dsimp only [r]
        rw [prefixVal_self, ← hdecomp, hpow_split]
        push_cast
        ring
      rw [hzero, mul_zero, zero_add, hrM, coe_topVertex_eq_natCast_sub_one hk] at hrM_eq
      have hval := congrArg ZMod.val hrM_eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hrem_lt_k] at hval
      omega
  let γ : ℕ → DigitVertex k := fun i ↦ if hi : i < M then ⟨r i, hr_ne i hi⟩ else topVertex hk
  have hγ_coe : ∀ i ≤ M, (γ i).1 = r i := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp [γ, hrM]
    · simp [γ, hlt]
  have hγ0 : γ 0 = x := by
    ext
    rw [hγ_coe 0 (by omega), hr0]
  have hγM : γ M = topVertex hk := by simp [γ]
  have hadj : ∀ i < M, (digitDigraph k t).Adj (γ i) (γ (i + 1)) := by
    intro i hi
    refine ⟨prefixVal t M z (i + 1) % t, Nat.mod_lt _ (by omega), ?_⟩
    rw [hγ_coe (i + 1) (by omega), hγ_coe i (by omega)]
    have hstep : ((t * prefixVal t M z i + prefixVal t M z (i + 1) % t : ℕ) : ZMod k) =
        (prefixVal t M z (i + 1) : ZMod k) :=
      congrArg (Nat.cast : ℕ → ZMod k) (prefixVal_succ_eq hi)
    dsimp only [r]
    rw [← hstep]
    push_cast
    ring
  exact exists_arrowWalk_of_seq γ M hγ0 hγM hadj

/-- For every `k ≥ 2` and `t ≥ 2`, the universal digit digraph `D_{k,t}` is strongly connected. -/
theorem digitDigraph_stronglyConnected {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (digitDigraph k t).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  obtain ⟨p₁, _⟩ := digitDigraph_exists_walk_to_top hk ht u
  obtain ⟨p₂, _⟩ := digitDigraph_exists_walk_from_top hk ht v
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁.comp p₂⟩

/-- For `k ≥ 2` and `t ≥ 2`, the directed distance from `topVertex hk` (`k - 1`) to any vertex `y`
in `digitDigraph k t` is at most `Nat.clog t k`. -/
theorem digitDigraph_dist_from_top_le {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (y : DigitVertex k) :
    (digitDigraph k t).dist (topVertex hk) y ≤ Nat.clog t k := by
  obtain ⟨p, hp⟩ := digitDigraph_exists_walk_from_top hk ht y
  exact hp ▸ (digitDigraph_stronglyConnected hk ht).dist_le_length p

/-- For `k ≥ 2` and `t ≥ 2`, the directed distance from any vertex `x` to `topVertex hk` (`k - 1`)
in `digitDigraph k t` is at most `Nat.clog t k`. -/
theorem digitDigraph_dist_to_top_le {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (x : DigitVertex k) :
    (digitDigraph k t).dist x (topVertex hk) ≤ Nat.clog t k := by
  obtain ⟨p, hp⟩ := digitDigraph_exists_walk_to_top hk ht x
  exact hp ▸ (digitDigraph_stronglyConnected hk ht).dist_le_length p

/-- Consequence matching the `2M - 1` reverse-walk bound: for `k ≥ 2` and `t ≥ 2`, every vertex `x`
satisfies `(digitDigraph k t).dist x (topVertex hk) ≤ 2 * Nat.clog t k - 1`. -/
theorem digitDigraph_dist_to_top_le_two_mul_clog_sub_one {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (x : DigitVertex k) :
    (digitDigraph k t).dist x (topVertex hk) ≤ 2 * Nat.clog t k - 1 := by
  have h1 : 1 ≤ Nat.clog t k := one_le_clog hk ht
  have hle := digitDigraph_dist_to_top_le hk ht x
  omega

/-- Every ordered pair `(u, v)` in `digitDigraph k t` (`k ≥ 2`, `t ≥ 2`) is joined by a directed
walk passing through `topVertex hk` of length `2 * Nat.clog t k ≤ 3 * Nat.clog t k - 1`. -/
theorem digitDigraph_exists_walk_through_top {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (u v : DigitVertex k) :
    ∃ p : TauCeti.ArrowWalk (digitDigraph k t).AdjHom u v,
      topVertex hk ∈ p.vertices ∧ p.length ≤ 3 * Nat.clog t k - 1 := by
  obtain ⟨p₁, hp₁⟩ := digitDigraph_exists_walk_to_top hk ht u
  obtain ⟨p₂, hp₂⟩ := digitDigraph_exists_walk_from_top hk ht v
  have h1 : 1 ≤ Nat.clog t k := one_le_clog hk ht
  refine ⟨p₁.comp p₂, ?_, ?_⟩
  · exact mem_vertices_comp_left p₁ p₂
      (@Quiver.Path.end_mem_vertices (DigitVertex k) ⟨(digitDigraph k t).AdjHom⟩
        u (topVertex hk) p₁)
  · have hcomp : (p₁.comp p₂).length = p₁.length + p₂.length :=
      @Quiver.Path.length_comp (DigitVertex k) ⟨(digitDigraph k t).AdjHom⟩
        u (topVertex hk) p₁ v p₂
    rw [hcomp, hp₁, hp₂]
    omega

/-- For `k ≥ 2` and `t ≥ 2`, every pair of vertices `(u, v)` in `digitDigraph k t` has directed
distance at most `2 * Nat.clog t k`. -/
theorem digitDigraph_dist_le_two_mul_clog {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (u v : DigitVertex k) :
    (digitDigraph k t).dist u v ≤ 2 * Nat.clog t k := by
  have hsc := digitDigraph_stronglyConnected hk ht
  have htri := hsc.dist_triangle u (topVertex hk) v
  have h1 := digitDigraph_dist_to_top_le hk ht u
  have h2 := digitDigraph_dist_from_top_le hk ht v
  omega

/-- For `k ≥ 2` and `t ≥ 2`, every pair of vertices `(u, v)` in `digitDigraph k t` has directed
distance at most `3 * Nat.clog t k - 1`. -/
theorem digitDigraph_dist_le {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (u v : DigitVertex k) :
    (digitDigraph k t).dist u v ≤ 3 * Nat.clog t k - 1 := by
  have h1 : 1 ≤ Nat.clog t k := one_le_clog hk ht
  have h2 := digitDigraph_dist_le_two_mul_clog hk ht u v
  omega

/-- Every ordered pair `(u, v)` in `digitDigraph k t` (`k ≥ 2`, `t ≥ 2`) is joined by a simple
directed path (`TauCeti.ArrowWalk.IsPath`) of length at most `3 * Nat.clog t k - 1`. -/
theorem digitDigraph_exists_isPath_length_le {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (u v : DigitVertex k) :
    ∃ p : TauCeti.ArrowWalk (digitDigraph k t).AdjHom u v,
      p.IsPath ∧ p.length ≤ 3 * Nat.clog t k - 1 :=
  ((digitDigraph_stronglyConnected hk ht).dist_le_iff_exists_isPath).mp
    (digitDigraph_dist_le hk ht u v)

/-- Sharper `2M` diameter bound: for `k ≥ 2` and `t ≥ 2`, the directed diameter of
`digitDigraph k t` is at most `2 * Nat.clog t k`. -/
theorem digitDigraph_diam_le_two_mul_clog {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (digitDigraph k t).diam ≤ 2 * Nat.clog t k := by
  have : Finite (DigitVertex k) := finite_digitVertex hk
  exact ((digitDigraph_stronglyConnected hk ht).diam_le_iff).mpr
    (digitDigraph_dist_le_two_mul_clog hk ht)

/-- For every `k ≥ 2` and `t ≥ 2`, the directed diameter of `digitDigraph k t` satisfies
`(digitDigraph k t).diam ≤ 3 * Nat.clog t k - 1`. -/
theorem digitDigraph_diam_le {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (digitDigraph k t).diam ≤ 3 * Nat.clog t k - 1 := by
  have h1 : 1 ≤ Nat.clog t k := one_le_clog hk ht
  have h2 := digitDigraph_diam_le_two_mul_clog hk ht
  omega

end ConnectivityAndDiameter

section SynchronizedWalks

/-- For `k ≥ 2`, `t ≥ 2`, any prescribed length `E ≥ 2 * Nat.clog t k`, and any target vertex
`z : DigitVertex k`, padding at the self-loop on `topVertex hk` (`k - 1`) produces a directed walk
in `digitDigraph k t` from `oneVertex hk` (`1`) to `z` of exact length `E` visiting `topVertex hk`.
-/
theorem exists_walk_from_one_of_le {k t E : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hE : 2 * Nat.clog t k ≤ E) (z : DigitVertex k) :
    ∃ p : TauCeti.ArrowWalk (digitDigraph k t).AdjHom (oneVertex hk) z,
      topVertex hk ∈ p.vertices ∧ p.length = E := by
  obtain ⟨p₁, hp₁⟩ := digitDigraph_exists_walk_to_top hk ht (oneVertex hk)
  obtain ⟨p₂, hp₂⟩ := digitDigraph_exists_walk_from_top hk ht z
  let pad := loopArrowWalk (digitDigraph_adj_top_self hk ht) (E - 2 * Nat.clog t k)
  refine ⟨(p₁.comp pad).comp p₂, ?_, ?_⟩
  · refine mem_vertices_comp_left (p₁.comp pad) p₂ ?_
    exact mem_vertices_comp_left p₁ pad
      (@Quiver.Path.end_mem_vertices (DigitVertex k) ⟨(digitDigraph k t).AdjHom⟩
        (oneVertex hk) (topVertex hk) p₁)
  · have hc1 : ((p₁.comp pad).comp p₂).length = (p₁.comp pad).length + p₂.length :=
      @Quiver.Path.length_comp (DigitVertex k) ⟨(digitDigraph k t).AdjHom⟩
        (oneVertex hk) (topVertex hk) (p₁.comp pad) z p₂
    have hc2 : (p₁.comp pad).length = p₁.length + pad.length :=
      @Quiver.Path.length_comp (DigitVertex k) ⟨(digitDigraph k t).AdjHom⟩
        (oneVertex hk) (topVertex hk) p₁ (topVertex hk) pad
    rw [hc1, hc2, hp₁, hp₂, length_loopArrowWalk]
    omega

/-- Uniform-length walk synchronization from `1` through `k - 1`: for `k ≥ 2` and `t ≥ 2`, there
exists a common walk length `E` such that every vertex `z : DigitVertex k` is reached from
`oneVertex hk` (`1`) by a directed walk of exact length `E` in `digitDigraph k t` visiting
`topVertex hk` (`k - 1`). -/
theorem exists_common_length_walk_from_one {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    ∃ E : ℕ, ∀ z : DigitVertex k,
      ∃ p : TauCeti.ArrowWalk (digitDigraph k t).AdjHom (oneVertex hk) z,
        topVertex hk ∈ p.vertices ∧ p.length = E :=
  ⟨2 * Nat.clog t k, exists_walk_from_one_of_le hk ht le_rfl⟩

private lemma exists_seq_of_arrowWalk {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ γ : ℕ → V, γ 0 = u ∧ γ p.length = v ∧
      (∀ w ∈ p.vertices, ∃ s ≤ p.length, γ s = w) ∧
      ∀ s < p.length, D.Adj (γ s) (γ (s + 1)) := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    refine ⟨fun _ ↦ u, rfl, rfl, ?_, fun _ hs ↦ (Nat.not_lt_zero _ hs).elim⟩
    intro w hw
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hw
    exact ⟨0, le_rfl, hw.symm⟩
  | @cons x y q e ih =>
    obtain ⟨γ, hγ0, hγlen, hmem, hadj⟩ := ih
    let m := TauCeti.ArrowWalk.length q
    let γ' : ℕ → V := fun s ↦ if s ≤ m then γ s else y
    have hlen_succ : TauCeti.ArrowWalk.length (q.cons e) = m + 1 := rfl
    rw [hlen_succ]
    refine ⟨γ', by simp [γ', hγ0], by simp [γ'], ?_, ?_⟩
    · intro w hw
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with hwq | rfl
      · obtain ⟨s, hs, rfl⟩ := hmem w hwq
        exact ⟨s, Nat.le_succ_of_le hs, by simp [γ', m, hs]⟩
      · exact ⟨m + 1, le_rfl, by simp [γ', m]⟩
    · intro s hs
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
      · simp only [γ', le_refl, ↓reduceIte, Nat.add_one_le_iff, lt_irrefl]
        rw [hγlen]
        exact e.down
      · have hs_le : s ≤ m := Nat.le_of_lt hlt
        have hs1_le : s + 1 ≤ m := hlt
        simp only [γ', hs_le, hs1_le, ↓reduceIte]
        exact hadj s hlt

/-- Step-sequence form of uniform-length walk synchronization from `1` through `k - 1`: for
`k ≥ 2` and `t ≥ 2`, there exists a common step count `E` such that every `z : DigitVertex k`
admits a vertex sequence `γ : ℕ → DigitVertex k` with `γ 0 = oneVertex hk`, `γ E = z`,
`γ s = topVertex hk` for some `s ≤ E`, and `(digitDigraph k t).Adj (γ s) (γ (s + 1))` for all
`s < E`. -/
theorem exists_common_length_seq_from_one {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    ∃ E : ℕ, ∀ z : DigitVertex k,
      ∃ γ : ℕ → DigitVertex k,
        γ 0 = oneVertex hk ∧ γ E = z ∧ (∃ s ≤ E, γ s = topVertex hk) ∧
          ∀ s < E, (digitDigraph k t).Adj (γ s) (γ (s + 1)) := by
  obtain ⟨E, hE⟩ := exists_common_length_walk_from_one hk ht
  refine ⟨E, fun z ↦ ?_⟩
  obtain ⟨p, htop, hlen⟩ := hE z
  obtain ⟨γ, hγ0, hγlen, hmem, hadj⟩ := exists_seq_of_arrowWalk p
  rw [hlen] at hγlen hmem hadj
  exact ⟨γ, hγ0, hγlen, hmem (topVertex hk) htop, hadj⟩

end SynchronizedWalks

section Benchmarks

/-- Non-vacuity benchmark on the intended domain `(k, t) = (3, 2)`: the universal digit digraph
`D_{3,2}` on `V_3 = {1, 2}` has exact directed diameter `1`. -/
theorem digitDigraph_three_two_diam : (digitDigraph 3 2).diam = 1 := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  have ht : (2 : ℕ) ≤ 2 := by decide
  have hsc := digitDigraph_stronglyConnected hk ht
  refine le_antisymm ?_ ?_
  · rw [hsc.diam_le_iff]
    intro u v
    rcases eq_or_ne u v with rfl | hne
    · simp
    · apply hsc.dist_le_of_adj
      have hu : u.1 = 1 ∨ u.1 = 2 := by
        have h1 := one_le_val_digitVertex u
        have h2 := val_digitVertex_lt u
        have hval : u.1.val = 1 ∨ u.1.val = 2 := by omega
        rcases hval with hval | hval
        · exact .inl (by rw [← ZMod.natCast_zmod_val u.1, hval]; decide)
        · exact .inr (by rw [← ZMod.natCast_zmod_val u.1, hval]; decide)
      have hv : v.1 = 1 ∨ v.1 = 2 := by
        have h1 := one_le_val_digitVertex v
        have h2 := val_digitVertex_lt v
        have hval : v.1.val = 1 ∨ v.1.val = 2 := by omega
        rcases hval with hval | hval
        · exact .inl (by rw [← ZMod.natCast_zmod_val v.1, hval]; decide)
        · exact .inr (by rw [← ZMod.natCast_zmod_val v.1, hval]; decide)
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact (hne (Subtype.ext (hu1.trans hv1.symm))).elim
      · exact ⟨0, by decide, by rw [hu1, hv2]; decide⟩
      · exact ⟨0, by decide, by rw [hu2, hv1]; decide⟩
      · exact (hne (Subtype.ext (hu2.trans hv2.symm))).elim
  · have hne : oneVertex hk ≠ topVertex hk := by
      intro h
      have hval := congrArg (fun v : DigitVertex 3 ↦ v.1.val) h
      rw [val_oneVertex, val_topVertex] at hval
      omega
    have hpos : 1 ≤ (digitDigraph 3 2).dist (oneVertex hk) (topVertex hk) :=
      hsc.dist_pos_of_ne hne
    exact hpos.trans (hsc.dist_le_diam (oneVertex hk) (topVertex hk))

/-- Hypothesis-sharpness witness for `t ≥ 2`: at `t = 1` and `k = 3`, `digitDigraph 3 1` is the
diagonal digraph on `{1, 2}` and is not strongly connected. -/
theorem not_stronglyConnected_digitDigraph_three_one :
    ¬ (digitDigraph 3 1).IsStronglyConnected := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  intro hsc
  have hreach := hsc (oneVertex hk) (topVertex hk)
  have heq : ∀ {u v : DigitVertex 3},
      ReflTransGen (digitDigraph 3 1).Adj u v → u = v := by
    intro u v h
    induction h with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨j, hj, hy⟩ := hxy
      have hj0 : j = 0 := by omega
      subst hj0
      refine ih.trans (Subtype.ext ?_)
      symm
      simpa using hy
  have h12 := heq hreach
  have hval := congrArg (fun v : DigitVertex 3 ↦ v.1.val) h12
  rw [val_oneVertex, val_topVertex] at hval
  omega

end Benchmarks

end Papers.arxiv_2608_12526
