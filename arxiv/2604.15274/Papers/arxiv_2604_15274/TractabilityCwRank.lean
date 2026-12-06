module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Papers.arxiv_2604_15274.ComplexityDefs
public import Papers.arxiv_2604_15274.TractabilityMndTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `GF(4)` Cut-Rank, Centroid Splits, and Polynomial-Time Gaussian Elimination (`arXiv:2604.15274`)

This module develops the linear-algebraic foundation for our axiom-free proof of **Theorem 14**
(`thm_logic_fpt_cw_k`: `MixedColoring ∈ FPT(mcw + χ)`) and **Corollary 16** (`cor_tw_fpt`:
`MixedColoring ∈ FPT(tw + χ)`), strictly under standard Lean axioms (zero megatheorems):

1. The four-element field `GF4` (`𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)`) with its Frobenius conjugation
   `GF4.conj : GF4 ≃+* GF4`, constant-length binary encoding `encGF4`, and polynomial-time field
   operations.
2. The Hermitian adjacency matrix `mixedGF4Matrix G : Matrix V V GF4` of an acyclic mixed graph
   (`0` = non-adjacent, `1` = undirected edge, `ω` = forward arc, `ω²` = backward arc), with
   cut-rank symmetry `cutRank Xᶜ = cutRank X`, column-union subadditivity, the `4^R` external
   neighborhood bound, and the centroid balanced-cut theorem from `G.HasMixedCliqueWidth w`.
3. Executable Gaussian elimination `gf4Rank` and `gf4RowBasis` over `List (List GF4)` with exact
   `finrank` correctness and `ComputableInPolyTime` certificates.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. The Finite Field `GF4` (`𝔽₄`) and Polynomial-Time Field Operations -/

/-- The four-element finite field `𝔽₄ = {0, 1, ω, ω²}` (`ω² + ω + 1 = 0`, characteristic `2`). -/
inductive GF4 : Type
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq, Repr

namespace GF4

/-- Addition in `𝔽₄` (bitwise XOR in characteristic `2`). -/
@[expose] def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | omega, omega => zero
  | omega2, omega2 => zero
  | one, omega => omega2
  | omega, one => omega2
  | one, omega2 => omega
  | omega2, one => omega
  | omega, omega2 => one
  | omega2, omega => one

/-- Multiplication in `𝔽₄` with `ω² + ω + 1 = 0`. -/
@[expose] def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omega2
  | omega, omega2 => one
  | omega2, omega => one
  | omega2, omega2 => omega

/-- Multiplicative inverse in `𝔽₄` (with `0⁻¹ = 0`). -/
@[expose] def inv : GF4 → GF4
  | zero => zero
  | one => one
  | omega => omega2
  | omega2 => omega

/-- Frobenius conjugation `x ↦ x²` on `𝔽₄` swapping `ω` and `ω²`. -/
@[expose] def conjFun : GF4 → GF4
  | zero => zero
  | one => one
  | omega => omega2
  | omega2 => omega

instance instZero : Zero GF4 := ⟨zero⟩
instance instOne : One GF4 := ⟨one⟩
instance instAdd : Add GF4 := ⟨add⟩
instance instNeg : Neg GF4 := ⟨id⟩
instance instSub : Sub GF4 := ⟨add⟩
instance instMul : Mul GF4 := ⟨mul⟩
instance instInv : Inv GF4 := ⟨inv⟩

instance instFintype : Fintype GF4 where
  elems := {zero, one, omega, omega2}
  complete x := by cases x <;> simp

theorem card_eq_four : Fintype.card GF4 = 4 := rfl

instance instField : Field GF4 where
  add := add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := zero
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  neg := id
  sub := add
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  zsmul := zsmulRec
  mul := mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  inv := inv
  mul_inv_cancel a ha := by cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- Frobenius conjugation `GF4 ≃+* GF4` as a ring automorphism. -/
@[expose] def conj : GF4 ≃+* GF4 where
  toFun := conjFun
  invFun := conjFun
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_mul' x y := by cases x <;> cases y <;> rfl
  map_add' x y := by cases x <;> cases y <;> rfl

/-- Encoding of `GF4` as a fixed 2-bit list via `Bool × Bool`. -/
@[expose] def toPair : GF4 → Bool × Bool
  | zero => (false, false)
  | one => (false, true)
  | omega => (true, false)
  | omega2 => (true, true)

/-- Decoding of `Bool × Bool` back to `GF4`. -/
@[expose] def ofPair : Bool × Bool → GF4
  | (false, false) => zero
  | (false, true) => one
  | (true, false) => omega
  | (true, true) => omega2

theorem ofPair_toPair (x : GF4) : ofPair (toPair x) = x := by cases x <;> rfl

theorem toPair_ofPair (p : Bool × Bool) : toPair (ofPair p) = p := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

end GF4

/-- Canonical binary encoding of `GF4` via `encPair encBool encBool`. -/
@[expose] def encGF4 : GF4 ↪ List Bool where
  toFun x := encPair encBool encBool (GF4.toPair x)
  inj' x y h := by
    have hp := (encPair encBool encBool).injective h
    simpa [GF4.ofPair_toPair] using congrArg GF4.ofPair hp

theorem length_encGF4 (x : GF4) : (encGF4 x).length = 4 := by
  cases x <;> decide

private theorem computableInPolyTime_gf4_toPair :
    ComputableInPolyTime GF4.toPair encGF4 (encPair encBool encBool) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_gf4_ofPair :
    ComputableInPolyTime GF4.ofPair (encPair encBool encBool) encGF4 :=
  ComputableInPolyTime.of_eq fun p ↦ by
    change encPair encBool encBool (GF4.toPair (GF4.ofPair p)) = _
    rw [GF4.toPair_ofPair]

theorem computableInPolyTime_gf4_add :
    ComputableInPolyTime (fun p : GF4 × GF4 ↦ p.1 + p.2) (encPair encGF4 encGF4) encGF4 := by
  let encIn := encPair encGF4 encGF4
  have h1 : ComputableInPolyTime (fun p : GF4 × GF4 ↦ GF4.toPair p.1)
      encIn (encPair encBool encBool) :=
    computableInPolyTime_gf4_toPair.comp (ComputableInPolyTime.fst encGF4 encGF4)
  have h2 : ComputableInPolyTime (fun p : GF4 × GF4 ↦ GF4.toPair p.2)
      encIn (encPair encBool encBool) :=
    computableInPolyTime_gf4_toPair.comp (ComputableInPolyTime.snd encGF4 encGF4)
  have h1a : ComputableInPolyTime (fun p : GF4 × GF4 ↦ (GF4.toPair p.1).1) encIn encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp h1
  have h1b : ComputableInPolyTime (fun p : GF4 × GF4 ↦ (GF4.toPair p.1).2) encIn encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp h1
  have h2a : ComputableInPolyTime (fun p : GF4 × GF4 ↦ (GF4.toPair p.2).1) encIn encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp h2
  have h2b : ComputableInPolyTime (fun p : GF4 × GF4 ↦ (GF4.toPair p.2).2) encIn encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp h2
  have hxa : ComputableInPolyTime
      (fun p : GF4 × GF4 ↦ xor (GF4.toPair p.1).1 (GF4.toPair p.2).1) encIn encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq h1a h2a)).of_enc_eq fun p ↦
      congrArg encBool (by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
  have hxb : ComputableInPolyTime
      (fun p : GF4 × GF4 ↦ xor (GF4.toPair p.1).2 (GF4.toPair p.2).2) encIn encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq h1b h2b)).of_enc_eq fun p ↦
      congrArg encBool (by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
  exact (computableInPolyTime_gf4_ofPair.comp (hxa.prod hxb)).of_enc_eq fun p ↦
    congrArg encGF4 (by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)

theorem computableInPolyTime_gf4_mul :
    ComputableInPolyTime (fun p : GF4 × GF4 ↦ p.1 * p.2) (encPair encGF4 encGF4) encGF4 := by
  let encIn := encPair encGF4 encGF4
  have h1 : ComputableInPolyTime (fun p : GF4 × GF4 ↦ GF4.toPair p.1)
      encIn (encPair encBool encBool) :=
    computableInPolyTime_gf4_toPair.comp (ComputableInPolyTime.fst encGF4 encGF4)
  have h2 : ComputableInPolyTime (fun p : GF4 × GF4 ↦ GF4.toPair p.2)
      encIn (encPair encBool encBool) :=
    computableInPolyTime_gf4_toPair.comp (ComputableInPolyTime.snd encGF4 encGF4)
  have h1a := (ComputableInPolyTime.fst encBool encBool).comp h1
  have h1b := (ComputableInPolyTime.snd encBool encBool).comp h1
  have h2a := (ComputableInPolyTime.fst encBool encBool).comp h2
  have h2b := (ComputableInPolyTime.snd encBool encBool).comp h2
  have hxor {f g : GF4 × GF4 → Bool}
      (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
      ComputableInPolyTime (fun p ↦ xor (f p) (g p)) encIn encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hf hg)).of_enc_eq fun p ↦
      congrArg encBool (by dsimp only [Function.comp_def]; cases f p <;> cases g p <;> rfl)
  have hr1 := hxor (hxor (ComputableInPolyTime.bool_and' h1a h2b)
    (ComputableInPolyTime.bool_and' h1b h2a)) (ComputableInPolyTime.bool_and' h1a h2a)
  have hr2 := hxor (ComputableInPolyTime.bool_and' h1b h2b)
    (ComputableInPolyTime.bool_and' h1a h2a)
  exact (computableInPolyTime_gf4_ofPair.comp (hr1.prod hr2)).of_enc_eq fun p ↦
    congrArg encGF4 (by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)

theorem computableInPolyTime_gf4_inv :
    ComputableInPolyTime (fun x : GF4 ↦ x⁻¹) encGF4 encGF4 := by
  have h1 := computableInPolyTime_gf4_toPair
  have ha := (ComputableInPolyTime.fst encBool encBool).comp h1
  have hb := (ComputableInPolyTime.snd encBool encBool).comp h1
  have hxb : ComputableInPolyTime
      (fun x : GF4 ↦ xor (GF4.toPair x).1 (GF4.toPair x).2) encGF4 encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq ha hb)).of_enc_eq fun x ↦
      congrArg encBool (by cases x <;> rfl)
  exact (computableInPolyTime_gf4_ofPair.comp (ha.prod hxb)).of_enc_eq fun x ↦
    congrArg encGF4 (by cases x <;> rfl)

/-! ### 2. Hermitian Mixed-Graph Matrix over `GF4` and Cut-Rank Theory -/

/-- Hermitian `GF4` adjacency entry of a mixed graph `G`:
`1` on undirected edges, `ω` on forward arcs, `ω²` on backward arcs, and `0` otherwise. -/
noncomputable def mixedGF4Matrix {V : Type*} (G : MixedGraph V) : Matrix V V GF4 :=
  fun u v ↦ by
    classical
    exact if G.Edge u v then GF4.one
      else if G.Arc u v then GF4.omega
      else if G.Arc v u then GF4.omega2
      else GF4.zero

theorem mixedGF4Matrix_apply_edge {V : Type*} {G : MixedGraph V} {u v : V} (h : G.Edge u v) :
    mixedGF4Matrix G u v = GF4.one := by
  classical unfold mixedGF4Matrix; simp [h]

theorem mixedGF4Matrix_apply_arc {V : Type*} {G : MixedGraph V} {u v : V}
    (he : ¬ G.Edge u v) (ha : G.Arc u v) :
    mixedGF4Matrix G u v = GF4.omega := by
  classical unfold mixedGF4Matrix; simp [he, ha]

theorem mixedGF4Matrix_apply_arc_rev {V : Type*} {G : MixedGraph V} {u v : V}
    (he : ¬ G.Edge u v) (ha : ¬ G.Arc u v) (hb : G.Arc v u) :
    mixedGF4Matrix G u v = GF4.omega2 := by
  classical unfold mixedGF4Matrix; simp [he, ha, hb]

theorem mixedGF4Matrix_apply_none {V : Type*} {G : MixedGraph V} {u v : V}
    (he : ¬ G.Edge u v) (ha : ¬ G.Arc u v) (hb : ¬ G.Arc v u) :
    mixedGF4Matrix G u v = GF4.zero := by
  classical unfold mixedGF4Matrix; simp [he, ha, hb]

theorem mixedGF4Matrix_hermitian {V : Type*} {G : MixedGraph V} (hacyc : G.IsAcyclic) (u v : V) :
    mixedGF4Matrix G v u = GF4.conj (mixedGF4Matrix G u v) := by
  classical
  unfold mixedGF4Matrix
  by_cases he : G.Edge u v
  · have he' : G.Edge v u := he.symm
    simp only [he, he', ↓reduceIte]; rfl
  · have he' : ¬ G.Edge v u := fun h ↦ he h.symm
    by_cases ha : G.Arc u v
    · have har : ¬ G.Arc v u := fun hba ↦
        (MixedGraph.isAcyclic_iff_irrefl_transGen.mp hacyc) u
          (Relation.TransGen.head ha (Relation.TransGen.single hba))
      simp only [he, he', ha, har, ↓reduceIte]; rfl
    · by_cases har : G.Arc v u
      · simp only [he, he', ha, har, ↓reduceIte]; rfl
      · simp only [he, he', ha, har, ↓reduceIte]; rfl

theorem mixedGF4Matrix_eq_iff_inc {V : Type*} {G : MixedGraph V} (hacyc : G.IsAcyclic)
    {u₁ u₂ v : V} :
    mixedGF4Matrix G u₁ v = mixedGF4Matrix G u₂ v ↔
      (G.Edge u₁ v ↔ G.Edge u₂ v) ∧ (G.Arc u₁ v ↔ G.Arc u₂ v) ∧ (G.Arc v u₁ ↔ G.Arc v u₂) := by
  classical
  have hna : ∀ a b : V, G.Arc a b → ¬ G.Arc b a := fun a b hab hba ↦
    (MixedGraph.isAcyclic_iff_irrefl_transGen.mp hacyc) a
      (Relation.TransGen.head hab (Relation.TransGen.single hba))
  have hde : ∀ a b : V, G.Edge a b → ¬ G.Arc a b ∧ ¬ G.Arc b a := fun a b he ↦
    ⟨G.disjoint_edge_arc he, G.disjoint_edge_arc he.symm⟩
  unfold mixedGF4Matrix
  by_cases he1 : G.Edge u₁ v <;> by_cases he2 : G.Edge u₂ v
  · have ⟨h1a, h1b⟩ := hde u₁ v he1
    have ⟨h2a, h2b⟩ := hde u₂ v he2
    simp [he1, he2, h1a, h1b, h2a, h2b]
  · by_cases ha2 : G.Arc u₂ v <;> by_cases hb2 : G.Arc v u₂ <;>
      simp [he1, he2, ha2, hb2]
  · by_cases ha1 : G.Arc u₁ v <;> by_cases hb1 : G.Arc v u₁ <;>
      simp [he1, he2, ha1, hb1]
  · by_cases ha1 : G.Arc u₁ v <;> by_cases ha2 : G.Arc u₂ v
    · have hb1 := hna _ _ ha1; have hb2 := hna _ _ ha2
      simp [he1, he2, ha1, ha2, hb1, hb2]
    · have hb1 := hna _ _ ha1
      by_cases hb2 : G.Arc v u₂ <;> simp [he1, he2, ha1, ha2, hb1, hb2]
    · have hb2 := hna _ _ ha2
      by_cases hb1 : G.Arc v u₁ <;> simp [he1, he2, ha1, ha2, hb1, hb2]
    · by_cases hb1 : G.Arc v u₁ <;> by_cases hb2 : G.Arc v u₂ <;>
        simp [he1, he2, ha1, ha2, hb1, hb2]

/-- Applying the field automorphism `GF4.conj` entrywise preserves matrix `blockRank`. -/
theorem blockRank_map_conj {m n : Type*} [Finite n]
    (M : Matrix m n GF4) (S : Set m) (T : Set n) :
    (M.map GF4.conj).blockRank S T = M.blockRank S T := by
  classical
  have _ : Fintype T := Fintype.ofFinite T
  let _ : RingHomInvPair GF4.conj.toRingHom GF4.conj.toRingHom :=
    ⟨RingHom.ext fun x ↦ by cases x <;> rfl, RingHom.ext fun x ↦ by cases x <;> rfl⟩
  let σ : (T → GF4) →ₛₗ[GF4.conj.toRingHom] (T → GF4) :=
    { toFun := fun f j ↦ GF4.conj (f j)
      map_add' := fun f g ↦ funext fun j ↦ map_add GF4.conj (f j) (g j)
      map_smul' := fun c f ↦ funext fun j ↦ map_mul GF4.conj c (f j) }
  let σe : (T → GF4) ≃ₛₗ[GF4.conj.toRingHom] (T → GF4) :=
    { σ with
      invFun := fun f j ↦ GF4.conj (f j)
      left_inv := fun f ↦ funext fun j ↦ GF4.conj.symm_apply_apply (f j)
      right_inv := fun f ↦ funext fun j ↦ GF4.conj.apply_symm_apply (f j) }
  have hrange : Set.range ((M.map GF4.conj).submatrix ((↑) : S → m) ((↑) : T → n)).row =
      σ '' Set.range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(M.submatrix ((↑) : S → m) ((↑) : T → n)).row i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [Matrix.blockRank, Matrix.blockRank, hrange, ← Submodule.map_span]
  let U := Submodule.span GF4 (Set.range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row)
  have hpow : ∀ W : Submodule GF4 (T → GF4), Nat.card W = 4 ^ Module.finrank GF4 W := fun W ↦ by
    let b := Module.finBasis GF4 W
    rw [Nat.card_eq_fintype_card, Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun,
      GF4.card_eq_four, Fintype.card_fin]
  have hcard_eq : Nat.card (U.map σ) = Nat.card U := by
    let eU : U ≃ U.map σ :=
      { toFun := fun x ↦ ⟨σ x.1, Submodule.mem_map_of_mem x.2⟩
        invFun := fun y ↦ ⟨σe.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
          have : σe.symm y.1 = x := by rw [← hxy]; exact σe.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext (σe.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (σe.apply_symm_apply y.1) }
    exact (Nat.card_congr eU).symm
  exact Nat.pow_right_injective (by decide : 1 < 4)
    (show 4 ^ Module.finrank GF4 (U.map σ) = 4 ^ Module.finrank GF4 U by
      rw [← hpow (U.map σ), ← hpow U, hcard_eq])

/-- Hermitian symmetry implies `cutRank Xᶜ = cutRank X` for every acyclic mixed graph `G`. -/
theorem mixedGF4Matrix_cutRank_compl {V : Type*} [Finite V] {G : MixedGraph V}
    (hacyc : G.IsAcyclic) (X : Set V) :
    (mixedGF4Matrix G).cutRank Xᶜ = (mixedGF4Matrix G).cutRank X := by
  have htrans : (mixedGF4Matrix G).transpose = (mixedGF4Matrix G).map GF4.conj := by
    ext u v
    exact mixedGF4Matrix_hermitian hacyc u v
  rw [← Matrix.cutRank_transpose_compl (mixedGF4Matrix G) X, htrans, Matrix.cutRank, Matrix.cutRank,
    blockRank_map_conj]

/-- Hermitian block-rank symmetry: `blockRank R C = blockRank C R` for acyclic `G`. -/
theorem mixedGF4Matrix_blockRank_symm {V : Type*} [Finite V] {G : MixedGraph V}
    (hacyc : G.IsAcyclic) (R C : Set V) :
    (mixedGF4Matrix G).blockRank R C = (mixedGF4Matrix G).blockRank C R := by
  have htrans : (mixedGF4Matrix G).transpose = (mixedGF4Matrix G).map GF4.conj := by
    ext u v
    exact mixedGF4Matrix_hermitian hacyc u v
  rw [← Matrix.blockRank_transpose (mixedGF4Matrix G) R C, htrans, blockRank_map_conj]

/-- Subadditivity of `blockRank` under column unions. -/
theorem blockRank_union_right_le {m n K : Type*} [Field K] [Finite m] [Finite n]
    (M : Matrix m n K) (R : Set m) (C₁ C₂ : Set n) :
    M.blockRank R (C₁ ∪ C₂) ≤ M.blockRank R C₁ + M.blockRank R C₂ := by
  rw [← M.blockRank_transpose R (C₁ ∪ C₂), ← M.blockRank_transpose R C₁,
    ← M.blockRank_transpose R C₂]
  have hrange : Set.range (M.transpose.submatrix ((↑) : ↥(C₁ ∪ C₂) → n) ((↑) : R → m)).row =
      Set.range (M.transpose.submatrix ((↑) : C₁ → n) ((↑) : R → m)).row ∪
      Set.range (M.transpose.submatrix ((↑) : C₂ → n) ((↑) : R → m)).row := by
    ext v; constructor
    · rintro ⟨⟨j, hj | hj⟩, rfl⟩
      · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
      · exact Or.inr ⟨⟨j, hj⟩, rfl⟩
    · rintro (⟨⟨j, hj⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩)
      · exact ⟨⟨j, Or.inl hj⟩, rfl⟩
      · exact ⟨⟨j, Or.inr hj⟩, rfl⟩
  rw [Matrix.blockRank, Matrix.blockRank, Matrix.blockRank, hrange, Submodule.span_union]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- Subadditivity of `blockRank` under row unions. -/
theorem blockRank_union_left_le {m n K : Type*} [Field K] [Finite m] [Finite n]
    (M : Matrix m n K) (R₁ R₂ : Set m) (C : Set n) :
    M.blockRank (R₁ ∪ R₂) C ≤ M.blockRank R₁ C + M.blockRank R₂ C := by
  rw [← M.blockRank_transpose (R₁ ∪ R₂) C, ← M.blockRank_transpose R₁ C,
    ← M.blockRank_transpose R₂ C]
  exact blockRank_union_right_le M.transpose C R₁ R₂

/-- If rows `S` span all rows of `R` on columns `T`, then `blockRank R₁ C ≤ blockRank S C`
for every `R₁ ⊆ R` and `C ⊆ T`. -/
theorem blockRank_le_of_row_span {m n K : Type*} [Field K] [Finite n]
    (M : Matrix m n K) {R R₁ S : Set m} {T C : Set n} (hR₁ : R₁ ⊆ R) (hC : C ⊆ T)
    (hspan : ∀ u ∈ R, (fun j : T ↦ M u j.1) ∈
      Submodule.span K (Set.range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row)) :
    M.blockRank R₁ C ≤ M.blockRank S C := by
  have hsub : Submodule.span K (Set.range (M.submatrix ((↑) : R₁ → m) ((↑) : C → n)).row) ≤
      Submodule.span K (Set.range (M.submatrix ((↑) : S → m) ((↑) : C → n)).row) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    have hmem := hspan u (hR₁ hu)
    rw [M.span_range_row_submatrix_eq_map S hC]
    exact ⟨fun j : T ↦ M u j.1, hmem, rfl⟩
  exact Submodule.finrank_mono hsub

/-- If `(mixedGF4Matrix G).cutRank W ≤ R`, then `W` has at most `4 ^ R` distinct rows in
`(mixedGF4Matrix G)[W, Wᶜ]`. -/
theorem card_extRows_le_four_pow {V : Type*} [Finite V] (G : MixedGraph V) (W : Set V) {R : ℕ}
    (hr : (mixedGF4Matrix G).cutRank W ≤ R) :
    Set.ncard (Set.range ((mixedGF4Matrix G).submatrix ((↑) : W → V) ((↑) : ↥Wᶜ → V)).row) ≤
      4 ^ R := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥Wᶜ := Fintype.ofFinite _
  let U := Submodule.span GF4
    (Set.range ((mixedGF4Matrix G).submatrix ((↑) : W → V) ((↑) : ↥Wᶜ → V)).row)
  have hsub : Set.range ((mixedGF4Matrix G).submatrix ((↑) : W → V) ((↑) : ↥Wᶜ → V)).row ⊆
      (U : Set (↥Wᶜ → GF4)) := Submodule.subset_span
  let b := Module.finBasis GF4 U
  have hcard_U : Nat.card U = 4 ^ Module.finrank GF4 U := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun,
      GF4.card_eq_four, Fintype.card_fin]
  calc Set.ncard (Set.range ((mixedGF4Matrix G).submatrix ((↑) : W → V) ((↑) : ↥Wᶜ → V)).row)
      ≤ Set.ncard (U : Set (↥Wᶜ → GF4)) := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Nat.card U := (Nat.card_coe_set_eq (U : Set (↥Wᶜ → GF4))).symm
    _ = 4 ^ Module.finrank GF4 U := hcard_U
    _ ≤ 4 ^ R := Nat.pow_le_pow_right (by decide) hr

/-- **Subexpression-cut lemma for `MixedCwExpr`**: every subexpression `e₀` embedded inside `e`
has vertices grouped into at most `k` external-neighborhood classes, so the `GF4` cut-rank of its
vertex set in `e` is at most `k`. -/
private inductive IsSubExpr {k : ℕ} : (e₀ e : MixedCwExpr k) → (e₀.Vertex → e.Vertex) → Prop
  | refl (e : MixedCwExpr k) : IsSubExpr e e id
  | union_left {e₀ e₁ e₂ : MixedCwExpr k} {f : e₀.Vertex → e₁.Vertex} :
      IsSubExpr e₀ e₁ f → IsSubExpr e₀ (.union e₁ e₂) (Sum.inl ∘ f)
  | union_right {e₀ e₁ e₂ : MixedCwExpr k} {f : e₀.Vertex → e₂.Vertex} :
      IsSubExpr e₀ e₂ f → IsSubExpr e₀ (.union e₁ e₂) (Sum.inr ∘ f)
  | edge {e₀ e : MixedCwExpr k} {s d : Fin k} {hne : s ≠ d} {f : e₀.Vertex → e.Vertex} :
      IsSubExpr e₀ e f → IsSubExpr e₀ (.edge s d hne e) f
  | arc {e₀ e : MixedCwExpr k} {s d : Fin k} {hne : s ≠ d} {f : e₀.Vertex → e.Vertex} :
      IsSubExpr e₀ e f → IsSubExpr e₀ (.arc s d hne e) f
  | relabel {e₀ e : MixedCwExpr k} {s d : Fin k} {f : e₀.Vertex → e.Vertex} :
      IsSubExpr e₀ e f → IsSubExpr e₀ (.relabel s d e) f

private theorem isSubExpr_inj {k : ℕ} {e₀ e : MixedCwExpr k} {f : e₀.Vertex → e.Vertex}
    (h : IsSubExpr e₀ e f) : Function.Injective f := by
  induction h with
  | refl => exact Function.injective_id
  | union_left _ ih => exact Sum.inl_injective.comp ih
  | union_right _ ih => exact Sum.inr_injective.comp ih
  | edge _ ih => exact ih
  | arc _ ih => exact ih
  | relabel _ ih => exact ih

private theorem IsSubExpr.trans {k : ℕ} {e₀ e₁ e₂ : MixedCwExpr k}
    {f : e₀.Vertex → e₁.Vertex} {g : e₁.Vertex → e₂.Vertex}
    (h₁ : IsSubExpr e₀ e₁ f) (h₂ : IsSubExpr e₁ e₂ g) :
    IsSubExpr e₀ e₂ (g ∘ f) := by
  induction h₂ with
  | refl => exact h₁
  | union_left _ ih => exact IsSubExpr.union_left ih
  | union_right _ ih => exact IsSubExpr.union_right ih
  | edge _ ih => exact IsSubExpr.edge ih
  | arc _ ih => exact IsSubExpr.arc ih
  | relabel _ ih => exact IsSubExpr.relabel ih

private theorem isSubExpr_label_and_ext {k : ℕ} {e₀ e : MixedCwExpr k} {f : e₀.Vertex → e.Vertex}
    (h : IsSubExpr e₀ e f) :
    (∃ φ : Fin k → Fin k, ∀ x : e₀.Vertex, e.label (f x) = φ (e₀.label x)) ∧
    (∀ x₁ x₂ : e₀.Vertex, e₀.label x₁ = e₀.label x₂ → ∀ y : e.Vertex, y ∉ Set.range f →
      (e.edgeRel (f x₁) y ↔ e.edgeRel (f x₂) y) ∧
      (e.arcRel (f x₁) y ↔ e.arcRel (f x₂) y) ∧
      (e.arcRel y (f x₁) ↔ e.arcRel y (f x₂))) := by
  induction h with
  | refl =>
    exact ⟨⟨id, fun _ ↦ rfl⟩, fun _ _ _ y hy ↦ absurd ⟨y, rfl⟩ hy⟩
  | union_left _ ih =>
    obtain ⟨⟨φ, hφ⟩, hext⟩ := ih
    refine ⟨⟨φ, fun x ↦ hφ x⟩, fun x₁ x₂ hl y hy ↦ ?_⟩
    rcases y with y₁ | y₂
    · have hy₁ : y₁ ∉ Set.range _ := fun ⟨z, hz⟩ ↦ hy ⟨z, congrArg Sum.inl hz⟩
      exact hext x₁ x₂ hl y₁ hy₁
    · simp
  | union_right _ ih =>
    obtain ⟨⟨φ, hφ⟩, hext⟩ := ih
    refine ⟨⟨φ, fun x ↦ hφ x⟩, fun x₁ x₂ hl y hy ↦ ?_⟩
    rcases y with y₁ | y₂
    · simp
    · have hy₂ : y₂ ∉ Set.range _ := fun ⟨z, hz⟩ ↦ hy ⟨z, congrArg Sum.inr hz⟩
      exact hext x₁ x₂ hl y₂ hy₂
  | edge _ ih =>
    obtain ⟨⟨φ, hφ⟩, hext⟩ := ih
    refine ⟨⟨φ, hφ⟩, fun x₁ x₂ hl y hy ↦ ?_⟩
    have hlbl := (hφ x₁).trans ((congrArg φ hl).trans (hφ x₂).symm)
    obtain ⟨he, ha1, ha2⟩ := hext x₁ x₂ hl y hy
    exact ⟨by simp [MixedCwExpr.edgeRel_edge, he, hlbl], ha1, ha2⟩
  | arc _ ih =>
    obtain ⟨⟨φ, hφ⟩, hext⟩ := ih
    refine ⟨⟨φ, hφ⟩, fun x₁ x₂ hl y hy ↦ ?_⟩
    have hlbl := (hφ x₁).trans ((congrArg φ hl).trans (hφ x₂).symm)
    obtain ⟨he, ha1, ha2⟩ := hext x₁ x₂ hl y hy
    exact ⟨he, by simp [MixedCwExpr.arcRel_arc, ha1, hlbl],
      by simp [MixedCwExpr.arcRel_arc, ha2, hlbl]⟩
  | relabel _ ih =>
    rename_i e' s d f' _
    obtain ⟨⟨φ, hφ⟩, hext⟩ := ih
    refine ⟨⟨fun c ↦ if φ c = s then d else φ c, fun x ↦ by simp [hφ x]⟩,
      hext⟩

private theorem exists_balanced_subExpr {k : ℕ} (e : MixedCwExpr k)
    (S : Finset e.Vertex) (hS : 3 ≤ S.card) :
    ∃ (e₀ : MixedCwExpr k) (f : e₀.Vertex → e.Vertex),
      IsSubExpr e₀ e f ∧
      let c := ((S : Set e.Vertex) ∩ Set.range f).ncard
      S.card / 3 ≤ c ∧ c ≤ 2 * S.card / 3 := by
  classical
  have hnc : ∀ (A : Set e.Vertex),
      ((S : Set e.Vertex) ∩ A).ncard = (S.filter fun v ↦ v ∈ A).card := fun A ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1; ext v; simp
  have hwalk : ∀ (e_cur : MixedCwExpr k) (g : e_cur.Vertex → e.Vertex),
      IsSubExpr e_cur e g →
      2 * S.card / 3 < (S.filter fun v ↦ v ∈ Set.range g).card →
      ∃ (e₀ : MixedCwExpr k) (f : e₀.Vertex → e.Vertex),
        IsSubExpr e₀ e f ∧
        S.card / 3 ≤ (S.filter fun v ↦ v ∈ Set.range f).card ∧
        (S.filter fun v ↦ v ∈ Set.range f).card ≤ 2 * S.card / 3 := by
    intro e_cur
    induction e_cur with
    | empty =>
      intro g _ hgt
      have h0 : (S.filter fun v ↦ v ∈ Set.range g).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro v _ ⟨x, _⟩; exact x.elim
      omega
    | vertex l =>
      intro g _ hgt
      have h1 : (S.filter fun v ↦ v ∈ Set.range g).card ≤ 1 := by
        refine (Finset.card_le_card (t := {g ()}) fun v hv ↦ ?_).trans (by simp)
        obtain ⟨⟨⟩, rfl⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_singleton_self _
      omega
    | union e₁ e₂ ih₁ ih₂ =>
      intro g hsub hgt
      let c₁ := (S.filter fun v ↦ v ∈ Set.range (g ∘ Sum.inl)).card
      let c₂ := (S.filter fun v ↦ v ∈ Set.range (g ∘ Sum.inr)).card
      have hpart : (S.filter fun v ↦ v ∈ Set.range g).card = c₁ + c₂ := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_union, Set.mem_range, Function.comp_apply]
          constructor
          · rintro ⟨hv, ⟨x | x, rfl⟩⟩
            · exact Or.inl ⟨hv, ⟨x, rfl⟩⟩
            · exact Or.inr ⟨hv, ⟨x, rfl⟩⟩
          · rintro (⟨hv, ⟨x, rfl⟩⟩ | ⟨hv, ⟨x, rfl⟩⟩)
            · exact ⟨hv, ⟨Sum.inl x, rfl⟩⟩
            · exact ⟨hv, ⟨Sum.inr x, rfl⟩⟩
        · rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp hv₁).2
          obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp hv₂).2
          exact Sum.inl_ne_inr (isSubExpr_inj hsub (hx₁.trans hx₂.symm))
      have hsub₁ : IsSubExpr e₁ e (g ∘ Sum.inl) :=
        (IsSubExpr.union_left (IsSubExpr.refl e₁)).trans hsub
      have hsub₂ : IsSubExpr e₂ e (g ∘ Sum.inr) :=
        (IsSubExpr.union_right (IsSubExpr.refl e₂)).trans hsub
      by_cases h1 : 2 * S.card / 3 < c₁
      · exact ih₁ (g ∘ Sum.inl) hsub₁ h1
      · by_cases h2 : 2 * S.card / 3 < c₂
        · exact ih₂ (g ∘ Sum.inr) hsub₂ h2
        · by_cases h1lo : S.card / 3 ≤ c₁
          · exact ⟨e₁, g ∘ Sum.inl, hsub₁, h1lo, by omega⟩
          · exact ⟨e₂, g ∘ Sum.inr, hsub₂, by omega, by omega⟩
    | edge s d hne e' ih =>
      intro g hsub hgt
      exact ih g
        ((IsSubExpr.edge (s := s) (d := d) (hne := hne) (IsSubExpr.refl e')).trans hsub) hgt
    | arc s d hne e' ih =>
      intro g hsub hgt
      exact ih g
        ((IsSubExpr.arc (s := s) (d := d) (hne := hne) (IsSubExpr.refl e')).trans hsub) hgt
    | relabel s d e' ih =>
      intro g hsub hgt
      exact ih g
        ((IsSubExpr.relabel (s := s) (d := d) (IsSubExpr.refl e')).trans hsub) hgt
  obtain ⟨e₀, f, hsub, hlo, hhi⟩ := hwalk e id (IsSubExpr.refl e) (by
    have hall : (S.filter fun v ↦ v ∈ Set.range (id : e.Vertex → e.Vertex)) = S := by
      ext v; simp
    rw [hall]; omega)
  exact ⟨e₀, f, hsub, by rw [hnc]; convert hlo, by rw [hnc]; convert hhi⟩

/-- **Balanced cut-rank theorem for bounded mixed clique-width**: if an acyclic finite mixed graph
`G` has `G.HasMixedCliqueWidth w` and `S : Finset V` satisfies `3 ≤ S.card`, then there exists
`X : Set V` with `(mixedGF4Matrix G).cutRank X ≤ w` and `S.card / 3 ≤ |S ∩ X| ≤ 2 * S.card / 3`. -/
theorem exists_balanced_cut_of_hasMixedCliqueWidth {V : Type*} [Finite V]
    {G : MixedGraph V} (hacyc : G.IsAcyclic) {w : ℕ} (hmcw : G.HasMixedCliqueWidth w)
    (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ X : Set V,
      (mixedGF4Matrix G).cutRank X ≤ w ∧
      S.card / 3 ≤ ((S : Set V) ∩ X).ncard ∧
      ((S : Set V) ∩ X).ncard ≤ 2 * S.card / 3 := by
  classical
  obtain ⟨e, eqv, he, ha⟩ := hmcw
  have _ : Finite e.Vertex := Finite.of_equiv V eqv.symm
  let Se : Finset e.Vertex := S.image eqv.symm
  have hSe_card : Se.card = S.card := Finset.card_image_of_injective S eqv.symm.injective
  obtain ⟨e₀, f, hsub, hlo, hhi⟩ := exists_balanced_subExpr e Se (hSe_card.symm ▸ hS)
  let X : Set V := eqv '' Set.range f
  have hcard_eq : ((S : Set V) ∩ X).ncard = ((Se : Set e.Vertex) ∩ Set.range f).ncard := by
    have himg : ((S : Set V) ∩ X) = eqv '' ((Se : Set e.Vertex) ∩ Set.range f) := by
      ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_image, X, Se, Finset.mem_image]
      constructor
      · rintro ⟨hvS, u, hu, rfl⟩
        exact ⟨u, ⟨⟨eqv u, hvS, eqv.symm_apply_apply u⟩, hu⟩, rfl⟩
      · rintro ⟨u, ⟨⟨v', hv', huv'⟩, hu⟩, rfl⟩
        have hv_eq : eqv u = v' := by rw [← huv', eqv.apply_symm_apply]
        exact ⟨hv_eq ▸ hv', ⟨u, hu, rfl⟩⟩
    rw [himg, Set.ncard_image_of_injective _ eqv.injective]
  refine ⟨X, ?_, by rw [hcard_eq, ← hSe_card]; exact hlo, by rw [hcard_eq, ← hSe_card]; exact hhi⟩
  -- Every vertex in `X` has its external row determined solely by its label in `Fin w`:
  have hrange_le : Set.ncard
      (Set.range ((mixedGF4Matrix G).submatrix ((↑) : X → V) ((↑) : ↥Xᶜ → V)).row) ≤ w := by
    let repFun : Fin w → (↥Xᶜ → GF4) := fun c ↦
      if h : ∃ x : e₀.Vertex, e₀.label x = c then
        fun y : ↥Xᶜ ↦ mixedGF4Matrix G (eqv (f h.choose)) y.1
      else 0
    have hsub_rng : Set.range ((mixedGF4Matrix G).submatrix ((↑) : X → V) ((↑) : ↥Xᶜ → V)).row ⊆
        Set.range repFun := by
      rintro _ ⟨⟨v, ⟨u, ⟨x, rfl⟩, rfl⟩⟩, rfl⟩
      refine ⟨e₀.label x, funext fun ⟨y, hy⟩ ↦ ?_⟩
      have hex : ∃ z : e₀.Vertex, e₀.label z = e₀.label x := ⟨x, rfl⟩
      dsimp only [repFun]
      simp only [hex, ↓reduceDIte]
      have hy_not : eqv.symm y ∉ Set.range f := by
        rintro ⟨z, hz⟩
        exact hy ⟨f z, ⟨z, rfl⟩, by rw [hz, eqv.apply_symm_apply]⟩
      obtain ⟨hext_e, hext_a1, hext_a2⟩ :=
        (isSubExpr_label_and_ext hsub).2 hex.choose x hex.choose_spec (eqv.symm y) hy_not
      refine (mixedGF4Matrix_eq_iff_inc hacyc).mpr ⟨?_, ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using
          (he (f hex.choose) (eqv.symm y)).symm.trans (hext_e.trans (he (f x) (eqv.symm y)))
      · simpa only [Equiv.apply_symm_apply] using
          (ha (f hex.choose) (eqv.symm y)).symm.trans (hext_a1.trans (ha (f x) (eqv.symm y)))
      · simpa only [Equiv.apply_symm_apply] using
          (ha (eqv.symm y) (f hex.choose)).symm.trans (hext_a2.trans (ha (eqv.symm y) (f x)))
    calc Set.ncard (Set.range ((mixedGF4Matrix G).submatrix ((↑) : X → V) ((↑) : ↥Xᶜ → V)).row)
        ≤ Set.ncard (Set.range repFun) := Set.ncard_le_ncard hsub_rng (Set.finite_range repFun)
      _ ≤ Fintype.card (Fin w) := by
          rw [Set.ncard_eq_toFinset_card']
          calc (Set.range repFun).toFinset.card
              = (Finset.univ.image repFun).card := by congr 1; ext; simp
            _ ≤ Finset.univ.card := Finset.card_image_le
            _ = Fintype.card (Fin w) := Finset.card_univ
      _ = w := Fintype.card_fin w
  rw [Matrix.cutRank, Matrix.blockRank]
  let S_rows := Set.range ((mixedGF4Matrix G).submatrix ((↑) : X → V) ((↑) : ↥Xᶜ → V)).row
  have hfin_S : S_rows.Finite := Set.toFinite S_rows
  let _ : Fintype S_rows := hfin_S.fintype
  have hle_card : Module.finrank GF4 (Submodule.span GF4 S_rows) ≤ Fintype.card S_rows := by
    have h1 := finrank_span_le_card (R := GF4) S_rows
    simpa [Nat.card_eq_fintype_card] using h1
  calc Module.finrank GF4 (Submodule.span GF4 S_rows)
      ≤ Fintype.card S_rows := hle_card
    _ = S_rows.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ ≤ w := hrange_le

/-! ### 3. Executable Gaussian Elimination (`gf4Rank` and `gf4RowBasis`) -/

/-- Row subtraction `r - s • p` over `GF4` (remembering `- = +` in characteristic `2`). -/
@[expose] def gf4RowElim (p : List GF4) (s : GF4) (r : List GF4) : List GF4 :=
  (List.range r.length).map fun j ↦ r.getD j 0 + s * p.getD j 0

/-- One column-elimination step at column `c` on a list of `(index, row)` pairs.
If some row has nonzero entry at `c`, eliminates column `c` from every row (turning the pivot
itself into the zero row) and appends the pivot's original index to `basis`. -/
@[expose] def gf4ElimStep (st : List ℕ × List (ℕ × List GF4)) (c : ℕ) :
    List ℕ × List (ℕ × List GF4) :=
  let nz := st.2.filter fun r ↦ decide (r.2.getD c 0 ≠ 0)
  if nz.isEmpty then st
  else
    let piv := nz.headD (0, [])
    let pv := piv.2.getD c 0
    (st.1 ++ [piv.1], st.2.map fun r ↦ (r.1, gf4RowElim piv.2 (r.2.getD c 0 * pv⁻¹) r.2))

/-- Returns the list of original row indices forming a row basis of `rows` (each of length `m`). -/
@[expose] def gf4RowBasis (m : ℕ) (rows : List (List GF4)) : List ℕ :=
  ((List.range m).foldl gf4ElimStep
    ([], (List.range rows.length).map fun i ↦ (i, rows.getD i []))).1

/-- Rank of a list of length-`m` `GF4` row vectors via Gaussian elimination. -/
@[expose] def gf4Rank (m : ℕ) (rows : List (List GF4)) : ℕ :=
  (gf4RowBasis m rows).length

/-- Vector interpretation of a `List GF4` in `Fin m → GF4`. -/
@[expose] def gf4ToVec (m : ℕ) (r : List GF4) : Fin m → GF4 :=
  fun j ↦ r.getD j.1 0

private theorem gf4RowElim_length (p : List GF4) (s : GF4) (r : List GF4) :
    (gf4RowElim p s r).length = r.length := by
  simp [gf4RowElim]

private theorem gf4RowElim_toVec {m : ℕ} {p r : List GF4} (hr : r.length = m) (s : GF4) :
    gf4ToVec m (gf4RowElim p s r) = gf4ToVec m r + s • gf4ToVec m p := by
  ext j
  simp only [gf4ToVec, gf4RowElim, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hr, j.2]),
    Option.getD_some, List.getElem_map, List.getElem_range]

private theorem gf4_charTwo_add_self (a : GF4) : a + a = 0 := by cases a <;> rfl

private theorem gf4RowElim_zero_at {m : ℕ} {p r : List GF4} (hr : r.length = m)
    {c : ℕ} (hc : c < m) (hp : p.getD c 0 ≠ 0) :
    (gf4RowElim p (r.getD c 0 * (p.getD c 0)⁻¹) r).getD c 0 = 0 := by
  have h := congrFun (gf4RowElim_toVec (p := p) hr (r.getD c 0 * (p.getD c 0)⁻¹)) ⟨c, hc⟩
  simp only [gf4ToVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  exact gf4_charTwo_add_self _

private def GF4ElimInv (m : ℕ) (orig : List (List GF4)) (t : ℕ)
    (st : List ℕ × List (ℕ × List GF4)) : Prop :=
  let origVec (i : ℕ) : Fin m → GF4 := gf4ToVec m (orig.getD i [])
  let curSpan := Submodule.span GF4 (Set.range fun p : {x // x ∈ st.2} ↦ gf4ToVec m p.1.2)
  let basSpan := Submodule.span GF4 (Set.range fun i : {x // x ∈ st.1} ↦ origVec i.1)
  st.1.Nodup ∧
  (∀ i ∈ st.1, i < orig.length) ∧
  st.2.length = orig.length ∧
  (∀ k (hk : k < st.2.length), st.2[k].1 = k ∧ st.2[k].2.length = m) ∧
  (∀ p ∈ st.2, ∀ c < t, p.2.getD c 0 = 0) ∧
  (∀ p ∈ st.2, gf4ToVec m p.2 + origVec p.1 ∈ basSpan) ∧
  basSpan ⊔ curSpan = Submodule.span GF4 (Set.range fun i : Fin orig.length ↦ origVec i.1) ∧
  basSpan ⊓ curSpan = ⊥ ∧
  Module.finrank GF4 basSpan = st.1.length

private theorem gf4ElimStep_of_isEmpty (st : List ℕ × List (ℕ × List GF4)) (c : ℕ)
    (he : (st.2.filter fun r ↦ decide (r.2.getD c 0 ≠ 0)).isEmpty = true) :
    gf4ElimStep st c = st := by
  unfold gf4ElimStep; dsimp only; rw [he]; rfl

private theorem gf4ElimStep_of_not_isEmpty (st : List ℕ × List (ℕ × List GF4)) (c : ℕ)
    (hne : (st.2.filter fun r ↦ decide (r.2.getD c 0 ≠ 0)).isEmpty = false) :
    let piv := (st.2.filter fun r ↦ decide (r.2.getD c 0 ≠ 0)).headD (0, [])
    gf4ElimStep st c = (st.1 ++ [piv.1],
      st.2.map fun r ↦ (r.1, gf4RowElim piv.2 (r.2.getD c 0 * (piv.2.getD c 0)⁻¹) r.2)) := by
  unfold gf4ElimStep; dsimp only; rw [hne]; rfl

private theorem gf4ElimStep_preserves {m : ℕ} (orig : List (List GF4)) {t : ℕ} (ht : t < m)
    {st : List ℕ × List (ℕ × List GF4)} (hinv : GF4ElimInv m orig t st) :
    GF4ElimInv m orig (t + 1) (gf4ElimStep st t) := by
  obtain ⟨hnd, hlt, hlen, hidx, hzero, hdiff, hsup, hinf, hfr⟩ := hinv
  set nz := st.2.filter fun r ↦ decide (r.2.getD t 0 ≠ 0)
  by_cases hemp : nz.isEmpty = true
  · rw [gf4ElimStep_of_isEmpty st t hemp]
    refine ⟨hnd, hlt, hlen, hidx, fun p hp c hc ↦ ?_, hdiff, hsup, hinf, hfr⟩
    by_cases hct : c < t
    · exact hzero p hp c hct
    · have hceq : c = t := by omega
      subst hceq
      by_contra hne
      have hmem : p ∈ nz := List.mem_filter.mpr ⟨hp, decide_eq_true hne⟩
      have := List.isEmpty_iff.mp hemp
      rw [this] at hmem; exact nomatch hmem
  · have hne_e : nz.isEmpty = false := Bool.eq_false_iff.mpr hemp
    have hnz_ne : nz ≠ [] := fun h ↦ hemp (by simp [h])
    set piv := nz.headD (0, [])
    set curVecs := st.2.map fun r ↦
      (r.1, gf4RowElim piv.2 (r.2.getD t 0 * (piv.2.getD t 0)⁻¹) r.2)
    rw [gf4ElimStep_of_not_isEmpty st t hne_e]
    have hpiv_mem : piv ∈ nz := by
      cases h : nz with
      | nil => exact absurd h hnz_ne
      | cons a xs => simp [piv, h]
    have hpiv_st : piv ∈ st.2 := (List.mem_filter.mp hpiv_mem).1
    have hpiv_nz : piv.2.getD t 0 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hpiv_mem).2
    obtain ⟨k₀, hk₀, hpiv_eq⟩ := List.getElem_of_mem hpiv_st
    have hk₀_orig : k₀ < orig.length := hlen ▸ hk₀
    have hpiv_idx : piv.1 = k₀ := hpiv_eq ▸ (hidx k₀ hk₀).1
    let oldCur := Submodule.span GF4 (Set.range fun p : {x // x ∈ st.2} ↦ gf4ToVec m p.1.2)
    let newCur := Submodule.span GF4 (Set.range fun p : {x // x ∈ curVecs} ↦ gf4ToVec m p.1.2)
    let oldBas := Submodule.span GF4
      (Set.range fun i : {x // x ∈ st.1} ↦ gf4ToVec m (orig.getD i.1 []))
    let newBas := Submodule.span GF4
      (Set.range fun i : {x // x ∈ st.1 ++ [piv.1]} ↦ gf4ToVec m (orig.getD i.1 []))
    have hnew_zero : ∀ p ∈ curVecs, ∀ c < t + 1, p.2.getD c 0 = 0 := by
      intro p hp c hc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, hr_eq⟩ := List.getElem_of_mem hr
      have hr_len : r.2.length = m := hr_eq ▸ (hidx k hk).2
      by_cases hct : c < t
      · have h1 := congrFun (gf4RowElim_toVec (p := piv.2) hr_len
            (r.2.getD t 0 * (piv.2.getD t 0)⁻¹)) ⟨c, by omega⟩
        simp only [gf4ToVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, hzero r hr c hct, hzero piv hpiv_st c hct]; simp
      · have hceq : c = t := by omega
        subst hceq
        exact gf4RowElim_zero_at hr_len ht hpiv_nz
    have hnewCur_zero_t : ∀ v ∈ newCur, v ⟨t, ht⟩ = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨p, hp⟩, rfl⟩ := hx; exact hnew_zero p hp t (by omega)
      | zero => rfl
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul _ _ _ ha => simp [ha]
    have hnewCur_le : newCur ≤ oldCur := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨_, hm⟩, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨k, hk, hr_eq⟩ := List.getElem_of_mem hr
      have hr_len : r.2.length = m := hr_eq ▸ (hidx k hk).2
      dsimp only
      rw [gf4RowElim_toVec (p := piv.2) hr_len]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨piv, hpiv_st⟩, rfl⟩))
    have holdCur_le : oldCur ≤ Submodule.span GF4 {gf4ToVec m piv.2} ⊔ newCur := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨r, hr⟩, rfl⟩
      obtain ⟨k, hk, hr_eq⟩ := List.getElem_of_mem hr
      have hr_len : r.2.length = m := hr_eq ▸ (hidx k hk).2
      let s := r.2.getD t 0 * (piv.2.getD t 0)⁻¹
      have hmem_new : gf4ToVec m r.2 + s • gf4ToVec m piv.2 ∈ newCur := by
        rw [← gf4RowElim_toVec (p := piv.2) hr_len]
        exact Submodule.subset_span ⟨⟨(r.1, gf4RowElim piv.2 s r.2),
          List.mem_map.mpr ⟨r, hr, rfl⟩⟩, rfl⟩
      have hmem_piv : s • gf4ToVec m piv.2 ∈ Submodule.span GF4 {gf4ToVec m piv.2} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have heq : gf4ToVec m r.2 =
          s • gf4ToVec m piv.2 + (gf4ToVec m r.2 + s • gf4ToVec m piv.2) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := gf4_charTwo_add_self (s * gf4ToVec m piv.2 j)
        rw [← add_assoc, add_comm (s * _) (gf4ToVec m r.2 j), add_assoc, this, add_zero]
      dsimp only
      rw [heq]
      exact Submodule.add_mem_sup hmem_piv hmem_new
    have hpiv_oldCur : gf4ToVec m piv.2 ∈ oldCur :=
      Submodule.subset_span ⟨⟨piv, hpiv_st⟩, rfl⟩
    have holdCur_eq : oldCur = Submodule.span GF4 {gf4ToVec m piv.2} ⊔ newCur :=
      le_antisymm holdCur_le
        (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpiv_oldCur)) hnewCur_le)
    have hnewBas_eq_orig : newBas =
        oldBas ⊔ Submodule.span GF4 {gf4ToVec m (orig.getD piv.1 [])} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        dsimp only
        rcases List.mem_append.mp hi with h1 | h2
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, h1⟩, rfl⟩)
        · rw [List.mem_singleton.mp h2]
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨⟨i, hi⟩, rfl⟩
          exact Submodule.subset_span ⟨⟨i, List.mem_append_left _ hi⟩, rfl⟩
        · rw [Set.singleton_subset_iff]
          exact Submodule.subset_span ⟨⟨piv.1, List.mem_append_right _ List.mem_cons_self⟩, rfl⟩
    have hpiv_diff : gf4ToVec m piv.2 + gf4ToVec m (orig.getD piv.1 []) ∈ oldBas :=
      hdiff piv hpiv_st
    have hnewBas_eq_piv : newBas = oldBas ⊔ Submodule.span GF4 {gf4ToVec m piv.2} := by
      rw [hnewBas_eq_orig]
      apply le_antisymm
      · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        have heq : gf4ToVec m (orig.getD piv.1 []) =
            (gf4ToVec m piv.2 + gf4ToVec m (orig.getD piv.1 [])) + gf4ToVec m piv.2 := by
          ext j; simp only [Pi.add_apply]
          have := gf4_charTwo_add_self (gf4ToVec m piv.2 j)
          rw [add_comm (gf4ToVec m piv.2 j), add_assoc, this, add_zero]
        rw [heq]
        exact Submodule.add_mem_sup hpiv_diff (Submodule.subset_span (Set.mem_singleton _))
      · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        have heq : gf4ToVec m piv.2 =
            (gf4ToVec m piv.2 + gf4ToVec m (orig.getD piv.1 [])) +
              gf4ToVec m (orig.getD piv.1 []) := by
          ext j; simp only [Pi.add_apply]
          have := gf4_charTwo_add_self (gf4ToVec m (orig.getD piv.1 []) j)
          rw [add_assoc, this, add_zero]
        rw [heq]
        exact Submodule.add_mem_sup hpiv_diff (Submodule.subset_span (Set.mem_singleton _))
    have hpiv_not_in_oldBas : gf4ToVec m piv.2 ∉ oldBas := by
      intro hm
      have hbot : gf4ToVec m piv.2 ∈ oldBas ⊓ oldCur := ⟨hm, hpiv_oldCur⟩
      rw [hinf, Submodule.mem_bot] at hbot
      exact hpiv_nz (congrFun hbot ⟨t, ht⟩)
    have hpiv_not_mem : piv.1 ∉ st.1 := by
      intro hm
      have horig_in : gf4ToVec m (orig.getD piv.1 []) ∈ oldBas :=
        Submodule.subset_span ⟨⟨piv.1, hm⟩, rfl⟩
      have heq : gf4ToVec m piv.2 =
          (gf4ToVec m piv.2 + gf4ToVec m (orig.getD piv.1 [])) +
            gf4ToVec m (orig.getD piv.1 []) := by
        ext j; simp only [Pi.add_apply]
        have := gf4_charTwo_add_self (gf4ToVec m (orig.getD piv.1 []) j)
        rw [add_assoc, this, add_zero]
      exact hpiv_not_in_oldBas (heq ▸ Submodule.add_mem _ hpiv_diff horig_in)
    have hnew_inf : newBas ⊓ newCur = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hvB, hvC⟩
      change v ∈ newBas at hvB
      rw [hnewBas_eq_piv, Submodule.mem_sup] at hvB
      obtain ⟨b, hb, w, hw, rfl⟩ := hvB
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨α, rfl⟩ := hw
      have hbC : b ∈ oldCur := by
        have hvO : b + α • gf4ToVec m piv.2 ∈ oldCur := hnewCur_le hvC
        have hwO : α • gf4ToVec m piv.2 ∈ oldCur := Submodule.smul_mem _ _ hpiv_oldCur
        have heq : b = (b + α • gf4ToVec m piv.2) + α • gf4ToVec m piv.2 := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have := gf4_charTwo_add_self (α * gf4ToVec m piv.2 j)
          rw [add_assoc, this, add_zero]
        rw [heq]; exact Submodule.add_mem _ hvO hwO
      have hb0 : b = 0 := by
        have : b ∈ oldBas ⊓ oldCur := ⟨hb, hbC⟩
        rwa [hinf, Submodule.mem_bot] at this
      subst hb0
      rw [zero_add] at hvC ⊢
      have h0 := hnewCur_zero_t _ hvC
      simp only [Pi.smul_apply, smul_eq_mul, gf4ToVec] at h0
      have hα : α = 0 := (mul_eq_zero.mp h0).resolve_right hpiv_nz
      subst hα; simp
    have hnew_fr : Module.finrank GF4 newBas = (st.1 ++ [piv.1]).length := by
      have hdisj : oldBas ⊓ Submodule.span GF4 {gf4ToVec m piv.2} = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
        have hvC : v ∈ oldCur :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpiv_oldCur) hv2
        have : v ∈ oldBas ⊓ oldCur := ⟨hv1, hvC⟩
        rwa [hinf] at this
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq oldBas
        (Submodule.span GF4 {gf4ToVec m piv.2})
      rw [← hnewBas_eq_piv, hdisj, finrank_bot, add_zero, hfr] at hsum
      have hpiv_ne0 : gf4ToVec m piv.2 ≠ 0 := fun h ↦ hpiv_nz (congrFun h ⟨t, ht⟩)
      rw [finrank_span_singleton hpiv_ne0] at hsum
      simp [hsum]
    have hnew_diff : ∀ p ∈ curVecs, gf4ToVec m p.2 + gf4ToVec m (orig.getD p.1 []) ∈ newBas := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, hr_eq⟩ := List.getElem_of_mem hr
      have hr_len : r.2.length = m := hr_eq ▸ (hidx k hk).2
      dsimp only
      rw [gf4RowElim_toVec (p := piv.2) hr_len, hnewBas_eq_piv]
      have heq : (gf4ToVec m r.2 + (r.2.getD t 0 * (piv.2.getD t 0)⁻¹) • gf4ToVec m piv.2) +
          gf4ToVec m (orig.getD r.1 []) =
          (gf4ToVec m r.2 + gf4ToVec m (orig.getD r.1 [])) +
            (r.2.getD t 0 * (piv.2.getD t 0)⁻¹) • gf4ToVec m piv.2 := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact Submodule.add_mem_sup (hdiff r hr)
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    have hnew_sup : newBas ⊔ newCur =
        Submodule.span GF4 (Set.range fun i : Fin orig.length ↦ gf4ToVec m (orig.getD i.1 [])) := by
      rw [hnewBas_eq_piv, sup_assoc, ← holdCur_eq, hsup]
    exact ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb heq ↦
        hpiv_not_mem (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩,
      fun i hi ↦ by
        rcases List.mem_append.mp hi with h1 | h2
        · exact hlt i h1
        · rw [List.mem_singleton.mp h2, hpiv_idx]; exact hk₀_orig,
      by simp [hlen],
      fun k hk ↦ by
        simp only [List.getElem_map]
        have hk' : k < st.2.length := by simpa [curVecs] using hk
        exact ⟨(hidx k hk').1, (gf4RowElim_length _ _ _).trans (hidx k hk').2⟩,
      hnew_zero, hnew_diff, hnew_sup, hnew_inf, hnew_fr⟩

private theorem gf4ElimStep_inv {m : ℕ} (orig : List (List GF4))
    (horig : ∀ r ∈ orig, r.length = m) :
    ∀ t ≤ m, GF4ElimInv m orig t ((List.range t).foldl gf4ElimStep
      ([], (List.range orig.length).map fun i ↦ (i, orig.getD i []))) := by
  intro t ht
  induction t with
  | zero =>
    rw [List.range_zero, List.foldl_nil]
    unfold GF4ElimInv
    dsimp only
    have hbot : Submodule.span GF4
        (Set.range fun i : {x // x ∈ ([] : List ℕ)} ↦ gf4ToVec m (orig.getD i.1 [])) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨⟨_, h⟩, _⟩; exact nomatch h
    refine ⟨List.nodup_nil, by simp, by simp, fun k hk ↦ ?_,
      fun _ _ _ hc ↦ absurd hc (Nat.not_lt_zero _), fun p hp ↦ ?_, ?_, ?_, ?_⟩
    · simp only [List.getElem_map, List.getElem_range, true_and]
      have hk' : k < orig.length := by simpa using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact horig _ (List.getElem_mem hk')
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      rw [hbot, Submodule.mem_bot]
      ext j; exact gf4_charTwo_add_self _
    · rw [hbot, bot_sup_eq]
      congr 1; ext v; constructor
      · rintro ⟨⟨⟨a, r⟩, hm⟩, rfl⟩
        obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
        injection heq with _ hr
        exact ⟨⟨k, List.mem_range.mp hk⟩, by dsimp only; rw [← hr]⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        exact ⟨⟨(k, orig.getD k []), List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩, rfl⟩
    · rw [hbot, bot_inf_eq]
    · simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact gf4ElimStep_preserves orig (by omega) (ih (by omega))

/-- Exact correctness of `gf4RowBasis` and `gf4Rank`: `gf4RowBasis m rows` returns a duplicate-free
list of valid indices whose rows span the exact row space of `rows` and whose length equals the
`GF4`-rank `finrank` of `rows`. -/
theorem gf4RowBasis_spec {m : ℕ} (rows : List (List GF4)) (hrows : ∀ r ∈ rows, r.length = m) :
    let B := gf4RowBasis m rows
    let vec (i : ℕ) : Fin m → GF4 := gf4ToVec m (rows.getD i [])
    B.Nodup ∧
    (∀ i ∈ B, i < rows.length) ∧
    Submodule.span GF4 (Set.range fun i : {x // x ∈ B} ↦ vec i.1) =
      Submodule.span GF4 (Set.range fun i : Fin rows.length ↦ vec i.1) ∧
    B.length = Module.finrank GF4
      (Submodule.span GF4 (Set.range fun i : Fin rows.length ↦ vec i.1)) := by
  obtain ⟨hnd, hlt, _, _, hzero, _, hsup, _, hfr⟩ := gf4ElimStep_inv rows hrows m le_rfl
  dsimp only at hnd hlt hzero hsup hfr
  have hcur_bot : Submodule.span GF4
      (Set.range fun p : {x // x ∈ ((List.range m).foldl gf4ElimStep
        ([], (List.range rows.length).map fun i ↦ (i, rows.getD i []))).2} ↦
        gf4ToVec m p.1.2) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    ext j; exact hzero p hp j.1 j.2
  rw [hcur_bot, sup_bot_eq] at hsup
  exact ⟨hnd, hlt, hsup, by rw [← hsup, hfr]; rfl⟩

/-- Exact rank characterization for `gf4Rank`. -/
theorem gf4Rank_eq_finrank {m : ℕ} (rows : List (List GF4)) (hrows : ∀ r ∈ rows, r.length = m) :
    gf4Rank m rows = Module.finrank GF4
      (Submodule.span GF4 (Set.range fun i : Fin rows.length ↦ gf4ToVec m (rows.getD i.1 []))) :=
  (gf4RowBasis_spec rows hrows).2.2.2

/-- Polynomial-time computability of `gf4RowElim`. -/
private theorem computableInPolyTime_gf4RowElim :
    ComputableInPolyTime
      (fun p : (List GF4 × GF4) × List GF4 ↦ gf4RowElim p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encGF4) encGF4) (encList encGF4))
      (encList encGF4) := by
  let encIn := encPair (encPair (encList encGF4) encGF4) (encList encGF4)
  unfold gf4RowElim
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encGF4).comp (by fun_prop))) ?_
  let encQ := encPair encIn encUnary
  have hr : ComputableInPolyTime (fun q : ((List GF4 × GF4) × List GF4) × ℕ ↦ q.1.2.getD q.2 0)
      encQ encGF4 :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0 : GF4)
  have hp : ComputableInPolyTime (fun q : ((List GF4 × GF4) × List GF4) × ℕ ↦ q.1.1.1.getD q.2 0)
      encQ encGF4 :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0 : GF4)
  have hs : ComputableInPolyTime (fun q : ((List GF4 × GF4) × List GF4) × ℕ ↦ q.1.1.2)
      encQ encGF4 := by fun_prop
  exact computableInPolyTime_gf4_add.comp (hr.prod (computableInPolyTime_gf4_mul.comp (hs.prod hp)))

private abbrev GF4St := List ℕ × List (ℕ × List GF4)
private abbrev encGF4Row : (ℕ × List GF4) ↪ List Bool := encPair encUnary (encList encGF4)
private abbrev encGF4St : GF4St ↪ List Bool := encPair (encList encUnary) (encList encGF4Row)

private theorem computableInPolyTime_gf4ElimStep :
    ComputableInPolyTime (fun p : GF4St × ℕ ↦ gf4ElimStep p.1 p.2)
      (encPair encGF4St encUnary) encGF4St := by
  let encIn := encPair encGF4St encUnary
  have hnz : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦ p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0))
      encIn (encList encGF4Row) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have hget : ComputableInPolyTime
        (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦ q.2.2.getD q.1.2 0)
        (encPair encIn encGF4Row) encGF4 :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0 : GF4)
    exact ComputableInPolyTime.decide_ne hget (ComputableInPolyTime.const (0 : GF4))
  have hemp : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦ (p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).isEmpty)
      encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' encGF4Row).comp hnz
  have hpiv : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦ (p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).headD (0, []))
      encIn encGF4Row :=
    (ComputableInPolyTime.headD (0, [])).comp hnz
  have hpiv1 : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦ ((p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).headD (0, [])).1)
      encIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encGF4)).comp hpiv
  have hpiv2 : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦ ((p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).headD (0, [])).2)
      encIn (encList encGF4) :=
    (ComputableInPolyTime.snd encUnary (encList encGF4)).comp hpiv
  have hpv : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦
        ((p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).headD (0, [])).2.getD p.2 0)
      encIn encGF4 :=
    ComputableInPolyTime.listGetDWithInput hpiv2 (by fun_prop) (0 : GF4)
  have hbas' : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦
        p.1.1 ++ [((p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).headD (0, [])).1])
      encIn (encList encUnary) :=
    ComputableInPolyTime.listAppend' (by fun_prop) (hpiv1.cons' (ComputableInPolyTime.const []))
  have hrows' : ComputableInPolyTime
      (fun p : GF4St × ℕ ↦
        let piv := (p.1.2.filter fun r ↦ decide (r.2.getD p.2 0 ≠ 0)).headD (0, [])
        let pv := piv.2.getD p.2 0
        p.1.2.map fun r ↦ (r.1, gf4RowElim piv.2 (r.2.getD p.2 0 * pv⁻¹) r.2))
      encIn (encList encGF4Row) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    let encQ := encPair encIn encGF4Row
    have hr1 : ComputableInPolyTime (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦ q.2.1)
        encQ encUnary := by fun_prop
    have hr2 : ComputableInPolyTime (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦ q.2.2)
        encQ (encList encGF4) := by fun_prop
    have hrc : ComputableInPolyTime (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦ q.2.2.getD q.1.2 0)
        encQ encGF4 :=
      ComputableInPolyTime.listGetDWithInput hr2 (by fun_prop) (0 : GF4)
    have hinv : ComputableInPolyTime
        (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦
          (((q.1.1.2.filter fun r ↦ decide (r.2.getD q.1.2 0 ≠ 0)).headD (0, [])).2.getD q.1.2 0)⁻¹)
        encQ encGF4 :=
      computableInPolyTime_gf4_inv.comp (hpv.comp (ComputableInPolyTime.fst encIn encGF4Row))
    have hsc : ComputableInPolyTime
        (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦
          q.2.2.getD q.1.2 0 *
            (((q.1.1.2.filter fun r ↦ decide (r.2.getD q.1.2 0 ≠ 0)).headD (0, [])).2.getD
              q.1.2 0)⁻¹)
        encQ encGF4 :=
      computableInPolyTime_gf4_mul.comp (hrc.prod hinv)
    have helim : ComputableInPolyTime
        (fun q : (GF4St × ℕ) × (ℕ × List GF4) ↦
          let piv := (q.1.1.2.filter fun r ↦ decide (r.2.getD q.1.2 0 ≠ 0)).headD (0, [])
          gf4RowElim piv.2 (q.2.2.getD q.1.2 0 * (piv.2.getD q.1.2 0)⁻¹) q.2.2)
        encQ (encList encGF4) :=
      computableInPolyTime_gf4RowElim.comp
        (((hpiv2.comp (ComputableInPolyTime.fst encIn encGF4Row)).prod hsc).prod hr2)
    exact hr1.prod helim
  unfold gf4ElimStep
  exact ComputableInPolyTime.ite' hemp (ComputableInPolyTime.fst encGF4St encUnary)
    (hbas'.prod hrows')

/-- Polynomial-time computability of `gf4RowBasis`. -/
theorem computableInPolyTime_gf4RowBasis :
    ComputableInPolyTime (fun p : ℕ × List (List GF4) ↦ gf4RowBasis p.1 p.2)
      (encPair encUnary (encList (encList encGF4))) (encList encUnary) := by
  let encIn := encPair encUnary (encList (encList encGF4))
  have hinit_rows : ComputableInPolyTime
      (fun p : ℕ × List (List GF4) ↦ (List.range p.2.length).map fun i ↦ (i, p.2.getD i []))
      encIn (encList encGF4Row) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list (encList encGF4)).comp (by fun_prop))) ?_
    exact (ComputableInPolyTime.snd encIn encUnary).prod
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) ([] : List GF4))
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List (List GF4) ↦
        (List.range p.1).foldl gf4ElimStep
          ([], (List.range p.2.length).map fun i ↦ (i, p.2.getD i [])))
      encIn encGF4St := by
    refine ComputableInPolyTime.foldl'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.const ([] : List ℕ)).prod hinit_rows)
      computableInPolyTime_gf4ElimStep
      (B := fun p : ℕ × List (List GF4) ↦ 128 * ((encIn p).length + 1) ^ 3)
      (PolyBounded.of_forall_le 128 3 fun _ ↦ le_rfl)
      (fun p i _ ↦ ?_)
    set L := (encIn p).length
    have hlen_in : L = 2 * p.1 + 1 + (encList (encList encGF4) p.2).length := by
      simp [L, encIn, length_encPair, encUnary_apply]
    have hm_le : p.1 ≤ L := by omega
    have hrows_enc : (encList (encList encGF4) p.2).length ≤ L := by omega
    have hrows_len : p.2.length ≤ L :=
      (length_le_length_encList (encList encGF4) p.2).trans hrows_enc
    have hrow_max : ∀ r ∈ p.2, r.length ≤ L := fun r hr ↦
      (length_le_length_encList encGF4 r).trans ((mnd_encList_mem_le _ hr).trans hrows_enc)
    have hstep_size : ∀ (st : GF4St) (c t : ℕ),
        st.1.length ≤ t → (∀ a ∈ st.1, a ≤ L) → st.2.length = p.2.length →
        (∀ r ∈ st.2, r.1 ≤ L ∧ r.2.length ≤ L) →
        (gf4ElimStep st c).1.length ≤ t + 1 ∧ (∀ a ∈ (gf4ElimStep st c).1, a ≤ L) ∧
        (gf4ElimStep st c).2.length = p.2.length ∧
        (∀ r ∈ (gf4ElimStep st c).2, r.1 ≤ L ∧ r.2.length ≤ L) := by
      intro st c t h1 h2 h3 h4
      set nz := st.2.filter fun r ↦ decide (r.2.getD c 0 ≠ 0)
      by_cases he : nz.isEmpty = true
      · rw [gf4ElimStep_of_isEmpty st c he]
        exact ⟨by omega, h2, h3, h4⟩
      · have hne : nz.isEmpty = false := Bool.eq_false_iff.mpr he
        set piv := nz.headD (0, [])
        rw [gf4ElimStep_of_not_isEmpty st c hne]
        have hpiv_in : piv ∈ st.2 ∨ piv = (0, []) := by
          cases hf : nz with
          | nil => exact Or.inr (by simp [piv, hf])
          | cons a xs =>
            have hpa : piv = a := by simp [piv, hf]
            have ha_nz : a ∈ nz := hf ▸ List.mem_cons_self
            exact Or.inl (hpa ▸ (List.mem_filter.mp ha_nz).1)
        have hp1_le : piv.1 ≤ L := by
          rcases hpiv_in with hm | heq
          · exact (h4 _ hm).1
          · rw [heq]; exact Nat.zero_le _
        refine ⟨by simp; omega, fun a ha ↦ ?_, by simp [h3], fun r hr ↦ ?_⟩
        · rcases List.mem_append.mp ha with ha1 | ha2
          · exact h2 a ha1
          · rw [List.mem_singleton.mp ha2]; exact hp1_le
        · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
          exact ⟨(h4 r₀ hr₀).1, by rw [gf4RowElim_length]; exact (h4 r₀ hr₀).2⟩
    have hinv : ∀ t : ℕ,
        let st := (List.range t).foldl gf4ElimStep
          ([], (List.range p.2.length).map fun j ↦ (j, p.2.getD j []))
        st.1.length ≤ t ∧ (∀ a ∈ st.1, a ≤ L) ∧
        st.2.length = p.2.length ∧ (∀ r ∈ st.2, r.1 ≤ L ∧ r.2.length ≤ L) := by
      intro t; induction t with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, List.length_nil, le_refl, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.length_map, List.length_range, true_and]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        have hjl : j < p.2.length := List.mem_range.mp hj
        refine ⟨by omega, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
        exact hrow_max _ (List.getElem_mem hjl)
      | succ t iht =>
        obtain ⟨h1, h2, h3, h4⟩ := iht
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hstep_size _ t t h1 h2 h3 h4
    rw [List.take_range]
    set st := (List.range (min i p.1)).foldl gf4ElimStep
      ([], (List.range p.2.length).map fun j ↦ (j, p.2.getD j []))
    obtain ⟨h1, h2, h3, h4⟩ := hinv (min i p.1)
    have hbas_enc : (encList encUnary st.1).length ≤ L * (2 * L + 2) :=
      (mnd_encList_unary_le_of_le L st.1 h2).trans (Nat.mul_le_mul_right _ (h1.trans (by omega)))
    have hrows_enc' : (encList encGF4Row st.2).length ≤ L * (2 * (18 * L + 4) + 2) := by
      refine (mnd_encList_le_of_mem_le encGF4Row (18 * L + 4) st.2 fun r hr ↦ ?_).trans
        (Nat.mul_le_mul_right _ (h3.le.trans hrows_len))
      obtain ⟨hr1, hr2⟩ := h4 r hr
      have hr2_enc : (encList encGF4 r.2).length ≤ L * (2 * 4 + 2) :=
        (mnd_encList_le_of_mem_le encGF4 4 r.2 fun x _ ↦ (length_encGF4 x).le).trans
          (Nat.mul_le_mul_right _ hr2)
      simp only [encGF4Row, length_encPair, encUnary_apply, List.length_replicate]
      omega
    have htot : (encGF4St st).length ≤ 2 * (L * (2 * L + 2)) + L * (2 * (18 * L + 4) + 2) + 2 := by
      simp only [encGF4St, length_encPair]
      omega
    have hpoly : 2 * (L * (2 * L + 2)) + L * (2 * (18 * L + 4) + 2) + 2 ≤ 128 * (L + 1) ^ 3 := by
      have : 2 * (L * (2 * L + 2)) + L * (2 * (18 * L + 4) + 2) + 2 +
          (128 * L ^ 3 + 344 * L ^ 2 + 370 * L + 126) = 128 * (L + 1) ^ 3 := by ring
      omega
    exact htot.trans hpoly
  unfold gf4RowBasis
  exact (ComputableInPolyTime.fst (encList encUnary) (encList encGF4Row)).comp hfold

/-- Polynomial-time computability of `gf4Rank`. -/
theorem computableInPolyTime_gf4Rank :
    ComputableInPolyTime (fun p : ℕ × List (List GF4) ↦ gf4Rank p.1 p.2)
      (encPair encUnary (encList (encList encGF4))) encUnary :=
  (ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_gf4RowBasis

end Papers.arxiv_2604_15274
