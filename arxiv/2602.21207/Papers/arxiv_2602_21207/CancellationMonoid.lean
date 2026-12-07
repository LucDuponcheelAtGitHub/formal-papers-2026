module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2602_21207.Preliminaries

/-!
# Ambient Cancellation Monoid and Projection to the Real Line

This module formalizes Section 6.1 (`\label{subsec:ambient-monoid}`) of Jaehwan Kim, *Three-sign
cancellation hypernumber systems and associator curvature* (`arXiv:2602.21207v1`), equipping the
ambient cancellation monoid `K = ℝ × ℝ≥0` (`Papers.«arxiv-2602.21207».CancellationMonoid`, defined
in `Defs.lean`) with its commutative monoid structure, canonical `ℝ × NNReal` bridge equivalence,
and projection homomorphism onto `ℝ`.

## Main declarations

- **Ambient cancellation monoid (`def:ambient-monoid`, `lem:oplus-basic`, `prop:Kamb-assoc`)**:
  - `Papers.«arxiv-2602.21207».CancellationMonoid.instZero`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.instInhabited`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.instAdd`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg`: zero element `(0, 0)`, addition
    `(x, c) + (y, d) = (x + y, c + d + C(x, y))`, and nonnegative-mass constructor.
  - `Papers.«arxiv-2602.21207».CancellationMonoid.zero_def`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.zero_val`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.zero_mass`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.add_def`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.add_val`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.add_mass`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg_def`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg_val`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg_mass`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg_zero_zero`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg_eta`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mkNonneg_add_mkNonneg`: definitional and
    simp/grind API.
  - `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_def`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_apply`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_apply_fst`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_apply_snd`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_symm_apply`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_symm_apply_val`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.equivRealProdNNReal_symm_apply_mass`: canonical
    type equivalence `CancellationMonoid ≃ ℝ × NNReal` with coordinate simp/grind lemmas.
  - `Papers.«arxiv-2602.21207».CancellationMonoid.add_comm`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.zero_add`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.add_zero`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.add_assoc`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.instAddCommMonoid`: commutative monoid
    structure.
- **Projection to the real line (`lem:Kamb-projection`)**:
  - `Papers.«arxiv-2602.21207».CancellationMonoid.proj`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.proj_def`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.proj_apply`: additive monoid homomorphism
    `CancellationMonoid →+ ℝ` taking `u ↦ u.val`.
  - `Papers.«arxiv-2602.21207».CancellationMonoid.proj_surjective`: surjectivity of `proj`.
  - `Papers.«arxiv-2602.21207».CancellationMonoid.proj_eq_zero_iff`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mker_proj`,
    `Papers.«arxiv-2602.21207».CancellationMonoid.mem_mker_proj_iff_exists`: kernel
    characterization `ker proj = {(0, c) : c ≥ 0}`.

## Source correspondence

Mapping against `main_submission_v2.tex`:

- `\label{subsec:ambient-monoid}`: ambient cancellation monoid and real-line projection.
- `\label{def:ambient-monoid}`: `CancellationMonoid`, `CancellationMonoid.instZero`,
  `CancellationMonoid.instInhabited`, `CancellationMonoid.instAdd`, `CancellationMonoid.mkNonneg`,
  `CancellationMonoid.equivRealProdNNReal`.
- `\label{lem:oplus-basic}`: `CancellationMonoid.instAdd` (well-definedness),
  `CancellationMonoid.add_comm`, `CancellationMonoid.zero_add`, `CancellationMonoid.add_zero`.
- `\label{prop:Kamb-assoc}`: `CancellationMonoid.add_assoc`,
  `CancellationMonoid.instAddCommMonoid`.
- `\label{lem:Kamb-projection}`: `CancellationMonoid.proj`, `CancellationMonoid.proj_surjective`,
  `CancellationMonoid.proj_eq_zero_iff`, `CancellationMonoid.mker_proj`,
  `CancellationMonoid.mem_mker_proj_iff_exists`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Ambient Cancellation Monoid -/

namespace CancellationMonoid

/-- Neutral element `0 = (0, 0)` of the ambient cancellation monoid. -/
instance instZero : Zero CancellationMonoid := ⟨⟨0, 0, le_rfl⟩⟩

/-- Default inhabited instance on `CancellationMonoid` given by `0`. -/
instance instInhabited : Inhabited CancellationMonoid := ⟨0⟩

/-- Ambient addition `(x, c) + (y, d) = (x + y, c + d + C(x, y))` accumulating real
cancellation mass. -/
instance instAdd : Add CancellationMonoid where
  add u v :=
    ⟨u.val + v.val, u.mass + v.mass + cancellationMass u.val v.val,
      add_nonneg (add_nonneg u.mass_nonneg v.mass_nonneg) (cancellationMass_nonneg u.val v.val)⟩

/-- Constructor for `CancellationMonoid` from a real value `x` and a nonnegative cancellation
mass `c`. -/
def mkNonneg (x c : ℝ) (hc : 0 ≤ c) : CancellationMonoid := ⟨x, c, hc⟩

/-- Definitional characterization of `0 : CancellationMonoid`. -/
lemma zero_def : (0 : CancellationMonoid) = ⟨0, 0, le_rfl⟩ := rfl

/-- First coordinate of `0 : CancellationMonoid`. -/
@[simp, grind =] theorem zero_val : (0 : CancellationMonoid).val = 0 := rfl

/-- Second coordinate of `0 : CancellationMonoid`. -/
@[simp, grind =] theorem zero_mass : (0 : CancellationMonoid).mass = 0 := rfl

/-- Definitional characterization of addition on `CancellationMonoid`. -/
lemma add_def (u v : CancellationMonoid) :
    u + v = ⟨u.val + v.val, u.mass + v.mass + cancellationMass u.val v.val,
      add_nonneg (add_nonneg u.mass_nonneg v.mass_nonneg) (cancellationMass_nonneg u.val v.val)⟩ :=
  rfl

/-- First coordinate of a sum in `CancellationMonoid`. -/
@[simp, grind =] theorem add_val (u v : CancellationMonoid) : (u + v).val = u.val + v.val := rfl

/-- Second coordinate of a sum in `CancellationMonoid`. -/
@[simp, grind =] theorem add_mass (u v : CancellationMonoid) :
    (u + v).mass = u.mass + v.mass + cancellationMass u.val v.val := rfl

/-- Definitional unfolding of `CancellationMonoid.mkNonneg`. -/
lemma mkNonneg_def (x c : ℝ) (hc : 0 ≤ c) : mkNonneg x c hc = ⟨x, c, hc⟩ := rfl

/-- First coordinate of `mkNonneg x c hc`. -/
@[simp, grind =] theorem mkNonneg_val (x c : ℝ) (hc : 0 ≤ c) : (mkNonneg x c hc).val = x := rfl

/-- Second coordinate of `mkNonneg x c hc`. -/
@[simp, grind =] theorem mkNonneg_mass (x c : ℝ) (hc : 0 ≤ c) : (mkNonneg x c hc).mass = c := rfl

/-- Constructing `mkNonneg` at `(0, 0)` yields `0 : CancellationMonoid`. -/
@[simp, grind =] theorem mkNonneg_zero_zero {hc : 0 ≤ (0 : ℝ)} : mkNonneg 0 0 hc = 0 := rfl

/-- Eta expansion of an element of `CancellationMonoid` via `mkNonneg`. -/
@[simp, grind =] theorem mkNonneg_eta (u : CancellationMonoid) :
    mkNonneg u.val u.mass u.mass_nonneg = u := rfl

/-- Addition of two elements constructed via `mkNonneg`. -/
theorem mkNonneg_add_mkNonneg (x c : ℝ) (hc : 0 ≤ c) (y d : ℝ) (hd : 0 ≤ d) :
    mkNonneg x c hc + mkNonneg y d hd =
      mkNonneg (x + y) (c + d + cancellationMass x y)
        (add_nonneg (add_nonneg hc hd) (cancellationMass_nonneg x y)) := rfl

/-- Canonical equivalence between `CancellationMonoid` and the product type `ℝ × NNReal`. -/
def equivRealProdNNReal : CancellationMonoid ≃ ℝ × NNReal where
  toFun u := (u.val, ⟨u.mass, u.mass_nonneg⟩)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `equivRealProdNNReal` as a function. -/
lemma equivRealProdNNReal_def :
    (equivRealProdNNReal : CancellationMonoid → ℝ × NNReal) =
      fun u ↦ (u.val, ⟨u.mass, u.mass_nonneg⟩) := rfl

/-- Evaluation of `equivRealProdNNReal`. -/
theorem equivRealProdNNReal_apply (u : CancellationMonoid) :
    equivRealProdNNReal u = (u.val, ⟨u.mass, u.mass_nonneg⟩) := rfl

/-- First coordinate of `equivRealProdNNReal u`. -/
@[simp, grind =] theorem equivRealProdNNReal_apply_fst (u : CancellationMonoid) :
    (equivRealProdNNReal u).1 = u.val := rfl

/-- Second coordinate of `equivRealProdNNReal u`. -/
@[simp, grind =] theorem equivRealProdNNReal_apply_snd (u : CancellationMonoid) :
    (equivRealProdNNReal u).2 = ⟨u.mass, u.mass_nonneg⟩ := rfl

/-- Evaluation of `equivRealProdNNReal.symm`. -/
theorem equivRealProdNNReal_symm_apply (p : ℝ × NNReal) :
    equivRealProdNNReal.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- First coordinate of `equivRealProdNNReal.symm p`. -/
@[simp, grind =] theorem equivRealProdNNReal_symm_apply_val (p : ℝ × NNReal) :
    (equivRealProdNNReal.symm p).val = p.1 := rfl

/-- Second coordinate of `equivRealProdNNReal.symm p`. -/
@[simp, grind =] theorem equivRealProdNNReal_symm_apply_mass (p : ℝ × NNReal) :
    (equivRealProdNNReal.symm p).mass = p.2.1 := rfl

/-- Commutativity of addition on `CancellationMonoid`. -/
protected theorem add_comm (u v : CancellationMonoid) : u + v = v + u := by
  ext
  · exact _root_.add_comm u.val v.val
  · simp only [add_mass, _root_.add_comm u.mass v.mass, cancellationMass_comm u.val v.val]

/-- Left additive identity law `0 + u = u` on `CancellationMonoid`. -/
protected theorem zero_add (u : CancellationMonoid) : 0 + u = u := by
  ext
  · simp
  · simp [cancellationMass_zero_left]

/-- Right additive identity law `u + 0 = u` on `CancellationMonoid`. -/
protected theorem add_zero (u : CancellationMonoid) : u + 0 = u := by
  ext
  · simp
  · simp [cancellationMass_zero_right]

/-- Associativity of addition on `CancellationMonoid`, reducing to the cocycle identity for
`cancellationMass`. -/
protected theorem add_assoc (u v w : CancellationMonoid) : u + v + w = u + (v + w) := by
  ext
  · exact _root_.add_assoc u.val v.val w.val
  · simp only [add_mass]
    calc
      u.mass + v.mass + cancellationMass u.val v.val + w.mass +
          cancellationMass (u.val + v.val) w.val
        = u.mass + v.mass + w.mass +
            (cancellationMass u.val v.val + cancellationMass (u.val + v.val) w.val) := by
          simp only [_root_.add_assoc, _root_.add_left_comm]
      _ = u.mass + v.mass + w.mass +
            (cancellationMass v.val w.val + cancellationMass u.val (v.val + w.val)) := by
          rw [cancellationMass_cocycle]
      _ = u.mass + (v.mass + w.mass + cancellationMass v.val w.val) +
            cancellationMass u.val (v.val + w.val) := by
          simp only [_root_.add_assoc]

/-- Commutative monoid structure on `CancellationMonoid`. -/
instance instAddCommMonoid : AddCommMonoid CancellationMonoid where
  add_assoc := CancellationMonoid.add_assoc
  zero_add := CancellationMonoid.zero_add
  add_zero := CancellationMonoid.add_zero
  nsmul := nsmulRec
  add_comm := CancellationMonoid.add_comm

/-! ### 2. Projection to the Real Line -/

/-- Additive monoid homomorphism `CancellationMonoid →+ ℝ` projecting `(x, c)` to its real sum
coordinate `x`. -/
def proj : CancellationMonoid →+ ℝ where
  toFun u := u.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `CancellationMonoid.proj` as a function. -/
lemma proj_def : (proj : CancellationMonoid → ℝ) = fun u ↦ u.val := rfl

/-- Evaluation of `CancellationMonoid.proj`. -/
@[simp, grind =] theorem proj_apply (u : CancellationMonoid) : proj u = u.val := rfl

/-- The projection `CancellationMonoid.proj` is surjective onto `ℝ`. -/
theorem proj_surjective : Function.Surjective proj :=
  fun r ↦ ⟨mkNonneg r 0 le_rfl, rfl⟩

/-- Characterization of `proj u = 0` in terms of `u.val`. -/
theorem proj_eq_zero_iff {u : CancellationMonoid} : proj u = 0 ↔ u.val = 0 :=
  Iff.rfl

/-- The additive kernel of `CancellationMonoid.proj` consists of all elements with zero real
coordinate. -/
theorem mker_proj :
    (AddMonoidHom.mker proj : Set CancellationMonoid) = {u | u.val = 0} := by
  ext u
  simp only [SetLike.mem_coe, AddMonoidHom.mem_mker, proj_apply, Set.mem_ofPred_eq]

/-- Elements in the additive kernel of `CancellationMonoid.proj` are precisely those of the form
`mkNonneg 0 c hc` with `0 ≤ c`. -/
theorem mem_mker_proj_iff_exists {u : CancellationMonoid} :
    u ∈ AddMonoidHom.mker proj ↔ ∃ (c : ℝ) (hc : 0 ≤ c), u = mkNonneg 0 c hc := by
  constructor
  · intro hu
    have hval : u.val = 0 := proj_eq_zero_iff.mp (AddMonoidHom.mem_mker.mp hu)
    exact ⟨u.mass, u.mass_nonneg, CancellationMonoid.ext hval rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact AddMonoidHom.mem_mker.mpr rfl

end CancellationMonoid

end Papers.arxiv_2602_21207

end
