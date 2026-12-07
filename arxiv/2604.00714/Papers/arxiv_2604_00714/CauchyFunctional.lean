module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cauchy Functional Equations on Cones, Bounded Intervals, and Hamel Counterexamples

This module formalizes the functional-equation preliminaries and Hamel-basis tools for
*Characterizations of fractional operators via integral transforms* (`arXiv:2604.00714v2`) by
Daniel Cao Labora and Marc Jornet, proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2604_00714.openCone`, `Papers.arxiv_2604_00714.closedCone`,
  `Papers.arxiv_2604_00714.posOrthant`, `Papers.arxiv_2604_00714.nonnegOrthant`:
  open and closed shifted orthant cones in `Fin n → ℝ` together with openness, closedness, and
  nonemptiness APIs.
* `Papers.arxiv_2604_00714.subsemigroup_closure_eq_sub`: Kuczma's subgroup generation identity
  `(AddSubgroup.closure (S : Set H) : Set H) = (S : Set H) - (S : Set H)` for nonempty additive
  subsemigroups of commutative groups.
* `Papers.arxiv_2604_00714.existsUnique_addMonoidHom_extend`: unique extension of an additive
  homomorphism `S →ₙ+ Y` from a generating subsemigroup `S` of a commutative group `X` into an
  arbitrary (not necessarily commutative) additive group `Y`.
* `Papers.arxiv_2604_00714.existsUnique_additive_linear_extension_openCone`,
  `Papers.arxiv_2604_00714.existsUnique_additive_linear_extension_closedCone`,
  `Papers.arxiv_2604_00714.exists_eq_sum_mul_of_cauchy_openCone`,
  `Papers.arxiv_2604_00714.exists_eq_sum_mul_of_cauchy_closedCone`,
  `Papers.arxiv_2604_00714.exists_eq_mul_of_cauchy_Ioi`,
  `Papers.arxiv_2604_00714.exists_eq_mul_of_cauchy_Ici`: unique continuous additive and
  continuous `ℝ`-linear extensions of maps satisfying the Cauchy functional equation on open or
  closed orthant cones and half-lines, with continuity at a single point.
* `Papers.arxiv_2604_00714.cauchy_Ioi_apply_rat`,
  `Papers.arxiv_2604_00714.cauchy_nonnegOrthant_apply_rat`,
  `Papers.arxiv_2604_00714.cauchy_posOrthant_exists_rat_linear`: rational homogeneity of additive
  maps on `(0, ∞)`, `[0, ∞)^n`, and `(0, ∞)^n` without regularity assumptions.
* `Papers.arxiv_2604_00714.exists_eq_mul_of_cauchy_Ioo`,
  `Papers.arxiv_2604_00714.exists_eq_mul_of_cauchy_Ioo_nat`: linearity of solutions to the
  restricted Cauchy functional equation on `(0, R)` and `(0, n)` that are continuous at one point.
* `Papers.arxiv_2604_00714.eq_mul_one_of_cauchy_Ioi_of_nonneg`,
  `Papers.arxiv_2604_00714.eq_id_of_cauchy_Ioi_of_nonneg_of_map_one`: the Aczél–Erdős theorem
  forcing automatic linearity of nonnegative additive functions on `(0, ∞)`.
* `Papers.arxiv_2604_00714.exists_hamel_rat_hom_pi`: existence of an additive homomorphism
  `φ : ℝ →+ ℚ` summing coordinates in a Hamel basis of `ℝ` over `ℚ` containing `π` and `π + 1`,
  vanishing on `ℚ`, taking value `1` at `π` and `π + 1`, and making `α ↦ 2 ^ φ(α)` discontinuous
  on `(0, ∞)`.

## Source correspondence

* Section 1.2, Lemma 1.1 (`main.tex` lines 123–125): `subsemigroup_closure_eq_sub`.
* Section 1.2, Lemma 1.2, `\label{lem_Ku}` (`main.tex` lines 127–130):
  `existsUnique_addMonoidHom_extend`.
* Section 1.2, Corollary 1.3, `\label{linear}` (`main.tex` lines 132–135):
  `openConeSubsemigroup`, `closedConeSubsemigroup`, `closure_openCone_eq_top`,
  `closure_closedCone_eq_top`, `existsUnique_additive_linear_extension_openCone`,
  `existsUnique_additive_linear_extension_closedCone`,
  `existsUnique_additive_linear_extension_openCone_pi`,
  `existsUnique_additive_linear_extension_closedCone_pi`,
  `exists_eq_sum_mul_of_cauchy_openCone`, `exists_eq_sum_mul_of_cauchy_closedCone`,
  `exists_eq_mul_of_cauchy_Ioi`, `exists_eq_mul_of_cauchy_Ici`.
* Section 1.2, Lemma 1.4, `\label{cfr}` (`main.tex` lines 137–155):
  `exists_eq_mul_of_cauchy_Ioo`, `exists_eq_mul_of_cauchy_Ioo_nat`.
* Section 2, Hamel-basis counterexample construction (`main.tex` lines 210–218):
  `exists_hamel_rat_hom_pi`.
* Section 2, Theorem 2.4 & Aczél–Erdős discussion (`main.tex` lines 228–243):
  `eq_mul_one_of_cauchy_Ioi_of_nonneg`, `eq_id_of_cauchy_Ioi_of_nonneg_of_map_one`.
* Section 4, Remark 4.4, `\label{rm_QQ}` (`main.tex` lines 329–331):
  `cauchy_Ioi_apply_rat`, `cauchy_nonnegOrthant_apply_rat`, `cauchy_posOrthant_exists_rat_linear`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2604_00714

/-! ### Shifted Orthant Cones in `Fin n → ℝ` -/

/-- The open shifted orthant cone `∏_{j=1}^n (a_j, ∞)` in `Fin n → ℝ`. -/
def openCone {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∀ j, a j < x j}

/-- Definitional expansion of `openCone`. -/
theorem openCone_def {n : ℕ} (a : Fin n → ℝ) : openCone a = {x | ∀ j, a j < x j} := rfl

/-- Membership characterization for `openCone`. -/
@[simp, grind =]
theorem mem_openCone_iff {n : ℕ} {a x : Fin n → ℝ} : x ∈ openCone a ↔ ∀ j, a j < x j := Iff.rfl

/-- Every open shifted orthant cone `openCone a` is an open subset of `Fin n → ℝ`. -/
theorem isOpen_openCone {n : ℕ} (a : Fin n → ℝ) : IsOpen (openCone a) := by
  have heq : openCone a = ⋂ j : Fin n, {x : Fin n → ℝ | a j < x j} := by ext x; simp
  exact heq ▸ isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

/-- Every open shifted orthant cone `openCone a` is nonempty. -/
theorem openCone_nonempty {n : ℕ} (a : Fin n → ℝ) : (openCone a).Nonempty :=
  ⟨fun j ↦ a j + 1, fun j ↦ lt_add_one (a j)⟩

/-- The closed shifted orthant cone `∏_{j=1}^n [a_j, ∞)` in `Fin n → ℝ`. -/
def closedCone {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∀ j, a j ≤ x j}

/-- Definitional expansion of `closedCone`. -/
theorem closedCone_def {n : ℕ} (a : Fin n → ℝ) : closedCone a = {x | ∀ j, a j ≤ x j} := rfl

/-- Membership characterization for `closedCone`. -/
@[simp, grind =]
theorem mem_closedCone_iff {n : ℕ} {a x : Fin n → ℝ} : x ∈ closedCone a ↔ ∀ j, a j ≤ x j := Iff.rfl

/-- Every closed shifted orthant cone `closedCone a` is a closed subset of `Fin n → ℝ`. -/
theorem isClosed_closedCone {n : ℕ} (a : Fin n → ℝ) : IsClosed (closedCone a) := by
  have heq : closedCone a = ⋂ j : Fin n, {x : Fin n → ℝ | a j ≤ x j} := by ext x; simp
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

/-- Every closed shifted orthant cone `closedCone a` is nonempty. -/
theorem closedCone_nonempty {n : ℕ} (a : Fin n → ℝ) : (closedCone a).Nonempty :=
  ⟨a, fun _ ↦ le_rfl⟩

/-- The open shifted cone `openCone a` is contained in `closedCone a`. -/
theorem openCone_subset_closedCone {n : ℕ} (a : Fin n → ℝ) : openCone a ⊆ closedCone a :=
  fun _ hx j ↦ (hx j).le

/-- The strictly positive orthant `(0, ∞)^n` in `Fin n → ℝ`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := openCone 0

/-- Definitional expansion of `posOrthant`. -/
theorem posOrthant_def (n : ℕ) : posOrthant n = openCone 0 := rfl

/-- Membership characterization for `posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : Fin n → ℝ} : x ∈ posOrthant n ↔ ∀ j, 0 < x j := by
  simp [posOrthant]

/-- The strictly positive orthant `posOrthant n` is open in `Fin n → ℝ`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := isOpen_openCone 0

/-- The strictly positive orthant `posOrthant n` is nonempty. -/
theorem posOrthant_nonempty (n : ℕ) : (posOrthant n).Nonempty := openCone_nonempty 0

/-- The nonnegative orthant `[0, ∞)^n` in `Fin n → ℝ`. -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := closedCone 0

/-- Definitional expansion of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = closedCone 0 := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : Fin n → ℝ} : x ∈ nonnegOrthant n ↔ ∀ j, 0 ≤ x j := by
  simp [nonnegOrthant]

/-- The nonnegative orthant `nonnegOrthant n` is closed in `Fin n → ℝ`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := isClosed_closedCone 0

/-- The nonnegative orthant `nonnegOrthant n` is nonempty. -/
theorem nonnegOrthant_nonempty (n : ℕ) : (nonnegOrthant n).Nonempty := closedCone_nonempty 0

/-! ### Subgroup Generation and Additive Extension from Subsemigroups -/

/-- If `S` is a nonempty additive subsemigroup of a commutative group `H`, then the additive
subgroup generated by `S` has carrier `(S : Set H) - (S : Set H)`. -/
theorem subsemigroup_closure_eq_sub {H : Type*} [AddCommGroup H] (S : AddSubsemigroup H)
    (hS : (S : Set H).Nonempty) :
    (AddSubgroup.closure (S : Set H) : Set H) = (S : Set H) - (S : Set H) := by
  obtain ⟨s₀, hs₀⟩ := hS
  let G : AddSubgroup H :=
    { carrier := (S : Set H) - (S : Set H)
      zero_mem' := ⟨s₀, hs₀, s₀, hs₀, sub_self s₀⟩
      add_mem' := by
        rintro _ _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        refine ⟨s₁ + t₁, S.add_mem hs₁ ht₁, s₂ + t₂, S.add_mem hs₂ ht₂, ?_⟩
        change (s₁ + t₁) - (s₂ + t₂) = (s₁ - s₂) + (t₁ - t₂); abel
      neg_mem' := by
        rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        exact ⟨s₂, hs₂, s₁, hs₁, (neg_sub s₁ s₂).symm⟩ }
  apply Subset.antisymm
  · have hle : AddSubgroup.closure (S : Set H) ≤ G :=
      (AddSubgroup.closure_le G).mpr fun s hs ↦
        ⟨s + s₀, S.add_mem hs hs₀, s₀, hs₀, add_sub_cancel_right s s₀⟩
    exact hle
  · rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact sub_mem (AddSubgroup.subset_closure hs₁) (AddSubgroup.subset_closure hs₂)

private lemma addGroup_comm_neg_right {Y : Type*} [AddGroup Y] {u v : Y} (h : u + v = v + u) :
    u + -v = -v + u := by
  calc
    u + -v = (-v + v) + u + -v := by simp
    _ = -v + (v + u) + -v := by rw [add_assoc (-v) v u]
    _ = -v + (u + v) + -v := by rw [← h]
    _ = -v + u + (v + -v) := by simp [add_assoc]
    _ = -v + u := by simp

private lemma addGroup_comm_neg_neg {Y : Type*} [AddGroup Y] {u v : Y} (h : u + v = v + u) :
    -u + -v = -v + -u :=
  addGroup_comm_neg_right (addGroup_comm_neg_right h.symm).symm

/-- Every additive homomorphism `g : S →ₙ+ Y` from a generating subsemigroup `S` of a commutative
group `X` into an arbitrary additive group `Y` admits a unique additive homomorphism extension
`f : X →+ Y` satisfying `∀ s : S, f s = g s`. -/
theorem existsUnique_addMonoidHom_extend {X Y : Type*} [AddCommGroup X] [AddGroup Y]
    (S : AddSubsemigroup X) (hS : AddSubgroup.closure (S : Set X) = ⊤) (g : S →ₙ+ Y) :
    ∃! f : X →+ Y, ∀ s : S, f s = g s := by
  by_cases hne : (S : Set X).Nonempty
  · have hcov : ∀ x : X, ∃ p : S × S, (p.1 : X) - (p.2 : X) = x := fun x ↦ by
      have hx : x ∈ ((AddSubgroup.closure (S : Set X) : AddSubgroup X) : Set X) := by
        rw [hS]; trivial
      rw [subsemigroup_closure_eq_sub S hne] at hx
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hx
      exact ⟨(⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩), rfl⟩
    have hcomm : ∀ a b : S, g a + g b = g b + g a := fun a b ↦ by
      rw [← map_add, ← map_add]
      exact congrArg g (Subtype.ext (add_comm (a : X) (b : X)))
    have hwd : ∀ s₁ s₂ s₃ s₄ : S, (s₁ : X) - (s₂ : X) = (s₃ : X) - (s₄ : X) →
        g s₁ - g s₂ = g s₃ - g s₄ := fun s₁ s₂ s₃ s₄ heq ↦ by
      have hsum : s₁ + s₄ = s₃ + s₂ := Subtype.ext (by
        change (s₁ : X) + (s₄ : X) = (s₃ : X) + (s₂ : X)
        exact sub_eq_sub_iff_add_eq_add.mp heq)
      have hg : g s₁ + g s₄ = g s₃ + g s₂ := by rw [← map_add, ← map_add, hsum]
      calc
        g s₁ - g s₂ = g s₁ + (g s₄ + -g s₄) + -g s₂ := by simp [sub_eq_add_neg]
        _ = (g s₁ + g s₄) + -g s₄ + -g s₂ := by simp [add_assoc]
        _ = (g s₃ + g s₂) + -g s₄ + -g s₂ := by rw [hg]
        _ = g s₃ + (g s₂ + (-g s₄ + -g s₂)) := by simp [add_assoc]
        _ = g s₃ + (g s₂ + (-g s₂ + -g s₄)) := by rw [addGroup_comm_neg_neg (hcomm s₄ s₂)]
        _ = g s₃ + ((g s₂ + -g s₂) + -g s₄) := by rw [← add_assoc (g s₂) (-g s₂) (-g s₄)]
        _ = g s₃ - g s₄ := by simp [sub_eq_add_neg]
    let rep : X → S × S := fun x ↦ Classical.choose (hcov x)
    have hrep : ∀ x : X, ((rep x).1 : X) - ((rep x).2 : X) = x :=
      fun x ↦ Classical.choose_spec (hcov x)
    have hf_eq : ∀ (x : X) (s₁ s₂ : S), (s₁ : X) - (s₂ : X) = x →
        g (rep x).1 - g (rep x).2 = g s₁ - g s₂ :=
      fun x s₁ s₂ hx ↦ hwd (rep x).1 (rep x).2 s₁ s₂ ((hrep x).trans hx.symm)
    obtain ⟨x₀, hx₀⟩ := hne
    let s₀ : S := ⟨x₀, hx₀⟩
    let f : X →+ Y :=
      { toFun := fun x ↦ g (rep x).1 - g (rep x).2
        map_zero' := by rw [hf_eq 0 s₀ s₀ (sub_self x₀), sub_self]
        map_add' := fun x z ↦ by
          set s₁ := (rep x).1; set s₂ := (rep x).2; set t₁ := (rep z).1; set t₂ := (rep z).2
          have hxz : ((s₁ + t₁ : S) : X) - ((s₂ + t₂ : S) : X) = x + z := by
            change ((s₁ : X) + (t₁ : X)) - ((s₂ : X) + (t₂ : X)) = x + z
            rw [← hrep x, ← hrep z]; abel
          rw [hf_eq (x + z) (s₁ + t₁) (s₂ + t₂) hxz]
          calc
            g (s₁ + t₁) - g (s₂ + t₂) = (g s₁ + g t₁) + (-g t₂ + -g s₂) := by
              rw [map_add, map_add, sub_eq_add_neg, neg_add_rev]
            _ = g s₁ + (g t₁ + (-g t₂ + -g s₂)) := by simp [add_assoc]
            _ = g s₁ + (g t₁ + (-g s₂ + -g t₂)) := by rw [addGroup_comm_neg_neg (hcomm t₂ s₂)]
            _ = g s₁ + ((g t₁ + -g s₂) + -g t₂) := by simp [add_assoc]
            _ = g s₁ + ((-g s₂ + g t₁) + -g t₂) := by rw [addGroup_comm_neg_right (hcomm t₁ s₂)]
            _ = (g s₁ - g s₂) + (g t₁ - g t₂) := by simp [sub_eq_add_neg, add_assoc] }
    have hf_on_S : ∀ s : S, f s = g s := fun s ↦ by
      have hs : ((s + s : S) : X) - (s : X) = (s : X) := add_sub_cancel_right (s : X) (s : X)
      change g (rep s).1 - g (rep s).2 = g s
      rw [hf_eq s (s + s) s hs, map_add, add_sub_cancel_right]
    refine ⟨f, hf_on_S, fun f' hf' ↦ ?_⟩
    ext x
    rw [← hrep x, map_sub, map_sub, hf', hf', ← hf_on_S, ← hf_on_S]
  · have hemp : (S : Set X) = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hbot : (⊤ : AddSubgroup X) = ⊥ := by rw [← hS, hemp, AddSubgroup.closure_empty]
    have hx0 : ∀ x : X, x = 0 := fun x ↦ AddSubgroup.mem_bot.mp (hbot ▸ trivial)
    refine ⟨0, fun s ↦ ?_, fun f' _ ↦ ?_⟩
    · exfalso; have hs : (s : X) ∈ (S : Set X) := s.2; rw [hemp] at hs; exact hs
    · ext x; rw [hx0 x, map_zero, AddMonoidHom.zero_apply]

/-! ### Subsemigroup Structure and Continuity-to-Linearity on Shifted Orthant Cones -/

/-- When `∀ j, 0 ≤ a j`, the open shifted orthant cone `openCone a` is an additive subsemigroup of
`Fin n → ℝ`. -/
def openConeSubsemigroup {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    AddSubsemigroup (Fin n → ℝ) where
  carrier := openCone a
  add_mem' hx hy j := by change a j < _ + _; linarith [hx j, hy j, ha j]

/-- Underlying set of `openConeSubsemigroup`. -/
@[simp, grind =]
theorem coe_openConeSubsemigroup {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (openConeSubsemigroup ha : Set (Fin n → ℝ)) = openCone a := rfl

/-- Membership characterization for `openConeSubsemigroup`. -/
@[simp, grind =]
theorem mem_openConeSubsemigroup_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {x : Fin n → ℝ} : x ∈ openConeSubsemigroup ha ↔ x ∈ openCone a := Iff.rfl

/-- When `∀ j, 0 ≤ a j`, the closed shifted orthant cone `closedCone a` is an additive subsemigroup
of `Fin n → ℝ`. -/
def closedConeSubsemigroup {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    AddSubsemigroup (Fin n → ℝ) where
  carrier := closedCone a
  add_mem' hx hy j := by change a j ≤ _ + _; linarith [hx j, hy j, ha j]

/-- Underlying set of `closedConeSubsemigroup`. -/
@[simp, grind =]
theorem coe_closedConeSubsemigroup {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (closedConeSubsemigroup ha : Set (Fin n → ℝ)) = closedCone a := rfl

/-- Membership characterization for `closedConeSubsemigroup`. -/
@[simp, grind =]
theorem mem_closedConeSubsemigroup_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {x : Fin n → ℝ} : x ∈ closedConeSubsemigroup ha ↔ x ∈ closedCone a := Iff.rfl

/-- Every open shifted orthant cone `openCone a` generates the full additive group `Fin n → ℝ`. -/
theorem closure_openCone_eq_top {n : ℕ} (a : Fin n → ℝ) :
    AddSubgroup.closure (openCone a) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let s₂ : Fin n → ℝ := fun j ↦ max (a j + 1) (a j + 1 - x j)
  let s₁ : Fin n → ℝ := fun j ↦ x j + s₂ j
  have hs₂ : s₂ ∈ openCone a := fun j ↦ lt_of_lt_of_le (lt_add_one (a j)) (le_max_left _ _)
  have hs₁ : s₁ ∈ openCone a := fun j ↦ by
    have hle : a j + 1 - x j ≤ s₂ j := le_max_right _ _
    dsimp [s₁]; linarith
  have hsub : s₁ - s₂ = x := funext fun j ↦ add_sub_cancel_right (x j) (s₂ j)
  exact hsub ▸ sub_mem (AddSubgroup.subset_closure hs₁) (AddSubgroup.subset_closure hs₂)

/-- Every closed shifted orthant cone `closedCone a` generates the full additive group
`Fin n → ℝ`. -/
theorem closure_closedCone_eq_top {n : ℕ} (a : Fin n → ℝ) :
    AddSubgroup.closure (closedCone a) = ⊤ := by
  rw [eq_top_iff, ← closure_openCone_eq_top a]
  exact AddSubgroup.closure_mono (openCone_subset_closedCone a)

/-- The subsemigroup `openConeSubsemigroup ha` generates `Fin n → ℝ` as an additive group. -/
theorem closure_openConeSubsemigroup_eq_top {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    AddSubgroup.closure (openConeSubsemigroup ha : Set (Fin n → ℝ)) = ⊤ :=
  closure_openCone_eq_top a

/-- The subsemigroup `closedConeSubsemigroup ha` generates `Fin n → ℝ` as an additive group. -/
theorem closure_closedConeSubsemigroup_eq_top {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    AddSubgroup.closure (closedConeSubsemigroup ha : Set (Fin n → ℝ)) = ⊤ :=
  closure_closedCone_eq_top a

private lemma addMonoidHom_rat_smul_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℝ →+ E) (q : ℚ) : φ (q : ℝ) = (q : ℝ) • φ 1 := by
  have hint : ∀ z : ℤ, φ (z : ℝ) = (z : ℝ) • φ 1 := fun z ↦ by
    have hz1 : φ (z • (1 : ℝ)) = z • φ 1 := map_zsmul φ z 1
    rwa [zsmul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul ℝ] at hz1
  have hden_ne : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.pos).ne'
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hden_ne]
  have hq1 : (q.den : ℝ) • φ (q : ℝ) = φ (q.num : ℝ) := by
    rw [Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul]
    congr 1; simpa [nsmul_eq_mul] using hmul
  calc
    φ (q : ℝ) = (q.den : ℝ)⁻¹ • ((q.den : ℝ) • φ (q : ℝ)) :=
      (inv_smul_smul₀ hden_ne (φ (q : ℝ))).symm
    _ = (q.den : ℝ)⁻¹ • φ (q.num : ℝ) := by rw [hq1]
    _ = (q.den : ℝ)⁻¹ • ((q.num : ℝ) • φ 1) := by rw [hint q.num]
    _ = ((q.den : ℝ)⁻¹ * (q.num : ℝ)) • φ 1 := smul_smul _ _ _
    _ = (q : ℝ) • φ 1 := by rw [Rat.cast_def, inv_mul_eq_div]

private lemma continuous_and_continuousLinearMap_of_continuousAt {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V →+ E) (hcont : ∃ x₀ : V, ContinuousAt f x₀) :
    Continuous f ∧ ∃ L : V →L[ℝ] E, ∀ x, f x = L x := by
  obtain ⟨x₀, hx₀⟩ := hcont
  have h0 : ContinuousAt f 0 := by
    have hf_add : ContinuousAt (fun u : V ↦ f (x₀ + u)) 0 :=
      ContinuousAt.comp (by simpa using hx₀) (continuousAt_const.add continuousAt_id)
    have hcomp : ContinuousAt (fun u : V ↦ f (x₀ + u) - f x₀) 0 := hf_add.sub continuousAt_const
    have heq : (fun u : V ↦ f (x₀ + u) - f x₀) = f := by ext u; rw [map_add, add_sub_cancel_left]
    rwa [heq] at hcomp
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ by
    have hf_sub : ContinuousAt (fun z : V ↦ f (z - y)) y :=
      ContinuousAt.comp (by simpa using h0) (continuousAt_id.sub continuousAt_const)
    have hcomp : ContinuousAt (fun z : V ↦ f y + f (z - y)) y := continuousAt_const.add hf_sub
    have heq : (fun z : V ↦ f y + f (z - y)) = f := by ext z; rw [← map_add, add_sub_cancel]
    rwa [heq] at hcomp
  have hsmul : ∀ (r : ℝ) (x : V), f (r • x) = r • f x := fun r x ↦ by
    let φ : ℝ →+ E :=
      { toFun := fun t ↦ f (t • x)
        map_zero' := by simp
        map_add' := fun s t ↦ by rw [add_smul, map_add] }
    have hφ_cont : Continuous φ := hf_cont.comp (continuous_id.smul continuous_const)
    have hψ_cont : Continuous (fun t : ℝ ↦ t • f x) := continuous_id.smul continuous_const
    have hrat : ∀ q : ℚ, φ (q : ℝ) = (q : ℝ) • f x := fun q ↦ by
      simpa [φ] using addMonoidHom_rat_smul_real φ q
    exact congrFun (DenseRange.equalizer Rat.denseRange_cast hφ_cont hψ_cont (funext hrat)) r
  let L₀ : V →ₗ[ℝ] E := { toAddHom := f.toAddHom, map_smul' := hsmul }
  exact ⟨hf_cont, ⟨{ toLinearMap := L₀, cont := hf_cont }, fun _ ↦ rfl⟩⟩

/-- Any additive map `h : (Fin n → ℝ) → E` on `openCone a` (`∀ j, 0 ≤ a j`) into a real normed
space `E` that is continuous within `openCone a` at a single point admits a unique additive
extension `f : (Fin n → ℝ) →+ E` continuous at some point, and this extension is realized by a
continuous `ℝ`-linear map `L : (Fin n → ℝ) →L[ℝ] E`. -/
theorem existsUnique_additive_linear_extension_openCone {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {h : (Fin n → ℝ) → E}
    (hadd : ∀ x ∈ openCone a, ∀ y ∈ openCone a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ openCone a, ContinuousWithinAt h (openCone a) x₀) :
    (∃! f : (Fin n → ℝ) →+ E, (∃ x, ContinuousAt f x) ∧ ∀ x ∈ openCone a, f x = h x) ∧
      ∃ L : (Fin n → ℝ) →L[ℝ] E,
        (∀ x ∈ openCone a, h x = L x) ∧
          ∀ f : (Fin n → ℝ) →+ E, (∀ x ∈ openCone a, f x = h x) → ∀ x, f x = L x := by
  let S := openConeSubsemigroup ha
  let g : S →ₙ+ E := { toFun := fun s ↦ h s.1, map_add' := fun s t ↦ hadd s.1 s.2 t.1 t.2 }
  obtain ⟨f, hf_ext, hf_uniq⟩ :=
    existsUnique_addMonoidHom_extend S (closure_openConeSubsemigroup_eq_top ha) g
  have hf_cone : ∀ x ∈ openCone a, f x = h x := fun x hx ↦ hf_ext ⟨x, hx⟩
  obtain ⟨x₀, hx₀, hx₀_cont⟩ := hcont
  have hx₀_nhds : openCone a ∈ 𝓝 x₀ := (isOpen_openCone a).mem_nhds hx₀
  have hf_contAt : ContinuousAt f x₀ :=
    (hx₀_cont.continuousAt hx₀_nhds).congr
      (eventuallyEq_of_mem hx₀_nhds fun x hx ↦ (hf_cone x hx).symm)
  obtain ⟨_, L, hL⟩ := continuous_and_continuousLinearMap_of_continuousAt f ⟨x₀, hf_contAt⟩
  refine ⟨⟨f, ⟨⟨x₀, hf_contAt⟩, hf_cone⟩, fun f' ⟨_, hf'_cone⟩ ↦
    hf_uniq f' fun s ↦ hf'_cone s.1 s.2⟩, L, fun x hx ↦ ?_, fun f' hf'_cone x ↦ ?_⟩
  · rw [← hf_cone x hx, hL x]
  · rw [hf_uniq f' fun s ↦ hf'_cone s.1 s.2, hL x]

/-- Any additive map `h : (Fin n → ℝ) → E` on `closedCone a` (`∀ j, 0 ≤ a j`) into a real normed
space `E` that is continuous within `closedCone a` at a single point (possibly on the boundary)
admits a unique additive extension `f : (Fin n → ℝ) →+ E` continuous at some point, and this
extension is realized by a continuous `ℝ`-linear map `L : (Fin n → ℝ) →L[ℝ] E`. -/
theorem existsUnique_additive_linear_extension_closedCone {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {h : (Fin n → ℝ) → E}
    (hadd : ∀ x ∈ closedCone a, ∀ y ∈ closedCone a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ closedCone a, ContinuousWithinAt h (closedCone a) x₀) :
    (∃! f : (Fin n → ℝ) →+ E, (∃ x, ContinuousAt f x) ∧ ∀ x ∈ closedCone a, f x = h x) ∧
      ∃ L : (Fin n → ℝ) →L[ℝ] E,
        (∀ x ∈ closedCone a, h x = L x) ∧
          ∀ f : (Fin n → ℝ) →+ E, (∀ x ∈ closedCone a, f x = h x) → ∀ x, f x = L x := by
  let S := closedConeSubsemigroup ha
  let g : S →ₙ+ E := { toFun := fun s ↦ h s.1, map_add' := fun s t ↦ hadd s.1 s.2 t.1 t.2 }
  obtain ⟨f, hf_ext, hf_uniq⟩ :=
    existsUnique_addMonoidHom_extend S (closure_closedConeSubsemigroup_eq_top ha) g
  have hf_cone : ∀ x ∈ closedCone a, f x = h x := fun x hx ↦ hf_ext ⟨x, hx⟩
  obtain ⟨x₀, hx₀, hx₀_cont⟩ := hcont
  let posPart : (Fin n → ℝ) → Fin n → ℝ := fun u j ↦ max (u j) 0
  let negPart : (Fin n → ℝ) → Fin n → ℝ := fun u j ↦ max (-u j) 0
  have hpos_cont : Continuous posPart :=
    continuous_pi fun j ↦ (continuous_apply j).max continuous_const
  have hneg_cont : Continuous negPart :=
    continuous_pi fun j ↦ (continuous_apply j).neg.max continuous_const
  have hpos_zero : posPart 0 = 0 := by ext j; simp [posPart]
  have hneg_zero : negPart 0 = 0 := by ext j; simp [negPart]
  have hx₀_pos_mem : ∀ u, x₀ + posPart u ∈ closedCone a := fun u j ↦ by
    linarith [hx₀ j, le_max_right (u j) 0, Pi.add_apply x₀ (posPart u) j]
  have hx₀_neg_mem : ∀ u, x₀ + negPart u ∈ closedCone a := fun u j ↦ by
    linarith [hx₀ j, le_max_right (-u j) 0, Pi.add_apply x₀ (negPart u) j]
  have hdecomp : ∀ u : Fin n → ℝ, posPart u - negPart u = u := fun u ↦ by
    ext j; change max (u j) 0 - max (-u j) 0 = u j
    rcases le_total 0 (u j) with hj | hj
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
  have hf_decomp : ∀ u : Fin n → ℝ,
      f u = (h (x₀ + posPart u) - h x₀) - (h (x₀ + negPart u) - h x₀) := fun u ↦ by
    have hfp : f (posPart u) = h (x₀ + posPart u) - h x₀ := by
      rw [← hf_cone (x₀ + posPart u) (hx₀_pos_mem u), ← hf_cone x₀ hx₀, map_add,
        add_sub_cancel_left]
    have hfn : f (negPart u) = h (x₀ + negPart u) - h x₀ := by
      rw [← hf_cone (x₀ + negPart u) (hx₀_neg_mem u), ← hf_cone x₀ hx₀, map_add,
        add_sub_cancel_left]
    conv_lhs => rw [← hdecomp u]
    rw [map_sub, hfp, hfn]
  have htend_pos : Tendsto (fun u ↦ h (x₀ + posPart u) - h x₀) (𝓝 0) (𝓝 0) := by
    have h_in : Tendsto (fun u ↦ x₀ + posPart u) (𝓝 0) (𝓝[closedCone a] x₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hx₀_pos_mem)
      have hc : Continuous (fun u ↦ x₀ + posPart u) := continuous_const.add hpos_cont
      have ht := hc.continuousAt (x := 0).tendsto
      rwa [hpos_zero, add_zero] at ht
    simpa [sub_self] using (hx₀_cont.tendsto.comp h_in).sub_const (h x₀)
  have htend_neg : Tendsto (fun u ↦ h (x₀ + negPart u) - h x₀) (𝓝 0) (𝓝 0) := by
    have h_in : Tendsto (fun u ↦ x₀ + negPart u) (𝓝 0) (𝓝[closedCone a] x₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hx₀_neg_mem)
      have hc : Continuous (fun u ↦ x₀ + negPart u) := continuous_const.add hneg_cont
      have ht := hc.continuousAt (x := 0).tendsto
      rwa [hneg_zero, add_zero] at ht
    simpa [sub_self] using (hx₀_cont.tendsto.comp h_in).sub_const (h x₀)
  have hf_contAt0 : ContinuousAt f 0 := by
    rw [ContinuousAt, map_zero]
    have hsub := htend_pos.sub htend_neg
    rw [sub_zero] at hsub
    exact hsub.congr fun u ↦ (hf_decomp u).symm
  obtain ⟨_, L, hL⟩ := continuous_and_continuousLinearMap_of_continuousAt f ⟨0, hf_contAt0⟩
  refine ⟨⟨f, ⟨⟨0, hf_contAt0⟩, hf_cone⟩, fun f' ⟨_, hf'_cone⟩ ↦
    hf_uniq f' fun s ↦ hf'_cone s.1 s.2⟩, L, fun x hx ↦ ?_, fun f' hf'_cone x ↦ ?_⟩
  · rw [← hf_cone x hx, hL x]
  · rw [hf_uniq f' fun s ↦ hf'_cone s.1 s.2, hL x]

/-- Euclidean codomain specialization (`(Fin n → ℝ) → (Fin n → ℝ)`) of the unique continuous
additive and `ℝ`-linear extension theorem on `openCone a`. -/
theorem existsUnique_additive_linear_extension_openCone_pi {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) {h : (Fin n → ℝ) → Fin n → ℝ}
    (hadd : ∀ x ∈ openCone a, ∀ y ∈ openCone a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ openCone a, ContinuousWithinAt h (openCone a) x₀) :
    (∃! f : (Fin n → ℝ) →+ Fin n → ℝ, (∃ x, ContinuousAt f x) ∧ ∀ x ∈ openCone a, f x = h x) ∧
      ∃ L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
        (∀ x ∈ openCone a, h x = L x) ∧
          ∀ f : (Fin n → ℝ) →+ Fin n → ℝ, (∀ x ∈ openCone a, f x = h x) → ∀ x, f x = L x :=
  existsUnique_additive_linear_extension_openCone ha hadd hcont

/-- Euclidean codomain specialization (`(Fin n → ℝ) → (Fin n → ℝ)`) of the unique continuous
additive and `ℝ`-linear extension theorem on `closedCone a`. -/
theorem existsUnique_additive_linear_extension_closedCone_pi {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) {h : (Fin n → ℝ) → Fin n → ℝ}
    (hadd : ∀ x ∈ closedCone a, ∀ y ∈ closedCone a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ closedCone a, ContinuousWithinAt h (closedCone a) x₀) :
    (∃! f : (Fin n → ℝ) →+ Fin n → ℝ, (∃ x, ContinuousAt f x) ∧ ∀ x ∈ closedCone a, f x = h x) ∧
      ∃ L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
        (∀ x ∈ closedCone a, h x = L x) ∧
          ∀ f : (Fin n → ℝ) →+ Fin n → ℝ, (∀ x ∈ closedCone a, f x = h x) → ∀ x, f x = L x :=
  existsUnique_additive_linear_extension_closedCone ha hadd hcont

private lemma pi_eq_sum_single {n : ℕ} (x : Fin n → ℝ) :
    x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- Scalar dot-product representation for solutions of the Cauchy functional equation on
`openCone a` (`∀ j, 0 ≤ a j`) that are continuous at one point. -/
theorem exists_eq_sum_mul_of_cauchy_openCone {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {h : (Fin n → ℝ) → ℝ}
    (hadd : ∀ x ∈ openCone a, ∀ y ∈ openCone a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ openCone a, ContinuousWithinAt h (openCone a) x₀) :
    ∃ d : Fin n → ℝ, ∀ x ∈ openCone a, h x = ∑ j, d j * x j := by
  obtain ⟨_, L, hL_cone, _⟩ := existsUnique_additive_linear_extension_openCone ha hadd hcont
  refine ⟨fun j ↦ L (Pi.single j 1), fun x hx ↦ ?_⟩
  rw [hL_cone x hx]
  conv_lhs => rw [pi_eq_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

/-- Scalar dot-product representation for solutions of the Cauchy functional equation on
`closedCone a` (`∀ j, 0 ≤ a j`) that are continuous at one point. -/
theorem exists_eq_sum_mul_of_cauchy_closedCone {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {h : (Fin n → ℝ) → ℝ}
    (hadd : ∀ x ∈ closedCone a, ∀ y ∈ closedCone a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ closedCone a, ContinuousWithinAt h (closedCone a) x₀) :
    ∃ d : Fin n → ℝ, ∀ x ∈ closedCone a, h x = ∑ j, d j * x j := by
  obtain ⟨_, L, hL_cone, _⟩ := existsUnique_additive_linear_extension_closedCone ha hadd hcont
  refine ⟨fun j ↦ L (Pi.single j 1), fun x hx ↦ ?_⟩
  rw [hL_cone x hx]
  conv_lhs => rw [pi_eq_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

/-- Scalar dot-product representation for solutions of the Cauchy functional equation on the
positive orthant `posOrthant n` that are continuous at one point. -/
theorem exists_eq_sum_mul_of_cauchy_posOrthant {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hadd : ∀ x ∈ posOrthant n, ∀ y ∈ posOrthant n, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ posOrthant n, ContinuousWithinAt h (posOrthant n) x₀) :
    ∃ d : Fin n → ℝ, ∀ x ∈ posOrthant n, h x = ∑ j, d j * x j :=
  exists_eq_sum_mul_of_cauchy_openCone (fun _ ↦ le_rfl) hadd hcont

/-- Scalar dot-product representation for solutions of the Cauchy functional equation on the
nonnegative orthant `nonnegOrthant n` that are continuous at one point. -/
theorem exists_eq_sum_mul_of_cauchy_nonnegOrthant {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hadd : ∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ nonnegOrthant n, ContinuousWithinAt h (nonnegOrthant n) x₀) :
    ∃ d : Fin n → ℝ, ∀ x ∈ nonnegOrthant n, h x = ∑ j, d j * x j :=
  exists_eq_sum_mul_of_cauchy_closedCone (fun _ ↦ le_rfl) hadd hcont

/-- One-dimensional specialization on `(a, ∞)` (`0 ≤ a`): any function `h : ℝ → ℝ` additive on
`Set.Ioi a` and continuous within `Set.Ioi a` at one point has the form `h x = c * x` on
`Set.Ioi a`. -/
theorem exists_eq_mul_of_cauchy_Ioi {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ}
    (hadd : ∀ x ∈ Set.Ioi a, ∀ y ∈ Set.Ioi a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ Set.Ioi a, ContinuousWithinAt h (Set.Ioi a) x₀) :
    ∃ c : ℝ, ∀ x ∈ Set.Ioi a, h x = c * x := by
  obtain ⟨x₀, hx₀, hx₀_cont⟩ := hcont
  let aVec : Fin 1 → ℝ := fun _ ↦ a
  let hVec : (Fin 1 → ℝ) → ℝ := fun v ↦ h (v 0)
  have hVec_cont : ContinuousWithinAt hVec (openCone aVec) (fun _ ↦ x₀) :=
    hx₀_cont.comp (continuous_apply 0).continuousWithinAt fun _ hv ↦ hv 0
  obtain ⟨d, hd⟩ := exists_eq_sum_mul_of_cauchy_openCone (a := aVec) (fun _ ↦ ha)
    (fun x hx y hy ↦ hadd (x 0) (hx 0) (y 0) (hy 0)) ⟨fun _ ↦ x₀, fun _ ↦ hx₀, hVec_cont⟩
  exact ⟨d 0, fun x hx ↦ by simpa [hVec] using hd (fun _ ↦ x) (fun _ ↦ hx)⟩

/-- One-dimensional specialization on `[a, ∞)` (`0 ≤ a`): any function `h : ℝ → ℝ` additive on
`Set.Ici a` and continuous within `Set.Ici a` at one point has the form `h x = c * x` on
`Set.Ici a`. -/
theorem exists_eq_mul_of_cauchy_Ici {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ}
    (hadd : ∀ x ∈ Set.Ici a, ∀ y ∈ Set.Ici a, h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ Set.Ici a, ContinuousWithinAt h (Set.Ici a) x₀) :
    ∃ c : ℝ, ∀ x ∈ Set.Ici a, h x = c * x := by
  obtain ⟨x₀, hx₀, hx₀_cont⟩ := hcont
  let aVec : Fin 1 → ℝ := fun _ ↦ a
  let hVec : (Fin 1 → ℝ) → ℝ := fun v ↦ h (v 0)
  have hVec_cont : ContinuousWithinAt hVec (closedCone aVec) (fun _ ↦ x₀) :=
    hx₀_cont.comp (continuous_apply 0).continuousWithinAt fun _ hv ↦ hv 0
  obtain ⟨d, hd⟩ := exists_eq_sum_mul_of_cauchy_closedCone (a := aVec) (fun _ ↦ ha)
    (fun x hx y hy ↦ hadd (x 0) (hx 0) (y 0) (hy 0)) ⟨fun _ ↦ x₀, fun _ ↦ hx₀, hVec_cont⟩
  exact ⟨d 0, fun x hx ↦ by simpa [hVec] using hd (fun _ ↦ x) (fun _ ↦ hx)⟩

/-! ### Rational-Order Cauchy Homogeneity Without Regularity -/

private lemma cauchy_pos_nat_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Ω : Set ℝ} {h : ℝ → E}
    (hadd : ∀ x ∈ Ω, ∀ y ∈ Ω, x + y ∈ Ω → h (x + y) = h x + h y)
    {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu_mem : ∀ m : ℕ, 1 ≤ m → m ≤ k → (m : ℝ) * u ∈ Ω) :
    h ((k : ℝ) * u) = (k : ℝ) • h u := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : ((m + 1 : ℕ) : ℝ) * u = (m : ℝ) * u + u := by push_cast; ring
    have hm_mem : (m : ℝ) * u ∈ Ω := hu_mem m hm (Nat.le_succ m)
    have h1_mem : u ∈ Ω := by simpa using hu_mem 1 le_rfl (Nat.one_le_iff_ne_zero.mpr (by omega))
    have hsum_mem : (m : ℝ) * u + u ∈ Ω := hsplit ▸ hu_mem (m + 1) (by omega) le_rfl
    rw [hsplit, hadd _ hm_mem _ h1_mem hsum_mem,
      ih fun j hj1 hjm ↦ hu_mem j hj1 (hjm.trans (Nat.le_succ m))]
    push_cast; rw [add_smul, one_smul]

/-- Without any continuity or measurability assumption, every function `h : ℝ → ℝ` satisfying
`h (x + y) = h x + h y` for `x, y > 0` satisfies `h q = h 1 * q` for every positive rational `q`. -/
theorem cauchy_Ioi_apply_rat {h : ℝ → ℝ} (hadd : ∀ x > 0, ∀ y > 0, h (x + y) = h x + h y)
    {q : ℚ} (hq : 0 < q) : h (q : ℝ) = h 1 * (q : ℝ) := by
  have hadd' : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), x + y ∈ Set.Ioi (0 : ℝ) →
      h (x + y) = h x + h y := fun x hx y hy _ ↦ hadd x hx y hy
  have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  let m : ℕ := q.num.natAbs
  have hm_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (q.num : ℝ) := by
    have hmZ : (m : ℤ) = q.num := Int.natAbs_of_nonneg hm_pos.le
    exact_mod_cast hmZ
  have hden1 : 1 ≤ q.den := Nat.one_le_iff_ne_zero.mpr q.den_nz
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hmul : (q.den : ℝ) * (q : ℝ) = (m : ℝ) := by
    rw [hm_cast, Rat.cast_def, mul_div_cancel₀ _ hden_pos.ne']
  have h1 : h ((q.den : ℝ) * (q : ℝ)) = (q.den : ℝ) * h (q : ℝ) := by
    simpa [smul_eq_mul] using cauchy_pos_nat_mul hadd' hden1 (u := (q : ℝ))
      (fun j hj1 _ ↦ mul_pos (Nat.cast_pos.mpr (by omega)) hqR)
  have h2 : h ((m : ℝ) * 1) = (m : ℝ) * h 1 := by
    simpa [smul_eq_mul] using cauchy_pos_nat_mul hadd' hm1 (u := 1)
      (fun j hj1 _ ↦ mul_pos (Nat.cast_pos.mpr (by omega)) zero_lt_one)
  rw [hmul] at h1; rw [mul_one] at h2
  refine mul_left_cancel₀ hden_pos.ne' ?_
  calc
    (q.den : ℝ) * h (q : ℝ) = (m : ℝ) * h 1 := h1.symm.trans h2
    _ = ((q.den : ℝ) * (q : ℝ)) * h 1 := by rw [hmul]
    _ = (q.den : ℝ) * (h 1 * (q : ℝ)) := by ring

private lemma addMonoidHom_apply_rat_pi {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (Fin n → ℝ) →+ E) (q : Fin n → ℚ) :
    f (fun j ↦ (q j : ℝ)) = ∑ j : Fin n, (q j : ℝ) • f (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_single (fun j ↦ (q j : ℝ))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let φ : ℝ →+ E :=
    { toFun := fun t ↦ f (t • Pi.single j 1)
      map_zero' := by simp
      map_add' := fun s t ↦ by rw [add_smul, map_add] }
  simpa [φ] using addMonoidHom_rat_smul_real φ (q j)

/-- Without regularity assumptions, any map `h : (Fin n → ℝ) → E` into an `ℝ`-module `E` that is
additive on `nonnegOrthant n` satisfies `h q = ∑ j, q_j • h (e_j)` for every nonnegative rational
multi-index `q`. -/
theorem cauchy_nonnegOrthant_apply_rat {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : (Fin n → ℝ) → E}
    (hadd : ∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n, h (x + y) = h x + h y)
    {q : Fin n → ℚ} (hq : ∀ j, 0 ≤ q j) :
    h (fun j ↦ (q j : ℝ)) = ∑ j : Fin n, (q j : ℝ) • h (Pi.single j 1) := by
  let S := closedConeSubsemigroup (n := n) (a := 0) (fun _ ↦ le_rfl)
  let g : S →ₙ+ E := { toFun := fun s ↦ h s.1, map_add' := fun s t ↦ hadd s.1 s.2 t.1 t.2 }
  obtain ⟨f, hf_ext, _⟩ :=
    existsUnique_addMonoidHom_extend S (closure_closedConeSubsemigroup_eq_top (fun _ ↦ le_rfl)) g
  have hf_cone : ∀ x ∈ nonnegOrthant n, f x = h x := fun x hx ↦ hf_ext ⟨x, hx⟩
  have hq_mem : (fun j ↦ (q j : ℝ)) ∈ nonnegOrthant n := fun j ↦ Rat.cast_nonneg.mpr (hq j)
  have he_mem : ∀ j : Fin n, Pi.single j (1 : ℝ) ∈ nonnegOrthant n := fun j k ↦ by
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [Pi.single_eq_of_ne hjk]
  rw [← hf_cone (fun j ↦ (q j : ℝ)) hq_mem, addMonoidHom_apply_rat_pi f q]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hf_cone (Pi.single j 1) (he_mem j)]

/-- Without regularity assumptions, any map `h : (Fin n → ℝ) → E` into an `ℝ`-module `E` that is
additive on `posOrthant n` extends uniquely to an additive homomorphism `f : (Fin n → ℝ) →+ E`
satisfying `f q = ∑ j, q_j • f (e_j)` for every rational tuple `q : Fin n → ℚ`. -/
theorem cauchy_posOrthant_exists_rat_linear {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : (Fin n → ℝ) → E}
    (hadd : ∀ x ∈ posOrthant n, ∀ y ∈ posOrthant n, h (x + y) = h x + h y) :
    ∃! f : (Fin n → ℝ) →+ E,
      (∀ x ∈ posOrthant n, f x = h x) ∧
        ∀ q : Fin n → ℚ, f (fun j ↦ (q j : ℝ)) = ∑ j : Fin n, (q j : ℝ) • f (Pi.single j 1) := by
  let S := openConeSubsemigroup (n := n) (a := 0) (fun _ ↦ le_rfl)
  let g : S →ₙ+ E := { toFun := fun s ↦ h s.1, map_add' := fun s t ↦ hadd s.1 s.2 t.1 t.2 }
  obtain ⟨f, hf_ext, hf_uniq⟩ :=
    existsUnique_addMonoidHom_extend S (closure_openConeSubsemigroup_eq_top (fun _ ↦ le_rfl)) g
  exact ⟨f, ⟨fun x hx ↦ hf_ext ⟨x, hx⟩, addMonoidHom_apply_rat_pi f⟩,
    fun f' ⟨hf'_cone, _⟩ ↦ hf_uniq f' fun s ↦ hf'_cone s.1 s.2⟩

/-! ### Restricted Cauchy Functional Equation on `(0, R)` and `(0, n)` -/

/-- Any function `h : ℝ → ℝ` satisfying the restricted Cauchy functional equation
`h (x + y) = h x + h y` for `x, y, x + y ∈ (0, R)` that is continuous within `(0, R)` at one point
is linear on `(0, R)`, i.e., `∃ c : ℝ, ∀ x ∈ Set.Ioo 0 R, h x = c * x`. -/
theorem exists_eq_mul_of_cauchy_Ioo {R : ℝ} {h : ℝ → ℝ}
    (hadd : ∀ x ∈ Set.Ioo 0 R, ∀ y ∈ Set.Ioo 0 R, x + y ∈ Set.Ioo 0 R → h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ Set.Ioo 0 R, ContinuousWithinAt h (Set.Ioo 0 R) x₀) :
    ∃ c : ℝ, ∀ x ∈ Set.Ioo 0 R, h x = c * x := by
  obtain ⟨x₀, hx₀, hx₀_cont⟩ := hcont
  have hR : 0 < R := hx₀.1.trans hx₀.2
  have h_nat : ∀ {k : ℕ}, 1 ≤ k → ∀ {u : ℝ}, 0 < u → (k : ℝ) * u < R →
      h ((k : ℝ) * u) = (k : ℝ) * h u := fun {k} hk {u} hu hku ↦ by
    simpa [smul_eq_mul] using cauchy_pos_nat_mul hadd hk (u := u) fun m hm1 hmk ↦
      ⟨mul_pos (Nat.cast_pos.mpr (by omega)) hu,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hu.le) hku⟩
  have h_wd : ∀ {x : ℝ}, 0 < x → ∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m → x / k < R → x / m < R →
      (k : ℝ) * h (x / k) = (m : ℝ) * h (x / m) := fun {x} hx {k m} hk hm hxk hxm ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let u : ℝ := x / ((k : ℝ) * (m : ℝ))
    have hu_pos : 0 < u := div_pos hx (mul_pos hk_pos hm_pos)
    have hmu : (m : ℝ) * u = x / k := by
      dsimp [u]; have := hm_pos.ne'; have := hk_pos.ne'; field_simp
    have hku : (k : ℝ) * u = x / m := by
      dsimp [u]; have := hm_pos.ne'; have := hk_pos.ne'; field_simp
    have h1 : h (x / k) = (m : ℝ) * h u := hmu ▸ h_nat hm hu_pos (hmu.symm ▸ hxk)
    have h2 : h (x / m) = (k : ℝ) * h u := hku ▸ h_nat hk hu_pos (hku.symm ▸ hxm)
    rw [h1, h2]; ring
  have hexists_k : ∀ x > 0, ∃ k : ℕ, 1 ≤ k ∧ x / k < R := fun x _ ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (x / R)
    refine ⟨k₀ + 1, by omega, ?_⟩
    have hk_pos : (0 : ℝ) < (k₀ + 1 : ℕ) := by positivity
    have hlt : x / R < (k₀ + 1 : ℕ) := hk₀.trans (by exact_mod_cast Nat.lt_succ_self k₀)
    rw [div_lt_iff₀ hR] at hlt; rw [div_lt_iff₀ hk_pos]; linarith
  let F : ℝ → ℝ := fun x ↦
    if hx : 0 < x then
      let k := Classical.choose (hexists_k x hx)
      (k : ℝ) * h (x / k)
    else 0
  have hF_eq : ∀ {x : ℝ} (hx : 0 < x) {m : ℕ}, 1 ≤ m → x / m < R →
      F x = (m : ℝ) * h (x / m) := fun {x} hx {m} hm hxm ↦ by
    dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true hx)]
    obtain ⟨hk1, hxk⟩ := Classical.choose_spec (hexists_k x hx)
    exact h_wd hx hk1 hm hxk hxm
  have hF_Ioo : ∀ x ∈ Set.Ioo 0 R, F x = h x := fun x hx ↦ by
    simpa using hF_eq hx.1 le_rfl (by simpa using hx.2)
  have hF_add : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), F (x + y) = F x + F y :=
    fun x hx y hy ↦ by
      have hxy : 0 < x + y := add_pos hx hy
      obtain ⟨m, hm1, hxym⟩ := hexists_k (x + y) hxy
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hxm_lt : x / m < R :=
        lt_trans (div_lt_div_of_pos_right (lt_add_of_pos_right x hy) hm_pos) hxym
      have hym_lt : y / m < R :=
        lt_trans (div_lt_div_of_pos_right (lt_add_of_pos_left y hx) hm_pos) hxym
      have hsum_eq : x / m + y / m = (x + y) / m := (add_div x y m).symm
      have hsum_mem : x / m + y / m ∈ Set.Ioo 0 R := hsum_eq ▸ ⟨div_pos hxy hm_pos, hxym⟩
      rw [hF_eq hxy hm1 hxym, hF_eq hx hm1 hxm_lt, hF_eq hy hm1 hym_lt, ← hsum_eq,
        hadd _ ⟨div_pos hx hm_pos, hxm_lt⟩ _ ⟨div_pos hy hm_pos, hym_lt⟩ hsum_mem, mul_add]
  have hx₀_nhds : Set.Ioo 0 R ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds hx₀
  have hF_contAt : ContinuousAt F x₀ :=
    (hx₀_cont.continuousAt hx₀_nhds).congr
      (eventuallyEq_of_mem hx₀_nhds fun x hx ↦ (hF_Ioo x hx).symm)
  obtain ⟨c, hc⟩ := exists_eq_mul_of_cauchy_Ioi le_rfl hF_add
    ⟨x₀, hx₀.1, hF_contAt.continuousWithinAt⟩
  exact ⟨c, fun x hx ↦ (hF_Ioo x hx).symm.trans (hc x hx.1)⟩

/-- Natural-endpoint specialization on `(0, n)`: any function `h : ℝ → ℝ` satisfying
`h (x + y) = h x + h y` for `x, y, x + y ∈ (0, n)` that is continuous within `(0, n)` at one point
is linear on `(0, n)`. -/
theorem exists_eq_mul_of_cauchy_Ioo_nat {n : ℕ} {h : ℝ → ℝ}
    (hadd : ∀ x ∈ Set.Ioo (0 : ℝ) n, ∀ y ∈ Set.Ioo (0 : ℝ) n,
      x + y ∈ Set.Ioo (0 : ℝ) n → h (x + y) = h x + h y)
    (hcont : ∃ x₀ ∈ Set.Ioo (0 : ℝ) n, ContinuousWithinAt h (Set.Ioo (0 : ℝ) n) x₀) :
    ∃ c : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) n, h x = c * x :=
  exists_eq_mul_of_cauchy_Ioo hadd hcont

/-! ### Aczél–Erdős Theorem for Nonnegative Additive Maps on `(0, ∞)` -/

/-- The Aczél–Erdős theorem: every nonnegative function `f : ℝ → ℝ` on `(0, ∞)` satisfying
`f (x + y) = f x + f y` for all `x, y > 0` automatically satisfies `f x = f 1 * x` for all `x > 0`,
with no continuity or measurability assumption. -/
theorem eq_mul_one_of_cauchy_Ioi_of_nonneg {f : ℝ → ℝ} (hnn : ∀ x > 0, 0 ≤ f x)
    (hadd : ∀ x > 0, ∀ y > 0, f (x + y) = f x + f y) {x : ℝ} (hx : 0 < x) :
    f x = f 1 * x := by
  have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → f a ≤ f b := fun {a b} ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : f b = f a + f (b - a) := by
        conv_lhs => rw [← add_sub_cancel a b]
        exact hadd a ha (b - a) hba
      linarith [hnn (b - a) hba]
  rcases eq_or_lt_of_le (hnn 1 zero_lt_one) with hf1_zero | hf1_pos
  · obtain ⟨k, hk⟩ := exists_nat_gt x
    have hk_pos : 0 < k := by
      by_contra hk0; have hkz : k = 0 := by omega
      subst hkz; simp at hk; linarith
    have hfk : f (k : ℝ) = 0 := by
      simpa [← hf1_zero] using cauchy_Ioi_apply_rat hadd (Nat.cast_pos.mpr hk_pos : (0 : ℚ) < k)
    rw [le_antisymm ((hmono hx hk.le).trans_eq hfk) (hnn x hx), ← hf1_zero, zero_mul]
  · apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q, hxq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right x (div_pos hε hf1_pos))
      calc
        f x ≤ f (q : ℝ) := hmono hx hxq.le
        _ = f 1 * (q : ℝ) := cauchy_Ioi_apply_rat hadd (Rat.cast_pos.mp (hx.trans hxq))
        _ < f 1 * (x + ε / f 1) := mul_lt_mul_of_pos_left hq_lt hf1_pos
        _ = f 1 * x + ε := by rw [mul_add, mul_div_cancel₀ _ hf1_pos.ne']
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ : ℝ := min (x / 2) (ε / (2 * f 1))
      have hδ : 0 < δ := lt_min (half_pos hx) (div_pos hε (by positivity))
      obtain ⟨q, hq_gt, hqx⟩ := exists_rat_btwn (sub_lt_self x hδ)
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith [min_le_left (x / 2) (ε / (2 * f 1))]
      have hδ_bound : f 1 * δ ≤ ε / 2 := by
        have hm := mul_le_mul_of_nonneg_left (min_le_right (x / 2) (ε / (2 * f 1))) hf1_pos.le
        have hsimp : f 1 * (ε / (2 * f 1)) = ε / 2 := by have := hf1_pos.ne'; field_simp
        rwa [hsimp] at hm
      have h1 : f 1 * (x - δ) < f x :=
        (mul_lt_mul_of_pos_left hq_gt hf1_pos).trans_le
          ((cauchy_Ioi_apply_rat hadd (Rat.cast_pos.mp hqR_pos)).symm.trans_le
            (hmono hqR_pos hqx.le))
      linarith

/-- Normalized Aczél–Erdős corollary: if `f : ℝ → ℝ` is nonnegative and additive on `(0, ∞)` with
`f 1 = 1`, then `f x = x` for every `x > 0`. -/
theorem eq_id_of_cauchy_Ioi_of_nonneg_of_map_one {f : ℝ → ℝ} (hnn : ∀ x > 0, 0 ≤ f x)
    (hadd : ∀ x > 0, ∀ y > 0, f (x + y) = f x + f y) (h1 : f 1 = 1) {x : ℝ} (hx : 0 < x) :
    f x = x := by
  rw [eq_mul_one_of_cauchy_Ioi_of_nonneg hnn hadd hx, h1, one_mul]

/-! ### Hamel-Basis Coordinate-Sum Homomorphism Containing `π` and `π + 1` -/

/-- Extending the `ℚ`-linearly independent set `{π, π + 1}` to a Hamel basis of `ℝ` over `ℚ` and
summing rational coordinates yields an additive homomorphism `φ : ℝ →+ ℚ` such that `φ q = 0` for
every `q : ℚ`, `φ π = 1`, `φ (π + 1) = 1`, and `α ↦ 2 ^ (φ α : ℝ)` is not continuous on `(0, ∞)`. -/
theorem exists_hamel_rat_hom_pi :
    ∃ φ : ℝ →+ ℚ,
      (∀ q : ℚ, φ (q : ℝ) = 0) ∧
        φ Real.pi = 1 ∧
        φ (Real.pi + 1) = 1 ∧
        ¬ ContinuousOn (fun α : ℝ ↦ (2 : ℝ) ^ (φ α : ℝ)) (Set.Ioi 0) := by
  let v : Fin 2 → ℝ := ![Real.pi, Real.pi + 1]
  have hli : LinearIndependent ℚ v := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hsum : (a : ℝ) * Real.pi + (b : ℝ) * (Real.pi + 1) = 0 := by
      have hab0 : a • Real.pi + b • (Real.pi + 1) = 0 := hab
      rwa [Rat.smul_def, Rat.smul_def] at hab0
    have hab' : ((a + b : ℚ) : ℝ) * Real.pi + (b : ℝ) = 0 := by push_cast; linarith
    by_cases hab0 : a + b = 0
    · rw [hab0, Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at hab'
      subst hab'; rw [add_zero] at hab0; exact ⟨hab0, rfl⟩
    · exfalso
      have hpi : Real.pi = ((-b / (a + b) : ℚ) : ℝ) := by
        have hne : ((a + b : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hab0
        rw [eq_div_of_mul_eq hne (show Real.pi * ((a + b : ℚ) : ℝ) = -(b : ℝ) by linarith)]
        push_cast; ring
      exact irrational_pi ⟨-b / (a + b), hpi.symm⟩
  let hs := hli.linearIndepOn_id
  let B := Module.Basis.extend hs
  let F : ℝ →ₗ[ℚ] ℚ := B.constr ℚ (fun _ ↦ (1 : ℚ))
  have hF_pi : F Real.pi = 1 := by
    let idx : hs.extend (Set.subset_univ _) :=
      ⟨Real.pi, hs.subset_extend (Set.subset_univ _) ⟨0, rfl⟩⟩
    have hB : B idx = Real.pi := Module.Basis.extend_apply_self hs idx
    exact hB ▸ B.constr_basis ℚ (fun _ ↦ (1 : ℚ)) idx
  have hF_pi1 : F (Real.pi + 1) = 1 := by
    let idx : hs.extend (Set.subset_univ _) :=
      ⟨Real.pi + 1, hs.subset_extend (Set.subset_univ _) ⟨1, rfl⟩⟩
    have hB : B idx = Real.pi + 1 := Module.Basis.extend_apply_self hs idx
    exact hB ▸ B.constr_basis ℚ (fun _ ↦ (1 : ℚ)) idx
  have hF_one : F 1 = 0 := by
    rw [show (1 : ℝ) = (Real.pi + 1) - Real.pi by ring, map_sub, hF_pi1, hF_pi, sub_self]
  have hF_rat : ∀ q : ℚ, F (q : ℝ) = 0 := fun q ↦ by
    rw [show (q : ℝ) = q • (1 : ℝ) by simp [Rat.smul_def], F.map_smul, hF_one, smul_zero]
  refine ⟨F.toAddMonoidHom, hF_rat, hF_pi, hF_pi1, fun hcont ↦ ?_⟩
  let ψ : ℝ → ℝ := fun α ↦ (2 : ℝ) ^ (F α : ℝ)
  have h1_le_pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hcont_Icc : ContinuousOn ψ (Set.Icc 1 Real.pi) :=
    hcont.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hψ1 : ψ 1 = 1 := by simp [ψ, hF_one]
  have hψpi : ψ Real.pi = 2 := by simp [ψ, hF_pi]
  have hivt : Set.Icc (1 : ℝ) 2 ⊆ ψ '' Set.Icc 1 Real.pi := by
    have hsub := intermediate_value_Icc h1_le_pi hcont_Icc
    rwa [hψ1, hψpi] at hsub
  have hrange : ψ '' Set.Icc 1 Real.pi ⊆ Set.range (fun q : ℚ ↦ (2 : ℝ) ^ (q : ℝ)) := by
    rintro _ ⟨α, -, rfl⟩; exact ⟨F α, rfl⟩
  have hcount : (Set.Icc (1 : ℝ) 2).Countable :=
    (Set.countable_range (fun q : ℚ ↦ (2 : ℝ) ^ (q : ℝ))).mono (hivt.trans hrange)
  linarith [Cardinal.Real.Icc_countable_iff.mp hcount]

end Papers.arxiv_2604_00714
