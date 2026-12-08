module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pelle Brooke Borgeke,
   "PBNF-transform as a formulation of Propositional Calculus, II",
   arXiv:2602.11848 (v1), https://arxiv.org/abs/2602.11848v1.
   Original paper copyright (c) 2026 Pelle Brooke Borgeke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import PaperLib.Logic.Propositional.Clone
public import Papers.arxiv_2602_11848.Prerequisites.Logic.Propositional.Duality
public import Mathlib.Data.Matrix.Mul

/-!
# Shared Definitions for PBNF-Transform Propositional Calculus (`arXiv:2602.11848v1`)

Core definitions and basic evaluation lemmas for Pelle Brooke Borgeke,
*PBNF-transform as a formulation of Propositional Calculus, II* (`arXiv:2602.11848v1`):
binary and unary Boolean operators over `ZMod 2`, polynomial indeterminates in `MvPolynomial`
and `CommRingCat.Booleanization`, truth vectors and $2 \times 2$ truth matrices, the four binary
PBNF transform families, quadratic PBNF coefficients, and singular translation actions
(`document.tex`, §§1–4).
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

/-! ### Binary Selectors and Constants -/

/-- First binary coordinate selector `x ↦ x 0` (`p`) over `ZMod 2`. -/
@[expose] def projPOp : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 0
lemma projPOp_def : projPOp = fun x ↦ x 0 := rfl
@[simp, grind =] lemma projPOp_apply (x : Fin 2 → ZMod 2) : projPOp x = x 0 := rfl

/-- Second binary coordinate selector `x ↦ x 1` (`q`) over `ZMod 2`. -/
@[expose] def projQOp : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 1
lemma projQOp_def : projQOp = fun x ↦ x 1 := rfl
@[simp, grind =] lemma projQOp_apply (x : Fin 2 → ZMod 2) : projQOp x = x 1 := rfl

/-- Negated first binary coordinate selector `x ↦ x 0 + 1` (`p' = ¬p`) over `ZMod 2`. -/
@[expose] def negPOp : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 0 + 1
lemma negPOp_def : negPOp = fun x ↦ x 0 + 1 := rfl
@[simp, grind =] lemma negPOp_apply (x : Fin 2 → ZMod 2) : negPOp x = x 0 + 1 := rfl

/-- Negated second binary coordinate selector `x ↦ x 1 + 1` (`q' = ¬q`) over `ZMod 2`. -/
@[expose] def negQOp : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 1 + 1
lemma negQOp_def : negQOp = fun x ↦ x 1 + 1 := rfl
@[simp, grind =] lemma negQOp_apply (x : Fin 2 → ZMod 2) : negQOp x = x 1 + 1 := rfl

/-- Constant binary tautology operator `x ↦ 1` (`ι₁`) over `ZMod 2`. -/
@[expose] def tautOp : (Fin 2 → ZMod 2) → ZMod 2 := fun _ ↦ 1
lemma tautOp_def : tautOp = fun _ ↦ 1 := rfl
@[simp, grind =] lemma tautOp_apply (x : Fin 2 → ZMod 2) : tautOp x = 1 := rfl

/-- Constant binary contradiction operator `x ↦ 0` (`ι₀`) over `ZMod 2`. -/
@[expose] def contraOp : (Fin 2 → ZMod 2) → ZMod 2 := fun _ ↦ 0
lemma contraOp_def : contraOp = fun _ ↦ 0 := rfl
@[simp, grind =] lemma contraOp_apply (x : Fin 2 → ZMod 2) : contraOp x = 0 := rfl

/-! ### Polynomial Indeterminates and Booleanization Generators -/

/-- First polynomial indeterminate `X 0` (`p`) in `MvPolynomial (Fin 2) (ZMod 2)`. -/
@[expose] noncomputable def polyP : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
lemma polyP_def : polyP = MvPolynomial.X 0 := rfl
@[simp, grind =] lemma eval_polyP (x : Fin 2 → ZMod 2) : MvPolynomial.eval x polyP = x 0 :=
  MvPolynomial.eval_X 0

/-- Second polynomial indeterminate `X 1` (`q`) in `MvPolynomial (Fin 2) (ZMod 2)`. -/
@[expose] noncomputable def polyQ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
lemma polyQ_def : polyQ = MvPolynomial.X 1 := rfl
@[simp, grind =] lemma eval_polyQ (x : Fin 2 → ZMod 2) : MvPolynomial.eval x polyQ = x 1 :=
  MvPolynomial.eval_X 1

/-- First generator `p` in `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`. -/
@[expose] noncomputable def boolPolyP :
    CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2)) :=
  CommRingCat.Booleanization.mk _ polyP
lemma boolPolyP_def : boolPolyP = CommRingCat.Booleanization.mk _ polyP := rfl
@[simp, grind =] lemma booleanizationMvPolynomialEquiv_boolPolyP (x : Fin 2 → ZMod 2) :
    booleanizationMvPolynomialEquiv boolPolyP x = x 0 := by
  rw [boolPolyP_def, booleanizationMvPolynomialEquiv_apply_mk, eval_polyP]

/-- Second generator `q` in `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`. -/
@[expose] noncomputable def boolPolyQ :
    CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2)) :=
  CommRingCat.Booleanization.mk _ polyQ
lemma boolPolyQ_def : boolPolyQ = CommRingCat.Booleanization.mk _ polyQ := rfl
@[simp, grind =] lemma booleanizationMvPolynomialEquiv_boolPolyQ (x : Fin 2 → ZMod 2) :
    booleanizationMvPolynomialEquiv boolPolyQ x = x 1 := by
  rw [boolPolyQ_def, booleanizationMvPolynomialEquiv_apply_mk, eval_polyQ]

/-! ### Truth Vectors, Truth Matrices, and Binary PBNF Transforms -/

/-- Four-component truth vector `(f(1, 1), f(1, 0), f(0, 1), f(0, 0))` of `f`. -/
@[expose] def binaryTruthVec (f : (Fin 2 → ZMod 2) → ZMod 2) : Fin 4 → ZMod 2 :=
  ![f ![1, 1], f ![1, 0], f ![0, 1], f ![0, 0]]
lemma binaryTruthVec_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthVec f = ![f ![1, 1], f ![1, 0], f ![0, 1], f ![0, 0]] := rfl
@[simp, grind =] lemma binaryTruthVec_zero (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthVec f 0 = f ![1, 1] := rfl
@[simp, grind =] lemma binaryTruthVec_one (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthVec f 1 = f ![1, 0] := rfl
@[simp, grind =] lemma binaryTruthVec_two (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthVec f 2 = f ![0, 1] := rfl
@[simp, grind =] lemma binaryTruthVec_three (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthVec f 3 = f ![0, 0] := rfl

/-- $2 \times 2$ truth matrix placing `f ![1, 1]`, `f ![1, 0]`, `f ![0, 1]`, `f ![0, 0]` in rows. -/
@[expose] def binaryTruthMatrix (f : (Fin 2 → ZMod 2) → ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ f ![(i.val : ZMod 2) + 1, (j.val : ZMod 2) + 1]
lemma binaryTruthMatrix_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrix f =
      Matrix.of fun i j ↦ f ![(i.val : ZMod 2) + 1, (j.val : ZMod 2) + 1] := rfl
@[simp, grind =] lemma binaryTruthMatrix_apply (f : (Fin 2 → ZMod 2) → ZMod 2) (i j : Fin 2) :
    binaryTruthMatrix f i j = f ![(i.val : ZMod 2) + 1, (j.val : ZMod 2) + 1] := rfl

/-- Normal binary PBNF transform $\mathcal{H}^*$ (`g(p, q, 1)`), equal to `anfPoly f`. -/
@[expose] noncomputable def pbnfNormal
    (f : (Fin 2 → ZMod 2) → ZMod 2) : MvPolynomial (Fin 2) (ZMod 2) := anfPoly f
lemma pbnfNormal_def (f : (Fin 2 → ZMod 2) → ZMod 2) : pbnfNormal f = anfPoly f := rfl

/-- Complement binary PBNF transform $\mathcal{H}'$ (`g(p, q, 0)`), via `boolOutputCompl`. -/
@[expose] noncomputable def pbnfCompl
    (f : (Fin 2 → ZMod 2) → ZMod 2) : MvPolynomial (Fin 2) (ZMod 2) :=
  anfPoly (boolOutputCompl f)
lemma pbnfCompl_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfCompl f = anfPoly (boolOutputCompl f) := rfl

/-- Pullback binary PBNF transform $\mathcal{H}''$ (`g(p', q', 1)`), via `boolInputPullback`. -/
@[expose] noncomputable def pbnfPullback
    (f : (Fin 2 → ZMod 2) → ZMod 2) : MvPolynomial (Fin 2) (ZMod 2) :=
  anfPoly (boolInputPullback f)
lemma pbnfPullback_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfPullback f = anfPoly (boolInputPullback f) := rfl

/-- Pullback-complement binary PBNF transform $\mathcal{H}^{**}$ (`g(p', q', 0)`). -/
@[expose] noncomputable def pbnfPullbackCompl (f : (Fin 2 → ZMod 2) → ZMod 2) :
    MvPolynomial (Fin 2) (ZMod 2) := anfPoly (boolChurchDual f)
lemma pbnfPullbackCompl_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfPullbackCompl f = anfPoly (boolChurchDual f) := rfl

/-- Canonical quadratic coefficient tuple `(a₁, a₂, a₃, a₄)` of `pbnfNormal f`. -/
@[expose] def pbnfQuadraticCoeffs (f : (Fin 2 → ZMod 2) → ZMod 2) :
    ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (f ![1, 1] + f ![1, 0] + f ![0, 1] + f ![0, 0],
   f ![1, 0] + f ![0, 0], f ![0, 1] + f ![0, 0], f ![0, 0])
lemma pbnfQuadraticCoeffs_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfQuadraticCoeffs f = (f ![1, 1] + f ![1, 0] + f ![0, 1] + f ![0, 0],
      f ![1, 0] + f ![0, 0], f ![0, 1] + f ![0, 0], f ![0, 0]) := rfl

/-! ### Singular Operators and Translation Actions -/

/-- Singular neutral (identity) unary operator `x ↦ x 0` (`=`, pair `(1, 0)`) over `ZMod 2`. -/
@[expose] def unaryIdOp : (Fin 1 → ZMod 2) → ZMod 2 := fun x ↦ x 0
lemma unaryIdOp_def : unaryIdOp = fun x ↦ x 0 := rfl
@[simp, grind =] lemma unaryIdOp_apply (x : Fin 1 → ZMod 2) : unaryIdOp x = x 0 := rfl

/-- Singular annihilation unary operator `x ↦ 0` (`-`, pair `(0, 0)`) over `ZMod 2`. -/
@[expose] def unaryAnnihilOp : (Fin 1 → ZMod 2) → ZMod 2 := fun _ ↦ 0
lemma unaryAnnihilOp_def : unaryAnnihilOp = fun _ ↦ 0 := rfl
@[simp, grind =] lemma unaryAnnihilOp_apply (x : Fin 1 → ZMod 2) : unaryAnnihilOp x = 0 := rfl

/-- Singular creation unary operator `x ↦ 1` (`+`, pair `(1, 1)`) over `ZMod 2`. -/
@[expose] def unaryCreateOp : (Fin 1 → ZMod 2) → ZMod 2 := fun _ ↦ 1
lemma unaryCreateOp_def : unaryCreateOp = fun _ ↦ 1 := rfl
@[simp, grind =] lemma unaryCreateOp_apply (x : Fin 1 → ZMod 2) : unaryCreateOp x = 1 := rfl

/-- Two-component truth pair `(u ![1], u ![0])` of a singular operator `u`. -/
@[expose] def unaryTruthPair (u : (Fin 1 → ZMod 2) → ZMod 2) : ZMod 2 × ZMod 2 := (u ![1], u ![0])
lemma unaryTruthPair_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryTruthPair u = (u ![1], u ![0]) := rfl
@[simp, grind =] lemma unaryTruthPair_apply (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryTruthPair u = (u ![1], u ![0]) := rfl

/-- Single polynomial indeterminate `X 0` (`p`) in `MvPolynomial (Fin 1) (ZMod 2)`. -/
@[expose] noncomputable def unaryPolyP : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
lemma unaryPolyP_def : unaryPolyP = MvPolynomial.X 0 := rfl
@[simp, grind =] lemma eval_unaryPolyP (x : Fin 1 → ZMod 2) :
    MvPolynomial.eval x unaryPolyP = x 0 := MvPolynomial.eval_X 0

/-- Algebraic translation action `g + (u + unaryIdOp)` of a singular operator `u` on `g`. -/
@[expose] def singularActUnary (u g : (Fin 1 → ZMod 2) → ZMod 2) : (Fin 1 → ZMod 2) → ZMod 2 :=
  g + (u + unaryIdOp)
lemma singularActUnary_def (u g : (Fin 1 → ZMod 2) → ZMod 2) :
    singularActUnary u g = g + (u + unaryIdOp) := rfl
@[simp, grind =] lemma singularActUnary_apply (u g : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 1 → ZMod 2) : singularActUnary u g x = g x + (u x + x 0) := rfl

/-- First-coordinate shift `(x₀, x₁) ↦ u ![x₀] + x₀` induced by a singular operator `u`. -/
@[expose] def singularShiftP (u : (Fin 1 → ZMod 2) → ZMod 2) : (Fin 2 → ZMod 2) → ZMod 2 :=
  fun x ↦ u ![x 0] + x 0
lemma singularShiftP_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    singularShiftP u = fun x ↦ u ![x 0] + x 0 := rfl
@[simp, grind =] lemma singularShiftP_apply (u : (Fin 1 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    singularShiftP u x = u ![x 0] + x 0 := rfl

/-- Second-coordinate shift `(x₀, x₁) ↦ u ![x₁] + x₁` induced by a singular operator `u`. -/
@[expose] def singularShiftQ (u : (Fin 1 → ZMod 2) → ZMod 2) : (Fin 2 → ZMod 2) → ZMod 2 :=
  fun x ↦ u ![x 1] + x 1
lemma singularShiftQ_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    singularShiftQ u = fun x ↦ u ![x 1] + x 1 := rfl
@[simp, grind =] lemma singularShiftQ_apply (u : (Fin 1 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    singularShiftQ u x = u ![x 1] + x 1 := rfl

/-- First-coordinate singular translation action `g + singularShiftP u` on binary operators. -/
@[expose] def singularActP (u : (Fin 1 → ZMod 2) → ZMod 2) (g : (Fin 2 → ZMod 2) → ZMod 2) :
    (Fin 2 → ZMod 2) → ZMod 2 := g + singularShiftP u
lemma singularActP_def (u : (Fin 1 → ZMod 2) → ZMod 2) (g : (Fin 2 → ZMod 2) → ZMod 2) :
    singularActP u g = g + singularShiftP u := rfl
@[simp, grind =] lemma singularActP_apply (u : (Fin 1 → ZMod 2) → ZMod 2)
    (g : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    singularActP u g x = g x + (u ![x 0] + x 0) := rfl

/-- Second-coordinate singular translation action `g + singularShiftQ u` on binary operators. -/
@[expose] def singularActQ (u : (Fin 1 → ZMod 2) → ZMod 2) (g : (Fin 2 → ZMod 2) → ZMod 2) :
    (Fin 2 → ZMod 2) → ZMod 2 := g + singularShiftQ u
lemma singularActQ_def (u : (Fin 1 → ZMod 2) → ZMod 2) (g : (Fin 2 → ZMod 2) → ZMod 2) :
    singularActQ u g = g + singularShiftQ u := rfl
@[simp, grind =] lemma singularActQ_apply (u : (Fin 1 → ZMod 2) → ZMod 2)
    (g : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    singularActQ u g x = g x + (u ![x 1] + x 1) := rfl

/-- Extended linear XOR translation action `g ↦ g + boolXorOp` (`|` extension). -/
@[expose] def extendedXorAct (g : (Fin 2 → ZMod 2) → ZMod 2) : (Fin 2 → ZMod 2) → ZMod 2 :=
  g + boolXorOp
lemma extendedXorAct_def (g : (Fin 2 → ZMod 2) → ZMod 2) : extendedXorAct g = g + boolXorOp := rfl
@[simp, grind =] lemma extendedXorAct_apply (g : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    extendedXorAct g x = g x + (x 0 + x 1) := rfl

/-- Extended linear biconditional translation action `g ↦ g + boolIffOp` (`I` extension). -/
@[expose] def extendedIffAct (g : (Fin 2 → ZMod 2) → ZMod 2) : (Fin 2 → ZMod 2) → ZMod 2 :=
  g + boolIffOp
lemma extendedIffAct_def (g : (Fin 2 → ZMod 2) → ZMod 2) : extendedIffAct g = g + boolIffOp := rfl
@[simp, grind =] lemma extendedIffAct_apply (g : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    extendedIffAct g x = g x + (x 0 + x 1 + 1) := rfl

/-- Klein four-group composition law `u + v + unaryIdOp` on singular operators. -/
@[expose] def singularComp (u v : (Fin 1 → ZMod 2) → ZMod 2) : (Fin 1 → ZMod 2) → ZMod 2 :=
  u + v + unaryIdOp
lemma singularComp_def (u v : (Fin 1 → ZMod 2) → ZMod 2) :
    singularComp u v = u + v + unaryIdOp := rfl
@[simp, grind =] lemma singularComp_apply (u v : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 1 → ZMod 2) : singularComp u v x = u x + v x + x 0 := rfl

end Papers.arxiv_2602_11848
