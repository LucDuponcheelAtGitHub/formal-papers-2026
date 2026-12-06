module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Ramírez Ovalle, "From categorized
   neural architectures to subexponential proof theory", arXiv:2603.28946,
   https://arxiv.org/abs/2603.28946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.AddSub
public import Papers.arxiv_2603_28946.ZoneDiscipline

import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Sum

/-!
# The Extracted Subexponential Proof Theory `TZ_Σ`

This module formalizes Section 3 ("The extracted proof theory") of Carlos Ramírez Ovalle,
*From Categorized Neural Architectures to Subexponential Proof Theory* (`arXiv:2603.28946`).

## Main definitions

* `Papers.arxiv_2603_28946.TensorFormula` and `Papers.arxiv_2603_28946.ZoneContext`:
  tensorial formulas `A ::= p | I | A ⊗ B` and finite multiset zone contexts (`def:formulas`).
* `Papers.arxiv_2603_28946.TZCutFree`: the cut-free fragment of the extracted zone calculus.
* `Papers.arxiv_2603_28946.TZLiteral`: the literal calculus `TZ_Σ` of `def:tz` with an
  unguarded `cut` rule.
* `Papers.arxiv_2603_28946.TZ`: the preorder-guarded extracted zone calculus whose `cut`
  rule carries the standard subexponential promotion side condition `∀ x ∈ Γ, z ⪯ x.1`.
* `Papers.arxiv_2603_28946.TZPerm`: the sharp structural-permission-guarded calculus whose
  `cut` rule requires `z ∈ W → ∀ x ∈ Γ, x.1 ∈ W` and `z ∈ C → ∀ x ∈ Γ, x.1 ∈ C`.
* `Papers.arxiv_2603_28946.SELLFormula` and `Papers.arxiv_2603_28946.SELLCutFree`:
  a standard single-conclusion intuitionistic subexponential linear logic sequent calculus
  for `lem:fragment-closure`.

## Main results

* `Papers.arxiv_2603_28946.invariance_of_structural_equivalence`: invariance of the
  extracted signature and logic under structural equivalence (`thm:invariance`).
* `Papers.arxiv_2603_28946.fragment_closure`: closure of the tensorial fragment under
  cut-free `SELL` derivations (`lem:fragment-closure`).
* `Papers.arxiv_2603_28946.literal_cut_not_admissible_of_weak` and
  `Papers.arxiv_2603_28946.literal_cut_not_admissible_of_contr`: explicit counterexamples
  showing that the literal unguarded `cut` rule of `def:tz` is not admissible whenever
  `W` or `C` is a nontrivial subset of `Z`.
* `Papers.arxiv_2603_28946.cutAdmissiblePerm`, `Papers.arxiv_2603_28946.cutAdmissible`,
  `Papers.arxiv_2603_28946.cutEliminationPerm`, and
  `Papers.arxiv_2603_28946.cutElimination`: direct unconditional cut elimination under
  standard Lean axioms for `TZPerm` and `TZ` (`thm:cut`).
-/

public section

universe uZ uA uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits

/-! ### Tensorial formulas and zone contexts (`def:formulas`) -/

/-- Tensorial formulas `A ::= p | I | A ⊗ B` generated from atomic formulas `At`
(`def:formulas`). -/
inductive TensorFormula (At : Type uA) : Type uA where
  /-- An atomic formula `p ∈ At`. -/
  | atom (p : At) : TensorFormula At
  /-- The tensor unit `I`. -/
  | unit : TensorFormula At
  /-- Tensor product `A ⊗ B`. -/
  | tensor (A B : TensorFormula At) : TensorFormula At
  deriving DecidableEq

namespace TensorFormula

/-- Connective depth/size of a tensorial formula (number of `⊗` constructors). -/
@[expose]
def size {At : Type uA} : TensorFormula At → ℕ
  | .atom _ => 0
  | .unit => 0
  | .tensor A B => A.size + B.size + 1

/-- Number of atomic formula occurrences in a tensorial formula. -/
@[expose]
def atomCount {At : Type uA} : TensorFormula At → ℕ
  | .atom _ => 1
  | .unit => 0
  | .tensor A B => A.atomCount + B.atomCount

@[simp]
theorem atomCount_atom {At : Type uA} (p : At) : (atom p).atomCount = 1 := rfl

@[simp]
theorem atomCount_unit {At : Type uA} : (unit : TensorFormula At).atomCount = 0 := rfl

@[simp]
theorem atomCount_tensor {At : Type uA} (A B : TensorFormula At) :
    (tensor A B).atomCount = A.atomCount + B.atomCount := rfl

end TensorFormula

/-- A zone context is a finite multiset of zone-labelled tensorial formulas `z : A`,
taken modulo permutation (`def:formulas`). -/
abbrev ZoneContext (Z : Type uZ) (At : Type uA) := Multiset (Z × TensorFormula At)

/-- Total number of atomic formula occurrences in a zone context. -/
@[expose]
def ctxAtomCount {Z : Type uZ} {At : Type uA} (Γ : ZoneContext Z At) : ℕ :=
  (Γ.map (fun x ↦ x.2.atomCount)).sum

@[simp]
theorem ctxAtomCount_zero {Z : Type uZ} {At : Type uA} :
    ctxAtomCount (0 : ZoneContext Z At) = 0 := rfl

@[simp]
theorem ctxAtomCount_cons {Z : Type uZ} {At : Type uA}
    (x : Z × TensorFormula At) (Γ : ZoneContext Z At) :
    ctxAtomCount (x ::ₘ Γ) = x.2.atomCount + ctxAtomCount Γ := by
  simp [ctxAtomCount]

@[simp]
theorem ctxAtomCount_add {Z : Type uZ} {At : Type uA}
    (Γ Δ : ZoneContext Z At) :
    ctxAtomCount (Γ + Δ) = ctxAtomCount Γ + ctxAtomCount Δ := by
  simp [ctxAtomCount]

@[simp]
theorem ctxAtomCount_singleton {Z : Type uZ} {At : Type uA} (x : Z × TensorFormula At) :
    ctxAtomCount ({x} : ZoneContext Z At) = x.2.atomCount := by
  simp [ctxAtomCount]

/-! ### The extracted zone calculus (`def:tz`) -/

/-- Cut-free derivations in the extracted zone calculus `TZ_Σ` (`def:tz`). -/
inductive TZCutFree {Z : Type uZ} {At : Type uA} (S : SubexpSignature Z) :
    ZoneContext Z At → TensorFormula At → Type (max uZ uA) where
  /-- Identity axiom `z : A ⊢ A`. -/
  | ax (z : Z) (A : TensorFormula At) : TZCutFree S {(z, A)} A
  /-- Unit right rule `∅ ⊢ I`. -/
  | unitR : TZCutFree S 0 .unit
  /-- Tensor right rule `(Γ ⊢ A, Δ ⊢ B) / (Γ, Δ ⊢ A ⊗ B)`. -/
  | tensorR {Γ Δ : ZoneContext Z At} {A B : TensorFormula At} :
      TZCutFree S Γ A → TZCutFree S Δ B → TZCutFree S (Γ + Δ) (.tensor A B)
  /-- Tensor left rule `(Γ, z : A, z : B ⊢ C) / (Γ, z : A ⊗ B ⊢ C)`. -/
  | tensorL {Γ : ZoneContext Z At} {z : Z} {A B C : TensorFormula At} :
      TZCutFree S ((z, A) ::ₘ (z, B) ::ₘ Γ) C → TZCutFree S ((z, .tensor A B) ::ₘ Γ) C
  /-- Unit left rule `(Γ ⊢ C) / (Γ, z : I ⊢ C)`. -/
  | unitL {Γ : ZoneContext Z At} {z : Z} {C : TensorFormula At} :
      TZCutFree S Γ C → TZCutFree S ((z, .unit) ::ₘ Γ) C
  /-- Zone-indexed weakening `W_z` for `z ∈ Σ.W`. -/
  | weak {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.W) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZCutFree S Γ B → TZCutFree S ((z, A) ::ₘ Γ) B
  /-- Zone-indexed contraction `C_z` for `z ∈ Σ.C`. -/
  | contr {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.C) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZCutFree S ((z, A) ::ₘ (z, A) ::ₘ Γ) B → TZCutFree S ((z, A) ::ₘ Γ) B

/-- Derivation height of a cut-free `TZ_Σ` proof tree. -/
def TZCutFree.height {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZCutFree S Γ A → ℕ
  | _, _, .ax _ _ => 0
  | _, _, .unitR => 0
  | _, _, .tensorR π₁ π₂ => max π₁.height π₂.height + 1
  | _, _, .tensorL π₀ => π₀.height + 1
  | _, _, .unitL π₀ => π₀.height + 1
  | _, _, .weak _ _ π₀ => π₀.height + 1
  | _, _, .contr _ _ π₀ => π₀.height + 1

/-- The literal calculus `TZ_Σ` of `def:tz`, including the unguarded `cut` rule. -/
inductive TZLiteral {Z : Type uZ} {At : Type uA} (S : SubexpSignature Z) :
    ZoneContext Z At → TensorFormula At → Type (max uZ uA) where
  /-- Identity axiom `z : A ⊢ A`. -/
  | ax (z : Z) (A : TensorFormula At) : TZLiteral S {(z, A)} A
  /-- Unit right rule `∅ ⊢ I`. -/
  | unitR : TZLiteral S 0 .unit
  /-- Tensor right rule `(Γ ⊢ A, Δ ⊢ B) / (Γ, Δ ⊢ A ⊗ B)`. -/
  | tensorR {Γ Δ : ZoneContext Z At} {A B : TensorFormula At} :
      TZLiteral S Γ A → TZLiteral S Δ B → TZLiteral S (Γ + Δ) (.tensor A B)
  /-- Tensor left rule `(Γ, z : A, z : B ⊢ C) / (Γ, z : A ⊗ B ⊢ C)`. -/
  | tensorL {Γ : ZoneContext Z At} {z : Z} {A B C : TensorFormula At} :
      TZLiteral S ((z, A) ::ₘ (z, B) ::ₘ Γ) C → TZLiteral S ((z, .tensor A B) ::ₘ Γ) C
  /-- Unit left rule `(Γ ⊢ C) / (Γ, z : I ⊢ C)`. -/
  | unitL {Γ : ZoneContext Z At} {z : Z} {C : TensorFormula At} :
      TZLiteral S Γ C → TZLiteral S ((z, .unit) ::ₘ Γ) C
  /-- Unguarded cut rule `(Γ ⊢ A, Δ, z : A ⊢ B) / (Γ, Δ ⊢ B)` as printed in `def:tz`. -/
  | cut {Γ Δ : ZoneContext Z At} {z : Z} {A B : TensorFormula At} :
      TZLiteral S Γ A → TZLiteral S ((z, A) ::ₘ Δ) B → TZLiteral S (Γ + Δ) B
  /-- Zone-indexed weakening `W_z` for `z ∈ Σ.W`. -/
  | weak {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.W) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZLiteral S Γ B → TZLiteral S ((z, A) ::ₘ Γ) B
  /-- Zone-indexed contraction `C_z` for `z ∈ Σ.C`. -/
  | contr {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.C) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZLiteral S ((z, A) ::ₘ (z, A) ::ₘ Γ) B → TZLiteral S ((z, A) ::ₘ Γ) B

/-- Predicate stating that a `TZLiteral` derivation contains no applications of `cut`. -/
def TZLiteral.IsCutFree {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZLiteral S Γ A → Prop
  | _, _, .ax _ _ => True
  | _, _, .unitR => True
  | _, _, .tensorR π₁ π₂ => π₁.IsCutFree ∧ π₂.IsCutFree
  | _, _, .tensorL π₀ => π₀.IsCutFree
  | _, _, .unitL π₀ => π₀.IsCutFree
  | _, _, .cut _ _ => False
  | _, _, .weak _ _ π₀ => π₀.IsCutFree
  | _, _, .contr _ _ π₀ => π₀.IsCutFree

/-- Embed a cut-free derivation into `TZLiteral`. -/
def TZCutFree.toLiteral {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZCutFree S Γ A → TZLiteral S Γ A
  | _, _, .ax z A => .ax z A
  | _, _, .unitR => .unitR
  | _, _, .tensorR π₁ π₂ => .tensorR π₁.toLiteral π₂.toLiteral
  | _, _, .tensorL π₀ => .tensorL π₀.toLiteral
  | _, _, .unitL π₀ => .unitL π₀.toLiteral
  | _, _, .weak hz A π₀ => .weak hz A π₀.toLiteral
  | _, _, .contr hz A π₀ => .contr hz A π₀.toLiteral

/-- Every derivation produced by `TZCutFree.toLiteral` is cut-free. -/
theorem TZCutFree.toLiteral_isCutFree {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z}
    {Γ : ZoneContext Z At} {A : TensorFormula At} (π : TZCutFree S Γ A) :
    π.toLiteral.IsCutFree := by
  induction π with
  | ax => trivial
  | unitR => trivial
  | tensorR _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensorL _ ih => exact ih
  | unitL _ ih => exact ih
  | weak _ _ _ ih => exact ih
  | contr _ _ _ ih => exact ih

/-- Extract a `TZCutFree` derivation from a cut-free `TZLiteral` derivation. -/
def TZLiteral.toCutFree {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} →
    (π : TZLiteral S Γ A) → π.IsCutFree → TZCutFree S Γ A
  | _, _, .ax z A, _ => .ax z A
  | _, _, .unitR, _ => .unitR
  | _, _, .tensorR π₁ π₂, h => .tensorR (π₁.toCutFree h.1) (π₂.toCutFree h.2)
  | _, _, .tensorL π₀, h => .tensorL (π₀.toCutFree h)
  | _, _, .unitL π₀, h => .unitL (π₀.toCutFree h)
  | _, _, .cut _ _, h => False.elim h
  | _, _, .weak hz A π₀, h => .weak hz A (π₀.toCutFree h)
  | _, _, .contr hz A π₀, h => .contr hz A (π₀.toCutFree h)

/-- Sharp structural-permission-guarded calculus `TZPerm Σ`: identical to `def:tz` except
that cutting `Γ ⊢ A` into zone `z` requires every zone in `Γ` to inherit `z`'s weakening
and contraction permissions. -/
inductive TZPerm {Z : Type uZ} {At : Type uA} (S : SubexpSignature Z) :
    ZoneContext Z At → TensorFormula At → Type (max uZ uA) where
  /-- Identity axiom `z : A ⊢ A`. -/
  | ax (z : Z) (A : TensorFormula At) : TZPerm S {(z, A)} A
  /-- Unit right rule `∅ ⊢ I`. -/
  | unitR : TZPerm S 0 .unit
  /-- Tensor right rule. -/
  | tensorR {Γ Δ : ZoneContext Z At} {A B : TensorFormula At} :
      TZPerm S Γ A → TZPerm S Δ B → TZPerm S (Γ + Δ) (.tensor A B)
  /-- Tensor left rule. -/
  | tensorL {Γ : ZoneContext Z At} {z : Z} {A B C : TensorFormula At} :
      TZPerm S ((z, A) ::ₘ (z, B) ::ₘ Γ) C → TZPerm S ((z, .tensor A B) ::ₘ Γ) C
  /-- Unit left rule. -/
  | unitL {Γ : ZoneContext Z At} {z : Z} {C : TensorFormula At} :
      TZPerm S Γ C → TZPerm S ((z, .unit) ::ₘ Γ) C
  /-- Permission-guarded cut rule. -/
  | cut {Γ Δ : ZoneContext Z At} {z : Z} {A B : TensorFormula At}
      (hW : z ∈ S.W → ∀ x ∈ Γ, x.1 ∈ S.W)
      (hC : z ∈ S.C → ∀ x ∈ Γ, x.1 ∈ S.C) :
      TZPerm S Γ A → TZPerm S ((z, A) ::ₘ Δ) B → TZPerm S (Γ + Δ) B
  /-- Zone-indexed weakening `W_z` for `z ∈ Σ.W`. -/
  | weak {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.W) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZPerm S Γ B → TZPerm S ((z, A) ::ₘ Γ) B
  /-- Zone-indexed contraction `C_z` for `z ∈ Σ.C`. -/
  | contr {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.C) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZPerm S ((z, A) ::ₘ (z, A) ::ₘ Γ) B → TZPerm S ((z, A) ::ₘ Γ) B

/-- The canonical subexponential preorder-guarded extracted zone calculus `TZ Σ`:
identical to `def:tz` except that cutting `Γ ⊢ A` into zone `z` carries the standard
subexponential promotion side condition `∀ x ∈ Γ, z ⪯ x.1`. -/
inductive TZ {Z : Type uZ} {At : Type uA} (S : SubexpSignature Z) :
    ZoneContext Z At → TensorFormula At → Type (max uZ uA) where
  /-- Identity axiom `z : A ⊢ A`. -/
  | ax (z : Z) (A : TensorFormula At) : TZ S {(z, A)} A
  /-- Unit right rule `∅ ⊢ I`. -/
  | unitR : TZ S 0 .unit
  /-- Tensor right rule. -/
  | tensorR {Γ Δ : ZoneContext Z At} {A B : TensorFormula At} :
      TZ S Γ A → TZ S Δ B → TZ S (Γ + Δ) (.tensor A B)
  /-- Tensor left rule. -/
  | tensorL {Γ : ZoneContext Z At} {z : Z} {A B C : TensorFormula At} :
      TZ S ((z, A) ::ₘ (z, B) ::ₘ Γ) C → TZ S ((z, .tensor A B) ::ₘ Γ) C
  /-- Unit left rule. -/
  | unitL {Γ : ZoneContext Z At} {z : Z} {C : TensorFormula At} :
      TZ S Γ C → TZ S ((z, .unit) ::ₘ Γ) C
  /-- Preorder-guarded subexponential cut rule (`∀ x ∈ Γ, z ⪯ x.1`). -/
  | cut {Γ Δ : ZoneContext Z At} {z : Z} {A B : TensorFormula At}
      (hpre : ∀ x ∈ Γ, S.preorder.le z x.1) :
      TZ S Γ A → TZ S ((z, A) ::ₘ Δ) B → TZ S (Γ + Δ) B
  /-- Zone-indexed weakening `W_z` for `z ∈ Σ.W`. -/
  | weak {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.W) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZ S Γ B → TZ S ((z, A) ::ₘ Γ) B
  /-- Zone-indexed contraction `C_z` for `z ∈ Σ.C`. -/
  | contr {Γ : ZoneContext Z At} {z : Z} (hz : z ∈ S.C) (A : TensorFormula At)
      {B : TensorFormula At} :
      TZ S ((z, A) ::ₘ (z, A) ::ₘ Γ) B → TZ S ((z, A) ::ₘ Γ) B

/-- Embed a cut-free derivation into `TZ`. -/
def TZCutFree.toTZ {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZCutFree S Γ A → TZ S Γ A
  | _, _, .ax z A => .ax z A
  | _, _, .unitR => .unitR
  | _, _, .tensorR π₁ π₂ => .tensorR π₁.toTZ π₂.toTZ
  | _, _, .tensorL π₀ => .tensorL π₀.toTZ
  | _, _, .unitL π₀ => .unitL π₀.toTZ
  | _, _, .weak hz A π₀ => .weak hz A π₀.toTZ
  | _, _, .contr hz A π₀ => .contr hz A π₀.toTZ

/-- Embed a cut-free derivation into `TZPerm`. -/
def TZCutFree.toTZPerm {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZCutFree S Γ A → TZPerm S Γ A
  | _, _, .ax z A => .ax z A
  | _, _, .unitR => .unitR
  | _, _, .tensorR π₁ π₂ => .tensorR π₁.toTZPerm π₂.toTZPerm
  | _, _, .tensorL π₀ => .tensorL π₀.toTZPerm
  | _, _, .unitL π₀ => .unitL π₀.toTZPerm
  | _, _, .weak hz A π₀ => .weak hz A π₀.toTZPerm
  | _, _, .contr hz A π₀ => .contr hz A π₀.toTZPerm

/-- Every preorder-guarded derivation in `TZ Σ` is a permission-guarded derivation in `TZPerm Σ`,
by upward closure of `Σ.W` and `Σ.C`. -/
def TZ.toPerm {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZ S Γ A → TZPerm S Γ A
  | _, _, .ax z A => .ax z A
  | _, _, .unitR => .unitR
  | _, _, .tensorR π₁ π₂ => .tensorR π₁.toPerm π₂.toPerm
  | _, _, .tensorL π₀ => .tensorL π₀.toPerm
  | _, _, .unitL π₀ => .unitL π₀.toPerm
  | _, _, .cut hpre π₁ π₂ =>
      .cut (fun hz x hx ↦ S.W_upper (hpre x hx) hz)
        (fun hz x hx ↦ S.C_upper (hpre x hx) hz) π₁.toPerm π₂.toPerm
  | _, _, .weak hz A π₀ => .weak hz A π₀.toPerm
  | _, _, .contr hz A π₀ => .contr hz A π₀.toPerm

/-- Forget the permission guard to obtain a `TZLiteral Σ` derivation. -/
def TZPerm.toLiteral {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : ZoneContext Z At} → {A : TensorFormula At} → TZPerm S Γ A → TZLiteral S Γ A
  | _, _, .ax z A => .ax z A
  | _, _, .unitR => .unitR
  | _, _, .tensorR π₁ π₂ => .tensorR π₁.toLiteral π₂.toLiteral
  | _, _, .tensorL π₀ => .tensorL π₀.toLiteral
  | _, _, .unitL π₀ => .unitL π₀.toLiteral
  | _, _, .cut _ _ π₁ π₂ => .cut π₁.toLiteral π₂.toLiteral
  | _, _, .weak hz A π₀ => .weak hz A π₀.toLiteral
  | _, _, .contr hz A π₀ => .contr hz A π₀.toLiteral

/-- Forget the preorder guard to obtain a `TZLiteral Σ` derivation. -/
def TZ.toLiteral {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z}
    {Γ : ZoneContext Z At} {A : TensorFormula At} (π : TZ S Γ A) : TZLiteral S Γ A :=
  π.toPerm.toLiteral

/-! ### Invariance under structural equivalence (`thm:invariance`) -/

/-- Theorem (`thm:invariance`): if two coherent zone disciplines on `Arch Z C` share the same
zone preorder and the same licensed structural family `Str(Lic) = Str(Lic')`, then they induce
the same reconstructed weakening and contraction classes, the same extracted subexponential
signature `Σ_Lic = Σ_Lic'`, and the exact same extracted calculi (`TZLiteral`, `TZ`, `TZPerm`,
and `TZCutFree`). -/
theorem invariance_of_structural_equivalence {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (At : Type uA)
    (Lic Lic' : ZoneDiscipline Z C)
    (hpre : Lic.preorder = Lic'.preorder)
    (hstr : licensedFamily Lic = licensedFamily Lic') :
    weakeningZonesReconstructed Lic = weakeningZonesReconstructed Lic' ∧
    contractionZonesReconstructed Lic = contractionZonesReconstructed Lic' ∧
    extractedSignature Lic = extractedSignature Lic' ∧
    @TZLiteral Z At (extractedSignature Lic) = @TZLiteral Z At (extractedSignature Lic') ∧
    @TZ Z At (extractedSignature Lic) = @TZ Z At (extractedSignature Lic') ∧
    @TZCutFree Z At (extractedSignature Lic) = @TZCutFree Z At (extractedSignature Lic') := by
  have hW : weakeningZonesReconstructed Lic = weakeningZonesReconstructed Lic' :=
    weakeningZonesReconstructed_eq_of_licensedFamily_eq hstr
  have hC : contractionZonesReconstructed Lic = contractionZonesReconstructed Lic' :=
    contractionZonesReconstructed_eq_of_licensedFamily_eq hstr
  have hSig : extractedSignature Lic = extractedSignature Lic' :=
    SubexpSignature.ext hpre hW hC
  exact ⟨hW, hC, hSig, by rw [hSig], by rw [hSig], by rw [hSig]⟩

/-! ### Closure of the tensorial fragment under cut-free SELL derivations
(`lem:fragment-closure`) -/

/-- Formulas of single-conclusion intuitionistic linear logic with subexponentials (`SELL`). -/
inductive SELLFormula (Z : Type uZ) (At : Type uA) : Type (max uZ uA) where
  /-- Atomic formula. -/
  | atom (p : At) : SELLFormula Z At
  /-- Multiplicative unit `I`. -/
  | unit : SELLFormula Z At
  /-- Multiplicative conjunction `A ⊗ B`. -/
  | tensor (A B : SELLFormula Z At) : SELLFormula Z At
  /-- Linear implication `A ⊸ B`. -/
  | lollipop (A B : SELLFormula Z At) : SELLFormula Z At
  /-- Additive conjunction `A & B`. -/
  | with_ (A B : SELLFormula Z At) : SELLFormula Z At
  /-- Additive truth `⊤`. -/
  | top : SELLFormula Z At
  /-- Additive disjunction `A ⊕ B`. -/
  | oplus (A B : SELLFormula Z At) : SELLFormula Z At
  /-- Additive falsum `0`. -/
  | zero : SELLFormula Z At
  /-- Subexponential modality `!^z A`. -/
  | subexp (z : Z) (A : SELLFormula Z At) : SELLFormula Z At

/-- Embed a tensorial formula into `SELLFormula`. -/
def TensorFormula.toSELL {Z : Type uZ} {At : Type uA} : TensorFormula At → SELLFormula Z At
  | .atom p => .atom p
  | .unit => .unit
  | .tensor A B => .tensor A.toSELL B.toSELL

/-- Predicate identifying the tensorial fragment (`def:formulas`) inside `SELLFormula`. -/
inductive SELLFormula.IsTensorial {Z : Type uZ} {At : Type uA} : SELLFormula Z At → Prop where
  | atom (p : At) : IsTensorial (.atom p)
  | unit : IsTensorial .unit
  | tensor {A B : SELLFormula Z At} : IsTensorial A → IsTensorial B → IsTensorial (.tensor A B)

/-- Recover a `TensorFormula` from a `SELLFormula` satisfying `IsTensorial`. -/
def SELLFormula.toTensor {Z : Type uZ} {At : Type uA} :
    (A : SELLFormula Z At) → A.IsTensorial → TensorFormula At
  | .atom p, _ => .atom p
  | .unit, _ => .unit
  | .tensor A B, h =>
      have hA : A.IsTensorial := by cases h; assumption
      have hB : B.IsTensorial := by cases h; assumption
      .tensor (A.toTensor hA) (B.toTensor hB)

/-- Extract a `ZoneContext` from an ordered `SELL` antecedent all of whose formulas are
tensorial. -/
def sellCtxToZoneContext {Z : Type uZ} {At : Type uA} :
    (Γ : List (Z × SELLFormula Z At)) → (∀ x ∈ Γ, x.2.IsTensorial) → ZoneContext Z At
  | [], _ => 0
  | (z, A) :: Γ, h =>
      (z, A.toTensor (h (z, A) (by simp))) ::ₘ
        sellCtxToZoneContext Γ (fun x hx ↦ h x (by simp [hx]))

private lemma sellCtxToZoneContext_proof_irrel {Z : Type uZ} {At : Type uA}
    (Γ : List (Z × SELLFormula Z At)) (h₁ h₂ : ∀ x ∈ Γ, x.2.IsTensorial) :
    sellCtxToZoneContext Γ h₁ = sellCtxToZoneContext Γ h₂ := rfl

private lemma sellCtxToZoneContext_append {Z : Type uZ} {At : Type uA}
    (Γ Δ : List (Z × SELLFormula Z At))
    (h : ∀ x ∈ Γ ++ Δ, x.2.IsTensorial) :
    sellCtxToZoneContext (Γ ++ Δ) h =
      sellCtxToZoneContext Γ (fun x hx ↦ h x (List.mem_append_left Δ hx)) +
        sellCtxToZoneContext Δ (fun x hx ↦ h x (List.mem_append_right Γ hx)) := by
  induction Γ with
  | nil =>
    simp only [List.nil_append, sellCtxToZoneContext, zero_add]
  | cons a rest ih =>
    rcases a with ⟨z, A⟩
    simp only [List.cons_append, sellCtxToZoneContext, Multiset.cons_add]
    exact congrArg _ (ih (fun x hx ↦ h x (by simp [hx])))

private lemma sellCtxToZoneContext_perm {Z : Type uZ} {At : Type uA}
    {Γ Γ' : List (Z × SELLFormula Z At)} (hp : Γ.Perm Γ')
    (h : ∀ x ∈ Γ, x.2.IsTensorial) (h' : ∀ x ∈ Γ', x.2.IsTensorial) :
    sellCtxToZoneContext Γ h = sellCtxToZoneContext Γ' h' := by
  induction hp with
  | nil => rfl
  | cons a hp ih =>
    rcases a with ⟨z, A⟩
    simp only [sellCtxToZoneContext]
    exact congrArg _ (ih _ _)
  | swap a b l =>
    rcases a with ⟨z₁, A₁⟩
    rcases b with ⟨z₂, A₂⟩
    simp only [sellCtxToZoneContext]
    rw [Multiset.cons_swap]
  | @trans _ Γmid _ hp₁ hp₂ ih₁ ih₂ =>
    have hm : ∀ x ∈ Γmid, x.2.IsTensorial := fun x hx ↦ h x (hp₁.symm.subset hx)
    exact (ih₁ h hm).trans (ih₂ hm h')

/-- Cut-free derivations in a standard single-conclusion sequent calculus for intuitionistic
linear logic with subexponentials (`SELL`) over signature `Σ` (`lem:fragment-closure`). -/
inductive SELLCutFree {Z : Type uZ} {At : Type uA} (S : SubexpSignature Z) :
    List (Z × SELLFormula Z At) → SELLFormula Z At → Type (max uZ uA) where
  /-- Identity axiom. -/
  | ax (z : Z) (A : SELLFormula Z At) : SELLCutFree S [(z, A)] A
  /-- Multiplicative unit right rule. -/
  | unitR : SELLCutFree S [] .unit
  /-- Multiplicative unit left rule. -/
  | unitL {Γ} {z : Z} {C} : SELLCutFree S Γ C → SELLCutFree S ((z, .unit) :: Γ) C
  /-- Tensor right rule. -/
  | tensorR {Γ Δ} {A B} :
      SELLCutFree S Γ A → SELLCutFree S Δ B → SELLCutFree S (Γ ++ Δ) (.tensor A B)
  /-- Tensor left rule. -/
  | tensorL {Γ} {z : Z} {A B C} :
      SELLCutFree S ((z, A) :: (z, B) :: Γ) C → SELLCutFree S ((z, .tensor A B) :: Γ) C
  /-- Linear implication right rule. -/
  | lollipopR {Γ} {z : Z} {A B} :
      SELLCutFree S ((z, A) :: Γ) B → SELLCutFree S Γ (.lollipop A B)
  /-- Linear implication left rule. -/
  | lollipopL {Γ Δ} {z : Z} {A B C} :
      SELLCutFree S Γ A → SELLCutFree S ((z, B) :: Δ) C →
      SELLCutFree S ((z, .lollipop A B) :: (Γ ++ Δ)) C
  /-- Additive conjunction right rule. -/
  | withR {Γ} {A B} :
      SELLCutFree S Γ A → SELLCutFree S Γ B → SELLCutFree S Γ (.with_ A B)
  /-- Additive conjunction left rule (first projection). -/
  | withL₁ {Γ} {z : Z} {A B C} :
      SELLCutFree S ((z, A) :: Γ) C → SELLCutFree S ((z, .with_ A B) :: Γ) C
  /-- Additive conjunction left rule (second projection). -/
  | withL₂ {Γ} {z : Z} {A B C} :
      SELLCutFree S ((z, B) :: Γ) C → SELLCutFree S ((z, .with_ A B) :: Γ) C
  /-- Additive truth right rule. -/
  | topR {Γ} : SELLCutFree S Γ .top
  /-- Additive disjunction right rule (left injection). -/
  | oplusR₁ {Γ} {A B} : SELLCutFree S Γ A → SELLCutFree S Γ (.oplus A B)
  /-- Additive disjunction right rule (right injection). -/
  | oplusR₂ {Γ} {A B} : SELLCutFree S Γ B → SELLCutFree S Γ (.oplus A B)
  /-- Additive disjunction left rule. -/
  | oplusL {Γ} {z : Z} {A B C} :
      SELLCutFree S ((z, A) :: Γ) C → SELLCutFree S ((z, B) :: Γ) C →
      SELLCutFree S ((z, .oplus A B) :: Γ) C
  /-- Additive falsum left rule. -/
  | zeroL {Γ} {z : Z} {C} : SELLCutFree S ((z, .zero) :: Γ) C
  /-- Subexponential promotion right rule. -/
  | subexpR {Γ} {z : Z} {A} (hpre : ∀ x ∈ Γ, S.preorder.le z x.1) :
      SELLCutFree S Γ A → SELLCutFree S Γ (.subexp z A)
  /-- Subexponential dereliction / left rule. -/
  | subexpL {Γ} {z u : Z} {A C} :
      SELLCutFree S ((u, A) :: Γ) C → SELLCutFree S ((z, .subexp u A) :: Γ) C
  /-- Zone-indexed weakening for `z ∈ Σ.W`. -/
  | weak {Γ} {z : Z} (hz : z ∈ S.W) (A : SELLFormula Z At) {B} :
      SELLCutFree S Γ B → SELLCutFree S ((z, A) :: Γ) B
  /-- Zone-indexed contraction for `z ∈ Σ.C`. -/
  | contr {Γ} {z : Z} (hz : z ∈ S.C) (A : SELLFormula Z At) {B} :
      SELLCutFree S ((z, A) :: (z, A) :: Γ) B → SELLCutFree S ((z, A) :: Γ) B
  /-- Explicit exchange rule on ordered contexts. -/
  | exchange {Γ Γ'} {B} (hp : Γ.Perm Γ') : SELLCutFree S Γ B → SELLCutFree S Γ' B

/-- Predicate stating that every formula occurring anywhere in a cut-free `SELL` derivation
is tensorial and every inference belongs to the cut-free rules of `TZ_Σ` (modulo exchange). -/
def SELLCutFree.InTensorialFragment {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z} :
    {Γ : List (Z × SELLFormula Z At)} → {A : SELLFormula Z At} → SELLCutFree S Γ A → Prop
  | _, _, .ax _ A => A.IsTensorial
  | _, _, .unitR => True
  | _, _, .unitL π₀ => π₀.InTensorialFragment
  | _, _, .tensorR π₁ π₂ => π₁.InTensorialFragment ∧ π₂.InTensorialFragment
  | _, _, .tensorL π₀ => π₀.InTensorialFragment
  | _, _, .lollipopR _ => False
  | _, _, .lollipopL _ _ => False
  | _, _, .withR _ _ => False
  | _, _, .withL₁ _ => False
  | _, _, .withL₂ _ => False
  | _, _, .topR => False
  | _, _, .oplusR₁ _ => False
  | _, _, .oplusR₂ _ => False
  | _, _, .oplusL _ _ => False
  | _, _, .zeroL => False
  | _, _, .subexpR _ _ => False
  | _, _, .subexpL _ => False
  | _, _, .weak _ A π₀ => A.IsTensorial ∧ π₀.InTensorialFragment
  | _, _, .contr _ A π₀ => A.IsTensorial ∧ π₀.InTensorialFragment
  | _, _, .exchange _ π₀ => π₀.InTensorialFragment

/-- Lemma (`lem:fragment-closure`): if a cut-free `SELL` derivation has an end-sequent whose
formulas are all tensorial, then every formula occurring anywhere in the derivation is tensorial
and every inference belongs to the cut-free rules of `TZ_Σ` (modulo exchange), yielding a
cut-free `TZ_Σ` derivation of the corresponding sequent. -/
theorem fragment_closure {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z}
    {Γ : List (Z × SELLFormula Z At)} {A : SELLFormula Z At}
    (π : SELLCutFree S Γ A)
    (hΓ : ∀ x ∈ Γ, x.2.IsTensorial) (hA : A.IsTensorial) :
    π.InTensorialFragment ∧
      Nonempty (TZCutFree S (sellCtxToZoneContext Γ hΓ) (A.toTensor hA)) := by
  induction π with
  | ax z B =>
    refine ⟨hA, ⟨?_⟩⟩
    simpa [sellCtxToZoneContext] using TZCutFree.ax z (B.toTensor hA)
  | unitR =>
    exact ⟨trivial, ⟨.unitR⟩⟩
  | @unitL Γ₀ _ _ π₀ ih =>
    have hΓ' : ∀ x ∈ Γ₀, x.2.IsTensorial := fun x hx ↦ hΓ x (by simp [hx])
    rcases ih hΓ' hA with ⟨hfrag, ⟨d⟩⟩
    exact ⟨hfrag, ⟨.unitL d⟩⟩
  | @tensorR Γ₁ Γ₂ A₁ A₂ π₁ π₂ ih₁ ih₂ =>
    have hA₁ : A₁.IsTensorial := by cases hA; assumption
    have hA₂ : A₂.IsTensorial := by cases hA; assumption
    have hΓ₁ : ∀ x ∈ Γ₁, x.2.IsTensorial := fun x hx ↦ hΓ x (List.mem_append_left Γ₂ hx)
    have hΓ₂ : ∀ x ∈ Γ₂, x.2.IsTensorial := fun x hx ↦ hΓ x (List.mem_append_right Γ₁ hx)
    rcases ih₁ hΓ₁ hA₁ with ⟨hf₁, ⟨d₁⟩⟩
    rcases ih₂ hΓ₂ hA₂ with ⟨hf₂, ⟨d₂⟩⟩
    refine ⟨⟨hf₁, hf₂⟩, ⟨?_⟩⟩
    rw [sellCtxToZoneContext_append Γ₁ Γ₂ hΓ]
    exact .tensorR d₁ d₂
  | @tensorL Γ₀ z A₁ A₂ C π₀ ih =>
    have hT : (SELLFormula.tensor A₁ A₂).IsTensorial := hΓ (z, .tensor A₁ A₂) (by simp)
    have hA₁ : A₁.IsTensorial := by cases hT; assumption
    have hA₂ : A₂.IsTensorial := by cases hT; assumption
    have hΓ₀ : ∀ x ∈ (z, A₁) :: (z, A₂) :: Γ₀, x.2.IsTensorial := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hA₁
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hA₂
        · exact hΓ x (by simp [hx''])
    rcases ih hΓ₀ hA with ⟨hfrag, ⟨d⟩⟩
    refine ⟨hfrag, ⟨?_⟩⟩
    simpa [sellCtxToZoneContext, SELLFormula.toTensor] using TZCutFree.tensorL d
  | lollipopR _ => cases hA
  | @lollipopL _ _ z A₁ A₂ _ _ _ =>
    have h := hΓ (z, .lollipop A₁ A₂) (by simp)
    cases h
  | withR _ _ => cases hA
  | @withL₁ _ z A₁ A₂ _ _ =>
    have h := hΓ (z, .with_ A₁ A₂) (by simp)
    cases h
  | @withL₂ _ z A₁ A₂ _ _ =>
    have h := hΓ (z, .with_ A₁ A₂) (by simp)
    cases h
  | topR => cases hA
  | oplusR₁ _ => cases hA
  | oplusR₂ _ => cases hA
  | @oplusL _ z A₁ A₂ _ _ _ =>
    have h := hΓ (z, .oplus A₁ A₂) (by simp)
    cases h
  | @zeroL _ z _ =>
    have h := hΓ (z, .zero) (by simp)
    cases h
  | subexpR _ _ => cases hA
  | @subexpL _ z u A₁ _ _ =>
    have h := hΓ (z, .subexp u A₁) (by simp)
    cases h
  | @weak Γ₀ z hz B C π₀ ih =>
    have hB : B.IsTensorial := hΓ (z, B) (by simp)
    have hΓ₀ : ∀ x ∈ Γ₀, x.2.IsTensorial := fun x hx ↦ hΓ x (by simp [hx])
    rcases ih hΓ₀ hA with ⟨hfrag, ⟨d⟩⟩
    exact ⟨⟨hB, hfrag⟩, ⟨.weak hz (B.toTensor hB) d⟩⟩
  | @contr Γ₀ z hz B C π₀ ih =>
    have hB : B.IsTensorial := hΓ (z, B) (by simp)
    have hΓ₀ : ∀ x ∈ (z, B) :: (z, B) :: Γ₀, x.2.IsTensorial := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hB
      · exact hΓ x hx'
    rcases ih hΓ₀ hA with ⟨hfrag, ⟨d⟩⟩
    refine ⟨⟨hB, hfrag⟩, ⟨?_⟩⟩
    simpa [sellCtxToZoneContext] using TZCutFree.contr hz (B.toTensor hB) d
  | @exchange Γ₁ Γ₂ B hp π₀ ih =>
    have hΓ₁ : ∀ x ∈ Γ₁, x.2.IsTensorial := fun x hx ↦ hΓ x (hp.subset hx)
    rcases ih hΓ₁ hA with ⟨hfrag, ⟨d⟩⟩
    refine ⟨hfrag, ⟨?_⟩⟩
    rwa [← sellCtxToZoneContext_perm hp hΓ₁ hΓ]

/-! ### Non-admissibility of the literal unguarded `cut` rule (`def:tz`) -/

/-- No cut-free derivation derives `I` from a nonempty context of atoms whose zones all forbid
weakening. -/
theorem isEmpty_cutFree_unit_of_atoms_no_weak {Z : Type uZ} {At : Type uA}
    {S : SubexpSignature Z} {Γ : ZoneContext Z At}
    (hne : Γ ≠ 0)
    (hatom : ∀ x ∈ Γ, x.1 ∉ S.W ∧ ∃ p : At, x.2 = .atom p) :
    IsEmpty (TZCutFree S Γ .unit) := by
  refine ⟨fun π ↦ ?_⟩
  suffices h : ∀ {Δ : ZoneContext Z At} {B : TensorFormula At},
      TZCutFree S Δ B → B = .unit → Δ ≠ 0 →
      (∀ x ∈ Δ, x.1 ∉ S.W ∧ ∃ p : At, x.2 = .atom p) → False from
    h π rfl hne hatom
  intro Δ B d
  induction d with
  | ax z A =>
    intro hB _ hat
    subst hB
    rcases (hat (z, .unit) (by simp)).2 with ⟨p, hp⟩
    cases hp
  | unitR =>
    intro _ hΔ _
    exact hΔ rfl
  | tensorR _ _ =>
    intro hB _ _
    cases hB
  | @tensorL _ z A₁ A₂ _ _ =>
    intro _ _ hat
    rcases (hat (z, .tensor A₁ A₂) (by simp)).2 with ⟨p, hp⟩
    cases hp
  | @unitL _ z _ _ =>
    intro _ _ hat
    rcases (hat (z, .unit) (by simp)).2 with ⟨p, hp⟩
    cases hp
  | @weak _ z hz A _ _ =>
    intro _ _ hat
    exact (hat (z, A) (by simp)).1 hz
  | @contr _ z _ A _ _ ih =>
    intro hB _ hat
    apply ih hB (by simp)
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hat (z, A) (by simp)
    · exact hat x hx'

/-- In any cut-free derivation whose antecedent contains no contraction zones, the number of
atoms in the succedent is bounded by the number of atoms in the antecedent. -/
theorem atomCount_le_of_cutFree_no_contr {Z : Type uZ} {At : Type uA}
    {S : SubexpSignature Z} {Γ : ZoneContext Z At} {B : TensorFormula At}
    (π : TZCutFree S Γ B) (hnoC : ∀ x ∈ Γ, x.1 ∉ S.C) :
    B.atomCount ≤ ctxAtomCount Γ := by
  induction π with
  | ax z A => simp [ctxAtomCount]
  | unitR => simp [TensorFormula.atomCount]
  | tensorR _ _ ih₁ ih₂ =>
    have h₁ := ih₁ (fun x hx ↦ hnoC x (Multiset.mem_add.mpr (Or.inl hx)))
    have h₂ := ih₂ (fun x hx ↦ hnoC x (Multiset.mem_add.mpr (Or.inr hx)))
    simp only [TensorFormula.atomCount, ctxAtomCount_add]
    omega
  | @tensorL Γ₀ z A B C _ ih =>
    have h' : ∀ x ∈ (z, A) ::ₘ (z, B) ::ₘ Γ₀, x.1 ∉ S.C := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact hnoC (z, .tensor A B) (by simp)
      · rcases Multiset.mem_cons.mp hx' with rfl | hx''
        · exact hnoC (z, .tensor A B) (by simp)
        · exact hnoC x (Multiset.mem_cons_of_mem hx'')
    have hle := ih h'
    simp only [ctxAtomCount_cons, TensorFormula.atomCount] at hle ⊢
    omega
  | @unitL Γ₀ z C _ ih =>
    have hle := ih (fun x hx ↦ hnoC x (Multiset.mem_cons_of_mem hx))
    simp only [ctxAtomCount_cons, TensorFormula.atomCount]
    omega
  | @weak Γ₀ z _ A B _ ih =>
    have hle := ih (fun x hx ↦ hnoC x (Multiset.mem_cons_of_mem hx))
    simp only [ctxAtomCount_cons]
    omega
  | @contr _ z hz A _ _ =>
    exact False.elim (hnoC (z, A) (by simp) hz)

/-- Counterexample (weakening leakage): for any subexponential signature `Σ` having a weakening
zone `p ∈ Σ.W` and a non-weakening zone `l ∉ Σ.W`, the sequent `l : atom a ⊢ I` is derivable
in the literal unguarded calculus `TZLiteral Σ`, yet admits no cut-free derivation. -/
theorem literal_cut_not_admissible_of_weak {Z : Type uZ} {At : Type uA}
    (S : SubexpSignature Z) {p l : Z} (hp : p ∈ S.W) (hl : l ∉ S.W) (a : At) :
    Nonempty (TZLiteral S {(l, .atom a)} .unit) ∧
      IsEmpty (TZCutFree S {(l, .atom a)} .unit) := by
  constructor
  · refine ⟨?_⟩
    have h1 : TZLiteral S {(l, .atom a)} (.atom a) := .ax l (.atom a)
    have h2 : TZLiteral S ((p, .atom a) ::ₘ 0) .unit := .weak hp (.atom a) .unitR
    have h3 : TZLiteral S ({(l, .atom a)} + 0) .unit := .cut h1 h2
    simpa using h3
  · apply isEmpty_cutFree_unit_of_atoms_no_weak (by simp)
    intro x hx
    simp only [Multiset.mem_singleton] at hx
    subst hx
    exact ⟨hl, a, rfl⟩

/-- Counterexample (contraction leakage): for any subexponential signature `Σ` having a
contraction zone `r ∈ Σ.C` and a non-contraction zone `l ∉ Σ.C`, the sequent
`l : atom a ⊢ atom a ⊗ atom a` is derivable in the literal unguarded calculus `TZLiteral Σ`,
yet admits no cut-free derivation. -/
theorem literal_cut_not_admissible_of_contr {Z : Type uZ} {At : Type uA}
    (S : SubexpSignature Z) {r l : Z} (hr : r ∈ S.C) (hl : l ∉ S.C) (a : At) :
    Nonempty (TZLiteral S {(l, .atom a)} (.tensor (.atom a) (.atom a))) ∧
      IsEmpty (TZCutFree S {(l, .atom a)} (.tensor (.atom a) (.atom a))) := by
  constructor
  · refine ⟨?_⟩
    have h1 : TZLiteral S {(l, .atom a)} (.atom a) := .ax l (.atom a)
    have h2 : TZLiteral S ({(r, .atom a)} + {(r, .atom a)}) (.tensor (.atom a) (.atom a)) :=
      .tensorR (.ax r (.atom a)) (.ax r (.atom a))
    have h2' : TZLiteral S ((r, .atom a) ::ₘ (r, .atom a) ::ₘ 0) (.tensor (.atom a) (.atom a)) := by
      simpa using h2
    have h3 : TZLiteral S ((r, .atom a) ::ₘ 0) (.tensor (.atom a) (.atom a)) :=
      .contr hr (.atom a) h2'
    have h4 : TZLiteral S ({(l, .atom a)} + 0) (.tensor (.atom a) (.atom a)) := .cut h1 h3
    simpa using h4
  · refine ⟨fun π ↦ ?_⟩
    have hle := atomCount_le_of_cutFree_no_contr π (by
      intro x hx
      simp only [Multiset.mem_singleton] at hx
      subst hx
      exact hl)
    simp [TensorFormula.atomCount, ctxAtomCount] at hle

/-! ### Multiset splitting helpers for direct cut elimination -/

section CutElimination

variable {Z : Type uZ} {At : Type uA} {S : SubexpSignature Z}

private lemma multiset_cons_eq_cons_cases {α : Type*} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ ∃ u : Multiset α, s = b ::ₘ u ∧ t = a ::ₘ u := by
  classical
  by_cases hab : a = b
  · subst hab
    exact Or.inl ⟨rfl, Multiset.cons_inj_right a |>.mp h⟩
  · have hb : b ∈ s := by
      have hmem : b ∈ a ::ₘ s := by rw [h]; exact Multiset.mem_cons_self b t
      rcases Multiset.mem_cons.mp hmem with hba | hbs
      · exact False.elim (hab hba.symm)
      · exact hbs
    rcases Multiset.exists_cons_of_mem hb with ⟨u, rfl⟩
    refine Or.inr ⟨u, rfl, ?_⟩
    rw [Multiset.cons_swap] at h
    exact (Multiset.cons_inj_right b).mp h.symm

private lemma multiset_cons_eq_add_replicate {α : Type*} {a b : α} {s t : Multiset α} {k : ℕ}
    (h : b ::ₘ t = s + Multiset.replicate (k + 1) a) :
    (b = a ∧ t = s + Multiset.replicate k a) ∨
      ∃ s' : Multiset α, s = b ::ₘ s' ∧ t = s' + Multiset.replicate (k + 1) a := by
  rw [Multiset.replicate_succ, Multiset.add_cons] at h
  rcases multiset_cons_eq_cons_cases h with ⟨rfl, rfl⟩ | ⟨u, rfl, hu⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · classical
    by_cases hba : b = a
    · subst hba
      left
      refine ⟨rfl, ?_⟩
      rw [← hu]
    · have hb : b ∈ s := by
        have hmem : b ∈ s + Multiset.replicate k a := by
          rw [hu]; exact Multiset.mem_cons_self b u
        rcases Multiset.mem_add.mp hmem with hbs | hbr
        · exact hbs
        · exact False.elim (hba (Multiset.eq_of_mem_replicate hbr))
      rcases Multiset.exists_cons_of_mem hb with ⟨s', rfl⟩
      right
      refine ⟨s', rfl, ?_⟩
      rw [Multiset.cons_add] at hu
      have hu' : u = s' + Multiset.replicate k a := (Multiset.cons_inj_right b).mp hu.symm
      rw [hu', Multiset.replicate_succ, Multiset.add_cons]

private lemma multiset_add_eq_add_replicate {α : Type*} {a : α} {s t₁ t₂ : Multiset α} :
    ∀ {k : ℕ}, t₁ + t₂ = s + Multiset.replicate k a →
    ∃ k₁ k₂ : ℕ, ∃ s₁ s₂ : Multiset α,
      k₁ + k₂ = k ∧ s₁ + s₂ = s ∧
      t₁ = s₁ + Multiset.replicate k₁ a ∧ t₂ = s₂ + Multiset.replicate k₂ a
  | 0, h => by
    simp only [Multiset.replicate_zero, add_zero] at h
    exact ⟨0, 0, t₁, t₂, rfl, h, by simp, by simp⟩
  | k + 1, h => by
    have ha : a ∈ t₁ + t₂ := by
      rw [h, Multiset.replicate_succ, Multiset.add_cons]
      exact Multiset.mem_cons_self a _
    rcases Multiset.mem_add.mp ha with ha₁ | ha₂
    · rcases Multiset.exists_cons_of_mem ha₁ with ⟨t₁', rfl⟩
      rw [Multiset.cons_add, Multiset.replicate_succ, Multiset.add_cons] at h
      have h' : t₁' + t₂ = s + Multiset.replicate k a := (Multiset.cons_inj_right a).mp h
      rcases multiset_add_eq_add_replicate h' with ⟨k₁, k₂, s₁, s₂, hk, hs, ht₁, ht₂⟩
      refine ⟨k₁ + 1, k₂, s₁, s₂, by omega, hs, ?_, ht₂⟩
      rw [ht₁, Multiset.replicate_succ, Multiset.add_cons]
    · rcases Multiset.exists_cons_of_mem ha₂ with ⟨t₂', rfl⟩
      rw [Multiset.add_cons, Multiset.replicate_succ, Multiset.add_cons] at h
      have h' : t₁ + t₂' = s + Multiset.replicate k a := (Multiset.cons_inj_right a).mp h
      rcases multiset_add_eq_add_replicate h' with ⟨k₁, k₂, s₁, s₂, hk, hs, ht₁, ht₂⟩
      refine ⟨k₁, k₂ + 1, s₁, s₂, by omega, hs, ht₁, ?_⟩
      rw [ht₂, Multiset.replicate_succ, Multiset.add_cons]

private lemma multiset_singleton_eq_add_replicate {α : Type*} {a b : α} {s : Multiset α} {k : ℕ}
    (h : ({b} : Multiset α) = s + Multiset.replicate (k + 1) a) :
    k = 0 ∧ s = 0 ∧ b = a := by
  have hcard := congrArg Multiset.card h
  simp only [Multiset.card_singleton, Multiset.card_add, Multiset.card_replicate] at hcard
  have hk0 : k = 0 := by omega
  have hs0 : s = 0 := Multiset.card_eq_zero.mp (by omega)
  subst hk0
  subst hs0
  simp only [zero_add, Multiset.replicate_one, Multiset.singleton_inj] at h
  exact ⟨rfl, rfl, h⟩

private lemma weakMany_nonempty {Δ : ZoneContext Z At} {B : TensorFormula At}
    (Γ : ZoneContext Z At) (hW : ∀ x ∈ Γ, x.1 ∈ S.W) (π : TZCutFree S Δ B) :
    Nonempty (TZCutFree S (Γ + Δ) B) := by
  induction Γ using Multiset.induction with
  | empty => exact ⟨by simpa using π⟩
  | @cons x Γ' ih =>
    rcases x with ⟨z, A⟩
    have hz : z ∈ S.W := hW (z, A) (Multiset.mem_cons_self _ _)
    have hW' : ∀ y ∈ Γ', y.1 ∈ S.W := fun y hy ↦ hW y (Multiset.mem_cons_of_mem hy)
    rcases ih hW' with ⟨d⟩
    rw [Multiset.cons_add]
    exact ⟨.weak hz A d⟩

/-- Iterated weakening over an entire context `Γ` of weakening zones. -/
noncomputable def TZCutFree.weakMany {Δ : ZoneContext Z At} {B : TensorFormula At}
    (Γ : ZoneContext Z At) (hW : ∀ x ∈ Γ, x.1 ∈ S.W) (π : TZCutFree S Δ B) :
    TZCutFree S (Γ + Δ) B :=
  Classical.choice (weakMany_nonempty Γ hW π)

private lemma contrMany_nonempty {Δ : ZoneContext Z At} {B : TensorFormula At}
    (Γ : ZoneContext Z At) (hC : ∀ x ∈ Γ, x.1 ∈ S.C) :
    TZCutFree S (Γ + Γ + Δ) B → Nonempty (TZCutFree S (Γ + Δ) B) := by
  induction Γ using Multiset.induction generalizing Δ with
  | empty =>
    intro π
    exact ⟨by simpa using π⟩
  | @cons x Γ' ih =>
    intro π
    rcases x with ⟨z, A⟩
    have hz : z ∈ S.C := hC (z, A) (Multiset.mem_cons_self _ _)
    have hC' : ∀ y ∈ Γ', y.1 ∈ S.C := fun y hy ↦ hC y (Multiset.mem_cons_of_mem hy)
    have hrew : (z, A) ::ₘ Γ' + (z, A) ::ₘ Γ' + Δ =
        Γ' + Γ' + ((z, A) ::ₘ (z, A) ::ₘ Δ) := by
      simp only [Multiset.cons_add, Multiset.add_cons]
    rcases ih hC' (hrew ▸ π) with ⟨π'⟩
    have hrew2 : Γ' + ((z, A) ::ₘ (z, A) ::ₘ Δ) =
        (z, A) ::ₘ (z, A) ::ₘ (Γ' + Δ) := by
      simp only [Multiset.add_cons]
    have π'' : TZCutFree S ((z, A) ::ₘ (Γ' + Δ)) B := .contr hz A (hrew2 ▸ π')
    rw [Multiset.cons_add]
    exact ⟨π''⟩

/-- Iterated contraction over an entire context `Γ` of contraction zones. -/
noncomputable def TZCutFree.contrMany {Δ : ZoneContext Z At} {B : TensorFormula At}
    (Γ : ZoneContext Z At) (hC : ∀ x ∈ Γ, x.1 ∈ S.C) (π : TZCutFree S (Γ + Γ + Δ) B) :
    TZCutFree S (Γ + Δ) B :=
  Classical.choice (contrMany_nonempty Γ hC π)

private lemma TZCutFree.height_cast {Γ₁ Γ₂ : ZoneContext Z At} {B : TensorFormula At}
    (h : Γ₁ = Γ₂) (π : TZCutFree S Γ₁ B) : (h ▸ π).height = π.height := by
  subst h
  rfl

/-- Height-preserving zone relabeling in cut-free `TZ_Σ`: replacing one occurrence of `z : A`
by `w : A` is admissible whenever `w` inherits `z`'s weakening and contraction permissions. -/
theorem TZCutFree.relabelZone {z w : Z}
    (hW : z ∈ S.W → w ∈ S.W) (hC : z ∈ S.C → w ∈ S.C) :
    ∀ (n : ℕ) {Γ Δ : ZoneContext Z At} {A B : TensorFormula At}
      (π : TZCutFree S Γ B), π.height ≤ n → Γ = (z, A) ::ₘ Δ →
      ∃ π' : TZCutFree S ((w, A) ::ₘ Δ) B, π'.height ≤ n
  | n, _, Δ, A, _, .ax u C, _, hEq => by
    have h1 : ({(u, C)} : Multiset _) = Δ + Multiset.replicate 1 (z, A) := by
      rw [hEq, Multiset.replicate_one, add_comm, Multiset.singleton_add]
    rcases multiset_singleton_eq_add_replicate h1 with ⟨_, hΔ, hpair⟩
    subst hΔ
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨TZCutFree.ax w C, by simp [TZCutFree.height]⟩
  | _, _, _, _, _, .unitR, _, hEq => by
    simp at hEq
  | 0, _, _, _, _, .tensorR _ _, hh, _ => by
    simp [TZCutFree.height] at hh
  | n + 1, _, Δ, A, _, @TZCutFree.tensorR _ _ _ Γ₁ Γ₂ _ _ π₁ π₂, hh, hEq => by
    simp only [TZCutFree.height, Nat.add_le_add_iff_right, max_le_iff] at hh
    have hmem : (z, A) ∈ Γ₁ + Γ₂ := by rw [hEq]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hmem with hm₁ | hm₂
    · rcases Multiset.exists_cons_of_mem hm₁ with ⟨Γ₁', hΓ₁⟩
      have hΔ : Δ = Γ₁' + Γ₂ := by
        rw [hΓ₁, Multiset.cons_add] at hEq
        exact (Multiset.cons_inj_right (z, A)).mp hEq.symm
      rcases relabelZone hW hC n π₁ hh.1 hΓ₁ with ⟨π₁', hh₁'⟩
      have hconcl : ((w, A) ::ₘ Γ₁') + Γ₂ = (w, A) ::ₘ Δ := by
        rw [hΔ, Multiset.cons_add]
      exact ⟨hconcl ▸ .tensorR π₁' π₂, by
        rw [TZCutFree.height_cast]
        simp only [TZCutFree.height]
        omega⟩
    · rcases Multiset.exists_cons_of_mem hm₂ with ⟨Γ₂', hΓ₂⟩
      have hΔ : Δ = Γ₁ + Γ₂' := by
        rw [hΓ₂, Multiset.add_cons] at hEq
        exact (Multiset.cons_inj_right (z, A)).mp hEq.symm
      rcases relabelZone hW hC n π₂ hh.2 hΓ₂ with ⟨π₂', hh₂'⟩
      have hconcl : Γ₁ + ((w, A) ::ₘ Γ₂') = (w, A) ::ₘ Δ := by
        rw [hΔ, Multiset.add_cons]
      exact ⟨hconcl ▸ .tensorR π₁ π₂', by
        rw [TZCutFree.height_cast]
        simp only [TZCutFree.height]
        omega⟩
  | 0, _, _, _, _, .tensorL _, hh, _ => by
    simp [TZCutFree.height] at hh
  | n + 1, _, Δ, A, _, .tensorL (Γ := Γ₀) (z := u) (A := A₁) (B := A₂) π₀, hh, hEq => by
    simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh
    rcases multiset_cons_eq_cons_cases hEq with ⟨hpair, hΔ⟩ | ⟨Γ', hΓ', hΔ⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      subst hΔ
      rcases relabelZone hW hC n π₀ hh rfl with ⟨π₁, hh₁⟩
      have hswap : (w, A₁) ::ₘ (u, A₂) ::ₘ Γ₀ = (u, A₂) ::ₘ (w, A₁) ::ₘ Γ₀ :=
        Multiset.cons_swap _ _ _
      rcases relabelZone hW hC n π₁ hh₁ hswap with ⟨π₂, hh₂⟩
      have hswap2 : (w, A₂) ::ₘ (w, A₁) ::ₘ Γ₀ = (w, A₁) ::ₘ (w, A₂) ::ₘ Γ₀ :=
        Multiset.cons_swap _ _ _
      exact ⟨.tensorL (hswap2 ▸ π₂), by
        simp only [TZCutFree.height, TZCutFree.height_cast]
        omega⟩
    · have hprem : (u, A₁) ::ₘ (u, A₂) ::ₘ Γ₀ = (z, A) ::ₘ (u, A₁) ::ₘ (u, A₂) ::ₘ Γ' := by
        rw [hΓ', Multiset.cons_swap (u, A₂) (z, A), Multiset.cons_swap (u, A₁) (z, A)]
      rcases relabelZone hW hC n π₀ hh hprem with ⟨π₀', hh₀'⟩
      have hrew : (w, A) ::ₘ (u, A₁) ::ₘ (u, A₂) ::ₘ Γ' =
          (u, A₁) ::ₘ (u, A₂) ::ₘ (w, A) ::ₘ Γ' := by
        rw [Multiset.cons_swap (w, A) (u, A₁), Multiset.cons_swap (w, A) (u, A₂)]
      have hconcl : (u, .tensor A₁ A₂) ::ₘ (w, A) ::ₘ Γ' = (w, A) ::ₘ Δ := by
        rw [hΔ, Multiset.cons_swap]
      exact ⟨hconcl ▸ .tensorL (hrew ▸ π₀'), by
        simp only [TZCutFree.height_cast, TZCutFree.height]
        omega⟩
  | 0, _, _, _, _, .unitL _, hh, _ => by
    simp [TZCutFree.height] at hh
  | n + 1, _, Δ, A, _, .unitL (z := u) π₀, hh, hEq => by
    simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh
    rcases multiset_cons_eq_cons_cases hEq with ⟨hpair, hΔ⟩ | ⟨Γ', hΓ', hΔ⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      subst hΔ
      exact ⟨.unitL π₀, by simp [TZCutFree.height]; omega⟩
    · rcases relabelZone hW hC n π₀ hh hΓ' with ⟨π₀', hh₀'⟩
      have hconcl : (u, .unit) ::ₘ (w, A) ::ₘ Γ' = (w, A) ::ₘ Δ := by
        rw [hΔ, Multiset.cons_swap]
      exact ⟨hconcl ▸ .unitL π₀', by
        simp only [TZCutFree.height_cast, TZCutFree.height]
        omega⟩
  | 0, _, _, _, _, .weak _ _ _, hh, _ => by
    simp [TZCutFree.height] at hh
  | n + 1, _, Δ, A, _, .weak (z := u) hu D π₀, hh, hEq => by
    simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh
    rcases multiset_cons_eq_cons_cases hEq with ⟨hpair, hΔ⟩ | ⟨Γ', hΓ', hΔ⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      subst hΔ
      exact ⟨.weak (hW hu) D π₀, by simp [TZCutFree.height]; omega⟩
    · rcases relabelZone hW hC n π₀ hh hΓ' with ⟨π₀', hh₀'⟩
      have hconcl : (u, D) ::ₘ (w, A) ::ₘ Γ' = (w, A) ::ₘ Δ := by
        rw [hΔ, Multiset.cons_swap]
      exact ⟨hconcl ▸ .weak hu D π₀', by
        simp only [TZCutFree.height_cast, TZCutFree.height]
        omega⟩
  | 0, _, _, _, _, .contr _ _ _, hh, _ => by
    simp [TZCutFree.height] at hh
  | n + 1, _, Δ, A, _, .contr (Γ := Γ₀) (z := u) hu D π₀, hh, hEq => by
    simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh
    rcases multiset_cons_eq_cons_cases hEq with ⟨hpair, hΔ⟩ | ⟨Γ', hΓ', hΔ⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      subst hΔ
      rcases relabelZone hW hC n π₀ hh rfl with ⟨π₁, hh₁⟩
      have hswap : (w, D) ::ₘ (u, D) ::ₘ Γ₀ = (u, D) ::ₘ (w, D) ::ₘ Γ₀ :=
        Multiset.cons_swap _ _ _
      rcases relabelZone hW hC n π₁ hh₁ hswap with ⟨π₂, hh₂⟩
      exact ⟨.contr (hC hu) D π₂, by simp [TZCutFree.height]; omega⟩
    · have hprem : (u, D) ::ₘ (u, D) ::ₘ Γ₀ = (z, A) ::ₘ (u, D) ::ₘ (u, D) ::ₘ Γ' := by
        rw [hΓ', Multiset.cons_swap (u, D) (z, A), Multiset.cons_swap (u, D) (z, A)]
      rcases relabelZone hW hC n π₀ hh hprem with ⟨π₀', hh₀'⟩
      have hrew : (w, A) ::ₘ (u, D) ::ₘ (u, D) ::ₘ Γ' =
          (u, D) ::ₘ (u, D) ::ₘ (w, A) ::ₘ Γ' := by
        rw [Multiset.cons_swap (w, A) (u, D), Multiset.cons_swap (w, A) (u, D)]
      have hconcl : (u, D) ::ₘ (w, A) ::ₘ Γ' = (w, A) ::ₘ Δ := by
        rw [hΔ, Multiset.cons_swap]
      exact ⟨hconcl ▸ .contr hu D (hrew ▸ π₀'), by
        simp only [TZCutFree.height_cast, TZCutFree.height]
        omega⟩

/-- Cutting a cut-free derivation of `Γ ⊢ I` against `Δ ⊢ B` yields `Γ + Δ ⊢ B`. -/
noncomputable def TZCutFree.cutUnit {Γ Δ : ZoneContext Z At} {B : TensorFormula At}
    (π₁ : TZCutFree S Γ .unit) (π₂ : TZCutFree S Δ B) : TZCutFree S (Γ + Δ) B := by
  suffices h : ∀ {Γ' : ZoneContext Z At} {U : TensorFormula At},
      TZCutFree S Γ' U → U = .unit → TZCutFree S (Γ' + Δ) B from
    h π₁ rfl
  intro Γ' U d
  induction d with
  | ax z A =>
    intro hU
    subst hU
    simpa [Multiset.singleton_add] using TZCutFree.unitL (z := z) π₂
  | unitR =>
    intro _
    simpa using π₂
  | tensorR _ _ =>
    intro hU
    cases hU
  | @tensorL Γ₀ z A₁ A₂ C _ ih =>
    intro hU
    have d' := ih hU
    have hrew : ((z, A₁) ::ₘ (z, A₂) ::ₘ Γ₀) + Δ = (z, A₁) ::ₘ (z, A₂) ::ₘ (Γ₀ + Δ) := by
      simp [Multiset.cons_add]
    rw [Multiset.cons_add]
    exact .tensorL (hrew ▸ d')
  | @unitL Γ₀ z C _ ih =>
    intro hU
    rw [Multiset.cons_add]
    exact .unitL (ih hU)
  | @weak Γ₀ z hz D C _ ih =>
    intro hU
    rw [Multiset.cons_add]
    exact .weak hz D (ih hU)
  | @contr Γ₀ z hz D C _ ih =>
    intro hU
    have d' := ih hU
    have hrew : ((z, D) ::ₘ (z, D) ::ₘ Γ₀) + Δ = (z, D) ::ₘ (z, D) ::ₘ (Γ₀ + Δ) := by
      simp [Multiset.cons_add]
    rw [Multiset.cons_add]
    exact .contr hz D (hrew ▸ d')

/-- Principal tensor cut reduction (`rem:principal-cut`), lifted over left rules on `π₁`:
given cut admissibility on strictly smaller formulas `A₁` and `A₂`, cutting `Γ ⊢ A₁ ⊗ A₂`
against `z : A₁, z : A₂, Δ ⊢ B` produces a cut-free derivation of `Γ + Δ ⊢ B`. -/
theorem TZCutFree.cutTensorLeft {z : Z} {A₁ A₂ B : TensorFormula At}
    (cutSmall : ∀ {F : TensorFormula At}, F.size < (TensorFormula.tensor A₁ A₂).size →
      ∀ {Γ' Δ' : ZoneContext Z At} {B' : TensorFormula At},
      (z ∈ S.W → ∀ x ∈ Γ', x.1 ∈ S.W) →
      (z ∈ S.C → ∀ x ∈ Γ', x.1 ∈ S.C) →
      TZCutFree S Γ' F → TZCutFree S ((z, F) ::ₘ Δ') B' → Nonempty (TZCutFree S (Γ' + Δ') B')) :
    ∀ {Γ Δ : ZoneContext Z At},
      (z ∈ S.W → ∀ x ∈ Γ, x.1 ∈ S.W) →
      (z ∈ S.C → ∀ x ∈ Γ, x.1 ∈ S.C) →
      TZCutFree S Γ (.tensor A₁ A₂) →
      TZCutFree S ((z, A₁) ::ₘ (z, A₂) ::ₘ Δ) B →
      Nonempty (TZCutFree S (Γ + Δ) B) := by
  intro Γ Δ hW hC π₁ π₂
  suffices h : ∀ {Γ' : ZoneContext Z At} {T : TensorFormula At} (d : TZCutFree S Γ' T),
      T = .tensor A₁ A₂ →
      (z ∈ S.W → ∀ x ∈ Γ', x.1 ∈ S.W) →
      (z ∈ S.C → ∀ x ∈ Γ', x.1 ∈ S.C) →
      Nonempty (TZCutFree S (Γ' + Δ) B) from
    h π₁ rfl hW hC
  intro Γ' T d
  induction d with
  | ax w C =>
    intro hT hW' hC'
    subst hT
    have hWw : z ∈ S.W → w ∈ S.W := fun hz ↦ hW' hz (w, .tensor A₁ A₂) (by simp)
    have hCw : z ∈ S.C → w ∈ S.C := fun hz ↦ hC' hz (w, .tensor A₁ A₂) (by simp)
    rcases TZCutFree.relabelZone hWw hCw π₂.height π₂ le_rfl rfl with ⟨π₂', hh'⟩
    have hswap : (w, A₁) ::ₘ (z, A₂) ::ₘ Δ = (z, A₂) ::ₘ (w, A₁) ::ₘ Δ :=
      Multiset.cons_swap _ _ _
    rcases TZCutFree.relabelZone hWw hCw π₂.height π₂' hh' hswap with ⟨π₂'', _⟩
    have hswap2 : (w, A₂) ::ₘ (w, A₁) ::ₘ Δ = (w, A₁) ::ₘ (w, A₂) ::ₘ Δ :=
      Multiset.cons_swap _ _ _
    exact ⟨by simpa [Multiset.singleton_add] using TZCutFree.tensorL (hswap2 ▸ π₂'')⟩
  | unitR =>
    intro hT _ _
    cases hT
  | @tensorR Γ₁ Γ₂ C₁ C₂ d₁ d₂ _ _ =>
    intro hT hW' hC'
    rcases TensorFormula.tensor.inj hT with ⟨rfl, rfl⟩
    have hW₁ : z ∈ S.W → ∀ x ∈ Γ₁, x.1 ∈ S.W :=
      fun hz x hx ↦ hW' hz x (Multiset.mem_add.mpr (Or.inl hx))
    have hC₁ : z ∈ S.C → ∀ x ∈ Γ₁, x.1 ∈ S.C :=
      fun hz x hx ↦ hC' hz x (Multiset.mem_add.mpr (Or.inl hx))
    have hW₂ : z ∈ S.W → ∀ x ∈ Γ₂, x.1 ∈ S.W :=
      fun hz x hx ↦ hW' hz x (Multiset.mem_add.mpr (Or.inr hx))
    have hC₂ : z ∈ S.C → ∀ x ∈ Γ₂, x.1 ∈ S.C :=
      fun hz x hx ↦ hC' hz x (Multiset.mem_add.mpr (Or.inr hx))
    have hsz₁ : C₁.size < (TensorFormula.tensor C₁ C₂).size := by
      simp [TensorFormula.size]; omega
    have hsz₂ : C₂.size < (TensorFormula.tensor C₁ C₂).size := by
      simp [TensorFormula.size]; omega
    rcases cutSmall hsz₁ hW₁ hC₁ d₁ π₂ with ⟨step1⟩
    have hrew1 : Γ₁ + ((z, C₂) ::ₘ Δ) = (z, C₂) ::ₘ (Γ₁ + Δ) := by
      simp [Multiset.add_cons]
    rcases cutSmall hsz₂ hW₂ hC₂ d₂ (hrew1 ▸ step1) with ⟨step2⟩
    have hrew2 : Γ₂ + (Γ₁ + Δ) = Γ₁ + Γ₂ + Δ := by ac_rfl
    exact ⟨hrew2 ▸ step2⟩
  | @tensorL Γ₀ w C₁ C₂ D _ ih =>
    intro hT hW' hC'
    have hwW : z ∈ S.W → w ∈ S.W := fun hz ↦ hW' hz (w, .tensor C₁ C₂) (by simp)
    have hwC : z ∈ S.C → w ∈ S.C := fun hz ↦ hC' hz (w, .tensor C₁ C₂) (by simp)
    have hW'' : z ∈ S.W → ∀ x ∈ (w, C₁) ::ₘ (w, C₂) ::ₘ Γ₀, x.1 ∈ S.W := by
      intro hz x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact hwW hz
      · rcases Multiset.mem_cons.mp hx' with rfl | hx''
        · exact hwW hz
        · exact hW' hz x (Multiset.mem_cons_of_mem hx'')
    have hC'' : z ∈ S.C → ∀ x ∈ (w, C₁) ::ₘ (w, C₂) ::ₘ Γ₀, x.1 ∈ S.C := by
      intro hz x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact hwC hz
      · rcases Multiset.mem_cons.mp hx' with rfl | hx''
        · exact hwC hz
        · exact hC' hz x (Multiset.mem_cons_of_mem hx'')
    rcases ih hT hW'' hC'' with ⟨d'⟩
    have hrew : ((w, C₁) ::ₘ (w, C₂) ::ₘ Γ₀) + Δ = (w, C₁) ::ₘ (w, C₂) ::ₘ (Γ₀ + Δ) := by
      simp [Multiset.cons_add]
    rw [Multiset.cons_add]
    exact ⟨.tensorL (hrew ▸ d')⟩
  | @unitL Γ₀ w D _ ih =>
    intro hT hW' hC'
    rcases ih hT (fun hz x hx ↦ hW' hz x (Multiset.mem_cons_of_mem hx))
      (fun hz x hx ↦ hC' hz x (Multiset.mem_cons_of_mem hx)) with ⟨d'⟩
    rw [Multiset.cons_add]
    exact ⟨.unitL d'⟩
  | @weak Γ₀ w hw E D _ ih =>
    intro hT hW' hC'
    rcases ih hT (fun hz x hx ↦ hW' hz x (Multiset.mem_cons_of_mem hx))
      (fun hz x hx ↦ hC' hz x (Multiset.mem_cons_of_mem hx)) with ⟨d'⟩
    rw [Multiset.cons_add]
    exact ⟨.weak hw E d'⟩
  | @contr Γ₀ w hw E D _ ih =>
    intro hT hW' hC'
    have hW'' : z ∈ S.W → ∀ x ∈ (w, E) ::ₘ (w, E) ::ₘ Γ₀, x.1 ∈ S.W := by
      intro hz x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact hW' hz (w, E) (by simp)
      · exact hW' hz x hx'
    have hC'' : z ∈ S.C → ∀ x ∈ (w, E) ::ₘ (w, E) ::ₘ Γ₀, x.1 ∈ S.C := by
      intro hz x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact hC' hz (w, E) (by simp)
      · exact hC' hz x hx'
    rcases ih hT hW'' hC'' with ⟨d'⟩
    have hrew : ((w, E) ::ₘ (w, E) ::ₘ Γ₀) + Δ = (w, E) ::ₘ (w, E) ::ₘ (Γ₀ + Δ) := by
      simp [Multiset.cons_add]
    rw [Multiset.cons_add]
    exact ⟨.contr hw E (hrew ▸ d')⟩

/-- Gentzen-style multicut admissibility in `TZCutFree Σ` under the exact structural-permission
guards `hW` and `hC`, proved by lexicographic induction on `(A.size, π₂.height)`. -/
theorem TZCutFree.multicutAux :
    ∀ (m h₂ : ℕ) {z : Z} {A B : TensorFormula At} {Γ Δ Θ : ZoneContext Z At} {k : ℕ},
      A.size ≤ m →
      (k ≥ 1 → z ∈ S.C) →
      (z ∈ S.W → ∀ x ∈ Γ, x.1 ∈ S.W) →
      (z ∈ S.C → ∀ x ∈ Γ, x.1 ∈ S.C) →
      TZCutFree S Γ A →
      (π₂ : TZCutFree S Θ B) → π₂.height ≤ h₂ →
      Θ = Δ + Multiset.replicate (k + 1) (z, A) →
      Nonempty (TZCutFree S (Γ + Δ) B)
  | m, h₂, z, A, B, Γ, Δ, _, k, hsz, hkC, hW, hC, π₁, π₂, hh₂, hΘ => by
    cases π₂ with
    | ax u C =>
      rcases multiset_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hpair⟩
      subst hΔ
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨by simpa using π₁⟩
    | unitR =>
      have hcard := congrArg Multiset.card hΘ
      simp at hcard
    | @tensorR Θ₁ Θ₂ B₁ B₂ d₁ d₂ =>
      cases h₂ with
      | zero => simp [TZCutFree.height] at hh₂
      | succ h₂' =>
        simp only [TZCutFree.height, Nat.add_le_add_iff_right, max_le_iff] at hh₂
        rcases multiset_add_eq_add_replicate hΘ with ⟨k₁, k₂, Δ₁, Δ₂, hk, hΔ, hΘ₁, hΘ₂⟩
        cases k₁ with
        | zero =>
          have hk₂ : k₂ = k + 1 := by omega
          subst hk₂
          simp only [Multiset.replicate_zero, add_zero] at hΘ₁
          subst hΘ₁
          rcases multicutAux m h₂' hsz hkC hW hC π₁ d₂ hh₂.2 hΘ₂ with ⟨r₂⟩
          have hrew : Θ₁ + (Γ + Δ₂) = Γ + Δ := by rw [← hΔ]; ac_rfl
          exact ⟨hrew ▸ .tensorR d₁ r₂⟩
        | succ k₁' =>
          cases k₂ with
          | zero =>
            have hk₁ : k₁' = k := by omega
            subst hk₁
            simp only [Multiset.replicate_zero, add_zero] at hΘ₂
            subst hΘ₂
            rcases multicutAux m h₂' hsz hkC hW hC π₁ d₁ hh₂.1 hΘ₁ with ⟨r₁⟩
            have hrew : (Γ + Δ₁) + Θ₂ = Γ + Δ := by rw [← hΔ]; ac_rfl
            exact ⟨hrew ▸ .tensorR r₁ d₂⟩
          | succ k₂' =>
            have hzC : z ∈ S.C := hkC (by omega)
            rcases multicutAux m h₂' hsz (fun _ ↦ hzC) hW hC π₁ d₁ hh₂.1 hΘ₁ with ⟨r₁⟩
            rcases multicutAux m h₂' hsz (fun _ ↦ hzC) hW hC π₁ d₂ hh₂.2 hΘ₂ with ⟨r₂⟩
            have hrew : (Γ + Δ₁) + (Γ + Δ₂) = Γ + Γ + Δ := by rw [← hΔ]; ac_rfl
            exact contrMany_nonempty Γ (hC hzC) (hrew ▸ .tensorR r₁ r₂)
    | @tensorL Θ₀ u D₁ D₂ C d₀ =>
      cases h₂ with
      | zero => simp [TZCutFree.height] at hh₂
      | succ h₂' =>
        simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh₂
        rcases multiset_cons_eq_add_replicate hΘ with ⟨hpair, hΘ₀⟩ | ⟨Δ', hΔ, hΘ₀⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have hm : 1 ≤ m := by
            simp only [TensorFormula.size] at hsz
            omega
          have cutSmall : ∀ {F : TensorFormula At},
              F.size < (TensorFormula.tensor D₁ D₂).size →
              ∀ {Γ' Δ' : ZoneContext Z At} {B' : TensorFormula At},
              (u ∈ S.W → ∀ x ∈ Γ', x.1 ∈ S.W) →
              (u ∈ S.C → ∀ x ∈ Γ', x.1 ∈ S.C) →
              TZCutFree S Γ' F → TZCutFree S ((u, F) ::ₘ Δ') B' →
              Nonempty (TZCutFree S (Γ' + Δ') B') := by
            intro F hF Γ' Δ' B' hW' hC' q₁ q₂
            have hF' : F.size ≤ m - 1 := by omega
            exact multicutAux (m - 1) q₂.height (k := 0) hF' (by omega) hW' hC' q₁ q₂ le_rfl
              (by rw [Multiset.replicate_one, add_comm, Multiset.singleton_add])
          cases k with
          | zero =>
            simp only [Multiset.replicate_zero, add_zero] at hΘ₀
            subst hΘ₀
            exact TZCutFree.cutTensorLeft cutSmall hW hC π₁ d₀
          | succ k' =>
            have hzC : u ∈ S.C := hkC (by omega)
            have hprem : (u, D₁) ::ₘ (u, D₂) ::ₘ Θ₀ =
                ((u, D₁) ::ₘ (u, D₂) ::ₘ Δ) +
                  Multiset.replicate (k' + 1) (u, .tensor D₁ D₂) := by
              rw [hΘ₀, Multiset.cons_add, Multiset.cons_add]
            rcases multicutAux m h₂' hsz (fun _ ↦ hzC) hW hC π₁ d₀ hh₂ hprem with ⟨d₀'⟩
            have hrew1 : Γ + ((u, D₁) ::ₘ (u, D₂) ::ₘ Δ) =
                (u, D₁) ::ₘ (u, D₂) ::ₘ (Γ + Δ) := by
              simp [Multiset.add_cons]
            rcases TZCutFree.cutTensorLeft cutSmall hW hC π₁ (hrew1 ▸ d₀') with ⟨d₀''⟩
            have hrew2 : Γ + (Γ + Δ) = Γ + Γ + Δ := by ac_rfl
            exact contrMany_nonempty Γ (hC hzC) (hrew2 ▸ d₀'')
        · subst hΔ
          have hprem : (u, D₁) ::ₘ (u, D₂) ::ₘ Θ₀ =
              ((u, D₁) ::ₘ (u, D₂) ::ₘ Δ') + Multiset.replicate (k + 1) (z, A) := by
            rw [hΘ₀, Multiset.cons_add, Multiset.cons_add]
          rcases multicutAux m h₂' hsz hkC hW hC π₁ d₀ hh₂ hprem with ⟨r⟩
          have hrew : Γ + ((u, D₁) ::ₘ (u, D₂) ::ₘ Δ') =
              (u, D₁) ::ₘ (u, D₂) ::ₘ (Γ + Δ') := by
            simp [Multiset.add_cons]
          rw [Multiset.add_cons]
          exact ⟨.tensorL (hrew ▸ r)⟩
    | @unitL Θ₀ u C d₀ =>
      cases h₂ with
      | zero => simp [TZCutFree.height] at hh₂
      | succ h₂' =>
        simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh₂
        rcases multiset_cons_eq_add_replicate hΘ with ⟨hpair, hΘ₀⟩ | ⟨Δ', hΔ, hΘ₀⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          cases k with
          | zero =>
            simp only [Multiset.replicate_zero, add_zero] at hΘ₀
            subst hΘ₀
            exact ⟨TZCutFree.cutUnit π₁ d₀⟩
          | succ k' =>
            exact multicutAux m h₂' hsz (fun _ ↦ hkC (by omega)) hW hC π₁ d₀ hh₂ hΘ₀
        · subst hΔ
          rcases multicutAux m h₂' hsz hkC hW hC π₁ d₀ hh₂ hΘ₀ with ⟨r⟩
          rw [Multiset.add_cons]
          exact ⟨.unitL r⟩
    | @weak Θ₀ u hu D C d₀ =>
      cases h₂ with
      | zero => simp [TZCutFree.height] at hh₂
      | succ h₂' =>
        simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh₂
        rcases multiset_cons_eq_add_replicate hΘ with ⟨hpair, hΘ₀⟩ | ⟨Δ', hΔ, hΘ₀⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          cases k with
          | zero =>
            simp only [Multiset.replicate_zero, add_zero] at hΘ₀
            subst hΘ₀
            exact weakMany_nonempty Γ (hW hu) d₀
          | succ k' =>
            exact multicutAux m h₂' hsz (fun _ ↦ hkC (by omega)) hW hC π₁ d₀ hh₂ hΘ₀
        · subst hΔ
          rcases multicutAux m h₂' hsz hkC hW hC π₁ d₀ hh₂ hΘ₀ with ⟨r⟩
          rw [Multiset.add_cons]
          exact ⟨.weak hu D r⟩
    | @contr Θ₀ u hu D C d₀ =>
      cases h₂ with
      | zero => simp [TZCutFree.height] at hh₂
      | succ h₂' =>
        simp only [TZCutFree.height, Nat.add_le_add_iff_right] at hh₂
        rcases multiset_cons_eq_add_replicate hΘ with ⟨hpair, hΘ₀⟩ | ⟨Δ', hΔ, hΘ₀⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have hprem : (u, D) ::ₘ (u, D) ::ₘ Θ₀ =
              Δ + Multiset.replicate (k + 2) (u, D) := by
            rw [hΘ₀, Multiset.replicate_succ, Multiset.replicate_succ,
              Multiset.add_cons, Multiset.add_cons]
          exact multicutAux m h₂' (k := k + 1) hsz (fun _ ↦ hu) hW hC π₁ d₀ hh₂ hprem
        · subst hΔ
          have hprem : (u, D) ::ₘ (u, D) ::ₘ Θ₀ =
              ((u, D) ::ₘ (u, D) ::ₘ Δ') + Multiset.replicate (k + 1) (z, A) := by
            rw [hΘ₀, Multiset.cons_add, Multiset.cons_add]
          rcases multicutAux m h₂' hsz hkC hW hC π₁ d₀ hh₂ hprem with ⟨r⟩
          have hrew : Γ + ((u, D) ::ₘ (u, D) ::ₘ Δ') =
              (u, D) ::ₘ (u, D) ::ₘ (Γ + Δ') := by
            simp [Multiset.add_cons]
          rw [Multiset.add_cons]
          exact ⟨.contr hu D (hrew ▸ r)⟩
termination_by m h₂ => (m, h₂)

/-- Admissibility of the sharp permission-guarded `cut` rule in cut-free `TZ_Σ` (`thm:cut`). -/
noncomputable def cutAdmissiblePerm {Γ Δ : ZoneContext Z At} {z : Z} {A B : TensorFormula At}
    (hW : z ∈ S.W → ∀ x ∈ Γ, x.1 ∈ S.W)
    (hC : z ∈ S.C → ∀ x ∈ Γ, x.1 ∈ S.C)
    (π₁ : TZCutFree S Γ A) (π₂ : TZCutFree S ((z, A) ::ₘ Δ) B) :
    TZCutFree S (Γ + Δ) B :=
  Classical.choice (TZCutFree.multicutAux A.size π₂.height (k := 0) le_rfl (by omega) hW hC π₁ π₂
    le_rfl (by rw [Multiset.replicate_one, add_comm, Multiset.singleton_add]))

/-- Admissibility of the canonical preorder-guarded subexponential `cut` rule in cut-free
`TZ_Σ` (`thm:cut`). -/
noncomputable def cutAdmissible {Γ Δ : ZoneContext Z At} {z : Z} {A B : TensorFormula At}
    (hpre : ∀ x ∈ Γ, S.preorder.le z x.1)
    (π₁ : TZCutFree S Γ A) (π₂ : TZCutFree S ((z, A) ::ₘ Δ) B) :
    TZCutFree S (Γ + Δ) B :=
  cutAdmissiblePerm
    (fun hz x hx ↦ S.W_upper (hpre x hx) hz)
    (fun hz x hx ↦ S.C_upper (hpre x hx) hz) π₁ π₂

/-- Cut elimination for `TZPerm Σ`: every derivation in `TZPerm Σ` yields a cut-free
derivation of the same end-sequent (`thm:cut`). -/
noncomputable def cutEliminationPerm {Γ : ZoneContext Z At} {A : TensorFormula At} :
    TZPerm S Γ A → TZCutFree S Γ A
  | .ax z B => .ax z B
  | .unitR => .unitR
  | .tensorR π₁ π₂ => .tensorR (cutEliminationPerm π₁) (cutEliminationPerm π₂)
  | .tensorL π₀ => .tensorL (cutEliminationPerm π₀)
  | .unitL π₀ => .unitL (cutEliminationPerm π₀)
  | .cut hW hC π₁ π₂ =>
      cutAdmissiblePerm hW hC (cutEliminationPerm π₁) (cutEliminationPerm π₂)
  | .weak hz B π₀ => .weak hz B (cutEliminationPerm π₀)
  | .contr hz B π₀ => .contr hz B (cutEliminationPerm π₀)

/-- Cut elimination for the preorder-guarded extracted calculus `TZ Σ` (`thm:cut`):
every derivable sequent in `TZ Σ` has a cut-free derivation in `TZCutFree Σ`. -/
noncomputable def cutElimination {Γ : ZoneContext Z At} {A : TensorFormula At}
    (π : TZ S Γ A) : TZCutFree S Γ A :=
  cutEliminationPerm π.toPerm

/-- Equivalence characterization of cut elimination: a sequent is derivable in `TZ Σ`
iff it admits a cut-free derivation (`thm:cut`). -/
theorem cut_elimination_iff {Γ : ZoneContext Z At} {A : TensorFormula At} :
    Nonempty (TZ S Γ A) ↔ Nonempty (TZCutFree S Γ A) :=
  ⟨fun ⟨π⟩ ↦ ⟨cutElimination π⟩, fun ⟨π⟩ ↦ ⟨π.toTZ⟩⟩

/-- Principal cut reduction on tensor (`rem:principal-cut`): a cut between `⊗R` and `⊗L`
reduces directly to two successive cuts on the strictly smaller subformulas `A` and `B`. -/
def principalCutTensor {Γ Δ Θ : ZoneContext Z At} {z : Z} {A B C : TensorFormula At}
    (hpre₁ : ∀ x ∈ Γ, S.preorder.le z x.1)
    (hpre₂ : ∀ x ∈ Δ, S.preorder.le z x.1)
    (π₁ : TZ S Γ A) (π₂ : TZ S Δ B) (π₃ : TZ S ((z, A) ::ₘ (z, B) ::ₘ Θ) C) :
    TZ S (Γ + Δ + Θ) C := by
  have step1 : TZ S (Γ + ((z, B) ::ₘ Θ)) C := .cut hpre₁ π₁ π₃
  have hrew1 : Γ + ((z, B) ::ₘ Θ) = (z, B) ::ₘ (Γ + Θ) := by simp [Multiset.add_cons]
  have step2 : TZ S (Δ + (Γ + Θ)) C := .cut hpre₂ π₂ (hrew1 ▸ step1)
  have hrew2 : Δ + (Γ + Θ) = Γ + Δ + Θ := by ac_rfl
  exact hrew2 ▸ step2

end CutElimination

end Papers.arxiv_2603_28946
