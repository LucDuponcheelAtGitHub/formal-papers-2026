module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader Hamdouni, Imed Basdouri, Mariem
   Jendoubi, Ahmed Zahari Abdou Damdji, "Splitting of operations for Hom-diassociative and
   Hom-triassociative Algebras", arXiv:2601.00040, https://arxiv.org/abs/2601.00040. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00040.HomQuadriDendriform

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Hom-Dendriform Actions and Hom-Six-Dendriform Algebras (`arXiv:2601.00040v2`, Section 3)

First half of Section 3 of Abdelkader Hamdouni, Imed Basdouri, Mariem Jendoubi, and Ahmed Zahari
Abdou Damdji, *Splitting of operations for Hom-diassociative and Hom-triassociative Algebras*
(`arXiv:2601.00040v2`, `Homquadri_six_dendriformVersion2.tex`):
Hom-dendriform actions, semidirect products, homomorphic relative averaging operators, and
Hom-six-dendriform algebras, morphisms, equivalences, subalgebras, and ideals. Hom-triassociative
splitting, induced Hom-six-dendriform structures, and the quotient action theorem are in
`Papers.arxiv_2601_00040.HomTriassociative`.

## Main declarations

- `HomDendriformAction`, `HomDendriform.adjointAction`, `HomDendriform.semidirectOps`,
  `semidirect_iff_action`, `HomDendriformAction.semidirect`
- `HomDendriformAction.IsHomomorphicRelativeAveragingOp`, `HomDendriform.IsHomomorphicAveragingOp`
- `HomSixDendriform`, `HomSixDendriform.toHomDendriformPerp`, `HomSixDendriform.IsMultiplicative`,
  `HomSixDendriform.zero`, `HomDendriform.toHomSixDendriform`
- `HomSixDendriformHom`, `HomSixDendriformEquiv`, `HomSixDendriformEquiv.ofBijective`,
  `HomSixDendriform.IsSubalgebra`, `HomSixDendriform.IsIdeal`

## Source correspondence

- `Homquadri_six_dendriformVersion2.tex` (Section 3):
  - `\label{d12}` / Proposition 3.2 — `HomDendriformAction`, `HomDendriform.adjointAction`,
    `HomDendriform.semidirectOps`, `semidirect_iff_action`, `HomDendriformAction.semidirect`
  - `\label{d13}` — `HomDendriformAction.IsHomomorphicRelativeAveragingOp`,
    `HomDendriform.IsHomomorphicAveragingOp`
  - `\label{d14}` / `\label{d15}` — `HomSixDendriform`, `HomSixDendriform.IsMultiplicative`,
    `HomDendriform.toHomSixDendriform`, `HomSixDendriformHom`, `HomSixDendriformEquiv`,
    `HomSixDendriformEquiv.ofBijective`, `HomSixDendriform.IsSubalgebra`,
    `HomSixDendriform.IsIdeal`

## Formalization Notes

- In `\label{d14}` (line 667), `(sq15)` prints `\prec_\dashv` instead of `\succ_\dashv` on the
  middle and right terms, failing standard dendriform algebras
  (`asPrinted_sq15_fails_on_dendriform`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2601_00040

/-! ### 1. Actions of Hom-Dendriform Algebras and Semidirect Products -/

section HomDendriformAction

/-- An *action* of a Hom-dendriform algebra `(D, ≺, ≻, α)` on `(D', ≺', ≻', α')` consists of
four `R`-bilinear maps `precL, succL : D →ₗ[R] D' →ₗ[R] D'` and
`precR, succR : D' →ₗ[R] D →ₗ[R] D'` making `(D', α')` a representation of `A` and satisfying
the nine mixed compatibility identities `(eqtt)`–`(eqttc)`. -/
@[ext]
structure HomDendriformAction {R : Type u} {D : Type v} {D' : Type w}
    [CommRing R] [AddCommGroup D] [Module R D] [AddCommGroup D'] [Module R D']
    (A : HomDendriform R D) (B : HomDendriform R D') where
  /-- Left action `x ≺_l v`. -/
  precL : D →ₗ[R] D' →ₗ[R] D'
  /-- Left action `x ≻_l v`. -/
  succL : D →ₗ[R] D' →ₗ[R] D'
  /-- Right action `u ≺_r y`. -/
  precR : D' →ₗ[R] D →ₗ[R] D'
  /-- Right action `u ≻_r y`. -/
  succR : D' →ₗ[R] D →ₗ[R] D'
  /-- Representation Left I.1: `(x ≺ y) ≺_l α'(m) = α(x) ≺_l (y ≺_l m + y ≻_l m)`. -/
  left_prec_prec : ∀ x y m,
    precL (A.prec x y) (B.twist m) = precL (A.twist x) (precL y m + succL y m)
  /-- Representation Left I.2: `(x ≻ y) ≺_l α'(m) = α(x) ≻_l (y ≺_l m)`. -/
  left_succ_prec : ∀ x y m, precL (A.succ x y) (B.twist m) = succL (A.twist x) (precL y m)
  /-- Representation Left I.3: `α(x) ≻_l (y ≻_l m) = (x ≺ y + x ≻ y) ≻_l α'(m)`. -/
  left_succ_succ : ∀ x y m,
    succL (A.twist x) (succL y m) = succL (A.prec x y + A.succ x y) (B.twist m)
  /-- Representation Right II.1: `α'(m) ≺_r (x ≺ y + x ≻ y) = (m ≺_r x) ≺_r α(y)`. -/
  right_prec_prec : ∀ m x y,
    precR (B.twist m) (A.prec x y + A.succ x y) = precR (precR m x) (A.twist y)
  /-- Representation Right II.2: `α'(m) ≻_r (x ≺ y) = (m ≻_r x) ≺_r α(y)`. -/
  right_succ_prec : ∀ m x y, succR (B.twist m) (A.prec x y) = precR (succR m x) (A.twist y)
  /-- Representation Right II.3: `(m ≺_r x + m ≻_r x) ≻_r α(y) = α'(m) ≻_r (x ≻ y)`. -/
  right_succ_succ : ∀ m x y,
    succR (precR m x + succR m x) (A.twist y) = succR (B.twist m) (A.succ x y)
  /-- Representation Mixed III.1: `(x ≺_l m) ≺_r α(y) = α(x) ≺_l (m ≺_r y + m ≻_r y)`. -/
  mixed_prec_prec : ∀ x m y,
    precR (precL x m) (A.twist y) = precL (A.twist x) (precR m y + succR m y)
  /-- Representation Mixed III.2: `(x ≻_l m) ≺_r α(y) = α(x) ≻_l (m ≺_r y)`. -/
  mixed_succ_prec : ∀ x m y, precR (succL x m) (A.twist y) = succL (A.twist x) (precR m y)
  /-- Representation Mixed III.3: `(x ≺_l m + x ≻_l m) ≻_r α(y) = α(x) ≻_l (m ≻_r y)`. -/
  mixed_succ_succ : ∀ x m y,
    succR (precL x m + succL x m) (A.twist y) = succL (A.twist x) (succR m y)
  /-- Mixed identity `(eqtt)`: `(x ≺_l v) ≺' α'(w) = α(x) ≺_l (v ≺' w + v ≻' w)`. -/
  eqtt : ∀ x v w, B.prec (precL x v) (B.twist w) = precL (A.twist x) (B.prec v w + B.succ v w)
  /-- Mixed identity `(rq2)`: `(x ≻_l v) ≺' α'(w) = α(x) ≻_l (v ≺' w)`. -/
  rq2 : ∀ x v w, B.prec (succL x v) (B.twist w) = succL (A.twist x) (B.prec v w)
  /-- Mixed identity `(rq3)`: `α(x) ≻_l (v ≻' w) = (x ≺_l v + x ≻_l v) ≻' α'(w)`. -/
  rq3 : ∀ x v w, succL (A.twist x) (B.succ v w) = B.succ (precL x v + succL x v) (B.twist w)
  /-- Mixed identity `(rq4)`: `(u ≺_r y) ≺' α'(w) = α'(u) ≺' (y ≺_l w + y ≻_l w)`. -/
  rq4 : ∀ u y w, B.prec (precR u y) (B.twist w) = B.prec (B.twist u) (precL y w + succL y w)
  /-- Mixed identity `(rq5)`: `(u ≻_r y) ≺' α'(w) = α'(u) ≻' (y ≺_l w)`. -/
  rq5 : ∀ u y w, B.prec (succR u y) (B.twist w) = B.succ (B.twist u) (precL y w)
  /-- Mixed identity `(rq6)`: `α'(u) ≻' (y ≻_l w) = (u ≺_r y + u ≻_r y) ≻' α'(w)`. -/
  rq6 : ∀ u y w, B.succ (B.twist u) (succL y w) = B.succ (precR u y + succR u y) (B.twist w)
  /-- Mixed identity `(rq7)`: `(u ≺' v) ≺_r α(z) = α'(u) ≺' (v ≺_r z + v ≻_r z)`. -/
  rq7 : ∀ u v z, precR (B.prec u v) (A.twist z) = B.prec (B.twist u) (precR v z + succR v z)
  /-- Mixed identity `(rq8)`: `(u ≻' v) ≺_r α(z) = α'(u) ≻' (v ≺_r z)`. -/
  rq8 : ∀ u v z, precR (B.succ u v) (A.twist z) = B.succ (B.twist u) (precR v z)
  /-- Mixed identity `(eqttc)`: `α'(u) ≻' (v ≻_r z) = (u ≺' v + u ≻' v) ≻_r α(z)`. -/
  eqttc : ∀ u v z, B.succ (B.twist u) (succR v z) = succR (B.prec u v + B.succ u v) (A.twist z)

namespace HomDendriformAction

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']
  {A : HomDendriform R D} {B : HomDendriform R D'}

/-- Underlying representation of `A` on `D'` induced by an action
`act : HomDendriformAction A B`. -/
def toHomDendriformRep (act : HomDendriformAction A B) : HomDendriformRep (M := D') A :=
  { twist := B.twist, precL := act.precL, succL := act.succL
    precR := act.precR, succR := act.succR
    left_prec_prec' := act.left_prec_prec, left_succ_prec' := act.left_succ_prec
    left_succ_succ' := act.left_succ_succ, right_prec_prec' := act.right_prec_prec
    right_succ_prec' := act.right_succ_prec, right_succ_succ' := act.right_succ_succ
    mixed_prec_prec' := act.mixed_prec_prec, mixed_succ_prec' := act.mixed_succ_prec
    mixed_succ_succ' := act.mixed_succ_succ }

section RepSimp
variable (act : HomDendriformAction A B)
/-- Twist map of `HomDendriformAction.toHomDendriformRep`. -/
@[simp, grind =] theorem toHomDendriformRep_twist : act.toHomDendriformRep.twist = B.twist := rfl
/-- Left `prec` action of `HomDendriformAction.toHomDendriformRep`. -/
@[simp, grind =] theorem toHomDendriformRep_precL : act.toHomDendriformRep.precL = act.precL := rfl
/-- Left `succ` action of `HomDendriformAction.toHomDendriformRep`. -/
@[simp, grind =] theorem toHomDendriformRep_succL : act.toHomDendriformRep.succL = act.succL := rfl
/-- Right `prec` action of `HomDendriformAction.toHomDendriformRep`. -/
@[simp, grind =] theorem toHomDendriformRep_precR : act.toHomDendriformRep.precR = act.precR := rfl
/-- Right `succ` action of `HomDendriformAction.toHomDendriformRep`. -/
@[simp, grind =] theorem toHomDendriformRep_succR : act.toHomDendriformRep.succR = act.succR := rfl
end RepSimp
end HomDendriformAction

/-- The *adjoint action* of a Hom-dendriform algebra `(D, ≺, ≻, α)` on itself, with
`precL = precR = prec` and `succL = succR = succ`. -/
def HomDendriform.adjointAction {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    HomDendriformAction A A :=
  { precL := A.prec, succL := A.succ, precR := A.prec, succR := A.succ
    left_prec_prec := fun x y m ↦ (A.prec_prec x y m).symm
    left_succ_prec := fun x y m ↦ (A.succ_prec x y m).symm
    left_succ_succ := A.succ_succ
    right_prec_prec := A.prec_prec, right_succ_prec := A.succ_prec
    right_succ_succ := fun m x y ↦ (A.succ_succ m x y).symm
    mixed_prec_prec := fun x m y ↦ (A.prec_prec x m y).symm
    mixed_succ_prec := fun x m y ↦ (A.succ_prec x m y).symm
    mixed_succ_succ := fun x m y ↦ (A.succ_succ x m y).symm
    eqtt := fun x v w ↦ (A.prec_prec x v w).symm, rq2 := fun x v w ↦ (A.succ_prec x v w).symm
    rq3 := A.succ_succ, rq4 := fun u y w ↦ (A.prec_prec u y w).symm
    rq5 := fun u y w ↦ (A.succ_prec u y w).symm, rq6 := A.succ_succ
    rq7 := fun u v z ↦ (A.prec_prec u v z).symm, rq8 := fun u v z ↦ (A.succ_prec u v z).symm
    eqttc := A.succ_succ }

section AdjointActionSimp
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  (A : HomDendriform R D)
/-- Left `prec` action of `HomDendriform.adjointAction`. -/
@[simp, grind =] theorem HomDendriform.adjointAction_precL :
    A.adjointAction.precL = A.prec := rfl
/-- Left `succ` action of `HomDendriform.adjointAction`. -/
@[simp, grind =] theorem HomDendriform.adjointAction_succL :
    A.adjointAction.succL = A.succ := rfl
/-- Right `prec` action of `HomDendriform.adjointAction`. -/
@[simp, grind =] theorem HomDendriform.adjointAction_precR :
    A.adjointAction.precR = A.prec := rfl
/-- Right `succ` action of `HomDendriform.adjointAction`. -/
@[simp, grind =] theorem HomDendriform.adjointAction_succR :
    A.adjointAction.succR = A.succ := rfl
/-- Underlying representation of `HomDendriform.adjointAction` equals `HomDendriform.adjointRep`. -/
@[simp, grind =] theorem HomDendriform.adjointAction_toHomDendriformRep :
    A.adjointAction.toHomDendriformRep = A.adjointRep := rfl
end AdjointActionSimp

section SemidirectProduct

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']

/-- Bilinear semidirect product operations `(twist, prec_bowtie, succ_bowtie)` on `D × D'`
associated with `A`, `B`, and four bilinear maps `precL, succL, precR, succR`. -/
def HomDendriform.semidirectOps (A : HomDendriform R D) (B : HomDendriform R D')
    (precL succL : D →ₗ[R] D' →ₗ[R] D') (precR succR : D' →ₗ[R] D →ₗ[R] D') :
    ((D × D') →ₗ[R] (D × D')) × ((D × D') →ₗ[R] (D × D') →ₗ[R] (D × D')) ×
      ((D × D') →ₗ[R] (D × D') →ₗ[R] (D × D')) :=
  let mkOp (opA : D →ₗ[R] D →ₗ[R] D) (opB : D' →ₗ[R] D' →ₗ[R] D')
      (opL : D →ₗ[R] D' →ₗ[R] D') (opR : D' →ₗ[R] D →ₗ[R] D') :
      (D × D') →ₗ[R] (D × D') →ₗ[R] (D × D') :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (opA x.1 y.1, opL x.1 y.2 + opR x.2 y.1 + opB x.2 y.2)
          map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp; abel)
          map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp; abel)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp) }
  (LinearMap.prodMap A.twist B.twist, mkOp A.prec B.prec precL precR,
    mkOp A.succ B.succ succL succR)

section SemidirectOpsSimp
variable (A : HomDendriform R D) (B : HomDendriform R D')
  (precL succL : D →ₗ[R] D' →ₗ[R] D') (precR succR : D' →ₗ[R] D →ₗ[R] D')
/-- Evaluation of the twist map of `HomDendriform.semidirectOps`. -/
@[simp, grind =] theorem HomDendriform.semidirectOps_fst (x : D × D') :
    (HomDendriform.semidirectOps A B precL succL precR succR).1 x = (A.twist x.1, B.twist x.2) :=
  rfl
/-- Evaluation of `prec_bowtie` of `HomDendriform.semidirectOps`. -/
@[simp, grind =] theorem HomDendriform.semidirectOps_prec (x y : D × D') :
    (HomDendriform.semidirectOps A B precL succL precR succR).2.1 x y =
      (A.prec x.1 y.1, precL x.1 y.2 + precR x.2 y.1 + B.prec x.2 y.2) := rfl
/-- Evaluation of `succ_bowtie` of `HomDendriform.semidirectOps`. -/
@[simp, grind =] theorem HomDendriform.semidirectOps_succ (x y : D × D') :
    (HomDendriform.semidirectOps A B precL succL precR succR).2.2 x y =
      (A.succ x.1 y.1, succL x.1 y.2 + succR x.2 y.1 + B.succ x.2 y.2) := rfl
end SemidirectOpsSimp

/-- The semidirect product operations on `D × D'` satisfy the three Hom-dendriform axioms if and
only if the bilinear maps `precL, succL, precR, succR` satisfy the nine representation axioms and
the nine mixed action axioms `(eqtt)`–`(eqttc)`. -/
theorem semidirect_iff_action (A : HomDendriform R D) (B : HomDendriform R D')
    (precL succL : D →ₗ[R] D' →ₗ[R] D') (precR succR : D' →ₗ[R] D →ₗ[R] D') :
    let ops := HomDendriform.semidirectOps A B precL succL precR succR
    ((∀ x y z : D × D', ops.2.1 (ops.1 x) (ops.2.1 y z + ops.2.2 y z) =
        ops.2.1 (ops.2.1 x y) (ops.1 z)) ∧
      (∀ x y z : D × D', ops.2.2 (ops.1 x) (ops.2.1 y z) =
        ops.2.1 (ops.2.2 x y) (ops.1 z)) ∧
      (∀ x y z : D × D', ops.2.2 (ops.1 x) (ops.2.2 y z) =
        ops.2.2 (ops.2.1 x y + ops.2.2 x y) (ops.1 z))) ↔
      ((∀ x y m, precL (A.prec x y) (B.twist m) = precL (A.twist x) (precL y m + succL y m)) ∧
        (∀ x y m, precL (A.succ x y) (B.twist m) = succL (A.twist x) (precL y m)) ∧
        (∀ x y m, succL (A.twist x) (succL y m) = succL (A.prec x y + A.succ x y) (B.twist m)) ∧
        (∀ m x y, precR (B.twist m) (A.prec x y + A.succ x y) = precR (precR m x) (A.twist y)) ∧
        (∀ m x y, succR (B.twist m) (A.prec x y) = precR (succR m x) (A.twist y)) ∧
        (∀ m x y, succR (precR m x + succR m x) (A.twist y) = succR (B.twist m) (A.succ x y)) ∧
        (∀ x m y, precR (precL x m) (A.twist y) = precL (A.twist x) (precR m y + succR m y)) ∧
        (∀ x m y, precR (succL x m) (A.twist y) = succL (A.twist x) (precR m y)) ∧
        (∀ x m y, succR (precL x m + succL x m) (A.twist y) = succL (A.twist x) (succR m y))) ∧
      ((∀ x v w, B.prec (precL x v) (B.twist w) = precL (A.twist x) (B.prec v w + B.succ v w)) ∧
        (∀ x v w, B.prec (succL x v) (B.twist w) = succL (A.twist x) (B.prec v w)) ∧
        (∀ x v w, succL (A.twist x) (B.succ v w) = B.succ (precL x v + succL x v) (B.twist w)) ∧
        (∀ u y w, B.prec (precR u y) (B.twist w) = B.prec (B.twist u) (precL y w + succL y w)) ∧
        (∀ u y w, B.prec (succR u y) (B.twist w) = B.succ (B.twist u) (precL y w)) ∧
        (∀ u y w, B.succ (B.twist u) (succL y w) = B.succ (precR u y + succR u y) (B.twist w)) ∧
        (∀ u v z, precR (B.prec u v) (A.twist z) = B.prec (B.twist u) (precR v z + succR v z)) ∧
        (∀ u v z, precR (B.succ u v) (A.twist z) = B.succ (B.twist u) (precR v z)) ∧
        (∀ u v z,
          B.succ (B.twist u) (succR v z) = succR (B.prec u v + B.succ u v) (A.twist z))) := by
  dsimp only; constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x y m; simpa using congrArg Prod.snd (h1 (x, 0) (y, 0) (0, m)).symm
    · intro x y m; simpa using congrArg Prod.snd (h2 (x, 0) (y, 0) (0, m)).symm
    · intro x y m; simpa using congrArg Prod.snd (h3 (x, 0) (y, 0) (0, m))
    · intro m x y; simpa using congrArg Prod.snd (h1 (0, m) (x, 0) (y, 0))
    · intro m x y; simpa using congrArg Prod.snd (h2 (0, m) (x, 0) (y, 0))
    · intro m x y; simpa using congrArg Prod.snd (h3 (0, m) (x, 0) (y, 0)).symm
    · intro x m y; simpa using congrArg Prod.snd (h1 (x, 0) (0, m) (y, 0)).symm
    · intro x m y; simpa using congrArg Prod.snd (h2 (x, 0) (0, m) (y, 0)).symm
    · intro x m y; simpa using congrArg Prod.snd (h3 (x, 0) (0, m) (y, 0)).symm
    · intro x v w; simpa using congrArg Prod.snd (h1 (x, 0) (0, v) (0, w)).symm
    · intro x v w; simpa using congrArg Prod.snd (h2 (x, 0) (0, v) (0, w)).symm
    · intro x v w; simpa using congrArg Prod.snd (h3 (x, 0) (0, v) (0, w))
    · intro u y w; simpa using congrArg Prod.snd (h1 (0, u) (y, 0) (0, w)).symm
    · intro u y w; simpa using congrArg Prod.snd (h2 (0, u) (y, 0) (0, w)).symm
    · intro u y w; simpa using congrArg Prod.snd (h3 (0, u) (y, 0) (0, w))
    · intro u v z; simpa using congrArg Prod.snd (h1 (0, u) (0, v) (z, 0)).symm
    · intro u v z; simpa using congrArg Prod.snd (h2 (0, u) (0, v) (z, 0)).symm
    · intro u v z; simpa using congrArg Prod.snd (h3 (0, u) (0, v) (z, 0))
  · rintro ⟨⟨hl1, hl2, hl3, hr1, hr2, hr3, hm1, hm2, hm3⟩,
      ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9⟩⟩
    refine ⟨fun x y z ↦ Prod.ext (by simpa using A.prec_prec x.1 y.1 z.1) ?_,
      fun x y z ↦ Prod.ext (by simpa using A.succ_prec x.1 y.1 z.1) ?_,
      fun x y z ↦ Prod.ext (by simpa using A.succ_succ x.1 y.1 z.1) ?_⟩
    · have k1 := hl1 x.1 y.1 z.2; have k2 := hr1 x.2 y.1 z.1; have k3 := hm1 x.1 y.2 z.1
      have k4 := he1 x.1 y.2 z.2; have k5 := he4 x.2 y.1 z.2; have k6 := he7 x.2 y.2 z.1
      have kb := B.prec_prec x.2 y.2 z.2
      simp only [HomDendriform.semidirectOps_fst, HomDendriform.semidirectOps_prec,
        HomDendriform.semidirectOps_succ, Prod.snd_add, map_add, LinearMap.add_apply] at *
      rw [k1, ← k2, k3, k4, k5, k6, ← kb]; abel
    · have k1 := hl2 x.1 y.1 z.2; have k2 := hr2 x.2 y.1 z.1; have k3 := hm2 x.1 y.2 z.1
      have k4 := he2 x.1 y.2 z.2; have k5 := he5 x.2 y.1 z.2; have k6 := he8 x.2 y.2 z.1
      have kb := B.succ_prec x.2 y.2 z.2
      simp only [HomDendriform.semidirectOps_fst, HomDendriform.semidirectOps_prec,
        HomDendriform.semidirectOps_succ, map_add, LinearMap.add_apply] at *
      rw [k1, ← k2, k3, k4, k5, k6, ← kb]; abel
    · have k1 := hl3 x.1 y.1 z.2; have k2 := hr3 x.2 y.1 z.1; have k3 := hm3 x.1 y.2 z.1
      have k4 := he3 x.1 y.2 z.2; have k5 := he6 x.2 y.1 z.2; have k6 := he9 x.2 y.2 z.1
      have kb := B.succ_succ x.2 y.2 z.2
      simp only [HomDendriform.semidirectOps_fst, HomDendriform.semidirectOps_prec,
        HomDendriform.semidirectOps_succ, Prod.snd_add, map_add, LinearMap.add_apply] at *
      rw [k1, ← k2, ← k3, k4, k5, k6, kb]; abel

/-- The *semidirect product* Hom-dendriform algebra on `D × D'` associated with an action
`act : HomDendriformAction A B`. -/
def HomDendriformAction.semidirect {A : HomDendriform R D} {B : HomDendriform R D'}
    (act : HomDendriformAction A B) : HomDendriform R (D × D') :=
  let ops := HomDendriform.semidirectOps A B act.precL act.succL act.precR act.succR
  let h := (semidirect_iff_action A B act.precL act.succL act.precR act.succR).mpr
    ⟨⟨act.left_prec_prec, act.left_succ_prec, act.left_succ_succ, act.right_prec_prec,
      act.right_succ_prec, act.right_succ_succ, act.mixed_prec_prec, act.mixed_succ_prec,
      act.mixed_succ_succ⟩,
     ⟨act.eqtt, act.rq2, act.rq3, act.rq4, act.rq5, act.rq6, act.rq7, act.rq8, act.eqttc⟩⟩
  { twist := ops.1, prec := ops.2.1, succ := ops.2.2
    prec_prec' := h.1, succ_prec' := h.2.1, succ_succ' := h.2.2 }

section SemidirectSimp
variable {A : HomDendriform R D} {B : HomDendriform R D'} (act : HomDendriformAction A B)
/-- Twist map on `HomDendriformAction.semidirect`. -/
@[simp, grind =] theorem HomDendriformAction.semidirect_twist_apply (x : D × D') :
    act.semidirect.twist x = (A.twist x.1, B.twist x.2) := rfl
/-- Evaluation of `prec` on `HomDendriformAction.semidirect`. -/
@[simp, grind =] theorem HomDendriformAction.semidirect_prec_apply (x y : D × D') :
    act.semidirect.prec x y =
      (A.prec x.1 y.1, act.precL x.1 y.2 + act.precR x.2 y.1 + B.prec x.2 y.2) := rfl
/-- Evaluation of `succ` on `HomDendriformAction.semidirect`. -/
@[simp, grind =] theorem HomDendriformAction.semidirect_succ_apply (x y : D × D') :
    act.semidirect.succ x y =
      (A.succ x.1 y.1, act.succL x.1 y.2 + act.succR x.2 y.1 + B.succ x.2 y.2) := rfl
end SemidirectSimp
end SemidirectProduct
end HomDendriformAction

/-! ### 2. Homomorphic Relative Averaging Operators -/

section HomomorphicRelativeAveraging

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']

/-- A linear map `T : D' →ₗ[R] D` is a *homomorphic relative averaging operator* (or relative
averaging operator of weight `1`) with respect to an action `act : HomDendriformAction A B` if `T`
is both a relative averaging operator with respect to `act.toHomDendriformRep` and a
Hom-dendriform morphism from `B` to `A`. -/
class HomDendriformAction.IsHomomorphicRelativeAveragingOp
    {A : HomDendriform R D} {B : HomDendriform R D'}
    (act : HomDendriformAction A B) (T : D' →ₗ[R] D) : Prop
    extends act.toHomDendriformRep.IsRelativeAveragingOp T where
  /-- Preservation of `B.prec`: `T (u ≺' v) = T u ≺ T v`. -/
  map_prec : ∀ u v : D', T (B.prec u v) = A.prec (T u) (T v)
  /-- Preservation of `B.succ`: `T (u ≻' v) = T u ≻ T v`. -/
  map_succ : ∀ u v : D', T (B.succ u v) = A.succ (T u) (T v)
/-- Characterization of `HomDendriformAction.IsHomomorphicRelativeAveragingOp`. -/
@[simp, grind =] theorem HomDendriformAction.isHomomorphicRelativeAveragingOp_iff
    {A : HomDendriform R D} {B : HomDendriform R D'}
    (act : HomDendriformAction A B) (T : D' →ₗ[R] D) :
    act.IsHomomorphicRelativeAveragingOp T ↔
      act.toHomDendriformRep.IsRelativeAveragingOp T ∧
      (∀ u v : D', T (B.prec u v) = A.prec (T u) (T v)) ∧
      (∀ u v : D', T (B.succ u v) = A.succ (T u) (T v)) :=
  ⟨fun h ↦ ⟨h.toIsRelativeAveragingOp, h.map_prec, h.map_succ⟩,
    fun ⟨hr, hp, hs⟩ ↦ { hr with map_prec := hp, map_succ := hs }⟩
/-- Underlying Hom-dendriform morphism `B → A` of a homomorphic relative averaging operator. -/
def HomDendriformAction.toHomDendriformHom
    {A : HomDendriform R D} {B : HomDendriform R D'}
    (act : HomDendriformAction A B) (T : D' →ₗ[R] D)
    [act.IsHomomorphicRelativeAveragingOp T] : HomDendriformHom B A where
  toLinearMap := T
  map_twist' u := HomDendriformRep.IsRelativeAveragingOp.comm_twist
    (rep := act.toHomDendriformRep) (T := T) u
  map_prec' := HomDendriformAction.IsHomomorphicRelativeAveragingOp.map_prec (act := act)
  map_succ' := HomDendriformAction.IsHomomorphicRelativeAveragingOp.map_succ (act := act)
/-- Evaluation of `HomDendriformAction.toHomDendriformHom`. -/
@[simp, grind =] theorem HomDendriformAction.toHomDendriformHom_apply
    {A : HomDendriform R D} {B : HomDendriform R D'}
    (act : HomDendriformAction A B) (T : D' →ₗ[R] D)
    [act.IsHomomorphicRelativeAveragingOp T] (u : D') :
    act.toHomDendriformHom T u = T u := rfl
/-- A *homomorphic averaging operator* on a Hom-dendriform algebra `A` is a homomorphic relative
averaging operator with respect to the adjoint action `A.adjointAction`. -/
abbrev HomDendriform.IsHomomorphicAveragingOp (A : HomDendriform R D) (T : D →ₗ[R] D) : Prop :=
  A.adjointAction.IsHomomorphicRelativeAveragingOp T
/-- Characterization of `HomDendriform.IsHomomorphicAveragingOp`. -/
@[grind =] theorem HomDendriform.isHomomorphicAveragingOp_iff
    (A : HomDendriform R D) (T : D →ₗ[R] D) :
    A.IsHomomorphicAveragingOp T ↔
      A.IsAveragingOp T ∧
      (∀ x y : D, T (A.prec x y) = A.prec (T x) (T y)) ∧
      (∀ x y : D, T (A.succ x y) = A.succ (T x) (T y)) := by
  simp only [HomDendriformAction.isHomomorphicRelativeAveragingOp_iff,
    HomDendriformRep.isRelativeAveragingOp_iff]
  rfl
end HomomorphicRelativeAveraging

/-! ### 3. Hom-Six-Dendriform Algebras and Morphisms -/

section HomSixDendriform

/-- A *Hom-six-dendriform algebra* over a commutative ring `R` consists of a Hom-quadri-dendriform
algebra `(D, ≺_⊢, ≺_⊣, ≻_⊢, ≻_⊣, α)` together with two further `R`-bilinear operations `≺_⊥` and
`≻_⊥` forming a Hom-dendriform algebra `(D, ≺_⊥, ≻_⊥, α)` and satisfying the seventeen
compatibility identities `(sq1)`–`(sq17)`. -/
@[ext]
structure HomSixDendriform (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends HomQuadriDendriform R D where
  /-- Operation `x ≺_⊥ y`. -/
  precPerp : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≻_⊥ y`. -/
  succPerp : D →ₗ[R] D →ₗ[R] D
  /-- First Hom-dendriform identity for `(precPerp, succPerp)`. -/
  perp_prec_prec' : ∀ x y z : D,
    precPerp (twist x) (precPerp y z + succPerp y z) = precPerp (precPerp x y) (twist z)
  /-- Second Hom-dendriform identity for `(precPerp, succPerp)`. -/
  perp_succ_prec' : ∀ x y z : D,
    succPerp (twist x) (precPerp y z) = precPerp (succPerp x y) (twist z)
  /-- Third Hom-dendriform identity for `(precPerp, succPerp)`. -/
  perp_succ_succ' : ∀ x y z : D,
    succPerp (twist x) (succPerp y z) = succPerp (precPerp x y + succPerp x y) (twist z)
  /-- Compatibility `(sq1)`: `(x ≺_⊢ y) ≺_⊥ α z = α x ≺_⊢ (y ≺_⊥ z + y ≻_⊥ z)`. -/
  sq1' : ∀ x y z : D,
    precPerp (precVdash x y) (twist z) = precVdash (twist x) (precPerp y z + succPerp y z)
  /-- Compatibility `(sq2)`: `(x ≻_⊢ y) ≺_⊥ α z = α x ≻_⊢ (y ≺_⊥ z)`. -/
  sq2' : ∀ x y z, precPerp (succVdash x y) (twist z) = succVdash (twist x) (precPerp y z)
  /-- Compatibility `(sq3)`: `α x ≻_⊢ (y ≻_⊥ z) = (x ≺_⊢ y + x ≻_⊢ y) ≻_⊥ α z`. -/
  sq3' : ∀ x y z : D,
    succVdash (twist x) (succPerp y z) = succPerp (precVdash x y + succVdash x y) (twist z)
  /-- Compatibility `(sq4)`: `(x ≺_⊣ y) ≺_⊥ α z = α x ≺_⊥ (y ≺_⊢ z + y ≻_⊢ z)`. -/
  sq4' : ∀ x y z : D,
    precPerp (precDashv x y) (twist z) = precPerp (twist x) (precVdash y z + succVdash y z)
  /-- Compatibility `(sq5)`: `(x ≻_⊣ y) ≺_⊥ α z = α x ≻_⊥ (y ≺_⊢ z)`. -/
  sq5' : ∀ x y z, precPerp (succDashv x y) (twist z) = succPerp (twist x) (precVdash y z)
  /-- Compatibility `(sq6)`: `α x ≻_⊥ (y ≻_⊢ z) = (x ≺_⊣ y + x ≻_⊣ y) ≻_⊥ α z`. -/
  sq6' : ∀ x y z : D,
    succPerp (twist x) (succVdash y z) = succPerp (precDashv x y + succDashv x y) (twist z)
  /-- Compatibility `(sq7)`: `(x ≺_⊥ y) ≺_⊣ α z = α x ≺_⊥ (y ≺_⊣ z + y ≻_⊣ z)`. -/
  sq7' : ∀ x y z : D,
    precDashv (precPerp x y) (twist z) = precPerp (twist x) (precDashv y z + succDashv y z)
  /-- Compatibility `(sq8)`: `(x ≻_⊥ y) ≺_⊣ α z = α x ≻_⊥ (y ≺_⊣ z)`. -/
  sq8' : ∀ x y z, precDashv (succPerp x y) (twist z) = succPerp (twist x) (precDashv y z)
  /-- Compatibility `(sq9)`: `α x ≻_⊥ (y ≻_⊣ z) = (x ≺_⊥ y + x ≻_⊥ y) ≻_⊣ α z`. -/
  sq9' : ∀ x y z : D,
    succPerp (twist x) (succDashv y z) = succDashv (precPerp x y + succPerp x y) (twist z)
  /-- Left part of `(sq10)`: `(x ≺_⊥ y) ≺_⊢ α z = (x ≺_⊢ y) ≺_⊢ α z`. -/
  sq10_left' : ∀ x y z, precVdash (precPerp x y) (twist z) = precVdash (precVdash x y) (twist z)
  /-- Right part of `(sq10)`: `(x ≺_⊥ y) ≺_⊢ α z = (x ≺_⊣ y) ≺_⊢ α z`. -/
  sq10_right' : ∀ x y z, precVdash (precPerp x y) (twist z) = precVdash (precDashv x y) (twist z)
  /-- Left part of `(sq11)`: `(x ≻_⊥ y) ≺_⊢ α z = (x ≻_⊢ y) ≺_⊢ α z`. -/
  sq11_left' : ∀ x y z, precVdash (succPerp x y) (twist z) = precVdash (succVdash x y) (twist z)
  /-- Right part of `(sq11)`: `(x ≻_⊥ y) ≺_⊢ α z = (x ≻_⊣ y) ≺_⊢ α z`. -/
  sq11_right' : ∀ x y z, precVdash (succPerp x y) (twist z) = precVdash (succDashv x y) (twist z)
  /-- Left part of `(sq12)`: `(x ≺_⊥ y) ≻_⊢ α z = (x ≺_⊢ y) ≻_⊢ α z`. -/
  sq12_left' : ∀ x y z, succVdash (precPerp x y) (twist z) = succVdash (precVdash x y) (twist z)
  /-- Right part of `(sq12)`: `(x ≺_⊥ y) ≻_⊢ α z = (x ≺_⊣ y) ≻_⊢ α z`. -/
  sq12_right' : ∀ x y z, succVdash (precPerp x y) (twist z) = succVdash (precDashv x y) (twist z)
  /-- Left part of `(sq13)`: `(x ≻_⊥ y) ≻_⊢ α z = (x ≻_⊢ y) ≻_⊢ α z`. -/
  sq13_left' : ∀ x y z, succVdash (succPerp x y) (twist z) = succVdash (succVdash x y) (twist z)
  /-- Right part of `(sq13)`: `(x ≻_⊥ y) ≻_⊢ α z = (x ≻_⊣ y) ≻_⊢ α z`. -/
  sq13_right' : ∀ x y z, succVdash (succPerp x y) (twist z) = succVdash (succDashv x y) (twist z)
  /-- Left part of `(sq14)`: `α x ≺_⊣ (y ≺_⊥ z) = α x ≺_⊣ (y ≺_⊢ z)`. -/
  sq14_left' : ∀ x y z, precDashv (twist x) (precPerp y z) = precDashv (twist x) (precVdash y z)
  /-- Right part of `(sq14)`: `α x ≺_⊣ (y ≺_⊥ z) = α x ≺_⊣ (y ≺_⊣ z)`. -/
  sq14_right' : ∀ x y z, precDashv (twist x) (precPerp y z) = precDashv (twist x) (precDashv y z)
  /-- Left part of repaired `(sq15)`: `α x ≻_⊣ (y ≺_⊥ z) = α x ≻_⊣ (y ≺_⊢ z)`. -/
  sq15_left' : ∀ x y z, succDashv (twist x) (precPerp y z) = succDashv (twist x) (precVdash y z)
  /-- Right part of repaired `(sq15)`: `α x ≻_⊣ (y ≺_⊥ z) = α x ≻_⊣ (y ≺_⊣ z)`. -/
  sq15_right' : ∀ x y z, succDashv (twist x) (precPerp y z) = succDashv (twist x) (precDashv y z)
  /-- Left part of `(sq16)`: `α x ≻_⊣ (y ≻_⊥ z) = α x ≻_⊣ (y ≻_⊢ z)`. -/
  sq16_left' : ∀ x y z, succDashv (twist x) (succPerp y z) = succDashv (twist x) (succVdash y z)
  /-- Right part of `(sq16)`: `α x ≻_⊣ (y ≻_⊥ z) = α x ≻_⊣ (y ≻_⊣ z)`. -/
  sq16_right' : ∀ x y z, succDashv (twist x) (succPerp y z) = succDashv (twist x) (succDashv y z)
  /-- Left part of `(sq17)`: `α x ≺_⊣ (y ≻_⊥ z) = α x ≺_⊣ (y ≻_⊢ z)`. -/
  sq17_left' : ∀ x y z, precDashv (twist x) (succPerp y z) = precDashv (twist x) (succVdash y z)
  /-- Right part of `(sq17)`: `α x ≺_⊣ (y ≻_⊥ z) = α x ≺_⊣ (y ≻_⊣ z)`. -/
  sq17_right' : ∀ x y z, precDashv (twist x) (succPerp y z) = precDashv (twist x) (succDashv y z)

namespace HomSixDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

section Axioms
variable (A : HomSixDendriform R D) (x y z : D)
/-- First Hom-dendriform identity for `(precPerp, succPerp)` on `A`. -/
theorem perp_prec_prec : A.precPerp (A.twist x) (A.precPerp y z + A.succPerp y z) =
    A.precPerp (A.precPerp x y) (A.twist z) := A.perp_prec_prec' x y z
/-- Second Hom-dendriform identity for `(precPerp, succPerp)` on `A`. -/
theorem perp_succ_prec : A.succPerp (A.twist x) (A.precPerp y z) =
    A.precPerp (A.succPerp x y) (A.twist z) := A.perp_succ_prec' x y z
/-- Third Hom-dendriform identity for `(precPerp, succPerp)` on `A`. -/
theorem perp_succ_succ : A.succPerp (A.twist x) (A.succPerp y z) =
    A.succPerp (A.precPerp x y + A.succPerp x y) (A.twist z) := A.perp_succ_succ' x y z
/-- Identity `(sq1)` on `A`. -/
theorem sq1 : A.precPerp (A.precVdash x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precPerp y z + A.succPerp y z) := A.sq1' x y z
/-- Identity `(sq2)` on `A`. -/
theorem sq2 : A.precPerp (A.succVdash x y) (A.twist z) =
    A.succVdash (A.twist x) (A.precPerp y z) := A.sq2' x y z
/-- Identity `(sq3)` on `A`. -/
theorem sq3 : A.succVdash (A.twist x) (A.succPerp y z) =
    A.succPerp (A.precVdash x y + A.succVdash x y) (A.twist z) := A.sq3' x y z
/-- Identity `(sq4)` on `A`. -/
theorem sq4 : A.precPerp (A.precDashv x y) (A.twist z) =
    A.precPerp (A.twist x) (A.precVdash y z + A.succVdash y z) := A.sq4' x y z
/-- Identity `(sq5)` on `A`. -/
theorem sq5 : A.precPerp (A.succDashv x y) (A.twist z) =
    A.succPerp (A.twist x) (A.precVdash y z) := A.sq5' x y z
/-- Identity `(sq6)` on `A`. -/
theorem sq6 : A.succPerp (A.twist x) (A.succVdash y z) =
    A.succPerp (A.precDashv x y + A.succDashv x y) (A.twist z) := A.sq6' x y z
/-- Identity `(sq7)` on `A`. -/
theorem sq7 : A.precDashv (A.precPerp x y) (A.twist z) =
    A.precPerp (A.twist x) (A.precDashv y z + A.succDashv y z) := A.sq7' x y z
/-- Identity `(sq8)` on `A`. -/
theorem sq8 : A.precDashv (A.succPerp x y) (A.twist z) =
    A.succPerp (A.twist x) (A.precDashv y z) := A.sq8' x y z
/-- Identity `(sq9)` on `A`. -/
theorem sq9 : A.succPerp (A.twist x) (A.succDashv y z) =
    A.succDashv (A.precPerp x y + A.succPerp x y) (A.twist z) := A.sq9' x y z
/-- Left part of `(sq10)` on `A`. -/
theorem sq10_left : A.precVdash (A.precPerp x y) (A.twist z) =
    A.precVdash (A.precVdash x y) (A.twist z) := A.sq10_left' x y z
/-- Right part of `(sq10)` on `A`. -/
theorem sq10_right : A.precVdash (A.precPerp x y) (A.twist z) =
    A.precVdash (A.precDashv x y) (A.twist z) := A.sq10_right' x y z
/-- Left part of `(sq11)` on `A`. -/
theorem sq11_left : A.precVdash (A.succPerp x y) (A.twist z) =
    A.precVdash (A.succVdash x y) (A.twist z) := A.sq11_left' x y z
/-- Right part of `(sq11)` on `A`. -/
theorem sq11_right : A.precVdash (A.succPerp x y) (A.twist z) =
    A.precVdash (A.succDashv x y) (A.twist z) := A.sq11_right' x y z
/-- Left part of `(sq12)` on `A`. -/
theorem sq12_left : A.succVdash (A.precPerp x y) (A.twist z) =
    A.succVdash (A.precVdash x y) (A.twist z) := A.sq12_left' x y z
/-- Right part of `(sq12)` on `A`. -/
theorem sq12_right : A.succVdash (A.precPerp x y) (A.twist z) =
    A.succVdash (A.precDashv x y) (A.twist z) := A.sq12_right' x y z
/-- Left part of `(sq13)` on `A`. -/
theorem sq13_left : A.succVdash (A.succPerp x y) (A.twist z) =
    A.succVdash (A.succVdash x y) (A.twist z) := A.sq13_left' x y z
/-- Right part of `(sq13)` on `A`. -/
theorem sq13_right : A.succVdash (A.succPerp x y) (A.twist z) =
    A.succVdash (A.succDashv x y) (A.twist z) := A.sq13_right' x y z
/-- Left part of `(sq14)` on `A`. -/
theorem sq14_left : A.precDashv (A.twist x) (A.precPerp y z) =
    A.precDashv (A.twist x) (A.precVdash y z) := A.sq14_left' x y z
/-- Right part of `(sq14)` on `A`. -/
theorem sq14_right : A.precDashv (A.twist x) (A.precPerp y z) =
    A.precDashv (A.twist x) (A.precDashv y z) := A.sq14_right' x y z
/-- Left part of repaired `(sq15)` on `A`. -/
theorem sq15_left : A.succDashv (A.twist x) (A.precPerp y z) =
    A.succDashv (A.twist x) (A.precVdash y z) := A.sq15_left' x y z
/-- Right part of repaired `(sq15)` on `A`. -/
theorem sq15_right : A.succDashv (A.twist x) (A.precPerp y z) =
    A.succDashv (A.twist x) (A.precDashv y z) := A.sq15_right' x y z
/-- Left part of `(sq16)` on `A`. -/
theorem sq16_left : A.succDashv (A.twist x) (A.succPerp y z) =
    A.succDashv (A.twist x) (A.succVdash y z) := A.sq16_left' x y z
/-- Right part of `(sq16)` on `A`. -/
theorem sq16_right : A.succDashv (A.twist x) (A.succPerp y z) =
    A.succDashv (A.twist x) (A.succDashv y z) := A.sq16_right' x y z
/-- Left part of `(sq17)` on `A`. -/
theorem sq17_left : A.precDashv (A.twist x) (A.succPerp y z) =
    A.precDashv (A.twist x) (A.succVdash y z) := A.sq17_left' x y z
/-- Right part of `(sq17)` on `A`. -/
theorem sq17_right : A.precDashv (A.twist x) (A.succPerp y z) =
    A.precDashv (A.twist x) (A.succDashv y z) := A.sq17_right' x y z
end Axioms

/-- Underlying Hom-dendriform algebra `(D, ≺_⊥, ≻_⊥, α)` of a Hom-six-dendriform algebra. -/
def toHomDendriformPerp (A : HomSixDendriform R D) : HomDendriform R D where
  twist := A.twist
  prec := A.precPerp
  succ := A.succPerp
  prec_prec' := A.perp_prec_prec'
  succ_prec' := A.perp_succ_prec'
  succ_succ' := A.perp_succ_succ'

/-- Twist map of `HomSixDendriform.toHomDendriformPerp`. -/
@[simp, grind =] theorem toHomDendriformPerp_twist (A : HomSixDendriform R D) :
    A.toHomDendriformPerp.twist = A.twist := rfl
/-- Evaluation of `prec` on `HomSixDendriform.toHomDendriformPerp`. -/
@[simp, grind =] theorem toHomDendriformPerp_prec (A : HomSixDendriform R D) (x y : D) :
    A.toHomDendriformPerp.prec x y = A.precPerp x y := rfl
/-- Evaluation of `succ` on `HomSixDendriform.toHomDendriformPerp`. -/
@[simp, grind =] theorem toHomDendriformPerp_succ (A : HomSixDendriform R D) (x y : D) :
    A.toHomDendriformPerp.succ x y = A.succPerp x y := rfl

/-- A Hom-six-dendriform algebra `(D, ≺_⊥, ≻_⊥, ≺_⊢, ≻_⊢, ≺_⊣, ≻_⊣, α)` is *multiplicative* if
`α` distributes over all six binary operations. -/
class IsMultiplicative (A : HomSixDendriform R D) : Prop where
  /-- Multiplicativity with respect to `precPerp`. -/
  map_precPerp : ∀ x y : D, A.twist (A.precPerp x y) = A.precPerp (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `succPerp`. -/
  map_succPerp : ∀ x y : D, A.twist (A.succPerp x y) = A.succPerp (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `precVdash`. -/
  map_precVdash : ∀ x y : D, A.twist (A.precVdash x y) = A.precVdash (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `precDashv`. -/
  map_precDashv : ∀ x y : D, A.twist (A.precDashv x y) = A.precDashv (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `succVdash`. -/
  map_succVdash : ∀ x y : D, A.twist (A.succVdash x y) = A.succVdash (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `succDashv`. -/
  map_succDashv : ∀ x y : D, A.twist (A.succDashv x y) = A.succDashv (A.twist x) (A.twist y)

/-- Characterization of `HomSixDendriform.IsMultiplicative`. -/
@[simp, grind =] theorem isMultiplicative_iff (A : HomSixDendriform R D) :
    A.IsMultiplicative ↔
      (∀ x y : D, A.twist (A.precPerp x y) = A.precPerp (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.succPerp x y) = A.succPerp (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.precVdash x y) = A.precVdash (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.precDashv x y) = A.precDashv (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.succVdash x y) = A.succVdash (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.succDashv x y) = A.succDashv (A.twist x) (A.twist y)) :=
  ⟨fun h ↦ ⟨h.map_precPerp, h.map_succPerp, h.map_precVdash, h.map_precDashv, h.map_succVdash,
      h.map_succDashv⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Multiplicativity of `A` implies multiplicativity of `A.toHomQuadriDendriform`. -/
instance IsMultiplicative.toHomQuadriDendriform (A : HomSixDendriform R D)
    [A.IsMultiplicative] : A.toHomQuadriDendriform.IsMultiplicative where
  map_precVdash := IsMultiplicative.map_precVdash (A := A)
  map_precDashv := IsMultiplicative.map_precDashv (A := A)
  map_succVdash := IsMultiplicative.map_succVdash (A := A)
  map_succDashv := IsMultiplicative.map_succDashv (A := A)
/-- Multiplicativity of `A` implies multiplicativity of `A.toHomDendriformPerp`. -/
instance IsMultiplicative.toHomDendriformPerp (A : HomSixDendriform R D)
    [A.IsMultiplicative] : A.toHomDendriformPerp.IsMultiplicative where
  map_prec x y := IsMultiplicative.map_precPerp (A := A) x y
  map_succ x y := IsMultiplicative.map_succPerp (A := A) x y
variable (R D) in
/-- The zero Hom-six-dendriform algebra on `D` with identity twist and zero operations. -/
def zero : HomSixDendriform R D :=
  by refine ⟨HomQuadriDendriform.zero R D, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _ _; simp)
/-- Twist map on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_twist (x : D) : (zero R D).twist x = x := rfl
/-- Evaluation of `precPerp` on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_precPerp (x y : D) : (zero R D).precPerp x y = 0 := rfl
/-- Evaluation of `succPerp` on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_succPerp (x y : D) : (zero R D).succPerp x y = 0 := rfl
/-- Evaluation of `precVdash` on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_precVdash (x y : D) : (zero R D).precVdash x y = 0 := rfl
/-- Evaluation of `precDashv` on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_precDashv (x y : D) : (zero R D).precDashv x y = 0 := rfl
/-- Evaluation of `succVdash` on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_succVdash (x y : D) : (zero R D).succVdash x y = 0 := rfl
/-- Evaluation of `succDashv` on `HomSixDendriform.zero`. -/
@[simp, grind =] theorem zero_succDashv (x y : D) : (zero R D).succDashv x y = 0 := rfl
/-- Inhabited instance on `HomSixDendriform R D`. -/
instance instInhabited : Inhabited (HomSixDendriform R D) := ⟨HomSixDendriform.zero R D⟩
end HomSixDendriform

/-- Every Hom-dendriform algebra `(D, ≺, ≻, α)` yields a Hom-six-dendriform algebra with
`≺_⊥ = ≺_⊢ = ≺_⊣ = ≺` and `≻_⊥ = ≻_⊢ = ≻_⊣ = ≻`. -/
def HomDendriform.toHomSixDendriform {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    HomSixDendriform R D :=
  let hp := fun x y z ↦ (A.prec_prec x y z).symm
  let hs := fun x y z ↦ (A.succ_prec x y z).symm
  { toHomQuadriDendriform := A.toHomQuadriDendriform, precPerp := A.prec, succPerp := A.succ
    perp_prec_prec' := A.prec_prec, perp_succ_prec' := A.succ_prec, perp_succ_succ' := A.succ_succ
    sq1' := hp, sq2' := hs, sq3' := A.succ_succ, sq4' := hp, sq5' := hs, sq6' := A.succ_succ
    sq7' := hp, sq8' := hs, sq9' := A.succ_succ
    sq10_left' := fun _ _ _ ↦ rfl, sq10_right' := fun _ _ _ ↦ rfl
    sq11_left' := fun _ _ _ ↦ rfl, sq11_right' := fun _ _ _ ↦ rfl
    sq12_left' := fun _ _ _ ↦ rfl, sq12_right' := fun _ _ _ ↦ rfl
    sq13_left' := fun _ _ _ ↦ rfl, sq13_right' := fun _ _ _ ↦ rfl
    sq14_left' := fun _ _ _ ↦ rfl, sq14_right' := fun _ _ _ ↦ rfl
    sq15_left' := fun _ _ _ ↦ rfl, sq15_right' := fun _ _ _ ↦ rfl
    sq16_left' := fun _ _ _ ↦ rfl, sq16_right' := fun _ _ _ ↦ rfl
    sq17_left' := fun _ _ _ ↦ rfl, sq17_right' := fun _ _ _ ↦ rfl }
section ToHomSixDendriformSimp
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  (A : HomDendriform R D)
/-- Underlying Hom-quadri-dendriform algebra of `HomDendriform.toHomSixDendriform`. -/
@[simp, grind =] theorem HomDendriform.toHomSixDendriform_toHomQuadriDendriform :
    A.toHomSixDendriform.toHomQuadriDendriform = A.toHomQuadriDendriform := rfl
/-- Evaluation of `precPerp` on `HomDendriform.toHomSixDendriform`. -/
@[simp, grind =] theorem HomDendriform.toHomSixDendriform_precPerp (x y : D) :
    A.toHomSixDendriform.precPerp x y = A.prec x y := rfl
/-- Evaluation of `succPerp` on `HomDendriform.toHomSixDendriform`. -/
@[simp, grind =] theorem HomDendriform.toHomSixDendriform_succPerp (x y : D) :
    A.toHomSixDendriform.succPerp x y = A.succ x y := rfl
end ToHomSixDendriformSimp
end HomSixDendriform

/-! ### 4. Morphisms and Equivalences of Hom-Six-Dendriform Algebras -/

section HomSixDendriformHom
/-- A morphism of Hom-six-dendriform algebras `T : A → B` is a Hom-quadri-dendriform morphism
preserving `precPerp` and `succPerp`. -/
@[ext]
structure HomSixDendriformHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomSixDendriform R D) (B : HomSixDendriform R D')
    extends HomQuadriDendriformHom A.toHomQuadriDendriform B.toHomQuadriDendriform where
  /-- Preservation of `precPerp`. -/
  map_precPerp' : ∀ x y : D,
    toLinearMap (A.precPerp x y) = B.precPerp (toLinearMap x) (toLinearMap y)
  /-- Preservation of `succPerp`. -/
  map_succPerp' : ∀ x y : D,
    toLinearMap (A.succPerp x y) = B.succPerp (toLinearMap x) (toLinearMap y)
namespace HomSixDendriformHom
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D'] {D'' : Type*} [AddCommGroup D''] [Module R D'']
  {A : HomSixDendriform R D} {B : HomSixDendriform R D'} {C : HomSixDendriform R D''}
/-- Coercion of a Hom-six-dendriform morphism to a function `D → D'`. -/
instance : FunLike (HomSixDendriformHom A B) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact HomQuadriDendriformHom.ext (LinearMap.ext fun x ↦ congrFun h x)
section SimpLemmas
variable (f : HomSixDendriformHom A B) (x y : D)
/-- Coercion to `HomQuadriDendriformHom` agrees with function coercion. -/
@[simp, grind =] theorem coe_toHomQuadriDendriformHom : f.toHomQuadriDendriformHom x = f x := rfl
/-- A Hom-six-dendriform morphism preserves `precPerp`. -/
@[simp, grind =] theorem map_precPerp : f (A.precPerp x y) = B.precPerp (f x) (f y) :=
  f.map_precPerp' x y
/-- A Hom-six-dendriform morphism preserves `succPerp`. -/
@[simp, grind =] theorem map_succPerp : f (A.succPerp x y) = B.succPerp (f x) (f y) :=
  f.map_succPerp' x y
/-- A Hom-six-dendriform morphism preserves `precVdash`. -/
@[simp, grind =] theorem map_precVdash : f (A.precVdash x y) = B.precVdash (f x) (f y) :=
  f.map_precVdash' x y
/-- A Hom-six-dendriform morphism preserves `precDashv`. -/
@[simp, grind =] theorem map_precDashv : f (A.precDashv x y) = B.precDashv (f x) (f y) :=
  f.map_precDashv' x y
/-- A Hom-six-dendriform morphism preserves `succVdash`. -/
@[simp, grind =] theorem map_succVdash : f (A.succVdash x y) = B.succVdash (f x) (f y) :=
  f.map_succVdash' x y
/-- A Hom-six-dendriform morphism preserves `succDashv`. -/
@[simp, grind =] theorem map_succDashv : f (A.succDashv x y) = B.succDashv (f x) (f y) :=
  f.map_succDashv' x y
/-- A Hom-six-dendriform morphism commutes with the twisting maps. -/
@[simp, grind =] theorem map_twist : f (A.twist x) = B.twist (f x) := f.map_twist' x
end SimpLemmas
/-- Identity Hom-six-dendriform morphism. -/
def id (A : HomSixDendriform R D) : HomSixDendriformHom A A where
  toHomQuadriDendriformHom := HomQuadriDendriformHom.id A.toHomQuadriDendriform
  map_precPerp' _ _ := rfl
  map_succPerp' _ _ := rfl
/-- Evaluation of the identity Hom-six-dendriform morphism. -/
@[simp, grind =] theorem id_apply (A : HomSixDendriform R D) (x : D) :
    HomSixDendriformHom.id A x = x := rfl
/-- Composition of Hom-six-dendriform morphisms. -/
def comp (g : HomSixDendriformHom B C) (f : HomSixDendriformHom A B) :
    HomSixDendriformHom A C where
  toHomQuadriDendriformHom := g.toHomQuadriDendriformHom.comp f.toHomQuadriDendriformHom
  map_precPerp' x y := by change g (f (A.precPerp x y)) = _; simp
  map_succPerp' x y := by change g (f (A.succPerp x y)) = _; simp
/-- Evaluation of a composition of Hom-six-dendriform morphisms. -/
@[simp, grind =] theorem comp_apply (g : HomSixDendriformHom B C)
    (f : HomSixDendriformHom A B) (x : D) : (g.comp f) x = g (f x) := rfl
end HomSixDendriformHom

/-- An isomorphism (equivalence) of Hom-six-dendriform algebras. -/
@[ext]
structure HomSixDendriformEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomSixDendriform R D) (B : HomSixDendriform R D')
    extends HomQuadriDendriformEquiv A.toHomQuadriDendriform B.toHomQuadriDendriform where
  /-- Preservation of `precPerp`. -/
  map_precPerp' : ∀ x y : D,
    toLinearEquiv (A.precPerp x y) = B.precPerp (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `succPerp`. -/
  map_succPerp' : ∀ x y : D,
    toLinearEquiv (A.succPerp x y) = B.succPerp (toLinearEquiv x) (toLinearEquiv y)

namespace HomSixDendriformEquiv
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']
  {A : HomSixDendriform R D} {B : HomSixDendriform R D'}

/-- Coercion of a Hom-six-dendriform equivalence to a function `D → D'`. -/
instance : FunLike (HomSixDendriformEquiv A B) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr
    exact HomQuadriDendriformEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)
/-- Underlying Hom-six-dendriform morphism of an equivalence. -/
def toHomSixDendriformHom (e : HomSixDendriformEquiv A B) : HomSixDendriformHom A B where
  toHomQuadriDendriformHom := e.toHomQuadriDendriformEquiv.toHomQuadriDendriformHom
  map_precPerp' := e.map_precPerp'
  map_succPerp' := e.map_succPerp'
section EquivSimp
variable (e : HomSixDendriformEquiv A B) (x y : D)
/-- Evaluation of `toHomSixDendriformHom`. -/
@[simp, grind =] theorem toHomSixDendriformHom_apply : e.toHomSixDendriformHom x = e x := rfl
/-- Coercion to `HomQuadriDendriformEquiv` agrees with function coercion. -/
@[simp, grind =] theorem coe_toHomQuadriDendriformEquiv :
    e.toHomQuadriDendriformEquiv x = e x := rfl
/-- Commutation with the twisting maps. -/
@[simp, grind =] theorem map_twist : e (A.twist x) = B.twist (e x) := e.map_twist' x
/-- Preservation of `precPerp`. -/
@[simp, grind =] theorem map_precPerp : e (A.precPerp x y) = B.precPerp (e x) (e y) :=
  e.map_precPerp' x y
/-- Preservation of `succPerp`. -/
@[simp, grind =] theorem map_succPerp : e (A.succPerp x y) = B.succPerp (e x) (e y) :=
  e.map_succPerp' x y
/-- Preservation of `precVdash`. -/
@[simp, grind =] theorem map_precVdash : e (A.precVdash x y) = B.precVdash (e x) (e y) :=
  e.map_precVdash' x y
/-- Preservation of `precDashv`. -/
@[simp, grind =] theorem map_precDashv : e (A.precDashv x y) = B.precDashv (e x) (e y) :=
  e.map_precDashv' x y
/-- Preservation of `succVdash`. -/
@[simp, grind =] theorem map_succVdash : e (A.succVdash x y) = B.succVdash (e x) (e y) :=
  e.map_succVdash' x y
/-- Preservation of `succDashv`. -/
@[simp, grind =] theorem map_succDashv : e (A.succDashv x y) = B.succDashv (e x) (e y) :=
  e.map_succDashv' x y
end EquivSimp
private lemma symm_op_aux {e : D ≃ₗ[R] D'} {opA : D →ₗ[R] D →ₗ[R] D}
    {opB : D' →ₗ[R] D' →ₗ[R] D'} (hop : ∀ x y : D, e (opA x y) = opB (e x) (e y)) (x y : D') :
    e.symm (opB x y) = opA (e.symm x) (e.symm y) :=
  e.injective (by rw [e.apply_symm_apply, hop, e.apply_symm_apply, e.apply_symm_apply])
/-- Inverse of a Hom-six-dendriform equivalence. -/
def symm (e : HomSixDendriformEquiv A B) : HomSixDendriformEquiv B A where
  toHomQuadriDendriformEquiv := e.toHomQuadriDendriformEquiv.symm
  map_precPerp' x y := by exact symm_op_aux e.map_precPerp' x y
  map_succPerp' x y := by exact symm_op_aux e.map_succPerp' x y
/-- Left inverse identity for `HomSixDendriformEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : HomSixDendriformEquiv A B) (x : D) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
/-- Right inverse identity for `HomSixDendriformEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : HomSixDendriformEquiv A B) (y : D') :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- A bijective Hom-six-dendriform morphism defines a Hom-six-dendriform equivalence. -/
noncomputable def ofBijective (f : HomSixDendriformHom A B) (hf : Function.Bijective f) :
    HomSixDendriformEquiv A B where
  toHomQuadriDendriformEquiv :=
    HomQuadriDendriformEquiv.ofBijective f.toHomQuadriDendriformHom hf
  map_precPerp' := f.map_precPerp'
  map_succPerp' := f.map_succPerp'

/-- Evaluation of `HomSixDendriformEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : HomSixDendriformHom A B)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := rfl

end HomSixDendriformEquiv
end HomSixDendriformHom

/-! ### 5. Subalgebras, Ideals, and `(sq15)` Counterexample -/

section SubalgebraIdealAndErrata

namespace HomSixDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- A submodule `S` of `D` is a *Hom-six-dendriform subalgebra* of `A` if it is a
Hom-quadri-dendriform subalgebra of `A.toHomQuadriDendriform` and closed under `precPerp` and
`succPerp`. -/
class IsSubalgebra (A : HomSixDendriform R D) (S : Submodule R D) : Prop
    extends A.toHomQuadriDendriform.IsSubalgebra S where
  /-- Closure under `A.precPerp`. -/
  precPerp_mem : ∀ {x y : D}, x ∈ S → y ∈ S → A.precPerp x y ∈ S
  /-- Closure under `A.succPerp`. -/
  succPerp_mem : ∀ {x y : D}, x ∈ S → y ∈ S → A.succPerp x y ∈ S

/-- Characterization of `HomSixDendriform.IsSubalgebra`. -/
@[simp, grind =] theorem isSubalgebra_iff (A : HomSixDendriform R D) (S : Submodule R D) :
    A.IsSubalgebra S ↔
      A.toHomQuadriDendriform.IsSubalgebra S ∧
      (∀ {x y : D}, x ∈ S → y ∈ S → A.precPerp x y ∈ S) ∧
      (∀ {x y : D}, x ∈ S → y ∈ S → A.succPerp x y ∈ S) :=
  ⟨fun h ↦ ⟨h.toIsSubalgebra, h.precPerp_mem, h.succPerp_mem⟩,
    fun ⟨hq, hp, hs⟩ ↦ { toIsSubalgebra := hq, precPerp_mem := hp, succPerp_mem := hs }⟩

/-- A submodule `I` of `D` is a (two-sided) *Hom-six-dendriform ideal* of `A` if it is a
Hom-quadri-dendriform ideal of `A.toHomQuadriDendriform` and absorbs left and right multiplication
under `precPerp` and `succPerp`. -/
class IsIdeal (A : HomSixDendriform R D) (I : Submodule R D) : Prop
    extends A.toHomQuadriDendriform.IsIdeal I where
  /-- Left absorption under `precPerp`. -/
  precPerp_mem_left : ∀ {x : D} (y : D), x ∈ I → A.precPerp x y ∈ I
  /-- Right absorption under `precPerp`. -/
  precPerp_mem_right : ∀ (x : D) {y : D}, y ∈ I → A.precPerp x y ∈ I
  /-- Left absorption under `succPerp`. -/
  succPerp_mem_left : ∀ {x : D} (y : D), x ∈ I → A.succPerp x y ∈ I
  /-- Right absorption under `succPerp`. -/
  succPerp_mem_right : ∀ (x : D) {y : D}, y ∈ I → A.succPerp x y ∈ I

/-- Characterization of `HomSixDendriform.IsIdeal`. -/
@[simp, grind =] theorem isIdeal_iff (A : HomSixDendriform R D) (I : Submodule R D) :
    A.IsIdeal I ↔
      A.toHomQuadriDendriform.IsIdeal I ∧
      (∀ {x : D} (y : D), x ∈ I → A.precPerp x y ∈ I) ∧
      (∀ (x : D) {y : D}, y ∈ I → A.precPerp x y ∈ I) ∧
      (∀ {x : D} (y : D), x ∈ I → A.succPerp x y ∈ I) ∧
      (∀ (x : D) {y : D}, y ∈ I → A.succPerp x y ∈ I) :=
  ⟨fun h ↦ ⟨h.toIsIdeal, h.precPerp_mem_left, h.precPerp_mem_right, h.succPerp_mem_left,
      h.succPerp_mem_right⟩,
    fun ⟨hq, h1, h2, h3, h4⟩ ↦
      { toIsIdeal := hq, precPerp_mem_left := h1, precPerp_mem_right := h2,
        succPerp_mem_left := h3, succPerp_mem_right := h4 }⟩

end HomSixDendriform

/-- On `(ℚ, *, 0, id)`, the induced Hom-six-dendriform algebra fails the as-printed `(sq15)`
identity `α(x) ≻_⊣ (y ≺_⊥ z) = α(x) ≺_⊣ (y ≺_⊢ z)`. -/
theorem asPrinted_sq15_fails_on_dendriform :
    ∃ (A : HomSixDendriform ℚ ℚ) (x y z : ℚ),
      A.succDashv (A.twist x) (A.precPerp y z) ≠ A.precDashv (A.twist x) (A.precVdash y z) := by
  let D : HomDendriform ℚ ℚ :=
    { twist := LinearMap.id, prec := LinearMap.mul ℚ ℚ, succ := 0
      prec_prec' := fun x y z ↦ by simp [mul_assoc]
      succ_prec' := fun _ _ _ ↦ by simp, succ_succ' := fun _ _ _ ↦ by simp }
  refine ⟨D.toHomSixDendriform, 1, 1, 1, ?_⟩; simp [D]

end SubalgebraIdealAndErrata

end Papers.arxiv_2601_00040
