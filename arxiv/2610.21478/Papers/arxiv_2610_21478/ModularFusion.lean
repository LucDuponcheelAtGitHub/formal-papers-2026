module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Fukusumi, Shuma Nakashiba,
   "Difference between pair creation and anomaly matching: Nontrivial aspects of invertible
   symmetries and defects in $SU(N)$ models", arXiv:2610.21478 (v2),
   https://arxiv.org/abs/2610.21478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2610_21478.Defs
import PaperLib.CategoryTheory.ModularTensorExtension.OrderTwoAlgebra
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Modular Fusion Ring Operators, AGQDs, and $SU(2)_K$ / $SU(3)_1$ Bridges

Formalizes the modular-category operator framework and noninvertible algebraic generalized quantum
dimension (AGQD) identities from Sections 2 and 5 of Fukusumi--Nakashiba (`arXiv:2610.21478v2`) on
`CategoryTheory.ModularFusionRing`, including the normalization note on Eqs. (13) and (17)
(`anomaly_pairing_v5.tex:223, 233`) and exact bridges to the affine $\mathfrak{sl}_2$ modular
fusion ring `sl2ModularFusionRing` ($SU(2)_K$) and the chiral $\mathbb{Z}_3$ modular fusion ring
`ModularFusionRing.chiralZ3` ($SU(3)_1$).

## Main declarations

- Primary space and Verlinde/symmetry operators (Sec. 2): `BipartitePrimarySpace`, `chiralIdemp`,
  `primaryState`, `bipartiteEval`, `chiralSymOpLiteral`, `antiChiralSymOpLiteral`, `verlindeOp`,
  `verlindeChiralSymOp`, `chiralSymOpLiteral_apply_primaryState`,
  `verlindeOp_apply_primaryState_unit`, `verlindeChiralSymOp_apply_primaryState`.
- Modular $S$-trace identity and normalization note (Eqs. (13)/(17)): `diagSectorTrace`,
  `diagOpTrace`, `verlindeModularTrace`, `verlindeChiralSymOp_modularTrace`,
  `diagOpTrace_verlindeChiralSymOp_modularTrace`,
  `chiralSymOpLiteral_modularTrace_false_fibonacci`,
  `chiralSymOpLiteral_eq_verlindeChiralSymOp_of_qdim_eq`.
- AGQDs, simple currents, and pairing consequences (Sec. 2 & Sec. 5): `fusionAGQD`,
  `fusionAGQDMultiset`, `simpleCurrentMul`, `qdim_simpleCurrentMul`,
  `star_fusionAGQD_simpleCurrent_eq_twist_ratio`, `star_fusionAGQD_simpleCurrent_dual`,
  `twist_eq_or_neg_of_fusionAGQD_eq`, `twist_mul_eq_one_or_neg_one_of_fusionAGQD_eq_star`,
  `fusionAGQDMultiset_eq_of_equiv`.
- Concrete WZW bridges: `sl2_top_isSimpleCurrent`, `sl2_top_twist_eq_suNTwist`,
  `star_sl2_top_fusionAGQD_self_eq_suNAGQD`, `chiralZ3_isSimpleCurrent`,
  `chiralZ3_twist_eq_suNTwist`, `star_chiralZ3_sMatrix_eq_suNAGQD`.

## Source correspondence

- `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`):
  - Sec. 2, Eqs. (13)--(15) (L223--225), Eq. (16) (L229), Eq. (17) (L233), Eq. (19) (L244), and
    footnote at L246: `BipartitePrimarySpace`, `chiralIdemp`, `chiralSymOpLiteral`,
    `antiChiralSymOpLiteral`, `verlindeOp`, `verlindeChiralSymOp`,
    `verlindeChiralSymOp_modularTrace`, `chiralSymOpLiteral_modularTrace_false_fibonacci`.
  - Sec. 2, Eqs. (20)--(21) (L249--254, `\label{definition_charge}`): `fusionAGQD`,
    `simpleCurrentMul`, `star_fusionAGQD_simpleCurrent_eq_twist_ratio`.
  - Sec. 2, L258--262, L279: `sl2_two_fixed_point`, `sl2_two_ising_fusion`.
  - Sec. 5, Eqs. (71)--(74) (L490--506): `fusionAGQDMultiset`,
    `twist_eq_or_neg_of_fusionAGQD_eq`, `twist_mul_eq_one_or_neg_one_of_fusionAGQD_eq_star`,
    `fusionAGQDMultiset_eq_of_equiv`.

## Formalization notes

- Sec. 2, Eqs. (13) and (17) (`anomaly_pairing_v5.tex:223--233`): Literal Eq. (13) (line 223)
  normalizes the chiral symmetry operator by $S_{I, \alpha} = d_\alpha$, whereas the modular
  $S$-transformation identity Eq. (17) (line 233) matches the Verlinde-character operator
  `verlindeChiralSymOp` normalized by $S_{I, a} = d_a$. We prove the sharp identity
  `verlindeChiralSymOp_modularTrace`, exhibit a counterexample to literal Eq. (13) against
  Eq. (17) on `ModularFusionRing.fibonacci` at $\alpha = \tau$
  (`chiralSymOpLiteral_modularTrace_false_fibonacci`), and prove agreement whenever
  $d_\alpha = d_a$ (`chiralSymOpLiteral_eq_verlindeChiralSymOp_of_qdim_eq`).
-/

public section

namespace Papers.arxiv_2610_21478

open CategoryTheory
open scoped TensorProduct

/-! ### Bipartite Primary Space, Idempotents, and Chiral/Verlinde Operators -/

section BipartiteOperators

/-- The bipartite primary Hilbert-space model `(I → ℂ) ⊗[ℂ] (I → ℂ)` indexed by chiral/antichiral
primary sectors `I`. -/
abbrev BipartitePrimarySpace (I : Type*) : Type _ :=
  (I → ℂ) ⊗[ℂ] (I → ℂ)

/-- Chiral sector projection idempotent `e_a` acting on `I → ℂ` by picking out coordinate `a`. -/
@[expose] def chiralIdemp {I : Type*} [DecidableEq I] (a : I) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun f i := if i = a then f a else 0
  map_add' f g := by
    ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

/-- Definitional unfolding of `chiralIdemp`. -/
lemma chiralIdemp_def {I : Type*} [DecidableEq I] (a : I) :
    chiralIdemp a =
      { toFun := fun f i ↦ if i = a then f a else 0
        map_add' := fun f g ↦ by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c f ↦ by
          ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp } :=
  rfl

/-- Evaluation of `chiralIdemp a f` at index `i`. -/
@[simp] theorem chiralIdemp_apply {I : Type*} [DecidableEq I] (a : I) (f : I → ℂ) (i : I) :
    chiralIdemp a f i = if i = a then f a else 0 := rfl

/-- Action of `chiralIdemp a` on a basis primary vector `Pi.single b c`. -/
@[simp] theorem chiralIdemp_single {I : Type*} [DecidableEq I] (a b : I) (c : ℂ) :
    chiralIdemp a (Pi.single b c) = if a = b then Pi.single a c else 0 := by
  ext i
  by_cases hab : a = b
  · subst hab; by_cases hia : i = a <;> simp [hia]
  · simp [hab]

/-- Orthogonality of chiral idempotents: `e_a ∘ e_b = δ_{a, b} e_a`. -/
@[simp] theorem chiralIdemp_comp {I : Type*} [DecidableEq I] (a b : I) :
    (chiralIdemp a).comp (chiralIdemp b) = if a = b then chiralIdemp a else 0 := by
  ext f i
  by_cases hab : a = b
  · subst hab; simp only [LinearMap.comp_apply, chiralIdemp_apply, ↓reduceIte]
  · simp [hab]

/-- Partition of unity for chiral sector projections: `∑ a, e_a = id`. -/
@[simp] theorem sum_chiralIdemp {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ a : I, chiralIdemp a) = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.id_apply, Finset.sum_apply, chiralIdemp_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai; simp [Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Bipartite primary state `|a⟩ ⊗ |b⟩` in `BipartitePrimarySpace I`. -/
@[expose] noncomputable def primaryState {I : Type*} [DecidableEq I] (a b : I) :
    BipartitePrimarySpace I :=
  Pi.single a (1 : ℂ) ⊗ₜ[ℂ] Pi.single b (1 : ℂ)

/-- Definitional unfolding of `primaryState`. -/
lemma primaryState_def {I : Type*} [DecidableEq I] (a b : I) :
    primaryState a b = Pi.single a (1 : ℂ) ⊗ₜ[ℂ] Pi.single b (1 : ℂ) := rfl

/-- Coordinate extraction linear functional on `BipartitePrimarySpace I` at `(a, b)`. -/
@[expose] noncomputable def bipartiteEval {I : Type*} (a b : I) :
    BipartitePrimarySpace I →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦ f a * g b
          map_add' := fun g₁ g₂ ↦ by simp [mul_add]
          map_smul' := fun c g ↦ by simp [mul_left_comm] }
      map_add' := fun f₁ f₂ ↦ by ext g; simp [add_mul]
      map_smul' := fun c f ↦ by ext g; simp [mul_assoc] }

/-- Definitional evaluation of `bipartiteEval a b` on pure tensors. -/
@[simp] theorem bipartiteEval_tmul {I : Type*} (a b : I) (f g : I → ℂ) :
    bipartiteEval a b (f ⊗ₜ[ℂ] g) = f a * g b := rfl

/-- Coordinate extraction on a basis primary state `primaryState x y`. -/
@[simp] theorem bipartiteEval_primaryState {I : Type*} [DecidableEq I] (a b x y : I) :
    bipartiteEval a b (primaryState x y) = if x = a ∧ y = b then 1 else 0 := by
  rw [primaryState_def, bipartiteEval_tmul]
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

section ModularOps

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- Literal chiral symmetry operator `Q_α = ∑ a, (S_{α, a} / S_{I, α}) e_a ⊗ 1`. -/
@[expose] noncomputable def chiralSymOpLiteral (α : I) :
    BipartitePrimarySpace I →ₗ[ℂ] BipartitePrimarySpace I :=
  ∑ a : I, (M.sMatrix α a / M.sMatrix M.unit α) •
    TensorProduct.map (chiralIdemp a) LinearMap.id

/-- Definitional unfolding of `chiralSymOpLiteral`. -/
lemma chiralSymOpLiteral_def (α : I) :
    chiralSymOpLiteral M α =
      ∑ a : I, (M.sMatrix α a / M.sMatrix M.unit α) •
        TensorProduct.map (chiralIdemp a) LinearMap.id := rfl

/-- Literal antichiral symmetry operator
`\overline{Q_α} = ∑ a, (star S_{α, a} / star S_{I, α}) 1 ⊗ \overline{e_a}`. -/
@[expose] noncomputable def antiChiralSymOpLiteral (α : I) :
    BipartitePrimarySpace I →ₗ[ℂ] BipartitePrimarySpace I :=
  ∑ a : I, (star (M.sMatrix α a) / star (M.sMatrix M.unit α)) •
    TensorProduct.map LinearMap.id (chiralIdemp a)

/-- Definitional unfolding of `antiChiralSymOpLiteral`. -/
lemma antiChiralSymOpLiteral_def (α : I) :
    antiChiralSymOpLiteral M α =
      ∑ a : I, (star (M.sMatrix α a) / star (M.sMatrix M.unit α)) •
        TensorProduct.map LinearMap.id (chiralIdemp a) := rfl

/-- Diagonal Verlinde operator `V_α = ∑ a, (S_{α, a} / S_{I, α}) e_a ⊗ \overline{e_a}`. -/
@[expose] noncomputable def verlindeOp (α : I) :
    BipartitePrimarySpace I →ₗ[ℂ] BipartitePrimarySpace I :=
  ∑ a : I, (M.sMatrix α a / M.sMatrix M.unit α) •
    TensorProduct.map (chiralIdemp a) (chiralIdemp a)

/-- Definitional unfolding of `verlindeOp`. -/
lemma verlindeOp_def (α : I) :
    verlindeOp M α =
      ∑ a : I, (M.sMatrix α a / M.sMatrix M.unit α) •
        TensorProduct.map (chiralIdemp a) (chiralIdemp a) := rfl

/-- Verlinde-character chiral symmetry operator
`Q^verl_α = ∑ a, (S_{α, a} / S_{I, a}) e_a ⊗ 1` satisfying the modular $S$-duality trace law.
-/
@[expose] noncomputable def verlindeChiralSymOp (α : I) :
    BipartitePrimarySpace I →ₗ[ℂ] BipartitePrimarySpace I :=
  ∑ a : I, (M.sMatrix α a / M.sMatrix M.unit a) •
    TensorProduct.map (chiralIdemp a) LinearMap.id

/-- Definitional unfolding of `verlindeChiralSymOp`. -/
lemma verlindeChiralSymOp_def (α : I) :
    verlindeChiralSymOp M α =
      ∑ a : I, (M.sMatrix α a / M.sMatrix M.unit a) •
        TensorProduct.map (chiralIdemp a) LinearMap.id := rfl

private theorem diagChiralMap_apply_primaryState (w : I → ℂ) (a b : I) :
    (∑ c : I, w c • TensorProduct.map (chiralIdemp c) LinearMap.id) (primaryState a b) =
      w a • primaryState a b := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, primaryState_def,
    TensorProduct.map_tmul, chiralIdemp_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hca; simp [hca]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Action of `chiralSymOpLiteral M α` on any primary state `|a⟩ ⊗ |b⟩`. -/
@[simp] theorem chiralSymOpLiteral_apply_primaryState (α a b : I) :
    chiralSymOpLiteral M α (primaryState a b) =
      (M.sMatrix α a / M.sMatrix M.unit α) • primaryState a b := by
  rw [chiralSymOpLiteral_def]; exact diagChiralMap_apply_primaryState _ a b

/-- Action of `chiralSymOpLiteral M α` on the defect-created state `|a⟩ ⊗ |0⟩`. -/
theorem chiralSymOpLiteral_apply_primaryState_unit (α a : I) :
    chiralSymOpLiteral M α (primaryState a M.unit) =
      (M.sMatrix α a / M.sMatrix M.unit α) • primaryState a M.unit :=
  chiralSymOpLiteral_apply_primaryState M α a M.unit

/-- Action of `antiChiralSymOpLiteral M α` on any primary state `|a⟩ ⊗ |b⟩`. -/
@[simp] theorem antiChiralSymOpLiteral_apply_primaryState (α a b : I) :
    antiChiralSymOpLiteral M α (primaryState a b) =
      (star (M.sMatrix α b) / star (M.sMatrix M.unit α)) • primaryState a b := by
  rw [antiChiralSymOpLiteral_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, primaryState_def,
    TensorProduct.map_tmul, LinearMap.id_apply, chiralIdemp_single]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; simp [hcb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Action of `verlindeOp M α` on any primary state `|a⟩ ⊗ |b⟩`. -/
@[simp] theorem verlindeOp_apply_primaryState (α a b : I) :
    verlindeOp M α (primaryState a b) =
      if a = b then (M.sMatrix α a / M.sMatrix M.unit α) • primaryState a b else 0 := by
  rw [verlindeOp_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, primaryState_def,
    TensorProduct.map_tmul, chiralIdemp_single]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hca : c = a
    · subst hca; simp [hab]
    · simp [hca]

/-- For any non-vacuum sector `a ≠ M.unit`, `verlindeOp M α (primaryState a M.unit) = 0`. -/
theorem verlindeOp_apply_primaryState_unit (α a : I) (ha : a ≠ M.unit) :
    verlindeOp M α (primaryState a M.unit) = 0 := by
  simp [verlindeOp_apply_primaryState, ha]

/-- Action of `verlindeChiralSymOp M α` on any primary state `|a⟩ ⊗ |b⟩`. -/
@[simp] theorem verlindeChiralSymOp_apply_primaryState (α a b : I) :
    verlindeChiralSymOp M α (primaryState a b) =
      (M.sMatrix α a / M.sMatrix M.unit a) • primaryState a b := by
  rw [verlindeChiralSymOp_def]; exact diagChiralMap_apply_primaryState _ a b

/-- On any sector `a` with `M.qdim α = M.qdim a`, `chiralSymOpLiteral` and
`verlindeChiralSymOp` agree on `primaryState a b`. -/
theorem chiralSymOpLiteral_eq_verlindeChiralSymOp_on_sector (α a b : I)
    (hq : M.qdim α = M.qdim a) :
    chiralSymOpLiteral M α (primaryState a b) = verlindeChiralSymOp M α (primaryState a b) := by
  simp [M.sMatrix_unit_left, hq]

/-- Whenever `∀ a, M.qdim α = M.qdim a` (for example in any pointed fusion ring),
`chiralSymOpLiteral M α = verlindeChiralSymOp M α`. -/
theorem chiralSymOpLiteral_eq_verlindeChiralSymOp_of_qdim_eq (α : I)
    (hq : ∀ a : I, M.qdim α = M.qdim a) :
    chiralSymOpLiteral M α = verlindeChiralSymOp M α := by
  rw [chiralSymOpLiteral_def, verlindeChiralSymOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.sMatrix_unit_left, M.sMatrix_unit_left, hq a]

/-- If `α` and every sector `a` are simple currents, then `chiralSymOpLiteral` equals
`verlindeChiralSymOp`. -/
theorem chiralSymOpLiteral_eq_verlindeChiralSymOp_of_simpleCurrents (α : I)
    (hα : M.IsSimpleCurrent α) (hall : ∀ a : I, M.IsSimpleCurrent a) :
    chiralSymOpLiteral M α = verlindeChiralSymOp M α :=
  chiralSymOpLiteral_eq_verlindeChiralSymOp_of_qdim_eq M α fun a ↦ hα.1.trans (hall a).1.symm

end ModularOps

end BipartiteOperators

/-! ### Modular $S$-Trace Identity and Chiral Operator Normalization -/

section ModularSTrace

/-- Diagonal-theory character bilinear weight sum `∑ a, w a * χ a * star (χ a)`. -/
@[expose] def diagSectorTrace {I : Type*} [Fintype I] (w : I → ℂ) (χ : I → ℂ) : ℂ :=
  ∑ a : I, w a * χ a * star (χ a)

/-- Definitional unfolding of `diagSectorTrace`. -/
lemma diagSectorTrace_def {I : Type*} [Fintype I] (w : I → ℂ) (χ : I → ℂ) :
    diagSectorTrace w χ = ∑ a : I, w a * χ a * star (χ a) := rfl

/-- Partition-function trace of an endomorphism `T` on `BipartitePrimarySpace I` evaluated
against diagonal sector characters `χ`. -/
@[expose] noncomputable def diagOpTrace {I : Type*} [Fintype I] [DecidableEq I]
    (T : BipartitePrimarySpace I →ₗ[ℂ] BipartitePrimarySpace I) (χ : I → ℂ) : ℂ :=
  ∑ a : I, bipartiteEval a a (T (primaryState a a)) * χ a * star (χ a)

/-- Definitional unfolding of `diagOpTrace`. -/
lemma diagOpTrace_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : BipartitePrimarySpace I →ₗ[ℂ] BipartitePrimarySpace I) (χ : I → ℂ) :
    diagOpTrace T χ = ∑ a : I, bipartiteEval a a (T (primaryState a a)) * χ a * star (χ a) := rfl

/-- `diagOpTrace` of `chiralSymOpLiteral M α` equals `diagSectorTrace` with weight
`S_{α, a} / S_{I, α}`. -/
theorem diagOpTrace_chiralSymOpLiteral {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) (χ : I → ℂ) :
    diagOpTrace (chiralSymOpLiteral M α) χ =
      diagSectorTrace (fun a ↦ M.sMatrix α a / M.sMatrix M.unit α) χ := by
  simp [diagOpTrace_def, diagSectorTrace_def]

/-- `diagOpTrace` of `verlindeChiralSymOp M α` equals `diagSectorTrace` with weight
`S_{α, a} / S_{I, a}`. -/
theorem diagOpTrace_verlindeChiralSymOp {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) (χ : I → ℂ) :
    diagOpTrace (verlindeChiralSymOp M α) χ =
      diagSectorTrace (fun a ↦ M.sMatrix α a / M.sMatrix M.unit a) χ := by
  simp [diagOpTrace_def, diagSectorTrace_def]

/-- Modular $S$-transformed fusion trace `M.globalDim⁻¹ * ∑ β γ, N^γ_{α,β} (Sχ)_γ (Sχ)*_β`
for the unnormalized $S$-matrix `M.sMatrix`. -/
@[expose] noncomputable def verlindeModularTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) (χ : I → ℂ) : ℂ :=
  (M.globalDim : ℂ)⁻¹ *
    ∑ β : I, ∑ γ : I, (M.fusion α β γ : ℂ) *
      (∑ a : I, M.sMatrix γ a * χ a) * star (∑ b : I, M.sMatrix β b * χ b)

/-- Definitional unfolding of `verlindeModularTrace`. -/
lemma verlindeModularTrace_def {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) (χ : I → ℂ) :
    verlindeModularTrace M α χ =
      (M.globalDim : ℂ)⁻¹ *
        ∑ β : I, ∑ γ : I, (M.fusion α β γ : ℂ) *
          (∑ a : I, M.sMatrix γ a * χ a) * star (∑ b : I, M.sMatrix β b * χ b) := rfl

/-- For every modular fusion ring `M`, index `α`, and character vector `χ`, the
Verlinde-normalized diagonal sector trace equals `verlindeModularTrace M α χ`. -/
theorem verlindeChiralSymOp_modularTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) (χ : I → ℂ) :
    diagSectorTrace (fun a ↦ M.sMatrix α a / M.sMatrix M.unit a) χ =
      verlindeModularTrace M α χ := by
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hchar (β a : I) :
      ∑ γ : I, (M.fusion α β γ : ℂ) * M.sMatrix γ a =
        (M.sMatrix α a / M.sMatrix M.unit a) * M.sMatrix β a := by
    have hq : (M.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero a)
    have hv := M.verlinde_character_law α β a
    rw [M.sMatrix_unit_left, div_mul_eq_mul_div, eq_div_iff hq]
    linear_combination -hv
  have hexp :
      ∑ β : I, ∑ γ : I, (M.fusion α β γ : ℂ) *
          (∑ a : I, M.sMatrix γ a * χ a) * star (∑ b : I, M.sMatrix β b * χ b) =
        ∑ a : I, ∑ b : I, χ a * star (χ b) *
          ∑ β : I, (∑ γ : I, (M.fusion α β γ : ℂ) * M.sMatrix γ a) * star (M.sMatrix β b) := by
    calc ∑ β : I, ∑ γ : I, (M.fusion α β γ : ℂ) *
            (∑ a : I, M.sMatrix γ a * χ a) * star (∑ b : I, M.sMatrix β b * χ b)
        = ∑ β : I, ∑ γ : I, ∑ a : I, ∑ b : I,
            χ a * star (χ b) * ((M.fusion α β γ : ℂ) * M.sMatrix γ a * star (M.sMatrix β b)) := by
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [star_mul']; ring
      _ = ∑ β : I, ∑ a : I, ∑ b : I, ∑ γ : I,
            χ a * star (χ b) * ((M.fusion α β γ : ℂ) * M.sMatrix γ a * star (M.sMatrix β b)) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : I, ∑ b : I, ∑ β : I, ∑ γ : I,
            χ a * star (χ b) * ((M.fusion α β γ : ℂ) * M.sMatrix γ a * star (M.sMatrix β b)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : I, ∑ b : I, χ a * star (χ b) *
            ∑ β : I, (∑ γ : I, (M.fusion α β γ : ℂ) * M.sMatrix γ a) * star (M.sMatrix β b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hinner (a b : I) :
      ∑ β : I, (∑ γ : I, (M.fusion α β γ : ℂ) * M.sMatrix γ a) * star (M.sMatrix β b) =
        (M.sMatrix α a / M.sMatrix M.unit a) * (if b = a then (M.globalDim : ℂ) else 0) := by
    calc ∑ β : I, (∑ γ : I, (M.fusion α β γ : ℂ) * M.sMatrix γ a) * star (M.sMatrix β b)
        = (M.sMatrix α a / M.sMatrix M.unit a) *
            ∑ β : I, star (M.sMatrix β b) * M.sMatrix β a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hchar β a]; ring
      _ = (M.sMatrix α a / M.sMatrix M.unit a) *
            (if b = a then (M.globalDim : ℂ) else 0) := by
          rw [M.sMatrix_col_orthog b a]
  rw [verlindeModularTrace_def, hexp]
  simp_rw [hinner]
  rw [Finset.mul_sum, diagSectorTrace_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]; field_simp [hD]
  · intro b _ hba; simp [hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Operator-trace modular $S$-duality identity for `verlindeChiralSymOp M α`. -/
theorem diagOpTrace_verlindeChiralSymOp_modularTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) (χ : I → ℂ) :
    diagOpTrace (verlindeChiralSymOp M α) χ = verlindeModularTrace M α χ := by
  rw [diagOpTrace_verlindeChiralSymOp, verlindeChiralSymOp_modularTrace]

private lemma fibonacci_unit : ModularFusionRing.fibonacci.unit = false := rfl

private lemma fibonacci_sMatrix (a b : Bool) :
    ModularFusionRing.fibonacci.sMatrix a b = match a, b with
      | false, false => 1
      | false, true | true, false => (Real.goldenRatio : ℂ)
      | true, true => -1 := rfl

/-- Counterexample showing `chiralSymOpLiteral` fails modular $S$-trace duality on
`ModularFusionRing.fibonacci` at `α = true` (`τ`) and `χ = fun b ↦ if b then 0 else 1`, giving
`1 ≠ Real.goldenRatio`. -/
theorem chiralSymOpLiteral_modularTrace_false_fibonacci :
    let χ : Bool → ℂ := fun b ↦ if b then 0 else 1
    diagOpTrace (chiralSymOpLiteral ModularFusionRing.fibonacci true) χ = 1 ∧
      verlindeModularTrace ModularFusionRing.fibonacci true χ = (Real.goldenRatio : ℂ) ∧
      diagOpTrace (chiralSymOpLiteral ModularFusionRing.fibonacci true) χ ≠
        verlindeModularTrace ModularFusionRing.fibonacci true χ := by
  intro χ
  have hφ_ne : (Real.goldenRatio : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  have hφ_ne_one : (Real.goldenRatio : ℂ) ≠ 1 := by
    intro h1
    have hR : Real.goldenRatio = 1 := Complex.ofReal_injective h1
    have hsq := Real.goldenRatio_sq
    rw [hR] at hsq
    norm_num at hsq
  have hlhs : diagOpTrace (chiralSymOpLiteral ModularFusionRing.fibonacci true) χ = 1 := by
    rw [diagOpTrace_chiralSymOpLiteral, diagSectorTrace_def]
    simp only [Fintype.sum_bool, fibonacci_unit, fibonacci_sMatrix, χ, ↓reduceIte,
      Bool.false_eq_true, mul_one, mul_zero, star_one, star_zero, zero_add]
    exact div_self hφ_ne
  have hrhs :
      verlindeModularTrace ModularFusionRing.fibonacci true χ = (Real.goldenRatio : ℂ) := by
    rw [← verlindeChiralSymOp_modularTrace, diagSectorTrace_def]
    simp only [Fintype.sum_bool, fibonacci_unit, fibonacci_sMatrix, χ, ↓reduceIte,
      Bool.false_eq_true, div_one, mul_one, mul_zero, star_one, star_zero, zero_add]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact hφ_ne_one.symm

/-- `chiralSymOpLiteral` cannot universally satisfy the modular $S$-transformation trace identity
`verlindeModularTrace`. -/
theorem not_forall_chiralSymOpLiteral_modularTrace :
    ¬ ∀ (I : Type) [Fintype I] [DecidableEq I] (M : ModularFusionRing I) (α : I) (χ : I → ℂ),
        diagOpTrace (chiralSymOpLiteral M α) χ = verlindeModularTrace M α χ := by
  intro hall
  exact chiralSymOpLiteral_modularTrace_false_fibonacci.2.2
    (hall Bool ModularFusionRing.fibonacci true fun b ↦ if b then 0 else 1)

end ModularSTrace

/-! ### AGQDs, Simple Currents, and Noninvertible Matching -/

section AGQDTheory

/-- Algebraic generalized quantum dimension (AGQD) `q_{α, (a)} = S_{α, a} / S_{I, α}`. -/
@[expose] noncomputable def fusionAGQD {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α a : I) : ℂ :=
  M.sMatrix α a / M.sMatrix M.unit α

/-- Definitional unfolding of `fusionAGQD`. -/
lemma fusionAGQD_def {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α a : I) :
    fusionAGQD M α a = M.sMatrix α a / M.sMatrix M.unit α := rfl

/-- Evaluating `fusionAGQD M α` on the vacuum defect `M.unit` gives `1`. -/
@[simp] theorem fusionAGQD_unit_right {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) : fusionAGQD M α M.unit = 1 := by
  rw [fusionAGQD_def, M.sMatrix_unit_right, M.sMatrix_unit_left,
    div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero α))]

/-- Evaluating `fusionAGQD M M.unit` on defect `a` gives `M.qdim a`. -/
@[simp] theorem fusionAGQD_unit_left {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (a : I) : fusionAGQD M M.unit a = (M.qdim a : ℂ) := by
  rw [fusionAGQD_def, M.sMatrix_unit_left, M.sMatrix_unit_left, M.qdim_unit,
    Complex.ofReal_one, div_one]

/-- When `M.qdim α = 1`, `fusionAGQD M α a` simplifies to `M.sMatrix α a`. -/
theorem fusionAGQD_of_qdim_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) {α : I} (hα : M.qdim α = 1) (a : I) :
    fusionAGQD M α a = M.sMatrix α a := by
  rw [fusionAGQD_def, M.sMatrix_unit_left, hα, Complex.ofReal_one, div_one]

/-- Action of `chiralSymOpLiteral M α` on `primaryState a M.unit` in terms of `fusionAGQD`. -/
theorem chiralSymOpLiteral_apply_primaryState_unit_eq_fusionAGQD {I : Type*} [Fintype I]
    [DecidableEq I] (M : ModularFusionRing I) (α a : I) :
    chiralSymOpLiteral M α (primaryState a M.unit) =
      fusionAGQD M α a • primaryState a M.unit := by
  rw [chiralSymOpLiteral_apply_primaryState_unit, fusionAGQD_def]

/-- Dualizing the symmetry label conjugates the AGQD: `q_{α*, (a)} = \overline{q_{α, (a)}}`. -/
theorem fusionAGQD_dual_left {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α a : I) :
    fusionAGQD M (M.dual α) a = star (fusionAGQD M α a) := by
  rw [fusionAGQD_def, fusionAGQD_def, M.sMatrix_dual_left, M.sMatrix_unit_left,
    M.qdim_dual, M.sMatrix_unit_left, star_div₀]
  simp

/-- Dualizing the defect label conjugates the AGQD: `q_{α, (a*)} = \overline{q_{α, (a)}}`. -/
theorem fusionAGQD_dual_right {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α a : I) :
    fusionAGQD M α (M.dual a) = star (fusionAGQD M α a) := by
  rw [fusionAGQD_def, fusionAGQD_def, M.sMatrix_symm α (M.dual a), M.sMatrix_dual_left,
    M.sMatrix_symm a α, M.sMatrix_unit_left, star_div₀]
  simp

/-- Braiding reversal conjugates every AGQD. -/
@[simp] theorem fusionAGQD_rev {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α a : I) :
    fusionAGQD M.rev α a = star (fusionAGQD M α a) := by
  simp [fusionAGQD_def]

/-- Multiset of AGQDs `ℚ_α = {q_{α, (a)}}_{a ∈ I}`. -/
@[expose] noncomputable def fusionAGQDMultiset {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) : Multiset ℂ :=
  (Finset.univ : Finset I).val.map (fusionAGQD M α)

/-- Definitional unfolding of `fusionAGQDMultiset`. -/
lemma fusionAGQDMultiset_def {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) :
    fusionAGQDMultiset M α = (Finset.univ : Finset I).val.map (fusionAGQD M α) := rfl

/-- Cardinality of `fusionAGQDMultiset M α` equals `Fintype.card I`. -/
@[simp] theorem card_fusionAGQDMultiset {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) :
    (fusionAGQDMultiset M α).card = Fintype.card I := by
  simp [fusionAGQDMultiset_def]

/-- Braiding reversal acts on `fusionAGQDMultiset` by elementwise complex conjugation. -/
theorem fusionAGQDMultiset_rev {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (α : I) :
    fusionAGQDMultiset M.rev α = (fusionAGQDMultiset M α).map star := by
  simp [fusionAGQDMultiset_def, Multiset.map_map]

/-- Pointwise symmetry-defect AGQD matching along a bijection `ρ : I₁ ≃ I₂` implies multiset
anomaly matching `ℚ_{α₁} = ℚ_{α₂}`. -/
theorem fusionAGQDMultiset_eq_of_equiv {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂]
    (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)
    (α₁ : I₁) (α₂ : I₂) (ρ : I₁ ≃ I₂)
    (hmatch : ∀ a : I₁, fusionAGQD M₁ α₁ a = fusionAGQD M₂ α₂ (ρ a)) :
    fusionAGQDMultiset M₁ α₁ = fusionAGQDMultiset M₂ α₂ := by
  rw [fusionAGQDMultiset_def, fusionAGQDMultiset_def, ← Finset.map_univ_equiv ρ]
  simp only [Finset.map_val, Multiset.map_map, Function.comp_def]
  exact congrArg (fun f ↦ (Finset.univ : Finset I₁).val.map f) (funext hmatch)

/-- Antichiral symmetry-defect AGQD matching along a bijection `ρ : I₁ ≃ I₂` implies
antichiral multiset anomaly matching `ℚ_{α₁} = \overline{ℚ_{α₂}}`. -/
theorem fusionAGQDMultiset_eq_rev_of_equiv {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂]
    (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)
    (α₁ : I₁) (α₂ : I₂) (ρ : I₁ ≃ I₂)
    (hmatch : ∀ a : I₁, fusionAGQD M₁ α₁ a = star (fusionAGQD M₂ α₂ (ρ a))) :
    fusionAGQDMultiset M₁ α₁ = (fusionAGQDMultiset M₂ α₂).map star := by
  rw [← fusionAGQDMultiset_rev]
  exact fusionAGQDMultiset_eq_of_equiv M₁ M₂.rev α₁ α₂ ρ fun a ↦ by
    simpa [fusionAGQD_rev] using hmatch a

section SimpleCurrents

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unique fusion product `b ⋆ x` determined by a simple current `b`. -/
@[expose] noncomputable def simpleCurrentMul {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) (x : I) : I :=
  (hb.2 x).choose

/-- Fusion coefficients with a simple current `b` form a Kronecker delta at
`simpleCurrentMul hb x`. -/
theorem fusion_simpleCurrent_eq {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) (x z : I) :
    M.fusion b x z = if z = simpleCurrentMul hb x then 1 else 0 :=
  (hb.2 x).choose_spec.1 z

/-- Any nonzero fusion channel of `b ⊗ x` identifies `simpleCurrentMul hb x`. -/
theorem simpleCurrentMul_eq_of_fusion_ne_zero {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) {x y : I} (h : M.fusion b x y ≠ 0) :
    simpleCurrentMul hb x = y := by
  rw [fusion_simpleCurrent_eq hb x y] at h
  by_contra hne
  simp [Ne.symm hne] at h

/-- Multiplying the tensor unit by a simple current `b` yields `b`. -/
@[simp] theorem simpleCurrentMul_unit {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) : simpleCurrentMul hb M.unit = b :=
  simpleCurrentMul_eq_of_fusion_ne_zero hb (by rw [M.fusion_comm, M.fusion_unit_left]; simp)

/-- Multiplying `M.dual b` by a simple current `b` yields `M.unit`. -/
@[simp] theorem simpleCurrentMul_dual {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) : simpleCurrentMul hb (M.dual b) = M.unit :=
  simpleCurrentMul_eq_of_fusion_ne_zero hb (by rw [M.fusion_dual]; simp)

/-- Fusion with a simple current preserves quantum dimensions. -/
@[simp] theorem qdim_simpleCurrentMul {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) (x : I) : M.qdim (simpleCurrentMul hb x) = M.qdim x := by
  have hmul := M.qdim_mul b x
  rw [hb.1, one_mul, Finset.sum_eq_single (simpleCurrentMul hb x)] at hmul
  · rw [fusion_simpleCurrent_eq hb x, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Nat.cast_one, one_mul] at hmul
    exact hmul.symm
  · intro m _ hm
    rw [fusion_simpleCurrent_eq hb x m, ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      Nat.cast_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Ribbon-balancing formula for the $S$-matrix entry of a simple current `b` with any `x`:
`S_{b, x} = θ_b⁻¹ * θ_x⁻¹ * θ_{b ⋆ x} * d_x`. -/
theorem sMatrix_simpleCurrent_eq {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) (x : I) :
    M.sMatrix b x =
      (M.twist b)⁻¹ * (M.twist x)⁻¹ * M.twist (simpleCurrentMul hb x) * (M.qdim x : ℂ) := by
  rw [M.balancing b x, Finset.sum_eq_single (simpleCurrentMul hb x)]
  · rw [fusion_simpleCurrent_eq hb x, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Nat.cast_one, one_mul, qdim_simpleCurrentMul hb x]
    ring
  · intro k _ hk
    rw [fusion_simpleCurrent_eq hb x k, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      Nat.cast_zero, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugated simple-current AGQD formula in a modular fusion ring. -/
theorem star_fusionAGQD_simpleCurrent_eq {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) (x : I) :
    star (fusionAGQD M b x) =
      M.twist b * M.twist x * (M.twist (simpleCurrentMul hb x))⁻¹ * (M.qdim x : ℂ) := by
  rw [fusionAGQD_of_qdim_eq_one M hb.1 x, sMatrix_simpleCurrent_eq hb x]
  simp only [star_mul, star_inv₀, M.star_twist, inv_inv]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- For a simple current `b` and any simple object `x` with `M.qdim x = 1`,
`star (q_{b, (x)}) = θ_b * θ_x * θ_{b ⋆ x}⁻¹`, matching `suNAGQD_eq_twist_ratio`. -/
theorem star_fusionAGQD_simpleCurrent_eq_twist_ratio {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) {x : I} (hx : M.qdim x = 1) :
    star (fusionAGQD M b x) =
      M.twist b * M.twist x * (M.twist (simpleCurrentMul hb x))⁻¹ := by
  rw [star_fusionAGQD_simpleCurrent_eq hb x, hx, Complex.ofReal_one, mul_one]

/-- Conjugated self-dual AGQD of a simple current equals `θ_b²`:
`star (q_{b, (b*)}) = θ_b²`. -/
theorem star_fusionAGQD_simpleCurrent_dual {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) :
    star (fusionAGQD M b (M.dual b)) = M.twist b ^ 2 := by
  rw [star_fusionAGQD_simpleCurrent_eq_twist_ratio hb (by rw [M.qdim_dual, hb.1]),
    simpleCurrentMul_dual, M.twist_dual, M.twist_unit, inv_one, mul_one, sq]

/-- Self-dual AGQD of a simple current equals `(θ_b²)⁻¹`. -/
theorem fusionAGQD_simpleCurrent_dual {M : ModularFusionRing I} {b : I}
    (hb : M.IsSimpleCurrent b) :
    fusionAGQD M b (M.dual b) = (M.twist b ^ 2)⁻¹ := by
  have h := congrArg star (star_fusionAGQD_simpleCurrent_dual hb)
  rw [star_star, star_pow, M.star_twist, inv_pow] at h
  exact h

end SimpleCurrents

section PairingFromAGQD

variable {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂} {b₁ : I₁} {b₂ : I₂}

/-- Chiral-chiral AGQD matching on simple-current self-dual pairs forces `θ_{b₁}² = θ_{b₂}²`. -/
theorem twist_sq_eq_of_fusionAGQD_eq (hb₁ : M₁.IsSimpleCurrent b₁)
    (hb₂ : M₂.IsSimpleCurrent b₂)
    (hq : fusionAGQD M₁ b₁ (M₁.dual b₁) = fusionAGQD M₂ b₂ (M₂.dual b₂)) :
    M₁.twist b₁ ^ 2 = M₂.twist b₂ ^ 2 := by
  rw [← star_fusionAGQD_simpleCurrent_dual hb₁, ← star_fusionAGQD_simpleCurrent_dual hb₂, hq]

/-- Chiral-chiral AGQD matching forces the (half-)integer spin pairing relation `θ₁ = ±θ₂`. -/
theorem twist_eq_or_neg_of_fusionAGQD_eq (hb₁ : M₁.IsSimpleCurrent b₁)
    (hb₂ : M₂.IsSimpleCurrent b₂)
    (hq : fusionAGQD M₁ b₁ (M₁.dual b₁) = fusionAGQD M₂ b₂ (M₂.dual b₂)) :
    M₁.twist b₁ = M₂.twist b₂ ∨ M₁.twist b₁ = -M₂.twist b₂ :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (twist_sq_eq_of_fusionAGQD_eq hb₁ hb₂ hq)

/-- Chiral-antichiral AGQD matching forces `θ_{b₁}² = (θ_{b₂}²)⁻¹`. -/
theorem twist_sq_eq_inv_of_fusionAGQD_eq_star (hb₁ : M₁.IsSimpleCurrent b₁)
    (hb₂ : M₂.IsSimpleCurrent b₂)
    (hq : fusionAGQD M₁ b₁ (M₁.dual b₁) = star (fusionAGQD M₂ b₂ (M₂.dual b₂))) :
    M₁.twist b₁ ^ 2 = (M₂.twist b₂ ^ 2)⁻¹ := by
  have h1 := congrArg star hq
  rw [star_fusionAGQD_simpleCurrent_dual hb₁, star_star,
    fusionAGQD_simpleCurrent_dual hb₂] at h1
  exact h1

/-- Chiral-antichiral AGQD matching forces the (half-)integer spin pairing relation
`θ₁ * θ₂ = ±1`. -/
theorem twist_mul_eq_one_or_neg_one_of_fusionAGQD_eq_star (hb₁ : M₁.IsSimpleCurrent b₁)
    (hb₂ : M₂.IsSimpleCurrent b₂)
    (hq : fusionAGQD M₁ b₁ (M₁.dual b₁) = star (fusionAGQD M₂ b₂ (M₂.dual b₂))) :
    M₁.twist b₁ * M₂.twist b₂ = 1 ∨ M₁.twist b₁ * M₂.twist b₂ = -1 := by
  have hsq : (M₁.twist b₁ * M₂.twist b₂) ^ 2 = 1 := by
    have hinv := twist_sq_eq_inv_of_fusionAGQD_eq_star hb₁ hb₂ hq
    have ht2 : M₂.twist b₂ ^ 2 ≠ 0 := pow_ne_zero 2 (M₂.twist_ne_zero b₂)
    rw [mul_pow, hinv, inv_mul_cancel₀ ht2]
  exact sq_eq_one_iff.mp hsq

end PairingFromAGQD

end AGQDTheory

/-! ### Concrete Bridges to `sl2ModularFusionRing` ($SU(2)_K$) and `chiralZ3` ($SU(3)_1$) -/

section ConcreteBridges

private lemma sl2Fusion_apply (k : ℕ) (a b c : sl2Alcove k) :
    sl2Fusion k a b c =
      if a.1 + b.1 + c.1 ≤ 2 * k ∧ Even (a.1 + b.1 + c.1) ∧
          a.1 ≤ b.1 + c.1 ∧ b.1 ≤ a.1 + c.1 ∧ c.1 ≤ a.1 + b.1 then 1 else 0 := rfl

/-- Fusion with the highest weight `K : sl2Alcove K` in `sl2ModularFusionRing K` acts by alcove
reflection `x ↦ x.rev` (`j ↦ K - j`). -/
theorem sl2_top_fusion (K : ℕ) (x z : sl2Alcove K) :
    (sl2ModularFusionRing K).fusion ⟨K, Nat.lt_succ_self K⟩ x z =
      if z = x.rev then 1 else 0 := by
  rw [sl2ModularFusionRing_fusion, sl2Fusion_apply]
  congr 1
  apply propext
  have hx : x.1 ≤ K := Nat.lt_succ_iff.mp x.2
  have hz : z.1 ≤ K := Nat.lt_succ_iff.mp z.2
  have hrev : x.rev.1 = K - x.1 := by simp [Fin.val_rev]
  constructor
  · rintro ⟨h1, _, h3, _, _⟩
    exact Fin.ext (by dsimp only at h1 h3; omega)
  · rintro rfl
    refine ⟨by dsimp only; omega, ⟨K, by dsimp only; omega⟩,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-- The highest weight `K : sl2Alcove K` has quantum dimension `1` in `sl2ModularFusionRing K`. -/
theorem sl2_top_qdim (K : ℕ) :
    (sl2ModularFusionRing K).qdim ⟨K, Nat.lt_succ_self K⟩ = 1 := by
  rw [sl2ModularFusionRing_qdim, sl2QDim_def, sl2SMatrix_symm]
  have htop : (⟨K, Nat.lt_succ_self K⟩ : sl2Alcove K) = (0 : sl2Alcove K).rev :=
    Fin.ext (by simp)
  rw [htop, sl2SMatrix_reflect]
  simp [sl2QDim_zero]

/-- The highest weight `K : sl2Alcove K` is a $\mathbb{Z}_2$ simple current in
`sl2ModularFusionRing K` for every level `K`. -/
theorem sl2_top_isSimpleCurrent (K : ℕ) :
    (sl2ModularFusionRing K).IsSimpleCurrent ⟨K, Nat.lt_succ_self K⟩ := by
  refine ⟨sl2_top_qdim K, fun x ↦ ⟨x.rev, fun z ↦ sl2_top_fusion K x z, fun y' hy' ↦ ?_⟩⟩
  have h := hy' y'
  rw [sl2_top_fusion K x y'] at h
  simp only [↓reduceIte] at h
  by_contra hne
  simp [hne] at h

/-- On `sl2ModularFusionRing K`, `simpleCurrentMul` for the simple current `⟨K, _⟩` is `x.rev`. -/
@[simp] theorem simpleCurrentMul_sl2_top (K : ℕ) (x : sl2Alcove K) :
    simpleCurrentMul (sl2_top_isSimpleCurrent K) x = x.rev :=
  simpleCurrentMul_eq_of_fusion_ne_zero (sl2_top_isSimpleCurrent K)
    (by rw [sl2_top_fusion]; simp)

/-- The ribbon twist of the simple current `⟨K, _⟩` in `sl2ModularFusionRing K` equals
`suNTwist 2 K 1`. -/
theorem sl2_top_twist_eq_suNTwist (K : ℕ) :
    (sl2ModularFusionRing K).twist ⟨K, Nat.lt_succ_self K⟩ = suNTwist 2 K 1 := by
  rw [sl2ModularFusionRing_twist, sl2Twist_def, suNTwist_def, suNConformalDim_def]
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have hK2 : ((K : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : K + 2 ≠ 0)
  rw [h1]
  congr 1
  dsimp only
  push_cast
  field_simp [hK2]
  ring

/-- The AGQD of `⟨K, _⟩` on any `x : sl2Alcove K` equals `(-1)^x * d_x`. -/
theorem sl2_top_fusionAGQD (K : ℕ) (x : sl2Alcove K) :
    fusionAGQD (sl2ModularFusionRing K) ⟨K, Nat.lt_succ_self K⟩ x =
      (-1 : ℂ) ^ x.1 * (sl2QDim K x : ℂ) := by
  rw [fusionAGQD_of_qdim_eq_one (sl2ModularFusionRing K) (sl2_top_qdim K) x,
    sl2ModularFusionRing_sMatrix]
  have htop : (⟨K, Nat.lt_succ_self K⟩ : sl2Alcove K) = (0 : sl2Alcove K).rev :=
    Fin.ext (by simp)
  rw [htop, sl2SMatrix_reflect, sl2SMatrix_zero_left]
  push_cast
  rfl

/-- On `sl2ModularFusionRing K`, the conjugated self-dual AGQD of `⟨K, _⟩` matches
`suNAGQD 2 K 1 1`. -/
theorem star_sl2_top_fusionAGQD_self_eq_suNAGQD (K : ℕ) :
    star (fusionAGQD (sl2ModularFusionRing K) ⟨K, Nat.lt_succ_self K⟩
      ⟨K, Nat.lt_succ_self K⟩) = suNAGQD 2 K 1 1 := by
  have hdual : (sl2ModularFusionRing K).dual ⟨K, Nat.lt_succ_self K⟩ =
      ⟨K, Nat.lt_succ_self K⟩ := rfl
  have hs := star_fusionAGQD_simpleCurrent_dual (sl2_top_isSimpleCurrent K)
  rw [hdual, sl2_top_twist_eq_suNTwist K] at hs
  rw [hs, suNAGQD_eq_twist_ratio]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, suNTwist_zero, inv_one, mul_one, sq]

/-- Fixed-point witness in the Ising modular fusion ring (`sl2ModularFusionRing 2`): the
spin-$1/2$ primary `⟨1, _⟩` is fixed by the $\mathbb{Z}_2$ simple current `ψ = ⟨2, _⟩` and has
non-unit quantum dimension. -/
theorem sl2_two_fixed_point :
    simpleCurrentMul (sl2_top_isSimpleCurrent 2) ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
      (sl2ModularFusionRing 2).qdim ⟨1, by omega⟩ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · simp
  · intro h1
    rw [sl2ModularFusionRing_qdim, sl2QDim_eq_div_sin] at h1
    dsimp only at h1
    rw [Nat.cast_one, Nat.cast_ofNat,
      show Real.pi * ((1 : ℝ) + 1) / ((2 : ℝ) + 2) = Real.pi / 2 by ring,
      show Real.pi / ((2 : ℝ) + 2) = Real.pi / 4 by ring,
      Real.sin_pi_div_two, Real.sin_pi_div_four] at h1
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval : (1 : ℝ) / (Real.sqrt 2 / 2) = Real.sqrt 2 := by
      field_simp
      linarith [hsq]
    rw [hval] at h1
    have h1sq := congrArg (· ^ 2) h1
    rw [hsq] at h1sq
    norm_num at h1sq

/-- Ising fusion rules on `sl2ModularFusionRing 2` (`I = 0`, `σ = 1`, `ψ = 2`):
`ψ × ψ = I`, `ψ × σ = σ`, and `σ × σ = I + ψ`. -/
theorem sl2_two_ising_fusion :
    let I : sl2Alcove 2 := ⟨0, by omega⟩
    let σ : sl2Alcove 2 := ⟨1, by omega⟩
    let ψ : sl2Alcove 2 := ⟨2, by omega⟩
    (∀ z, (sl2ModularFusionRing 2).fusion ψ ψ z = if z = I then 1 else 0) ∧
    (∀ z, (sl2ModularFusionRing 2).fusion ψ σ z = if z = σ then 1 else 0) ∧
    ((sl2ModularFusionRing 2).fusion σ σ I = 1 ∧
      (sl2ModularFusionRing 2).fusion σ σ σ = 0 ∧
      (sl2ModularFusionRing 2).fusion σ σ ψ = 1) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, ?_, ?_, ?_⟩
  · have hrev : (⟨2, by omega⟩ : sl2Alcove 2).rev = ⟨0, by omega⟩ := Fin.ext (by decide)
    rw [sl2_top_fusion, hrev]
  · have hrev : (⟨1, by omega⟩ : sl2Alcove 2).rev = ⟨1, by omega⟩ := Fin.ext (by decide)
    rw [sl2_top_fusion, hrev]
  · rw [sl2ModularFusionRing_fusion, sl2Fusion_apply]; decide
  · rw [sl2ModularFusionRing_fusion, sl2Fusion_apply]; decide
  · rw [sl2ModularFusionRing_fusion, sl2Fusion_apply]; decide

/-- Every element of `ModularFusionRing.chiralZ3` ($SU(3)_1$) is a simple current. -/
theorem chiralZ3_isSimpleCurrent (a : ZMod 3) : ModularFusionRing.chiralZ3.IsSimpleCurrent a := by
  refine ⟨rfl, fun x ↦ ⟨a + x, fun z ↦ ?_, fun y' hy' ↦ ?_⟩⟩
  · change (if a + x = z then 1 else 0) = if z = a + x then 1 else 0
    simp [eq_comm]
  · have h := hy' y'
    change (if a + x = y' then 1 else 0) = if y' = y' then 1 else 0 at h
    simp only [↓reduceIte] at h
    by_contra hne
    simp [Ne.symm hne] at h

/-- On `ModularFusionRing.chiralZ3`, `simpleCurrentMul` is addition in `ZMod 3`. -/
@[simp] theorem simpleCurrentMul_chiralZ3 (a b : ZMod 3) :
    simpleCurrentMul (chiralZ3_isSimpleCurrent a) b = a + b :=
  simpleCurrentMul_eq_of_fusion_ne_zero (chiralZ3_isSimpleCurrent a)
    (by change (if a + b = a + b then 1 else 0) ≠ 0; simp)

private lemma chiralZ3_twist (a : ZMod 3) :
    ModularFusionRing.chiralZ3.twist a =
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ (a * a).val := rfl

/-- Ribbon twists in `ModularFusionRing.chiralZ3` agree with `suNTwist 3 1`. -/
theorem chiralZ3_twist_eq_suNTwist (a : ZMod 3) :
    ModularFusionRing.chiralZ3.twist a = suNTwist 3 1 a := by
  have hz : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases hz with rfl | rfl | rfl
  · simp [chiralZ3_twist]
  · have hval : ((1 : ZMod 3) * 1).val = 1 := by decide
    have hval1 : (1 : ZMod 3).val = 1 := by decide
    have hdim : suNConformalDim 3 1 (1 : ZMod 3) = 1 / 3 := by
      rw [suNConformalDim_def, hval1]; norm_num
    rw [chiralZ3_twist, hval, pow_one, suNTwist_def, hdim]
    congr 1; push_cast; ring
  · have hval : ((2 : ZMod 3) * 2).val = 1 := by decide
    have hval2 : (2 : ZMod 3).val = 2 := by decide
    have hdim : suNConformalDim 3 1 (2 : ZMod 3) = 1 / 3 := by
      rw [suNConformalDim_def, hval2]; norm_num
    rw [chiralZ3_twist, hval, pow_one, suNTwist_def, hdim]
    congr 1; push_cast; ring

/-- Conjugated $S$-matrix entries of `ModularFusionRing.chiralZ3` match `suNAGQD 3 1`. -/
theorem star_chiralZ3_sMatrix_eq_suNAGQD (a b : ZMod 3) :
    star (ModularFusionRing.chiralZ3.sMatrix a b) = suNAGQD 3 1 a b := by
  have h1 : fusionAGQD ModularFusionRing.chiralZ3 a b =
      ModularFusionRing.chiralZ3.sMatrix a b :=
    fusionAGQD_of_qdim_eq_one ModularFusionRing.chiralZ3 rfl b
  rw [← h1, star_fusionAGQD_simpleCurrent_eq_twist_ratio (chiralZ3_isSimpleCurrent a) rfl,
    simpleCurrentMul_chiralZ3, chiralZ3_twist_eq_suNTwist a, chiralZ3_twist_eq_suNTwist b,
    chiralZ3_twist_eq_suNTwist (a + b), suNAGQD_eq_twist_ratio]

/-- Conjugated AGQDs of `ModularFusionRing.chiralZ3` match `suNAGQD 3 1`. -/
theorem star_chiralZ3_fusionAGQD_eq_suNAGQD (a b : ZMod 3) :
    star (fusionAGQD ModularFusionRing.chiralZ3 a b) = suNAGQD 3 1 a b := by
  rw [fusionAGQD_of_qdim_eq_one ModularFusionRing.chiralZ3 rfl b]
  exact star_chiralZ3_sMatrix_eq_suNAGQD a b

/-- The AGQD multiset of `ModularFusionRing.chiralZ3.rev` equals `suNChargeMultiset 3 1`. -/
theorem chiralZ3_rev_fusionAGQDMultiset_eq_suNChargeMultiset (r : ZMod 3) :
    fusionAGQDMultiset ModularFusionRing.chiralZ3.rev r = suNChargeMultiset 3 1 r := by
  rw [fusionAGQDMultiset_rev, fusionAGQDMultiset_def, suNChargeMultiset_def,
    Multiset.map_map, Function.comp_def]
  exact congrArg (fun f ↦ (Finset.univ : Finset (ZMod 3)).val.map f)
    (funext fun b ↦ star_chiralZ3_fusionAGQD_eq_suNAGQD r b)

end ConcreteBridges

end Papers.arxiv_2610_21478
