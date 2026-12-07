module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Papers.arxiv_2602_22530.LevelSets

/-!
# Dynamic Level Set Decompositions and Block Incomputability (Sections 4–5)

This module proves the core structural and computability results in Sections 4–5 of Michael
Stephen Fiske, *Dynamic Level Sets* (`arXiv:2602.22530v2`):

1. **Blockwise Invertible Boolean Transformations and Finite-State Boundary**:
   - Cancellation identities `invertBlockTransform_applyBlockTransform` and
     `applyBlockTransform_invertBlockTransform`.
   - General `[Primcodable S]` computability transfer assuming uniform computability of
     `(s, v) ↦ B s v` / `(s, v) ↦ (B s).symm v` (`Computable.applyBlockTransform_of_computable`,
     `Computable.invertBlockTransform_of_computable`,
     `computable_applyBlockTransform_iff_of_computable`), specialized automatically via
     `Primrec.dom_finite` whenever `[Finite S]` (`Computable.applyBlockTransform`,
     `Computable.invertBlockTransform`, `computable_applyBlockTransform_iff`).
   - Explicit infinite-state counterexample (`exists_infinite_state_computable_realization` over
     `S = ℕ`) proving why uniform inverse computability (automatic for finite `S`) is essential.
2. **Dynamic Level Set Decompositions (Section 4, ,
   )**:
   - Step-$j$ physical circuit realization (`DynamicLevelSetDecomposition.physicalLevelSet_eq`,
     `DynamicLevelSetDecomposition.physicalLevelSet_eq_step`,
     `DynamicLevelSetDecomposition.physicalLevelSets_partition`) proving invariant logical level
     sets $f^{-1}\{0\}$ and $f^{-1}\{1\}$ alongside Turing incomputability of the physical
     realization sequence (`DynamicLevelSetDecomposition.not_computable_realization`,
     `DynamicLevelSetDecomposition.realization_ne_of_computable`).
3. **Block Extraction, Bitstream Flattening, and Lemma 5.1 (Section 5)**:
   - Round-trip identities and computability equivalences for `zeroIndexedBlock`, `oneIndexedBlock`,
     `flattenBlocks`, and `oneIndexedFlattenBlocks`.
   - **Lemma 5.1** in both the exact 1-based `{k : ℕ // 1 ≤ k ∧ k ≤ m}` form
     (`not_computable_of_oneIndexedBlock_eq_Icc`) and the canonical `Fin m` and functional forms
     (`not_computable_of_oneIndexedBlock_eq`, `not_computable_oneIndexedBlockTransform`,
     `not_computable_zeroIndexedBlockTransform`), plus **$n = 0$ sharpness**
     (`exists_computable_oneIndexedBlock_eq_of_n_eq_zero`) showing $n > 0$ is necessary.

## Source correspondence

- `ms.tex`:
  Section 4 (, Definition 4.1 ,
  lines 316–367),
  Section 5 (Lemma 5.1 `[Fiske 2012]`, lines 370–397).
-/

public section

namespace Papers.arxiv_2602_22530

/-! ### Blockwise Invertible Boolean Transformations and Computability Transfer -/

section BlockTransformations

variable {S : Type*} {n : ℕ}

@[simp]
lemma invertBlockTransform_applyBlockTransform
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (ω : ℕ → (Fin n → Bool)) :
    invertBlockTransform B h (applyBlockTransform B h ω) = ω := by
  funext j
  simp only [invertBlockTransform_apply, applyBlockTransform_apply, Equiv.symm_apply_apply]

@[simp]
lemma applyBlockTransform_invertBlockTransform
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (r : ℕ → (Fin n → Bool)) :
    applyBlockTransform B h (invertBlockTransform B h r) = r := by
  funext j
  simp only [applyBlockTransform_apply, invertBlockTransform_apply, Equiv.apply_symm_apply]

variable [Primcodable S]

/-- If `(s, v) ↦ B s v` is uniformly computable over `S × (Fin n → Bool)` together with `h` and
`ω`, then `applyBlockTransform B h ω` is computable. -/
theorem Computable.applyBlockTransform_of_computable
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (hB : Computable (fun p : S × (Fin n → Bool) ↦ B p.1 p.2))
    {h : ℕ → S} {ω : ℕ → (Fin n → Bool)}
    (hh : Computable h) (hω : Computable ω) :
    Computable (applyBlockTransform B h ω) :=
  (hB.comp (Computable.pair hh hω)).of_eq fun j ↦ (applyBlockTransform_apply B h ω j).symm

/-- If `(s, v) ↦ (B s).symm v` is uniformly computable over `S × (Fin n → Bool)` together with
`h` and `r`, then `invertBlockTransform B h r` is computable. -/
theorem Computable.invertBlockTransform_of_computable
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (hBinv : Computable (fun p : S × (Fin n → Bool) ↦ (B p.1).symm p.2))
    {h : ℕ → S} {r : ℕ → (Fin n → Bool)}
    (hh : Computable h) (hr : Computable r) :
    Computable (invertBlockTransform B h r) :=
  (hBinv.comp (Computable.pair hh hr)).of_eq fun j ↦ (invertBlockTransform_apply B h r j).symm

/-- General computability equivalence for `applyBlockTransform B h ω` over `[Primcodable S]` when
both `B` and `B⁻¹` are uniformly computable. -/
theorem computable_applyBlockTransform_iff_of_computable
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (hB : Computable (fun p : S × (Fin n → Bool) ↦ B p.1 p.2))
    (hBinv : Computable (fun p : S × (Fin n → Bool) ↦ (B p.1).symm p.2))
    {h : ℕ → S} (hh : Computable h) {ω : ℕ → (Fin n → Bool)} :
    Computable (applyBlockTransform B h ω) ↔ Computable ω := by
  refine ⟨fun hcomp ↦ ?_, Computable.applyBlockTransform_of_computable B hB hh⟩
  simpa only [invertBlockTransform_applyBlockTransform] using
    Computable.invertBlockTransform_of_computable B hBinv hh hcomp

private lemma primrec_apply_of_finite [Finite S]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool))) :
    Primrec (fun p : S × (Fin n → Bool) ↦ B p.1 p.2) :=
  Primrec.dom_finite (fun p : S × (Fin n → Bool) ↦ B p.1 p.2)

private lemma primrec_symm_apply_of_finite [Finite S]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool))) :
    Primrec (fun p : S × (Fin n → Bool) ↦ (B p.1).symm p.2) :=
  Primrec.dom_finite (fun p : S × (Fin n → Bool) ↦ (B p.1).symm p.2)

/-- If `S` is finite and `h : ℕ → S` and `ω : ℕ → (Fin n → Bool)` are computable, then
`applyBlockTransform B h ω` is computable. -/
theorem Computable.applyBlockTransform [Finite S]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} {ω : ℕ → (Fin n → Bool)}
    (hh : Computable h) (hω : Computable ω) :
    Computable (applyBlockTransform B h ω) :=
  Computable.applyBlockTransform_of_computable B (primrec_apply_of_finite B).to_comp hh hω

/-- If `S` is finite and `h : ℕ → S` and `r : ℕ → (Fin n → Bool)` are computable, then
`invertBlockTransform B h r` is computable. -/
theorem Computable.invertBlockTransform [Finite S]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} {r : ℕ → (Fin n → Bool)}
    (hh : Computable h) (hr : Computable r) :
    Computable (invertBlockTransform B h r) :=
  Computable.invertBlockTransform_of_computable B (primrec_symm_apply_of_finite B).to_comp hh hr

/-- Because each `B s` is invertible and `S` is finite, `applyBlockTransform B h ω` along a
computable state trajectory `h : ℕ → S` is computable if and only if `ω` is computable. -/
theorem computable_applyBlockTransform_iff [Finite S]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} (hh : Computable h) {ω : ℕ → (Fin n → Bool)} :
    Computable (applyBlockTransform B h ω) ↔ Computable ω :=
  computable_applyBlockTransform_iff_of_computable B
    (primrec_apply_of_finite B).to_comp (primrec_symm_apply_of_finite B).to_comp hh

end BlockTransformations

/-! ### Halting Witness and Necessity of Finiteness / Uniform Inverse Computability -/

section HaltingAndBoundary

/-- Explicit boolean sequence encoding the diagonal halting problem on `Nat.Partrec.Code` at
input `0`, providing a concrete Turing-incomputable bitstream `ℕ → Bool`. -/
noncomputable def haltingBitSeq (k : ℕ) : Bool := by
  classical
  exact decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code k) 0).Dom)

/-- The diagonal halting sequence `haltingBitSeq` is Turing incomputable. -/
theorem not_computable_haltingBitSeq : ¬ Computable haltingBitSeq := by
  classical
  intro hcomp
  have hcode :
      Computable (fun c : Nat.Partrec.Code ↦ decide ((Nat.Partrec.Code.eval c 0).Dom)) := by
    refine (hcomp.comp Computable.encode).of_eq ?_
    intro c
    simp [haltingBitSeq]
  exact ComputablePred.halting_problem 0 ⟨inferInstance, hcode⟩

/-- Sharp boundary counterexample for Section 4 (`[Finite S]` / uniform inverse computability):
over the infinite state space `S = ℕ`, there exists a `DynamicLevelSetDecomposition Bool ℕ 1`
with an incomputable `ω` and computable `h = id` whose realization `j ↦ B (h j) (ω j)` is the
constant computable sequence `fun _ _ ↦ false`. -/
theorem exists_infinite_state_computable_realization :
    ∃ D : DynamicLevelSetDecomposition Bool ℕ 1,
      D.realization = (fun _ _ ↦ false) ∧ Computable D.realization := by
  let B : ℕ → ((Fin 1 → Bool) ≃ (Fin 1 → Bool)) := fun s ↦
    { toFun := fun v i ↦ xor (v i) (haltingBitSeq s)
      invFun := fun v i ↦ xor (v i) (haltingBitSeq s)
      left_inv := fun v ↦ by
        funext i
        dsimp only
        cases v i <;> cases haltingBitSeq s <;> rfl
      right_inv := fun v ↦ by
        funext i
        dsimp only
        cases v i <;> cases haltingBitSeq s <;> rfl }
  let ω : ℕ → (Fin 1 → Bool) := fun j _ ↦ haltingBitSeq j
  have hnot_ω : ¬ Computable ω := by
    intro hω
    have hcomp : Computable haltingBitSeq :=
      (Computable.fin_app.comp hω (Computable.const 0)).of_eq fun _ ↦ rfl
    exact not_computable_haltingBitSeq hcomp
  let D : DynamicLevelSetDecomposition Bool ℕ 1 :=
    { f := id
      B := B
      ω := ω
      not_computable_ω := hnot_ω
      h := id
      computable_h := Computable.id }
  have hreal : D.realization = fun _ _ ↦ false := by
    funext j i
    rw [DynamicLevelSetDecomposition.realization_apply]
    change xor (haltingBitSeq j) (haltingBitSeq j) = false
    cases haltingBitSeq j <;> rfl
  refine ⟨D, hreal, ?_⟩
  rw [hreal]
  exact Computable.const _

end HaltingAndBoundary

/-! ### Section 4: Dynamic Level Set Decompositions (`defn:dynamic_level_set`) -/

section DynamicLevelSet

namespace DynamicLevelSetDecomposition

variable {X S : Type*} [Primcodable S] {n : ℕ}

/-- Applying the inverse boolean transformation `(D.B (D.h j)).symm` to `D.realization j`
recovers `D.ω j`. -/
lemma symm_B_realization (D : DynamicLevelSetDecomposition X S n) (j : ℕ) :
    (D.B (D.h j)).symm (D.realization j) = D.ω j := by
  rw [realization_apply]
  exact (D.B (D.h j)).symm_apply_apply (D.ω j)

/-- Whenever a physical evaluation circuit `evalPhys` satisfies `D.RealizesLogicalLevelSets`,
its step-`j` physical level set coincides with the fixed logical level set `boolLevelSet D.f b`
(Definition 4.1). -/
theorem physicalLevelSet_eq (D : DynamicLevelSetDecomposition X S n)
    {evalPhys : S → (Fin n → Bool) → X → Bool}
    (hreal : D.RealizesLogicalLevelSets evalPhys) (j : ℕ) (b : Bool) :
    D.physicalLevelSet evalPhys j b = boolLevelSet D.f b := by
  ext x
  simp only [mem_physicalLevelSet_iff, mem_boolLevelSet_iff,
    realizesLogicalLevelSets_iff.mp hreal j x]

/-- Step-to-step invariance of the realized physical level sets under
`D.RealizesLogicalLevelSets evalPhys` (`ms.tex`, lines 321–330). -/
theorem physicalLevelSet_eq_step (D : DynamicLevelSetDecomposition X S n)
    {evalPhys : S → (Fin n → Bool) → X → Bool}
    (hreal : D.RealizesLogicalLevelSets evalPhys) (j₁ j₂ : ℕ) (b : Bool) :
    D.physicalLevelSet evalPhys j₁ b = D.physicalLevelSet evalPhys j₂ b :=
  (D.physicalLevelSet_eq hreal j₁ b).trans (D.physicalLevelSet_eq hreal j₂ b).symm

/-- At every computational step `j`, the realized `false`- and `true`-level sets partition `X`. -/
theorem physicalLevelSets_partition (D : DynamicLevelSetDecomposition X S n)
    {evalPhys : S → (Fin n → Bool) → X → Bool}
    (hreal : D.RealizesLogicalLevelSets evalPhys) (j : ℕ) :
    Disjoint (D.physicalLevelSet evalPhys j false) (D.physicalLevelSet evalPhys j true) ∧
      D.physicalLevelSet evalPhys j false ∪ D.physicalLevelSet evalPhys j true = Set.univ := by
  rw [D.physicalLevelSet_eq hreal j false, D.physicalLevelSet_eq hreal j true]
  exact ⟨disjoint_boolLevelSet_false_true D.f, boolLevelSet_false_union_true D.f⟩

/-- Over any `[Primcodable S]` whose inverse transformation `(s, v) ↦ (D.B s).symm v` is
uniformly computable, `D.realization` is Turing incomputable. -/
theorem not_computable_realization_of_computable
    (D : DynamicLevelSetDecomposition X S n)
    (hBinv : Computable (fun p : S × (Fin n → Bool) ↦ (D.B p.1).symm p.2)) :
    ¬ Computable D.realization := by
  intro hcomp
  have hω : Computable D.ω := by
    have hinv := Computable.invertBlockTransform_of_computable D.B hBinv D.computable_h hcomp
    rw [D.realization_def, invertBlockTransform_applyBlockTransform] at hinv
    exact hinv
  exact D.not_computable_ω hω

/-- Over a finite state space `S`, the step-`j` physical realization sequence
`j ↦ D.B (D.h j) (D.ω j)` is Turing incomputable (`ms.tex`, Section 4). -/
theorem not_computable_realization [Finite S]
    (D : DynamicLevelSetDecomposition X S n) :
    ¬ Computable D.realization :=
  D.not_computable_realization_of_computable (primrec_symm_apply_of_finite D.B).to_comp

/-- Over a finite state space `S`, `D.realization` cannot coincide with any predetermined
computable sequence `γ : ℕ → (Fin n → Bool)`. -/
theorem realization_ne_of_computable [Finite S]
    (D : DynamicLevelSetDecomposition X S n)
    (γ : ℕ → (Fin n → Bool)) (hγ : Computable γ) :
    D.realization ≠ γ := by
  intro hEq
  exact D.not_computable_realization (hEq ▸ hγ)

end DynamicLevelSetDecomposition

end DynamicLevelSet

/-! ### Section 5: Block Extraction, Bitstream Flattening, and Lemma 5.1 (Fiske 2012) -/

section IncomputabilityLemma

private lemma mul_add_div_of_lt {n : ℕ} (j : ℕ) (i : Fin n) :
    (j * n + i.1) / n = j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.2
  rw [mul_comm j n, Nat.mul_add_div hn, Nat.div_eq_zero_iff.mpr (Or.inr i.2), add_zero]

private lemma mul_add_mod_of_lt {n : ℕ} (j : ℕ) (i : Fin n) :
    (j * n + i.1) % n = i.1 := by
  rw [mul_comm j n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]

@[simp]
lemma zeroIndexedBlock_flattenBlocks (n : ℕ) [NeZero n] (ω : ℕ → (Fin n → Bool)) :
    zeroIndexedBlock n (flattenBlocks n ω) = ω := by
  funext j i
  simp only [zeroIndexedBlock_apply, flattenBlocks_apply]
  congr 1
  · exact mul_add_div_of_lt j i
  · ext
    exact mul_add_mod_of_lt j i

@[simp]
lemma flattenBlocks_zeroIndexedBlock (n : ℕ) [NeZero n] (φ : ℕ → Bool) :
    flattenBlocks n (zeroIndexedBlock n φ) = φ := by
  funext t
  simp only [flattenBlocks_apply, zeroIndexedBlock_apply]
  rw [mul_comm (t / n) n, Nat.div_add_mod]

@[simp]
lemma oneIndexedBlock_oneIndexedFlattenBlocks (n : ℕ) [NeZero n]
    (b₀ : Bool) (ω : ℕ → (Fin n → Bool)) :
    oneIndexedBlock n (oneIndexedFlattenBlocks n b₀ ω) = ω := by
  funext j i
  have hidx : j * n + (i.1 + 1) = (j * n + i.1) + 1 := by omega
  rw [oneIndexedBlock_apply, hidx, oneIndexedFlattenBlocks_succ]
  congr 1
  · exact mul_add_div_of_lt j i
  · ext
    exact mul_add_mod_of_lt j i

@[simp]
lemma oneIndexedFlattenBlocks_oneIndexedBlock (n : ℕ) [NeZero n] (φ : ℕ → Bool) :
    oneIndexedFlattenBlocks n (φ 0) (oneIndexedBlock n φ) = φ := by
  funext t
  cases t with
  | zero => rw [oneIndexedFlattenBlocks_zero]
  | succ k =>
    simp only [oneIndexedFlattenBlocks_succ, oneIndexedBlock_apply]
    have hdiv : (k / n) * n + (k % n + 1) = k + 1 := by
      rw [mul_comm (k / n) n, ← add_assoc, Nat.div_add_mod]
    rw [hdiv]

/-- If `φ : ℕ → Bool` is computable, then `zeroIndexedBlock n φ` is computable. -/
theorem Computable.zeroIndexedBlock (n : ℕ) {φ : ℕ → Bool} (hφ : Computable φ) :
    Computable (zeroIndexedBlock n φ) := by
  have hvec :
      Computable (fun j : ℕ ↦ List.Vector.ofFn (fun i : Fin n ↦ φ (j * n + i.1))) := by
    refine Computable.vector_ofFn (fun i ↦ hφ.comp ?_)
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp .id (.const n)) (.const i.1)).to_comp
  exact (Primrec.vector_get'.to_comp.comp hvec).of_eq (fun j ↦ by funext i; simp)

/-- If `φ : ℕ → Bool` is computable, then `oneIndexedBlock n φ` is computable. -/
theorem Computable.oneIndexedBlock (n : ℕ) {φ : ℕ → Bool} (hφ : Computable φ) :
    Computable (oneIndexedBlock n φ) := by
  have hvec :
      Computable (fun j : ℕ ↦ List.Vector.ofFn (fun i : Fin n ↦ φ (j * n + (i.1 + 1)))) := by
    refine Computable.vector_ofFn (fun i ↦ hφ.comp ?_)
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp .id (.const n)) (.const (i.1 + 1))).to_comp
  exact (Primrec.vector_get'.to_comp.comp hvec).of_eq (fun j ↦ by funext i; simp)

/-- If `ω : ℕ → (Fin n → Bool)` (`n > 0`) is computable, then `flattenBlocks n ω` is
computable. -/
theorem Computable.flattenBlocks (n : ℕ) [NeZero n]
    {ω : ℕ → (Fin n → Bool)} (hω : Computable ω) :
    Computable (flattenBlocks n ω) := by
  have hdiv : Computable (fun t : ℕ ↦ t / n) :=
    (Primrec.nat_div.comp .id (.const n)).to_comp
  have hrem : Primrec (fun t : ℕ ↦ (⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ : Fin n)) :=
    Primrec.fin_val_iff.1 (Primrec.nat_mod.comp .id (.const n))
  exact (Computable.fin_app.comp (hω.comp hdiv) hrem.to_comp).of_eq
    fun t ↦ (flattenBlocks_apply n ω t).symm

/-- If `ω : ℕ → (Fin n → Bool)` (`n > 0`) is computable, then `oneIndexedFlattenBlocks n b₀ ω` is
computable for any initial bit `b₀ : Bool`. -/
theorem Computable.oneIndexedFlattenBlocks (n : ℕ) [NeZero n] (b₀ : Bool)
    {ω : ℕ → (Fin n → Bool)} (hω : Computable ω) :
    Computable (oneIndexedFlattenBlocks n b₀ ω) := by
  have hflat : Computable (Papers.arxiv_2602_22530.flattenBlocks n ω) :=
    Computable.flattenBlocks n hω
  refine (Computable.nat_casesOn Computable.id (Computable.const b₀)
    (hflat.comp Computable.snd).to₂).of_eq ?_
  intro t
  cases t with
  | zero => rw [oneIndexedFlattenBlocks_zero]; rfl
  | succ k => rw [oneIndexedFlattenBlocks_succ, ← flattenBlocks_apply n ω k]; rfl

/-- For `n > 0`, `zeroIndexedBlock n φ` is computable if and only if `φ` is computable. -/
theorem computable_zeroIndexedBlock_iff (n : ℕ) [NeZero n] {φ : ℕ → Bool} :
    Computable (zeroIndexedBlock n φ) ↔ Computable φ := by
  refine ⟨fun h ↦ ?_, Computable.zeroIndexedBlock n⟩
  simpa only [flattenBlocks_zeroIndexedBlock] using Computable.flattenBlocks n h

/-- For `n > 0`, `oneIndexedBlock n φ` is computable if and only if `φ` is computable. -/
theorem computable_oneIndexedBlock_iff (n : ℕ) [NeZero n] {φ : ℕ → Bool} :
    Computable (oneIndexedBlock n φ) ↔ Computable φ := by
  refine ⟨fun h ↦ ?_, Computable.oneIndexedBlock n⟩
  simpa only [oneIndexedFlattenBlocks_oneIndexedBlock] using
    Computable.oneIndexedFlattenBlocks n (φ 0) h

/-- For `n > 0`, `flattenBlocks n ω` is computable if and only if `ω` is computable. -/
theorem computable_flattenBlocks_iff (n : ℕ) [NeZero n] {ω : ℕ → (Fin n → Bool)} :
    Computable (flattenBlocks n ω) ↔ Computable ω := by
  refine ⟨fun h ↦ ?_, Computable.flattenBlocks n⟩
  simpa only [zeroIndexedBlock_flattenBlocks] using Computable.zeroIndexedBlock n h

/-- **Lemma 5.1 (Fiske 2012, `ms.tex:375-386`, `Fin m` form)**: Let `φ : ℕ → Bool` be
incomputable, `B : Fin m → ((Fin n → Bool) ≃ (Fin n → Bool))` (`n > 0`), and `h : ℕ → Fin m`
be computable. If `g : ℕ → Bool` satisfies
`oneIndexedBlock n g j = B (h j) (oneIndexedBlock n φ j)` for all `j : ℕ`, then `g` is
incomputable. -/
theorem not_computable_of_oneIndexedBlock_eq {m n : ℕ} [NeZero n]
    {φ : ℕ → Bool} (hφ : ¬ Computable φ)
    (B : Fin m → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → Fin m} (hh : Computable h)
    {g : ℕ → Bool}
    (hg : ∀ j : ℕ, oneIndexedBlock n g j = B (h j) (oneIndexedBlock n φ j)) :
    ¬ Computable g := by
  intro hg_comp
  have hblock_g : Computable (oneIndexedBlock n g) := Computable.oneIndexedBlock n hg_comp
  have hEq : oneIndexedBlock n g = applyBlockTransform B h (oneIndexedBlock n φ) :=
    funext fun j ↦ (hg j).trans (applyBlockTransform_apply B h (oneIndexedBlock n φ) j).symm
  rw [hEq, computable_applyBlockTransform_iff B hh, computable_oneIndexedBlock_iff n] at hblock_g
  exact hφ hblock_g

/-- **Lemma 5.1 (Fiske 2012, `ms.tex:375-386`, exact 1-based `{1, ..., m}` form)**:
if `φ : ℕ → Bool` is incomputable, `B : {k : ℕ // 1 ≤ k ∧ k ≤ m} → ((Fin n → Bool) ≃ ...)`
(`n > 0`), `h : ℕ → {k : ℕ // 1 ≤ k ∧ k ≤ m}` has computable underlying `ℕ`-valued trace,
and `oneIndexedBlock n g j = B (h j) (oneIndexedBlock n φ j)` for all `j`, then `g` is
incomputable. -/
theorem not_computable_of_oneIndexedBlock_eq_Icc {m n : ℕ} [NeZero n]
    {φ : ℕ → Bool} (hφ : ¬ Computable φ)
    (B : {k : ℕ // 1 ≤ k ∧ k ≤ m} → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → {k : ℕ // 1 ≤ k ∧ k ≤ m}} (hh : Computable (fun j ↦ (h j : ℕ)))
    {g : ℕ → Bool}
    (hg : ∀ j : ℕ, oneIndexedBlock n g j = B (h j) (oneIndexedBlock n φ j)) :
    ¬ Computable g := by
  let B' : Fin m → ((Fin n → Bool) ≃ (Fin n → Bool)) :=
    fun i ↦ B ⟨i.1 + 1, Nat.succ_le_succ (Nat.zero_le _), i.2⟩
  let h' : ℕ → Fin m := fun j ↦
    ⟨(h j).1 - 1, by have h1 := (h j).2.1; have h2 := (h j).2.2; omega⟩
  have hh' : Computable h' := by
    rw [← Computable.encode_iff]
    exact (Primrec.nat_sub.to_comp.comp hh (Computable.const 1)).of_eq fun _ ↦ rfl
  refine not_computable_of_oneIndexedBlock_eq hφ B' hh' fun j ↦ ?_
  have hsub :
      (⟨(h' j).1 + 1, Nat.succ_le_succ (Nat.zero_le _), (h' j).2⟩ :
        {k : ℕ // 1 ≤ k ∧ k ≤ m}) = h j :=
    Subtype.ext (Nat.sub_add_cancel (h j).2.1)
  simpa only [B', hsub] using hg j

@[simp]
lemma oneIndexedBlock_oneIndexedBlockTransform {S : Type*} {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (φ : ℕ → Bool) (j : ℕ) :
    oneIndexedBlock n (oneIndexedBlockTransform B h φ) j =
      B (h j) (oneIndexedBlock n φ j) := by
  rw [oneIndexedBlockTransform_def, oneIndexedBlock_oneIndexedFlattenBlocks,
    applyBlockTransform_apply]

/-- For finite `S` and computable `h : ℕ → S`, `oneIndexedBlockTransform B h φ` is computable if
and only if `φ` is computable. -/
theorem computable_oneIndexedBlockTransform_iff {S : Type*} [Primcodable S] [Finite S]
    {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} (hh : Computable h) {φ : ℕ → Bool} :
    Computable (oneIndexedBlockTransform B h φ) ↔ Computable φ := by
  rw [← computable_oneIndexedBlock_iff n (φ := oneIndexedBlockTransform B h φ)]
  have hEq :
      oneIndexedBlock n (oneIndexedBlockTransform B h φ) =
        applyBlockTransform B h (oneIndexedBlock n φ) :=
    funext fun j ↦ (oneIndexedBlock_oneIndexedBlockTransform B h φ j).trans
      (applyBlockTransform_apply B h (oneIndexedBlock n φ) j).symm
  rw [hEq, computable_applyBlockTransform_iff B hh, computable_oneIndexedBlock_iff n]

/-- **Lemma 5.1 (functional form)**: if `φ` is incomputable and `h : ℕ → S` is computable into a
finite state space `S`, then `oneIndexedBlockTransform B h φ` is incomputable. -/
theorem not_computable_oneIndexedBlockTransform {S : Type*} [Primcodable S] [Finite S]
    {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} (hh : Computable h)
    {φ : ℕ → Bool} (hφ : ¬ Computable φ) :
    ¬ Computable (oneIndexedBlockTransform B h φ) := by
  rw [computable_oneIndexedBlockTransform_iff B hh]
  exact hφ

@[simp]
lemma zeroIndexedBlock_zeroIndexedBlockTransform {S : Type*} {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (φ : ℕ → Bool) (j : ℕ) :
    zeroIndexedBlock n (zeroIndexedBlockTransform B h φ) j =
      B (h j) (zeroIndexedBlock n φ j) := by
  rw [zeroIndexedBlockTransform_def, zeroIndexedBlock_flattenBlocks, applyBlockTransform_apply]

/-- For finite `S` and computable `h : ℕ → S`, `zeroIndexedBlockTransform B h φ` is computable if
and only if `φ` is computable. -/
theorem computable_zeroIndexedBlockTransform_iff {S : Type*} [Primcodable S] [Finite S]
    {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} (hh : Computable h) {φ : ℕ → Bool} :
    Computable (zeroIndexedBlockTransform B h φ) ↔ Computable φ := by
  rw [zeroIndexedBlockTransform_def, computable_flattenBlocks_iff n,
    computable_applyBlockTransform_iff B hh, computable_zeroIndexedBlock_iff n]

/-- **Lemma 5.1 (0-indexed form)**: if `φ` is incomputable and `h : ℕ → S` is computable into a
finite state space `S`, then `zeroIndexedBlockTransform B h φ` is incomputable. -/
theorem not_computable_zeroIndexedBlockTransform {S : Type*} [Primcodable S] [Finite S]
    {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    {h : ℕ → S} (hh : Computable h)
    {φ : ℕ → Bool} (hφ : ¬ Computable φ) :
    ¬ Computable (zeroIndexedBlockTransform B h φ) := by
  rw [computable_zeroIndexedBlockTransform_iff B hh]
  exact hφ

/-- For every `n > 0`, the 1-indexed `n`-bit block sequence of `haltingBitSeq` is Turing
incomputable. -/
theorem not_computable_oneIndexedBlock_haltingBitSeq (n : ℕ) [NeZero n] :
    ¬ Computable (oneIndexedBlock n haltingBitSeq) := by
  rw [computable_oneIndexedBlock_iff n]
  exact not_computable_haltingBitSeq

/-- Sharpness of the hypothesis `n > 0` (`[NeZero n]`) in Lemma 5.1: when `n = 0`, `Fin 0 → Bool`
is a subsingleton, so `oneIndexedBlock 0 g j = B (h j) (oneIndexedBlock 0 φ j)` holds trivially
for `φ = haltingBitSeq` (incomputable) and `g = fun _ ↦ false` (computable). -/
theorem exists_computable_oneIndexedBlock_eq_of_n_eq_zero :
    ∃ (m : ℕ) (φ : ℕ → Bool) (B : Fin m → ((Fin 0 → Bool) ≃ (Fin 0 → Bool)))
      (h : ℕ → Fin m) (g : ℕ → Bool),
      ¬ Computable φ ∧ Computable h ∧ Computable g ∧
        ∀ j : ℕ, oneIndexedBlock 0 g j = B (h j) (oneIndexedBlock 0 φ j) := by
  refine ⟨1, haltingBitSeq, fun _ ↦ Equiv.refl _, fun _ ↦ 0, fun _ ↦ false,
    not_computable_haltingBitSeq, Computable.const _, Computable.const _, fun j ↦ ?_⟩
  exact Subsingleton.elim _ _

/-- Flattened bitstream incomputability over any `[Primcodable S]` with uniformly computable
inverse `(s, v) ↦ (D.B s).symm v` (`n > 0`). -/
theorem DynamicLevelSetDecomposition.not_computable_flattenedRealization_of_computable
    {X S : Type*} [Primcodable S] {n : ℕ} [NeZero n]
    (D : DynamicLevelSetDecomposition X S n)
    (hBinv : Computable (fun p : S × (Fin n → Bool) ↦ (D.B p.1).symm p.2)) :
    ¬ Computable D.flattenedRealization := by
  rw [DynamicLevelSetDecomposition.flattenedRealization_def, computable_flattenBlocks_iff n]
  exact D.not_computable_realization_of_computable hBinv

/-- Over a finite state space `S`, the flattened observable firing bitstream
`D.flattenedRealization` (`n > 0`) is Turing incomputable (`ms.tex`, Section 5 & Section 8). -/
theorem DynamicLevelSetDecomposition.not_computable_flattenedRealization
    {X S : Type*} [Primcodable S] [Finite S] {n : ℕ} [NeZero n]
    (D : DynamicLevelSetDecomposition X S n) :
    ¬ Computable D.flattenedRealization :=
  D.not_computable_flattenedRealization_of_computable (primrec_symm_apply_of_finite D.B).to_comp

end IncomputabilityLemma

end Papers.arxiv_2602_22530
