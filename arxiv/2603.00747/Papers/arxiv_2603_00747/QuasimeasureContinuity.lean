module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00747.AuxLemmas
public import Papers.arxiv_2603_00747.QuasimeasureSupport

import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Quasimeasure Continuity, Remark 4, and Dyadic Plane Slices

Formalization of Section 3.1 (closedness and slice-positivity of dyadic planes `exmpl`) and
Section 3.2 (Theorem 1 `th-2-1`, Remark 4) of Anna Kazakova's `arXiv:2603.00747`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00747.splitCubeBox`, `splitCubeBox_eq_dyadicBox`: split dyadic
  parallelepiped `Δ^* × Δ^{(k)}(ξ)` matching `splitBoxRank` / `splitBoxIdx`.
* `Papers.arxiv_2603_00747.th_2_1_fintype`, `th_2_1`, `th_2_1_fintype_subseq`,
  `th_2_1_subseq`: Theorem 1 (`th-2-1`) and Remark 4 establishing nonlocal chessboard continuity
  along coordinate slices.
* `Papers.arxiv_2603_00747.dyadicSetCoset_isClosed`, `dyadicPlaneP_isClosed`,
  `dyadicPlaneD_isClosed`, `dyadicPlaneQ_isClosed`: closedness of dyadic planes and cosets.
* `Papers.arxiv_2603_00747.dyadicPlaneP_slice_pos`, `dyadicPlaneD_slice_pos`,
  `dyadicPlaneQ_slice_pos`, `dyadicPlaneP_slice_pos_self`, `dyadicPlaneD_slice_pos_self`,
  `dyadicPlaneQ_slice_pos_self`, `exmpl_disjoint_split_counterexample`: Example 1 (`exmpl`)
  slice-positivity (compatible splits and fixed `e' = e`) and counterexample when overlap fails.

## Source correspondence

* `Kazakova.tex`, Section 3.1 (`planes`), Section 3.2 (`th-2-1`,
  `Eq:1:1`, `Eq:1:2`, `Eq:1:11`, `T_k`, Remark 4, Example 1 `exmpl`).

## Formalization Notes

* Example 1 (`exmpl`, `Kazakova.tex:813–822`) asserts slice positivity `(3.7)` (`Eq:1:11`) for
  every dyadic plane `(3.4)` and every slice partition, and describes `D_m, Q_{m,q}` as
  `m`-dimensional instead of `(m + 1)`-dimensional. When the slice partition `e'` differs from
  the plane partition `e` so that no constrained plane coordinate `e.symm (.inl a₀)` lies in
  the slice block `e'.symm (.inl ·)`, the slice plane can embed into the dyadic plane, giving
  slice measure `0` (`exmpl_disjoint_split_counterexample`). Under `e' = e`, slice positivity
  holds unconditionally (`dyadicPlane{P,D,Q}_slice_pos_self`); for `e' ≠ e`, it requires the
  overlap `e.symm (.inl a₀) = e'.symm (.inl i₀)` (`dyadicPlane{P,D,Q}_slice_pos`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

/-! ### Split parallelepipeds -/

/-- Split dyadic parallelepiped `Δ^* × Δ^{(k)}(ξ)` along `e : Fin d ≃ ι₁ ⊕ ι₂`, equal to
`dyadicEnumCoset sΔ (mΔ a)` on `.inl a` and `dyadicCoset k (ξ b)` on `.inr b`. -/
def splitCubeBox {d : ℕ} {ι₁ ι₂ : Type*} (e : Fin d ≃ ι₁ ⊕ ι₂)
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (k : ℕ) (ξ : ι₂ → CantorDyadicGroup) :
    Set (DyadicVec d) :=
  {g : DyadicVec d |
    (∀ a : ι₁, g (e.symm (.inl a)) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
    (∀ b : ι₂, g (e.symm (.inr b)) ∈ CantorDyadicGroup.dyadicCoset k (ξ b))}

theorem splitCubeBox_def {d : ℕ} {ι₁ ι₂ : Type*} (e : Fin d ≃ ι₁ ⊕ ι₂)
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (k : ℕ) (ξ : ι₂ → CantorDyadicGroup) :
    splitCubeBox e sΔ mΔ k ξ =
      {g : DyadicVec d |
        (∀ a : ι₁, g (e.symm (.inl a)) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ι₂, g (e.symm (.inr b)) ∈ CantorDyadicGroup.dyadicCoset k (ξ b))} := by
  unfold splitCubeBox; rfl

@[simp]
theorem mem_splitCubeBox {d : ℕ} {ι₁ ι₂ : Type*} {e : Fin d ≃ ι₁ ⊕ ι₂}
    {sΔ : ℕ} {mΔ : ι₁ → Fin (2 ^ sΔ)} {k : ℕ} {ξ : ι₂ → CantorDyadicGroup}
    {g : DyadicVec d} :
    g ∈ splitCubeBox e sΔ mΔ k ξ ↔
      (∀ a : ι₁, g (e.symm (.inl a)) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
      (∀ b : ι₂, g (e.symm (.inr b)) ∈ CantorDyadicGroup.dyadicCoset k (ξ b)) := by
  rw [splitCubeBox_def]; rfl

/-- Identification of `splitCubeBox` with `dyadicBox (splitBoxRank ...) (splitBoxIdx ...)`. -/
theorem splitCubeBox_eq_dyadicBox {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    {sΔ : ℕ} (m₀ : Fin d → Fin (2 ^ sΔ)) (k : ℕ) (ξ : Fin m → CantorDyadicGroup) :
    splitCubeBox e sΔ (fun a ↦ m₀ (e.symm (.inl a))) k ξ =
      dyadicBox (splitBoxRank e sΔ k) (splitBoxIdx e m₀ k ξ) := by
  ext g
  simp only [mem_splitCubeBox, mem_dyadicBox, CantorDyadicGroup.mem_dyadicEnumCoset_iff,
    ← dyadicEnumCoset_dyadicCosetIdx]
  constructor
  · rintro ⟨ha, hb⟩ l i hi
    rcases hl : e l with a | b
    · have hl_eq : e.symm (.inl a) = l := e.symm_apply_eq.mpr hl.symm
      rw [splitBoxIdx_def, hl, splitBoxRank_of_inl e hl]
      rw [splitBoxRank_of_inl e hl] at hi
      simpa [hl_eq] using ha a i hi
    · have hl_eq : e.symm (.inr b) = l := e.symm_apply_eq.mpr hl.symm
      rw [splitBoxIdx_def, hl, splitBoxRank_of_inr e hl]
      rw [splitBoxRank_of_inr e hl] at hi
      simpa [hl_eq] using hb b i hi
  · intro hg
    refine ⟨fun a i hi ↦ ?_, fun b i hi ↦ ?_⟩
    · have he := e.apply_symm_apply (.inl a)
      have ha := hg (e.symm (.inl a)) i (by rwa [splitBoxRank_of_inl e he])
      rwa [splitBoxIdx_def, he, splitBoxRank_of_inl e he] at ha
    · have he := e.apply_symm_apply (.inr b)
      have hb := hg (e.symm (.inr b)) i (by rwa [splitBoxRank_of_inr e he])
      rwa [splitBoxIdx_def, he, splitBoxRank_of_inr e he] at hb

/-- Variant of `splitCubeBox_eq_dyadicBox` starting from `mΔ : Fin (d - m) → Fin (2 ^ sΔ)`. -/
theorem splitCubeBox_eq_dyadicBox' {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    {sΔ : ℕ} (mΔ : Fin (d - m) → Fin (2 ^ sΔ)) (k : ℕ) (ξ : Fin m → CantorDyadicGroup) :
    splitCubeBox e sΔ mΔ k ξ =
      dyadicBox (splitBoxRank e sΔ k) (splitBoxIdx e (combine e mΔ (fun _ ↦ 0)) k ξ) := by
  have hm : (fun a ↦ combine e mΔ (fun _ ↦ (0 : Fin (2 ^ sΔ))) (e.symm (.inl a))) = mΔ :=
    funext fun a ↦ combine_symm_inl e mΔ _ a
  conv_lhs => rw [← hm]
  exact splitCubeBox_eq_dyadicBox e (combine e mΔ (fun _ ↦ 0)) k ξ

/-! ### Nonlocal chessboard continuity (Theorem 1 and Remark 4) -/

private def sliceSet {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ))
    (ξ : ι₂ → CantorDyadicGroup) (A : Set (DyadicVec d)) (J : Finset ι₂) :
    Set (ι₁ ⊕ ↥J → CantorDyadicGroup) :=
  {y | (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
    (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
    combine e (fun a ↦ y (.inl a))
      (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A}

private theorem continuous_sliceCombine {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    Continuous (fun y : ι₁ ⊕ ↥J → CantorDyadicGroup ↦
      combine e (fun a ↦ y (.inl a))
        (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b)) := by
  refine continuous_pi fun l ↦ ?_
  rcases hl : e l with a | b
  · simpa [combine_apply, hl] using continuous_apply (.inl a : ι₁ ⊕ ↥J)
  · by_cases hb : b ∈ J
    · simpa [combine_apply, hl, hb] using continuous_apply (.inr ⟨b, hb⟩ : ι₁ ⊕ ↥J)
    · simp [combine_apply, hl, hb, continuous_const]

private theorem measurableSet_sliceSet {d : ℕ} {ι₁ ι₂ : Type*} [Countable ι₁]
    [DecidableEq ι₂] (e : Fin d ≃ ι₁ ⊕ ι₂) {A : Set (DyadicVec d)} (hA : MeasurableSet A)
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    MeasurableSet (sliceSet e sΔ mΔ ξ A J) := by
  have hbox : MeasurableSet (Set.univ.pi (Sum.elim
      (fun a ↦ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a))
      (fun b : ↥J ↦ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)))) :=
    MeasurableSet.univ_pi fun z ↦ by
      cases z with
      | inl a =>
        dsimp only [Sum.elim]
        rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
        exact CantorDyadicGroup.measurableSet_dyadicCoset _ _
      | inr b => exact CantorDyadicGroup.measurableSet_dyadicCoset _ _
  have heq : sliceSet e sΔ mΔ ξ A J =
      Set.univ.pi (Sum.elim (fun a ↦ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a))
        (fun b : ↥J ↦ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1))) ∩
      (fun y : ι₁ ⊕ ↥J → CantorDyadicGroup ↦ combine e (fun a ↦ y (.inl a))
        (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b)) ⁻¹' A := by
    ext y; simp [sliceSet, Set.mem_univ]; tauto
  rw [heq]
  exact hbox.inter (hA.preimage (continuous_sliceCombine e ξ J).measurable)

private theorem sliceSet_pos_of_piCongrLeft {d : ℕ} {ι₁ ι₂ ι₁' ι₂' : Type*}
    [Fintype ι₁] [Fintype ι₁'] [DecidableEq ι₂] [DecidableEq ι₂']
    {e : Fin d ≃ ι₁ ⊕ ι₂} {e' : Fin d ≃ ι₁' ⊕ ι₂'} {sΔ : ℕ}
    {mΔ : ι₁ → Fin (2 ^ sΔ)} {mΔ' : ι₁' → Fin (2 ^ sΔ)}
    {ξ : ι₂ → CantorDyadicGroup} {ξ' : ι₂' → CantorDyadicGroup}
    {A : Set (DyadicVec d)} (hA : MeasurableSet A) {K : Finset ι₂} {J' : Finset ι₂'}
    (p : ι₁ ⊕ ↥K ≃ ι₁' ⊕ ↥J')
    (hcomb : ∀ y : ι₁ ⊕ ↥K → CantorDyadicGroup,
      combine e' (fun z ↦ y (p.symm (.inl z)))
        (fun b' ↦ if hb' : b' ∈ J' then y (p.symm (.inr ⟨b', hb'⟩)) else ξ' b') =
      combine e (fun a ↦ y (.inl a))
        (fun b ↦ if hb : b ∈ K then y (.inr ⟨b, hb⟩) else ξ b))
    (hmem : ∀ y : ι₁ ⊕ ↥K → CantorDyadicGroup,
      ((∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
       (∀ b : ↥K, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1))) ↔
      ((∀ z : ι₁', y (p.symm (.inl z)) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ' z)) ∧
       (∀ b' : ↥J', y (p.symm (.inr b')) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ' b'.1))))
    (hpos : 0 < Measure.pi (fun _ : ι₁ ⊕ ↥K ↦ CantorDyadicGroup.haar)
      (sliceSet e sΔ mΔ ξ A K)) :
    0 < Measure.pi (fun _ : ι₁' ⊕ ↥J' ↦ CantorDyadicGroup.haar)
      (sliceSet e' sΔ mΔ' ξ' A J') := by
  let Φ := MeasurableEquiv.piCongrLeft (fun _ ↦ CantorDyadicGroup) p
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : ι₁' ⊕ ↥J' ↦ CantorDyadicGroup.haar) p
  have hpre : Φ ⁻¹' sliceSet e' sΔ mΔ' ξ' A J' = sliceSet e sΔ mΔ ξ A K := by
    ext y
    have hΦ : ∀ z, Φ y z = y (p.symm z) := fun z ↦ by
      simpa [Φ] using MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ ↦ CantorDyadicGroup)
        y (p.symm z)
    simp only [Set.mem_preimage, sliceSet, Set.mem_ofPred_eq, hΦ, hcomb y]
    have hm := hmem y
    tauto
  rw [← hmp.measure_preimage (measurableSet_sliceSet e' hA sΔ mΔ' ξ' J').nullMeasurableSet, hpre]
  exact hpos

private def splitSubEquiv {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) : Fin d ≃ (ι₁ ⊕ ↥J) ⊕ {b : ι₂ // b ∉ J} :=
  let eJ : ι₂ ≃ ↥J ⊕ {b : ι₂ // b ∉ J} :=
    { toFun := fun b ↦ if hb : b ∈ J then .inl ⟨b, hb⟩ else .inr ⟨b, hb⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun b ↦ by by_cases hb : b ∈ J <;> simp [hb]
      right_inv := by rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> simp [hb] }
  (e.trans (Equiv.sumCongr (Equiv.refl ι₁) eJ)).trans
    (Equiv.sumAssoc ι₁ ↥J {b : ι₂ // b ∉ J}).symm

private theorem splitSubEquiv_symm_inl_inl {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) (a : ι₁) :
    (splitSubEquiv e J).symm (.inl (.inl a)) = e.symm (.inl a) := rfl

private theorem splitSubEquiv_symm_inl_inr {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) (b : ↥J) :
    (splitSubEquiv e J).symm (.inl (.inr b)) = e.symm (.inr b.1) := rfl

private theorem splitSubEquiv_symm_inr {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) (b : {b : ι₂ // b ∉ J}) :
    (splitSubEquiv e J).symm (.inr b) = e.symm (.inr b.1) := rfl

private theorem splitSubEquiv_apply_of_inl {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) {l : Fin d} {a : ι₁} (h : e l = .inl a) :
    splitSubEquiv e J l = .inl (.inl a) := by dsimp only [splitSubEquiv]; simp [h]

private theorem splitSubEquiv_apply_of_inr_mem {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) {l : Fin d} {b : ι₂}
    (h : e l = .inr b) (hb : b ∈ J) :
    splitSubEquiv e J l = .inl (.inr ⟨b, hb⟩) := by dsimp only [splitSubEquiv]; simp [h, hb]

private theorem splitSubEquiv_apply_of_inr_notMem {d : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (J : Finset ι₂) {l : Fin d} {b : ι₂}
    (h : e l = .inr b) (hb : b ∉ J) :
    splitSubEquiv e J l = .inr ⟨b, hb⟩ := by dsimp only [splitSubEquiv]; simp [h, hb]

private theorem dyadicCoset_eq_dyadicEnumCoset_of_mem {s : ℕ} {m : Fin (2 ^ s)}
    {v : CantorDyadicGroup} (hv : v ∈ CantorDyadicGroup.dyadicEnumCoset s m) :
    CantorDyadicGroup.dyadicCoset s v = CantorDyadicGroup.dyadicEnumCoset s m := by
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hv ⊢
  exact (CantorDyadicGroup.dyadicCoset_eq_iff.mpr hv).symm

private theorem dirichletKernel_two_pow_add_sub_eq {k sΔ : ℕ} (hk : sΔ ≤ k)
    (u v : CantorDyadicGroup) :
    dirichletKernel (2 ^ k + 2 ^ sΔ) (u + v) - dirichletKernel (2 ^ k) (u + v) =
      (2 : ℂ) ^ sΔ * (CantorDyadicGroup.rademacher k v : ℂ) *
        (CantorDyadicGroup.dyadicCoset sΔ v).indicator
          (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) u := by
  rw [dirichletKernel_add_two_pow_sub (Nat.pow_dvd_pow 2 hk), dirichletKernel_two_pow]
  have hmem : u + v ∈ CantorDyadicGroup.dyadicSubgroup sΔ ↔
      u ∈ CantorDyadicGroup.dyadicCoset sΔ v := by
    rw [CantorDyadicGroup.dyadicCoset_def, Set.mem_ofPred_eq, CantorDyadicGroup.sub_eq_add]
  have hrad : CantorDyadicGroup.walsh (2 ^ k) (u + v) =
      CantorDyadicGroup.rademacher k v * CantorDyadicGroup.rademacher k u := by
    rw [← CantorDyadicGroup.rademacher_def, CantorDyadicGroup.rademacher_add, mul_comm]
  rw [hrad, Set.indicator_apply]
  simp only [hmem]
  split_ifs <;> push_cast <;> ring

private theorem dirichletKernel_two_pow_add_eq_dyadicCoset {k : ℕ} (u v : CantorDyadicGroup) :
    dirichletKernel (2 ^ k) (u + v) =
      (2 : ℂ) ^ k * (CantorDyadicGroup.dyadicCoset k v).indicator (fun _ ↦ (1 : ℂ)) u := by
  rw [dirichletKernel_two_pow, Set.indicator_apply]
  have hmem : u + v ∈ CantorDyadicGroup.dyadicSubgroup k ↔
      u ∈ CantorDyadicGroup.dyadicCoset k v := by
    rw [CantorDyadicGroup.dyadicCoset_def, Set.mem_ofPred_eq, CantorDyadicGroup.sub_eq_add]
  simp only [hmem]
  split_ifs <;> ring

private theorem sum_piFinset_Ico_split {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : Fin d ≃ ι₁ ⊕ ι₂)
    (N₁ N₂ : Fin d → ℕ) (a₁ a₂ b₁ b₂ : ℕ)
    (h1 : ∀ a : ι₁, N₁ (e.symm (.inl a)) = a₁ ∧ N₂ (e.symm (.inl a)) = a₂)
    (h2 : ∀ b : ι₂, N₁ (e.symm (.inr b)) = b₁ ∧ N₂ (e.symm (.inr b)) = b₂)
    (f : (Fin d → ℕ) → ℂ) :
    (∑ n ∈ Fintype.piFinset (fun l ↦ Finset.Ico (N₁ l) (N₂ l)), f n) =
      ∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ Finset.Ico a₁ a₂),
        ∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.Ico b₁ b₂), f (combine e n₁ n₂) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ combine e p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]; intro l
    rcases hl : e l with a | b
    · have hl_eq : e.symm (.inl a) = l := e.symm_apply_eq.mpr hl.symm
      rw [← hl_eq, (h1 a).1, (h1 a).2, hl_eq, combine_apply, hl, Sum.elim_inl]; exact hp.1 a
    · have hl_eq : e.symm (.inr b) = l := e.symm_apply_eq.mpr hl.symm
      rw [← hl_eq, (h2 b).1, (h2 b).2, hl_eq, combine_apply, hl, Sum.elim_inr]; exact hp.2 b
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (funext fun a ↦ by simpa using congrFun heq (e.symm (.inl a)))
      (funext fun b ↦ by simpa using congrFun heq (e.symm (.inr b)))
  · intro n hn
    rw [Fintype.mem_piFinset] at hn
    refine ⟨(fun a ↦ n (e.symm (.inl a)), fun b ↦ n (e.symm (.inr b))), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      exact ⟨fun a ↦ by have := hn (e.symm (.inl a)); rwa [(h1 a).1, (h1 a).2] at this,
        fun b ↦ by have := hn (e.symm (.inr b)); rwa [(h2 b).1, (h2 b).2] at this⟩
    · ext l; rcases hl : e l with a | b <;> simp [combine_apply, hl, e.symm_apply_eq.mpr hl.symm]

private theorem splitSubEquiv_indicator_eq {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (e : Fin d ≃ ι₁ ⊕ ι₂) (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ))
    (k : ℕ) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) (g : DyadicVec d) :
    (∏ a : ι₁, (CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)).indicator
      (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inl a)))) *
    ((∏ b ∈ J, (CantorDyadicGroup.dyadicCoset sΔ (ξ b)).indicator
      (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inr b)))) *
    (∏ b ∈ Finset.univ \ J, (CantorDyadicGroup.dyadicCoset k (ξ b)).indicator
      (fun _ ↦ (1 : ℂ)) (g (e.symm (.inr b))))) =
    (splitCubeBox (splitSubEquiv e J) sΔ
      (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) k
      (fun b : {b : ι₂ // b ∉ J} ↦ ξ b.1)).indicator
      (fun h ↦ ∏ z : ι₁ ⊕ ↥J,
        (CantorDyadicGroup.rademacher k (h ((splitSubEquiv e J).symm (.inl z))) : ℂ)) g := by
  classical
  by_cases hg : g ∈ splitCubeBox (splitSubEquiv e J) sΔ
      (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) k
      (fun b : {b : ι₂ // b ∉ J} ↦ ξ b.1)
  · rw [Set.indicator_of_mem hg]
    rw [mem_splitCubeBox] at hg
    have p1 : (∏ a : ι₁, (CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)).indicator
        (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inl a)))) =
        ∏ a : ι₁, (CantorDyadicGroup.rademacher k (g (e.symm (.inl a))) : ℂ) :=
      Finset.prod_congr rfl fun a _ ↦ Set.indicator_of_mem
        (by simpa [splitSubEquiv_symm_inl_inl] using hg.1 (.inl a)) _
    have p2 : (∏ b ∈ J, (CantorDyadicGroup.dyadicCoset sΔ (ξ b)).indicator
        (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inr b)))) =
        ∏ b : ↥J, (CantorDyadicGroup.rademacher k (g (e.symm (.inr b.1))) : ℂ) := by
      rw [← Finset.prod_coe_sort J]
      refine Finset.prod_congr rfl fun b _ ↦ Set.indicator_of_mem ?_ _
      have := hg.1 (.inr b)
      simpa [splitSubEquiv_symm_inl_inr, dyadicEnumCoset_dyadicCosetIdx] using this
    have p3 : (∏ b ∈ Finset.univ \ J, (CantorDyadicGroup.dyadicCoset k (ξ b)).indicator
        (fun _ ↦ (1 : ℂ)) (g (e.symm (.inr b)))) = 1 :=
      Finset.prod_eq_one fun b hb ↦ Set.indicator_of_mem
        (by simpa [splitSubEquiv_symm_inr] using hg.2 ⟨b, (Finset.mem_sdiff.mp hb).2⟩) _
    rw [p1, p2, p3, mul_one, Fintype.prod_sum_type]
    simp [splitSubEquiv_symm_inl_inl, splitSubEquiv_symm_inl_inr]
  · rw [Set.indicator_of_notMem hg]
    rw [mem_splitCubeBox] at hg; push Not at hg
    by_cases hA : ∀ z : ι₁ ⊕ ↥J, g ((splitSubEquiv e J).symm (.inl z)) ∈
        CantorDyadicGroup.dyadicEnumCoset sΔ
          (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1)) z)
    · obtain ⟨⟨b, hbJ⟩, hb⟩ := hg hA
      rw [splitSubEquiv_symm_inr] at hb
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbJ⟩)
        (Set.indicator_of_notMem hb _), mul_zero, mul_zero]
    · push Not at hA
      rcases hA with ⟨a | ⟨b, hb⟩, ha⟩
      · rw [splitSubEquiv_symm_inl_inl] at ha
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _), zero_mul]
      · rw [splitSubEquiv_symm_inl_inr, Sum.elim_inr, dyadicEnumCoset_dyadicCosetIdx] at ha
        rw [Finset.prod_eq_zero hb (Set.indicator_of_notMem ha _), zero_mul, mul_zero]

private theorem th_2_1_step4_eq {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Nonempty ι₁] (e : Fin d ≃ ι₁ ⊕ ι₂) (c : WalshSeries d)
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) {k : ℕ} (hk : sΔ ≤ k)
    {η : ι₁ → CantorDyadicGroup}
    (hη : ∀ a : ι₁, η a ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) :
    let K := max sΔ (k + 1)
    let δ : (ι₁ → ZMod 2) → (ι₁ → CantorDyadicGroup) := fun σ a ↦
      if σ a = 0 then 0 else dyadicGen k
    (∑ σ : ι₁ → ZMod 2, (-1 : ℂ) ^ (∑ a : ι₁, (σ a).val) *
      (cubicPartialSum c (2 ^ k + 2 ^ sΔ) (combine e (η + δ σ) ξ) -
       cubicPartialSum c (2 ^ k) (combine e (η + δ σ) ξ))) =
    (2 : ℂ) ^ (Fintype.card ι₁) * (2 : ℂ) ^ (Fintype.card ι₁ * sΔ) *
      (∏ a : ι₁, (CantorDyadicGroup.rademacher k (η a) : ℂ)) *
      ((2 : ℂ) ^ (Fintype.card ι₂ * k) *
        quasimeasureStepIntegral (generatedQuasimeasure c) K
          ((splitCubeBox e sΔ mΔ k ξ).indicator
            (fun g ↦ ∏ a : ι₁, (CantorDyadicGroup.rademacher k (g (e.symm (.inl a))) : ℂ))) +
       ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
         (2 : ℂ) ^ (J.card * sΔ) * (∏ b ∈ J, (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
           ((2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k) *
             quasimeasureStepIntegral (generatedQuasimeasure c) K
               ((splitCubeBox (splitSubEquiv e J) sΔ
                 (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) k
                 (fun b : {b : ι₂ // b ∉ J} ↦ ξ b.1)).indicator
                 (fun g ↦ ∏ z : ι₁ ⊕ ↥J, (CantorDyadicGroup.rademacher k
                   (g ((splitSubEquiv e J).symm (.inl z))) : ℂ))))) := by
  classical
  intro K δ
  rw [lem_1_alt_split e k (2 ^ sΔ) (Nat.pow_le_pow_right (by decide) hk) c η ξ]
  let N₁ : Fin d → ℕ := combine e (fun _ ↦ 2 ^ k) (fun _ ↦ 0)
  let N₂ : Fin d → ℕ := combine e (fun _ ↦ 2 ^ k + 2 ^ sΔ) (fun _ ↦ 2 ^ k + 2 ^ sΔ)
  have hsum_split :
      (∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ Finset.Ico (2 ^ k) (2 ^ k + 2 ^ sΔ)),
        (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range (2 ^ k + 2 ^ sΔ)),
          c (combine e n₁ n₂) * (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ))) *
        (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ))) =
      ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.Ico (N₁ l) (N₂ l)),
        c n * walshVec n (combine e η ξ) := by
    rw [sum_piFinset_Ico_split e N₁ N₂ (2 ^ k) (2 ^ k + 2 ^ sΔ) 0 (2 ^ k + 2 ^ sΔ)
      (fun a ↦ ⟨combine_symm_inl e _ _ a, combine_symm_inl e _ _ a⟩)
      (fun b ↦ ⟨combine_symm_inr e _ _ b, combine_symm_inr e _ _ b⟩)]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.sum_mul, show Finset.Ico 0 (2 ^ k + 2 ^ sΔ) = Finset.range (2 ^ k + 2 ^ sΔ)
      from by ext x; simp]
    exact Finset.sum_congr rfl fun n₂ _ ↦ by rw [walshVec_combine]; ring
  have hN : ∀ l : Fin d, N₁ l ≤ N₂ l ∧ N₂ l ≤ 2 ^ K := fun l ↦ by
    have hle : 2 ^ k + 2 ^ sΔ ≤ 2 ^ K :=
      (by rw [pow_succ']; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; omega :
        2 ^ k + 2 ^ sΔ ≤ 2 ^ (k + 1)).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right sΔ (k + 1)))
    rcases hl : e l with a | b <;> simp [N₁, N₂, combine_apply, hl, hle]
  rw [hsum_split, ← quasimeasureStepIntegral_generatedQuasimeasure_dirichletKernelVec_diff c hN
    (combine e η ξ)]
  let Q_fun : Finset ι₂ → DyadicVec d → ℂ := fun J g ↦
    (2 : ℂ) ^ (J.card * sΔ) * (∏ b ∈ J, (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
      (2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k) *
      ((splitCubeBox (splitSubEquiv e J) sΔ
        (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) k
        (fun b : {b : ι₂ // b ∉ J} ↦ ξ b.1)).indicator
        (fun h ↦ ∏ z : ι₁ ⊕ ↥J,
          (CantorDyadicGroup.rademacher k (h ((splitSubEquiv e J).symm (.inl z))) : ℂ)) g)
  have hintegrand : ∀ g : DyadicVec d,
      (∏ l : Fin d, (dirichletKernel (N₂ l) (g l + combine e η ξ l) -
        dirichletKernel (N₁ l) (g l + combine e η ξ l))) =
      (2 : ℂ) ^ (Fintype.card ι₁ * sΔ) * (∏ a : ι₁, (CantorDyadicGroup.rademacher k (η a) : ℂ)) *
        ∑ J : Finset ι₂, Q_fun J g := fun g ↦ by
    let F : ι₁ ⊕ ι₂ → ℂ := Sum.elim
      (fun a ↦ dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inl a)) + η a) -
        dirichletKernel (2 ^ k) (g (e.symm (.inl a)) + η a))
      (fun b ↦ dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inr b)) + ξ b))
    have he_prod :
        (∏ l : Fin d, (dirichletKernel (N₂ l) (g l + combine e η ξ l) -
          dirichletKernel (N₁ l) (g l + combine e η ξ l))) =
        (∏ a : ι₁, (dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inl a)) + η a) -
          dirichletKernel (2 ^ k) (g (e.symm (.inl a)) + η a))) *
        (∏ b : ι₂, dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inr b)) + ξ b)) := by
      rw [Fintype.prod_equiv e _ F (fun l ↦ by
        rcases hl : e l with a | b <;>
          simp [F, N₁, N₂, combine_apply, hl, e.symm_apply_eq.mpr hl.symm]),
        Fintype.prod_sum_type]
      simp [F]
    have hinl :
        (∏ a : ι₁, (dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inl a)) + η a) -
          dirichletKernel (2 ^ k) (g (e.symm (.inl a)) + η a))) =
        (2 : ℂ) ^ (Fintype.card ι₁ * sΔ) *
          (∏ a : ι₁, (CantorDyadicGroup.rademacher k (η a) : ℂ)) *
          (∏ a : ι₁, (CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)).indicator
            (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inl a)))) := by
      have hterm : ∀ a : ι₁,
          dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inl a)) + η a) -
            dirichletKernel (2 ^ k) (g (e.symm (.inl a)) + η a) =
          ((2 : ℂ) ^ sΔ * (CantorDyadicGroup.rademacher k (η a) : ℂ)) *
            (CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)).indicator
              (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inl a))) := fun a ↦ by
        rw [dirichletKernel_two_pow_add_sub_eq hk,
          dyadicCoset_eq_dyadicEnumCoset_of_mem (hη a), mul_assoc]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul,
        mul_comm sΔ _]
    have hinr :
        (∏ b : ι₂, dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inr b)) + ξ b)) =
        ∑ J : Finset ι₂,
          (2 : ℂ) ^ (J.card * sΔ) * (∏ b ∈ J, (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
          (2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k) *
          ((∏ b ∈ J, (CantorDyadicGroup.dyadicCoset sΔ (ξ b)).indicator
            (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inr b)))) *
          (∏ b ∈ Finset.univ \ J, (CantorDyadicGroup.dyadicCoset k (ξ b)).indicator
            (fun _ ↦ (1 : ℂ)) (g (e.symm (.inr b))))) := by
      let f₁ : ι₂ → ℂ := fun b ↦
        ((2 : ℂ) ^ sΔ * (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
          (CantorDyadicGroup.dyadicCoset sΔ (ξ b)).indicator
            (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inr b)))
      let f₀ : ι₂ → ℂ := fun b ↦
        (2 : ℂ) ^ k * (CantorDyadicGroup.dyadicCoset k (ξ b)).indicator
          (fun _ ↦ (1 : ℂ)) (g (e.symm (.inr b)))
      have hdecomp : ∀ b : ι₂,
          dirichletKernel (2 ^ k + 2 ^ sΔ) (g (e.symm (.inr b)) + ξ b) = f₁ b + f₀ b := fun b ↦ by
        have hsub := dirichletKernel_two_pow_add_sub_eq hk (g (e.symm (.inr b))) (ξ b)
        have hbase :=
          dirichletKernel_two_pow_add_eq_dyadicCoset (k := k) (g (e.symm (.inr b))) (ξ b)
        dsimp only [f₁, f₀]; linear_combination hsub + hbase
      simp_rw [hdecomp]
      rw [Finset.prod_add f₁ f₀ Finset.univ, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hcard : (Finset.univ \ J).card = Fintype.card {b : ι₂ // b ∉ J} := by
        rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
          Fintype.card_subtype_compl, Fintype.card_coe]
      have hf₁ : ∏ b ∈ J, f₁ b =
          (2 : ℂ) ^ (J.card * sΔ) * (∏ b ∈ J, (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
            ∏ b ∈ J, (CantorDyadicGroup.dyadicCoset sΔ (ξ b)).indicator
              (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inr b))) := by
        simp only [f₁, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm sΔ _]
      have hf₀ : ∏ b ∈ Finset.univ \ J, f₀ b =
          (2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k) *
            ∏ b ∈ Finset.univ \ J, (CantorDyadicGroup.dyadicCoset k (ξ b)).indicator
              (fun _ ↦ (1 : ℂ)) (g (e.symm (.inr b))) := by
        simp only [f₀, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul, mul_comm k _]
      rw [hf₁, hf₀]; ring
    rw [he_prod, hinl, hinr, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    calc _ = ((2 : ℂ) ^ (Fintype.card ι₁ * sΔ) *
            ∏ a : ι₁, (CantorDyadicGroup.rademacher k (η a) : ℂ)) *
          ((2 : ℂ) ^ (J.card * sΔ) * (∏ b ∈ J, (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
            (2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k) *
            ((∏ a : ι₁, (CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)).indicator
              (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inl a)))) *
            ((∏ b ∈ J, (CantorDyadicGroup.dyadicCoset sΔ (ξ b)).indicator
              (fun w ↦ (CantorDyadicGroup.rademacher k w : ℂ)) (g (e.symm (.inr b)))) *
            (∏ b ∈ Finset.univ \ J, (CantorDyadicGroup.dyadicCoset k (ξ b)).indicator
              (fun _ ↦ (1 : ℂ)) (g (e.symm (.inr b))))))) := by ring
      _ = _ := by dsimp only [Q_fun]; rw [splitSubEquiv_indicator_eq]
  simp_rw [hintegrand, quasimeasureStepIntegral_smul, quasimeasureStepIntegral_finset_sum]
  have hQ_eq : ∀ J : Finset ι₂,
      quasimeasureStepIntegral (generatedQuasimeasure c) K (Q_fun J) =
        (2 : ℂ) ^ (J.card * sΔ) * (∏ b ∈ J, (CantorDyadicGroup.rademacher k (ξ b) : ℂ)) *
          ((2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k) *
            quasimeasureStepIntegral (generatedQuasimeasure c) K
              ((splitCubeBox (splitSubEquiv e J) sΔ
                (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) k
                (fun b : {b : ι₂ // b ∉ J} ↦ ξ b.1)).indicator
                (fun h ↦ ∏ z : ι₁ ⊕ ↥J,
                  (CantorDyadicGroup.rademacher k
                    (h ((splitSubEquiv e J).symm (.inl z))) : ℂ)))) := fun J ↦ by
    dsimp only [Q_fun]; rw [quasimeasureStepIntegral_smul]; ring
  simp_rw [hQ_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι₂))]
  have hcard0 : Fintype.card {b : ι₂ // b ∉ (∅ : Finset ι₂)} = Fintype.card ι₂ := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_empty, Nat.sub_zero]
  have hind_eq :
      ((splitCubeBox (splitSubEquiv e ∅) sΔ
        (Sum.elim mΔ (fun b : ↥(∅ : Finset ι₂) ↦ dyadicCosetIdx sΔ (ξ b.1))) k
        (fun b : {b : ι₂ // b ∉ (∅ : Finset ι₂)} ↦ ξ b.1)).indicator
        (fun h ↦ ∏ z : ι₁ ⊕ ↥(∅ : Finset ι₂),
          (CantorDyadicGroup.rademacher k (h ((splitSubEquiv e ∅).symm (.inl z))) : ℂ))) =
      (splitCubeBox e sΔ mΔ k ξ).indicator
        (fun g ↦ ∏ a : ι₁, (CantorDyadicGroup.rademacher k (g (e.symm (.inl a))) : ℂ)) := by
    ext g
    have hbox : g ∈ splitCubeBox (splitSubEquiv e ∅) sΔ
        (Sum.elim mΔ (fun b : ↥(∅ : Finset ι₂) ↦ dyadicCosetIdx sΔ (ξ b.1))) k
        (fun b : {b : ι₂ // b ∉ (∅ : Finset ι₂)} ↦ ξ b.1) ↔
        g ∈ splitCubeBox e sΔ mΔ k ξ := by
      simp only [mem_splitCubeBox, Sum.forall, splitSubEquiv_symm_inl_inl,
        splitSubEquiv_symm_inr, Sum.elim_inl, Subtype.forall, Finset.notMem_empty,
        not_false_eq_true, forall_true_left, IsEmpty.forall_iff, and_true]
    have hprod : (∏ z : ι₁ ⊕ ↥(∅ : Finset ι₂),
        (CantorDyadicGroup.rademacher k (g ((splitSubEquiv e ∅).symm (.inl z))) : ℂ)) =
        ∏ a : ι₁, (CantorDyadicGroup.rademacher k (g (e.symm (.inl a))) : ℂ) := by
      rw [Fintype.prod_sum_type]; simp [splitSubEquiv_symm_inl_inl]
    by_cases hg : g ∈ splitCubeBox e sΔ mΔ k ξ
    · rw [Set.indicator_of_mem (hbox.mpr hg), Set.indicator_of_mem hg, hprod]
    · rw [Set.indicator_of_notMem (mt hbox.mp hg), Set.indicator_of_notMem hg]
  simp only [Finset.card_empty, zero_mul, pow_zero, Finset.prod_empty, mul_one, one_mul,
    hcard0, hind_eq]
  ring

private theorem th_2_1_fintype_type0 :
    ∀ (N : ℕ) {d : ℕ} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      [DecidableEq ι₂] [Nonempty ι₁]
      (_hcard : Fintype.card ι₂ = N)
      (e : Fin d ≃ ι₁ ⊕ ι₂) (c : WalshSeries d)
      {A : Set (DyadicVec d)} (_hA_meas : MeasurableSet A)
      (k : ℕ → ℕ) (_hk : Tendsto k atTop atTop)
      (_hconv : ∀ g ∈ A, ∃ L : ℂ,
        Tendsto (fun i : ℕ ↦ cubicPartialSum c (2 ^ k i) g) atTop (𝓝 L) ∧
        ∀ s : ℕ, Tendsto (fun i : ℕ ↦ cubicPartialSum c (2 ^ k i + 2 ^ s) g) atTop (𝓝 L))
      (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup)
      (_hslice : ∀ J : Finset ι₂,
        0 < Measure.pi (fun _ : ι₁ ⊕ J ↦ CantorDyadicGroup.haar) (sliceSet e sΔ mΔ ξ A J)),
    Tendsto (fun i : ℕ ↦
      (2 : ℂ) ^ (Fintype.card ι₂ * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox e sΔ mΔ (k i) ξ).indicator
            (fun g ↦ ∏ a : ι₁,
              (CantorDyadicGroup.rademacher (k i) (g (e.symm (.inl a))) : ℂ))))
      atTop (𝓝 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro d ι₁ ι₂ _ _ _ _ hcard e c A hA_meas k hk hconv sΔ mΔ ξ hslice
    classical
    let μ₁ := Measure.pi (fun _ : ι₁ ↦ CantorDyadicGroup.haar)
    let Δ_star : Set (ι₁ → CantorDyadicGroup) :=
      Set.univ.pi fun a ↦ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)
    let A_star : Set (ι₁ → CantorDyadicGroup) :=
      {x : ι₁ → CantorDyadicGroup |
        (∀ a : ι₁, x a ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧ combine e x ξ ∈ A}
    have hφ_cont : Continuous (fun x : ι₁ → CantorDyadicGroup ↦ combine e x ξ) :=
      continuous_pi fun l ↦ by
        rcases hl : e l with a | b
        · simpa [combine_apply, hl] using (continuous_apply a)
        · simpa [combine_apply, hl] using continuous_const
    have hΔ_meas : MeasurableSet Δ_star := MeasurableSet.univ_pi fun a ↦ by
      rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
      exact CantorDyadicGroup.measurableSet_dyadicCoset _ _
    have hA_star_meas : MeasurableSet A_star := by
      have heq : A_star = Δ_star ∩ (fun x ↦ combine e x ξ) ⁻¹' A := by
        ext x; simp [A_star, Δ_star, Set.mem_univ]
      rw [heq]; exact hΔ_meas.inter (hA_meas.preimage hφ_cont.measurable)
    have hA_star_pos : 0 < μ₁ A_star := by
      let p₀ : ι₁ ≃ ι₁ ⊕ ↥(∅ : Finset ι₂) :=
        { toFun := Sum.inl
          invFun := Sum.elim id isEmptyElim
          left_inv := fun _ ↦ rfl
          right_inv := fun z ↦ match z with
            | .inl _ => rfl
            | .inr ⟨b, hb⟩ => absurd hb (Finset.notMem_empty b) }
      let Ψ := MeasurableEquiv.piCongrLeft (fun _ ↦ CantorDyadicGroup) p₀
      have hmp := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : ι₁ ⊕ ↥(∅ : Finset ι₂) ↦ CantorDyadicGroup.haar) p₀
      have hpre : Ψ ⁻¹' sliceSet e sΔ mΔ ξ A ∅ = A_star := by
        ext x
        have hψ : ∀ a : ι₁, Ψ x (.inl a) = x a := fun a ↦ by
          change Ψ x (p₀ a) = x a; simp [Ψ, MeasurableEquiv.piCongrLeft_apply_apply]
        have hcomb : combine e (fun a ↦ Ψ x (.inl a))
            (fun b ↦ if hb : b ∈ (∅ : Finset ι₂) then Ψ x (.inr ⟨b, hb⟩) else ξ b) =
            combine e x ξ := by
          funext l; rcases hl : e l with a | b <;> simp [combine_apply, hl, hψ]
        simp only [Set.mem_preimage, sliceSet, A_star, Set.mem_ofPred_eq, hcomb]
        exact ⟨fun ⟨ha, _, hc⟩ ↦ ⟨fun a ↦ by simpa [hψ] using ha a, hc⟩,
          fun ⟨ha, hc⟩ ↦ ⟨fun a ↦ by simpa [hψ] using ha a,
            fun ⟨b, hb⟩ ↦ absurd hb (Finset.notMem_empty b), hc⟩⟩
      rw [← hpre, hmp.measure_preimage
        (measurableSet_sliceSet e hA_meas sΔ mΔ ξ ∅).nullMeasurableSet]
      exact hslice ∅
    let f : ℕ → (ι₁ → CantorDyadicGroup) → ℂ := fun i x ↦
      cubicPartialSum c (2 ^ k i + 2 ^ sΔ) (combine e x ξ) -
        cubicPartialSum c (2 ^ k i) (combine e x ξ)
    have hf_meas : ∀ i : ℕ, StronglyMeasurable (f i) := fun i ↦
      (((continuous_cubicPartialSum c _).comp hφ_cont).sub
        ((continuous_cubicPartialSum c _).comp hφ_cont)).stronglyMeasurable
    have hf_tend : ∀ᵐ x ∂μ₁, x ∈ A_star → Tendsto (fun i ↦ f i x) atTop (𝓝 (0 : ℂ)) :=
      Filter.Eventually.of_forall fun x hx ↦ by
        obtain ⟨L, hL1, hL2⟩ := hconv (combine e x ξ) hx.2
        simpa [f] using (hL2 sΔ).sub hL1
    obtain ⟨t, _, ht_meas, ht_le, ht_unif⟩ :=
      MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf_meas stronglyMeasurable_const
        hA_star_meas (measure_ne_top μ₁ A_star) hf_tend (ENNReal.half_pos hA_star_pos.ne')
    let E : Set (ι₁ → CantorDyadicGroup) := A_star \ t
    have hE_pos : 0 < μ₁ E := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      have hle : μ₁ A_star ≤ μ₁ E + μ₁ t :=
        (measure_mono (Set.subset_sdiff_union A_star t)).trans (measure_union_le E t)
      rw [h0, zero_add] at hle
      exact (hle.trans ht_le).not_gt
        (ENNReal.half_lt_self hA_star_pos.ne' (measure_ne_top μ₁ A_star))
    obtain ⟨k₁, hk₁_sΔ, hk₁⟩ :=
      lem_2_fintype sΔ mΔ (fun _ (hx : _ ∈ E) a _ ↦ hx.1.1 a)
        (hA_star_meas.diff ht_meas) hE_pos 1
    obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hk k₁)
    let δ : ℕ → (ι₁ → ZMod 2) → (ι₁ → CantorDyadicGroup) := fun r σ a ↦
      if σ a = 0 then 0 else dyadicGen r
    have hη_ex : ∀ r ≥ k₁, ∃ η ∈ Δ_star, ∀ σ : ι₁ → ZMod 2, η + δ r σ ∈ E := fun r hr ↦ by
      obtain ⟨η, hη_mem, hη_E⟩ := hk₁ (fun _ ↦ r) (fun _ ↦ hr)
      refine ⟨η, hη_mem, fun σ ↦ ?_⟩
      have hσ := hη_E (fun _ ↦ σ)
      rw [Fin.sum_univ_one] at hσ; exact hσ
    let η : ℕ → ι₁ → CantorDyadicGroup := fun i ↦
      if hi : k₁ ≤ k i then Classical.choose (hη_ex (k i) hi) else fun _ ↦ 0
    have hη_Δ : ∀ i ≥ i₁, ∀ a : ι₁, η i a ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a) :=
      fun i hi a ↦ by
        dsimp only [η]; simp only [hi₁ i hi, ↓reduceDIte]
        exact (Classical.choose_spec (hη_ex (k i) (hi₁ i hi))).1 a (Set.mem_univ a)
    have hη_E : ∀ i ≥ i₁, ∀ σ : ι₁ → ZMod 2, η i + δ (k i) σ ∈ E := fun i hi σ ↦ by
      dsimp only [η]; simp only [hi₁ i hi, ↓reduceDIte]
      exact (Classical.choose_spec (hη_ex (k i) (hi₁ i hi))).2 σ
    let T : ℕ → ℂ := fun i ↦
      ∑ σ : ι₁ → ZMod 2, (-1 : ℂ) ^ (∑ a : ι₁, (σ a).val) * f i (η i + δ (k i) σ)
    have hT_zero : Tendsto T atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε_pos
      have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι₁) := by positivity
      obtain ⟨i₂, hi₂⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp ht_unif)
        (ε / (2 : ℝ) ^ (Fintype.card ι₁)) (div_pos hε_pos hcard_pos))
      refine ⟨max i₁ i₂, fun i hi ↦ ?_⟩
      rw [dist_zero_right]
      have hnorm_le : ‖T i‖ ≤ ∑ σ : ι₁ → ZMod 2, ‖f i (η i + δ (k i) σ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
      have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ (_ : σ ∈ Finset.univ) ↦
        by simpa [dist_zero_left] using
          hi₂ i (le_trans (le_max_right _ _) hi) (η i + δ (k i) σ)
            (hη_E i (le_trans (le_max_left _ _) hi) σ))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ hcard_pos.ne'] at hlt
      exact hnorm_le.trans_lt hlt
    let Q : ℕ → ℂ := fun i ↦
      (2 : ℂ) ^ (Fintype.card ι₂ * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox e sΔ mΔ (k i) ξ).indicator
            (fun g ↦ ∏ a : ι₁,
              (CantorDyadicGroup.rademacher (k i) (g (e.symm (.inl a))) : ℂ)))
    let QJ : Finset ι₂ → ℕ → ℂ := fun J i ↦
      (2 : ℂ) ^ (Fintype.card {b : ι₂ // b ∉ J} * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox (splitSubEquiv e J) sΔ
            (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) (k i)
            (fun b : {b : ι₂ // b ∉ J} ↦ ξ b.1)).indicator
            (fun g ↦ ∏ z : ι₁ ⊕ ↥J, (CantorDyadicGroup.rademacher (k i)
              (g ((splitSubEquiv e J).symm (.inl z))) : ℂ)))
    have hQJ_zero : ∀ J ∈ Finset.univ.erase (∅ : Finset ι₂), Tendsto (QJ J) atTop (𝓝 0) := by
      intro J hJ
      have hJ_pos : 0 < J.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hJ))
      have hcard' : Fintype.card {b : ι₂ // b ∉ J} < N := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]; have := Finset.card_le_univ J; omega
      refine ih _ hcard' rfl (splitSubEquiv e J) c hA_meas k hk hconv sΔ
        (Sum.elim mΔ (fun b : ↥J ↦ dyadicCosetIdx sΔ (ξ b.1))) (fun b ↦ ξ b.1) fun J' ↦ ?_
      let K : Finset ι₂ := J ∪ J'.map ⟨Subtype.val, Subtype.val_injective⟩
      let p : ι₁ ⊕ ↥K ≃ (ι₁ ⊕ ↥J) ⊕ ↥J' :=
        { toFun := fun z ↦ match z with
            | .inl a => .inl (.inl a)
            | .inr ⟨b, hbK⟩ =>
              if hbJ : b ∈ J then .inl (.inr ⟨b, hbJ⟩)
              else .inr ⟨⟨b, hbJ⟩, by
                rcases Finset.mem_union.mp hbK with h | h
                · exact absurd h hbJ
                · obtain ⟨⟨b', _⟩, hb'J', rfl⟩ := Finset.mem_map.mp h; exact hb'J'⟩
          invFun := fun z ↦ match z with
            | .inl (.inl a) => .inl a
            | .inl (.inr ⟨b, hbJ⟩) => .inr ⟨b, Finset.mem_union_left _ hbJ⟩
            | .inr ⟨⟨b, _⟩, hbJ'⟩ => .inr ⟨b, Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨_, hbJ', rfl⟩)⟩
          left_inv := fun z ↦ by
            rcases z with a | ⟨b, hbK⟩
            · rfl
            · by_cases hbJ : b ∈ J <;> simp [hbJ]
          right_inv := fun z ↦ by
            rcases z with (a | ⟨b, hbJ⟩) | ⟨⟨b, hbJ⟩, hbJ'⟩
            · rfl
            · simp [hbJ]
            · simp [hbJ] }
      refine sliceSet_pos_of_piCongrLeft hA_meas p (fun y ↦ ?_) (fun y ↦ ?_) (hslice K)
      · funext l; rcases hl : e l with a | b
        · simp [combine_apply, hl, splitSubEquiv_apply_of_inl e J hl, p]
        · by_cases hbJ : b ∈ J
          · have hbK : b ∈ K := Finset.mem_union_left _ hbJ
            simp only [combine_apply, hl, splitSubEquiv_apply_of_inr_mem e J hl hbJ,
              Sum.elim_inl, Sum.elim_inr, p]
            split_ifs; rfl
          · by_cases hbJ' : ⟨b, hbJ⟩ ∈ J'
            · have hbK : b ∈ K :=
                Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, hbJ', rfl⟩)
              simp only [combine_apply, hl, splitSubEquiv_apply_of_inr_notMem e J hl hbJ,
                Sum.elim_inr, p]
              split_ifs; rfl
            · have hbK : b ∉ K := fun hmem ↦ by
                rcases Finset.mem_union.mp hmem with h | h
                · exact hbJ h
                · obtain ⟨⟨b', _⟩, hb'J', rfl⟩ := Finset.mem_map.mp h; exact hbJ' hb'J'
              simp [combine_apply, hl, splitSubEquiv_apply_of_inr_notMem e J hl hbJ, hbJ', hbK]
      · constructor
        · rintro ⟨ha, hbK⟩
          refine ⟨fun z ↦ ?_, fun ⟨⟨b, hbJ⟩, hbJ'⟩ ↦ ?_⟩
          · rcases z with a | ⟨b, hbJ⟩
            · exact ha a
            · simpa [p, dyadicEnumCoset_dyadicCosetIdx] using hbK ⟨b, Finset.mem_union_left _ hbJ⟩
          · exact hbK ⟨b, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, hbJ', rfl⟩)⟩
        · rintro ⟨hz, hb'⟩
          refine ⟨fun a ↦ hz (.inl a), fun ⟨b, hbK⟩ ↦ ?_⟩
          by_cases hbJ : b ∈ J
          · simpa [p, dyadicEnumCoset_dyadicCosetIdx] using hz (.inr ⟨b, hbJ⟩)
          · have hbJ' : ⟨b, hbJ⟩ ∈ J' := by
              rcases Finset.mem_union.mp hbK with h | h
              · exact absurd h hbJ
              · obtain ⟨⟨b', _⟩, hb'J', rfl⟩ := Finset.mem_map.mp h; exact hb'J'
            exact hb' ⟨⟨b, hbJ⟩, hbJ'⟩
    let C₀ : ℂ := (2 : ℂ) ^ (Fintype.card ι₁) * (2 : ℂ) ^ (Fintype.card ι₁ * sΔ)
    have hC₀_ne : C₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    have hQ_eventually : ∀ᶠ i in atTop,
        Q i = C₀⁻¹ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) * T i -
          ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
            (2 : ℂ) ^ (J.card * sΔ) *
              (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i := by
      refine eventually_atTop.mpr ⟨i₁, fun i hi ↦ ?_⟩
      have hstep := th_2_1_step4_eq e c sΔ mΔ ξ (hk₁_sΔ.trans (hi₁ i hi)) (hη_Δ i hi)
      change T i = C₀ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) *
        (Q i + ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
          (2 : ℂ) ^ (J.card * sΔ) *
            (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i) at hstep
      have hrad_sq : (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) *
          (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun a _ ↦
          by exact_mod_cast CantorDyadicGroup.rademacher_mul_self (k i) (η i a)
      have hmul := congrArg
        (C₀⁻¹ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) * ·) hstep
      have hsimp : C₀⁻¹ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) *
          (C₀ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) *
            (Q i + ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
              (2 : ℂ) ^ (J.card * sΔ) *
                (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i)) =
          Q i + ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
            (2 : ℂ) ^ (J.card * sΔ) *
              (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i := by
        calc _ = (C₀⁻¹ * C₀) *
                ((∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) *
                 (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ))) *
                (Q i + ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
                  (2 : ℂ) ^ (J.card * sΔ) *
                    (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i) := by
              ring
          _ = _ := by rw [inv_mul_cancel₀ hC₀_ne, hrad_sq, one_mul, one_mul]
      rw [hsimp] at hmul; exact eq_sub_of_add_eq hmul.symm
    have hT_part : Tendsto
        (fun i ↦ C₀⁻¹ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) * T i)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm :
          (fun i ↦ ‖C₀⁻¹ * (∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (η i a) : ℂ)) *
            T i‖) = fun i ↦ ‖C₀⁻¹‖ * ‖T i‖ := funext fun i ↦ by
        rw [norm_mul, norm_mul, norm_prod, Finset.prod_eq_one fun a _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, CantorDyadicGroup.abs_rademacher], mul_one]
      rw [hnorm]
      simpa using (tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hT_zero))
    have hJ_part : Tendsto
        (fun i ↦ ∑ J ∈ Finset.univ.erase (∅ : Finset ι₂),
          (2 : ℂ) ^ (J.card * sΔ) *
            (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i)
        atTop (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _J ∈ Finset.univ.erase (∅ : Finset ι₂), (0 : ℂ) from by simp]
      refine tendsto_finsetSum _ fun J hJ ↦ ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun i ↦ ‖(2 : ℂ) ^ (J.card * sΔ) *
          (∏ b ∈ J, (CantorDyadicGroup.rademacher (k i) (ξ b) : ℂ)) * QJ J i‖) =
          fun i ↦ (2 : ℝ) ^ (J.card * sΔ) * ‖QJ J i‖ := funext fun i ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_prod, Finset.prod_eq_one fun b _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, CantorDyadicGroup.abs_rademacher], mul_one]
        norm_num
      rw [hnorm]
      simpa using (tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp (hQJ_zero J hJ)))
    simpa using (hT_part.sub hJ_part).congr' (hQ_eventually.mono fun i hi ↦ hi.symm)

/-- `Fintype`-generalized subsequence version of nonlocal chessboard continuity along coordinate
slices (Remark 4 of `th-2-1`). -/
theorem th_2_1_fintype_subseq {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₁]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (c : WalshSeries d)
    {A : Set (DyadicVec d)} (hA_meas : MeasurableSet A)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hconv : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun i : ℕ ↦ cubicPartialSum c (2 ^ k i) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun i : ℕ ↦ cubicPartialSum c (2 ^ k i + 2 ^ s) g) atTop (𝓝 L))
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup)
    (hslice : ∀ J : Finset ι₂,
      0 < Measure.pi (fun _ : ι₁ ⊕ J ↦ CantorDyadicGroup.haar)
        {y : ι₁ ⊕ J → CantorDyadicGroup |
          (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
          (∀ b : J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
          combine e (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A}) :
    Tendsto (fun i : ℕ ↦
      (2 : ℂ) ^ (Fintype.card ι₂ * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox e sΔ mΔ (k i) ξ).indicator
            (fun g ↦ ∏ a : ι₁,
              (CantorDyadicGroup.rademacher (k i) (g (e.symm (.inl a))) : ℂ))))
      atTop (𝓝 0) := by
  classical
  let p₁ : ι₁ ≃ Fin (Fintype.card ι₁) := Fintype.equivFin ι₁
  let p₂ : ι₂ ≃ Fin (Fintype.card ι₂) := Fintype.equivFin ι₂
  have : Nonempty (Fin (Fintype.card ι₁)) := ⟨p₁ (Classical.arbitrary ι₁)⟩
  let e₀ : Fin d ≃ Fin (Fintype.card ι₁) ⊕ Fin (Fintype.card ι₂) :=
    e.trans (Equiv.sumCongr p₁ p₂)
  let mΔ₀ : Fin (Fintype.card ι₁) → Fin (2 ^ sΔ) := mΔ ∘ p₁.symm
  let ξ₀ : Fin (Fintype.card ι₂) → CantorDyadicGroup := ξ ∘ p₂.symm
  have hgoal := th_2_1_fintype_type0 (Fintype.card ι₂) (Fintype.card_fin _) e₀ c hA_meas k hk
      hconv sΔ mΔ₀ ξ₀ fun J₀ ↦ by
    let J : Finset ι₂ := J₀.map p₂.symm.toEmbedding
    let p : ι₁ ⊕ ↥J ≃ Fin (Fintype.card ι₁) ⊕ ↥J₀ :=
      { toFun := fun z ↦ match z with
          | .inl a => .inl (p₁ a)
          | .inr ⟨b, hb⟩ => .inr ⟨p₂ b, by
              obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_map.mp hb; simpa [← hb_eq] using hb₀⟩
        invFun := fun z ↦ match z with
          | .inl a₀ => .inl (p₁.symm a₀)
          | .inr ⟨b₀, hb₀⟩ => .inr ⟨p₂.symm b₀, Finset.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩
        left_inv := fun z ↦ by rcases z with a | ⟨b, hb⟩ <;> simp
        right_inv := fun z ↦ by rcases z with a₀ | ⟨b₀, hb₀⟩ <;> simp }
    refine sliceSet_pos_of_piCongrLeft hA_meas p (fun y ↦ ?_) (fun y ↦ ?_) (hslice J)
    · funext l; rcases hl : e l with a | b
      · simp [e₀, combine_apply, hl, p]
      · by_cases hbJ₀ : p₂ b ∈ J₀
        · have hbJ : b ∈ J := Finset.mem_map.mpr ⟨p₂ b, hbJ₀, by simp⟩
          simp [e₀, combine_apply, hl, hbJ₀, hbJ, p]
        · have hbJ : b ∉ J := fun hmem ↦ by
            obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_map.mp hmem
            exact hbJ₀ (by simpa [← hb_eq] using hb₀)
          simp [e₀, combine_apply, hl, hbJ₀, hbJ, ξ₀]
    · constructor
      · rintro ⟨ha, hb⟩
        refine ⟨fun a₀ ↦ ha (p₁.symm a₀), fun ⟨b₀, hb₀⟩ ↦ ?_⟩
        simpa [p, ξ₀] using hb ⟨p₂.symm b₀, Finset.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩
      · rintro ⟨ha₀, hb₀⟩
        refine ⟨fun a ↦ by simpa [mΔ₀, p] using ha₀ (p₁ a), fun ⟨b, hb⟩ ↦ ?_⟩
        obtain ⟨b₀, hb₀', rfl⟩ := Finset.mem_map.mp hb
        simpa [ξ₀, p] using hb₀ ⟨b₀, hb₀'⟩
  have heq :
      (fun i : ℕ ↦ (2 : ℂ) ^ (Fintype.card (Fin (Fintype.card ι₂)) * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox e₀ sΔ mΔ₀ (k i) ξ₀).indicator (fun g ↦ ∏ a₀ : Fin (Fintype.card ι₁),
            (CantorDyadicGroup.rademacher (k i) (g (e₀.symm (.inl a₀))) : ℂ)))) =
      (fun i : ℕ ↦ (2 : ℂ) ^ (Fintype.card ι₂ * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox e sΔ mΔ (k i) ξ).indicator
            (fun g ↦ ∏ a : ι₁,
              (CantorDyadicGroup.rademacher (k i) (g (e.symm (.inl a))) : ℂ)))) := by
    funext i
    have hbox : splitCubeBox e₀ sΔ mΔ₀ (k i) ξ₀ = splitCubeBox e sΔ mΔ (k i) ξ := by
      ext g; simp only [mem_splitCubeBox]
      exact and_congr
        ⟨fun h a ↦ by simpa [e₀, mΔ₀] using h (p₁ a),
         fun h a₀ ↦ by simpa [e₀, mΔ₀] using h (p₁.symm a₀)⟩
        ⟨fun h b ↦ by simpa [e₀, ξ₀] using h (p₂ b),
         fun h b₀ ↦ by simpa [e₀, ξ₀] using h (p₂.symm b₀)⟩
    have hprod : ∀ g : DyadicVec d,
        (∏ a₀ : Fin (Fintype.card ι₁),
          (CantorDyadicGroup.rademacher (k i) (g (e₀.symm (.inl a₀))) : ℂ)) =
        ∏ a : ι₁, (CantorDyadicGroup.rademacher (k i) (g (e.symm (.inl a))) : ℂ) := fun g ↦
      Fintype.prod_equiv p₁.symm _ _ fun a₀ ↦ by simp [e₀]
    simp_rw [hbox, hprod, Fintype.card_fin]
  exact heq ▸ hgoal

/-- `Fintype`-generalized nonlocal chessboard continuity along coordinate slices (`th-2-1`). -/
theorem th_2_1_fintype {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₁]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (c : WalshSeries d)
    {A : Set (DyadicVec d)} (hA_meas : MeasurableSet A)
    (hconv : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun k : ℕ ↦ cubicPartialSum c (2 ^ k) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun k : ℕ ↦ cubicPartialSum c (2 ^ k + 2 ^ s) g) atTop (𝓝 L))
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup)
    (hslice : ∀ J : Finset ι₂,
      0 < Measure.pi (fun _ : ι₁ ⊕ J ↦ CantorDyadicGroup.haar)
        {y : ι₁ ⊕ J → CantorDyadicGroup |
          (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
          (∀ b : J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
          combine e (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A}) :
    Tendsto (fun k : ℕ ↦
      (2 : ℂ) ^ (Fintype.card ι₂ * k) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k + 1))
          ((splitCubeBox e sΔ mΔ k ξ).indicator
            (fun g ↦ ∏ a : ι₁, (CantorDyadicGroup.rademacher k (g (e.symm (.inl a))) : ℂ))))
      atTop (𝓝 0) :=
  th_2_1_fintype_subseq e c hA_meas id tendsto_id hconv sΔ mΔ ξ hslice

/-- Nonlocal chessboard continuity of `generatedQuasimeasure c` along slices of a Borel set `A`
on which the `2^k + 2^s` and `2^k` cubic partial sums converge to the same limit (`th-2-1`). -/
theorem th_2_1 {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (c : WalshSeries d) {A : Set (DyadicVec d)} (hA_meas : MeasurableSet A)
    (_hA_pos : 0 < dyadicVecHaar d A)
    (hconv : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun k : ℕ ↦ cubicPartialSum c (2 ^ k) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun k : ℕ ↦ cubicPartialSum c (2 ^ k + 2 ^ s) g) atTop (𝓝 L))
    (sΔ : ℕ) (mΔ : Fin (d - m) → Fin (2 ^ sΔ)) (ξ : Fin m → CantorDyadicGroup)
    (hslice : ∀ J : Finset (Fin m),
      0 < Measure.pi (fun _ : Fin (d - m) ⊕ J ↦ CantorDyadicGroup.haar)
        {y : Fin (d - m) ⊕ J → CantorDyadicGroup |
          (∀ a : Fin (d - m), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
          (∀ b : J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
          combine e (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A}) :
    Tendsto (fun k : ℕ ↦
      (2 : ℂ) ^ (m * k) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k + 1))
          ((splitCubeBox e sΔ mΔ k ξ).indicator
            (fun g ↦ ∏ a : Fin (d - m),
              (CantorDyadicGroup.rademacher k (g (e.symm (.inl a))) : ℂ))))
      atTop (𝓝 0) := by
  have : Nonempty (Fin (d - m)) := ⟨⟨0, Nat.sub_pos_of_lt hm⟩⟩
  simpa only [Fintype.card_fin] using th_2_1_fintype e c hA_meas hconv sΔ mΔ ξ hslice

/-- Remark 4 (`Kazakova.tex:808–812`): subsequence variant of `th_2_1` for any `k : ℕ → ℕ` with
`Tendsto k atTop atTop`, assuming convergence along the subsequence `k i` in both the hypothesis
and conclusion. -/
theorem th_2_1_subseq {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (c : WalshSeries d) {A : Set (DyadicVec d)} (hA_meas : MeasurableSet A)
    (hA_pos : 0 < dyadicVecHaar d A)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hconv : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun i : ℕ ↦ cubicPartialSum c (2 ^ k i) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun i : ℕ ↦ cubicPartialSum c (2 ^ k i + 2 ^ s) g) atTop (𝓝 L))
    (sΔ : ℕ) (mΔ : Fin (d - m) → Fin (2 ^ sΔ)) (ξ : Fin m → CantorDyadicGroup)
    (hslice : ∀ J : Finset (Fin m),
      0 < Measure.pi (fun _ : Fin (d - m) ⊕ J ↦ CantorDyadicGroup.haar)
        {y : Fin (d - m) ⊕ J → CantorDyadicGroup |
          (∀ a : Fin (d - m), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
          (∀ b : J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
          combine e (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A}) :
    Tendsto (fun i : ℕ ↦
      (2 : ℂ) ^ (m * k i) *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max sΔ (k i + 1))
          ((splitCubeBox e sΔ mΔ (k i) ξ).indicator
            (fun g ↦ ∏ a : Fin (d - m),
              (CantorDyadicGroup.rademacher (k i) (g (e.symm (.inl a))) : ℂ))))
      atTop (𝓝 0) := by
  let _ := hA_pos
  have : Nonempty (Fin (d - m)) := ⟨⟨0, Nat.sub_pos_of_lt hm⟩⟩
  simpa only [Fintype.card_fin] using
    th_2_1_fintype_subseq e c hA_meas k hk hconv sΔ mΔ ξ hslice

/-! ### Plane closedness and slice-positivity (`exmpl`) -/

/-- Any coset `dyadicSetCoset E x` of a closed set `E ⊆ DyadicVec d` is closed. -/
theorem dyadicSetCoset_isClosed {d : ℕ} {E : Set (DyadicVec d)} (hE : IsClosed E)
    (x : DyadicVec d) : IsClosed (dyadicSetCoset E x) := by
  have heq : dyadicSetCoset E x = (fun g : DyadicVec d ↦ g + x) ⁻¹' E := by ext g; simp
  rw [heq]; exact hE.preimage (continuous_id.add continuous_const)

/-- Any coset `dyadicSetCoset E x` of a closed set `E ⊆ DyadicVec d` is Borel measurable. -/
theorem dyadicSetCoset_measurableSet {d : ℕ} {E : Set (DyadicVec d)} (hE : IsClosed E)
    (x : DyadicVec d) : MeasurableSet (dyadicSetCoset E x) :=
  (dyadicSetCoset_isClosed hE x).measurableSet

/-- Every coordinate-parallel dyadic plane `dyadicPlaneP e` is closed in `DyadicVec d`. -/
theorem dyadicPlaneP_isClosed {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    IsClosed (dyadicPlaneP e) := by
  have heq : dyadicPlaneP e =
      ⋂ a : Fin (d - m), {g : DyadicVec d | g (e.symm (.inl a)) = 0} := by ext g; simp
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_eq (continuous_apply (e.symm (.inl a))) continuous_const

/-- Every diagonal dyadic plane `dyadicPlaneD e` is closed in `DyadicVec d`. -/
theorem dyadicPlaneD_isClosed {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    IsClosed (dyadicPlaneD e) := by
  have heq : dyadicPlaneD e = ⋂ (a : Fin (d - m)) (b : Fin (d - m)),
      {g : DyadicVec d | g (e.symm (.inl a)) = g (e.symm (.inl b))} := by ext g; simp
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_eq (continuous_apply _) (continuous_apply _)

/-- Every shifted contraction plane `dyadicPlaneQ e q` is closed in `DyadicVec d`. -/
theorem dyadicPlaneQ_isClosed {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (q : Fin (d - m) → ℕ) : IsClosed (dyadicPlaneQ e q) := by
  by_cases hdm : 0 < d - m
  · have heq : dyadicPlaneQ e q = ⋂ (a : Fin (d - m)) (b : Fin (d - m)) (_ : q a ≤ q b) (k : ℕ),
        {g : DyadicVec d |
          g (e.symm (.inl a)) (k + (q b - q a)) = g (e.symm (.inl b)) k} := by
      ext g; rw [mem_dyadicPlaneQ_iff hdm e q g]; simp [mem_contraction]
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun k ↦ isClosed_eq
        ((CantorDyadicGroup.continuous_apply _).comp (continuous_apply _))
        ((CantorDyadicGroup.continuous_apply _).comp (continuous_apply _))
  · have : IsEmpty (Fin (d - m)) := ⟨fun a ↦ absurd a.isLt (by omega)⟩
    have huniv : dyadicPlaneQ e q = Set.univ := by
      ext g; simp [dyadicPlaneQ_def, Set.iInter_of_empty]
    rw [huniv]; exact isClosed_univ

private theorem contraction_finite (r : ℕ) (w : CantorDyadicGroup) :
    (contraction r w).Finite := by
  let proj : ↥(contraction r w) → (Fin r → ZMod 2) := fun u i ↦ u.1 i.val
  have hinj : Function.Injective proj := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h; ext i
    by_cases hi : i < r
    · exact congrFun h ⟨i, hi⟩
    · rw [show i = (i - r) + r by omega]
      exact ((mem_contraction.mp hu₁) (i - r)).trans ((mem_contraction.mp hu₂) (i - r)).symm
  have : Finite ↥(contraction r w) := Finite.of_injective proj hinj
  exact Set.toFinite _

private theorem contraction_preimage_finite (r : ℕ) (w : CantorDyadicGroup) :
    {u : CantorDyadicGroup | w ∈ contraction r u}.Finite := by
  refine (Set.finite_singleton (CantorDyadicGroup.ofSeq fun k ↦ w (k + r))).subset fun u hu ↦ ?_
  rw [Set.mem_singleton_iff]; ext k; exact ((mem_contraction.mp hu) k).symm

private theorem measure_pi_slice_null_of_section_null {d : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₂] (e' : Fin d ≃ ι₁ ⊕ ι₂)
    (T : Set (DyadicVec d)) (hT : MeasurableSet T) (i₀ : ι₁)
    (hnull : ∀ g₀ : DyadicVec d,
      CantorDyadicGroup.haar {u : CantorDyadicGroup |
        Function.update g₀ (e'.symm (.inl i₀)) u ∈ T} = 0)
    (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : ι₁ ⊕ ↥J → CantorDyadicGroup |
        combine e' (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ T} = 0 := by
  classical
  let κ := ι₁ ⊕ ↥J; let p₀ : κ := .inl i₀; let j₀ : Fin d := e'.symm (.inl i₀)
  let p : κ → Prop := (· ≠ p₀)
  let S : Set (κ → CantorDyadicGroup) :=
    {y | combine e' (fun a ↦ y (.inl a))
      (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ T}
  have hS_meas : MeasurableSet S := hT.preimage (continuous_sliceCombine e' ξ J).measurable
  let Φ₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ CantorDyadicGroup) p
  have hmp₁ := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : κ ↦ CantorDyadicGroup.haar) p
  let : Unique {k : κ // ¬ p k} :=
    ⟨⟨p₀, not_not.mpr rfl⟩, fun ⟨k, hk⟩ ↦ Subtype.ext (not_ne_iff.mp hk)⟩
  let Φ₂ := MeasurableEquiv.funUnique {k : κ // ¬ p k} CantorDyadicGroup
  have hmp₂ := MeasureTheory.measurePreserving_funUnique CantorDyadicGroup.haar {k : κ // ¬ p k}
  rw [← hmp₁.symm.measure_preimage hS_meas.nullMeasurableSet]
  refine MeasureTheory.Measure.measure_prod_null_of_ae_null
    (hS_meas.preimage Φ₁.symm.measurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpre_meas : MeasurableSet (Prod.mk x ⁻¹' (Φ₁.symm ⁻¹' S)) :=
    (hS_meas.preimage Φ₁.symm.measurable).preimage measurable_prodMk_left
  have hpi_eq := congrArg
    (fun inst ↦ @Measure.pi {k : κ // ¬ p k} (fun _ ↦ CantorDyadicGroup) inst
      (fun _ ↦ inferInstance) (fun _ ↦ CantorDyadicGroup.haar))
    (Subsingleton.elim (Subtype.fintype fun k ↦ ¬ p k) Unique.fintype)
  dsimp only [Pi.zero_apply]
  rw [hpi_eq]
  trans CantorDyadicGroup.haar (Φ₂.symm ⁻¹' (Prod.mk x ⁻¹' (Φ₁.symm ⁻¹' S)))
  · exact (hmp₂.symm.measure_preimage hpre_meas.nullMeasurableSet).symm
  let y₀ : κ → CantorDyadicGroup := fun k ↦ if h : k = p₀ then 0 else x ⟨k, h⟩
  let g₀ : DyadicVec d := combine e' (fun a ↦ y₀ (.inl a))
    (fun b ↦ if hb : b ∈ J then y₀ (.inr ⟨b, hb⟩) else ξ b)
  have hsec_eq : Φ₂.symm ⁻¹' (Prod.mk x ⁻¹' (Φ₁.symm ⁻¹' S)) =
      {u : CantorDyadicGroup | Function.update g₀ j₀ u ∈ T} := by
    ext u
    have hy_eq : Φ₁.symm (x, Φ₂.symm u) = Function.update y₀ p₀ u := by
      ext k; by_cases hk : k = p₀ <;> simp [Φ₁, Φ₂, p, hk, y₀]
    have hcomb_eq :
        combine e' (fun a ↦ Function.update y₀ p₀ u (.inl a))
          (fun b ↦ if hb : b ∈ J then Function.update y₀ p₀ u (.inr ⟨b, hb⟩) else ξ b) =
        Function.update g₀ j₀ u := by
      ext l; by_cases hl : l = j₀
      · subst hl; simp [j₀, p₀, combine_apply]
      · have hne_inl : e' l ≠ .inl i₀ := fun heq ↦ hl (e'.symm_apply_eq.mpr heq.symm).symm
        rcases he' : e' l with a | b
        · have ha : (.inl a : κ) ≠ p₀ := fun h ↦ hne_inl (by rw [he']; exact Sum.inl.inj h ▸ rfl)
          simp [g₀, combine_apply, he', Function.update_of_ne hl, Function.update_of_ne ha]
        · by_cases hb : b ∈ J
          · simp [g₀, combine_apply, he', hb, p₀, Function.update_of_ne hl]
          · simp [g₀, combine_apply, he', hb, Function.update_of_ne hl]
    change Φ₁.symm (x, Φ₂.symm u) ∈ S ↔ _
    rw [hy_eq]; simp only [S, Set.mem_ofPred_eq, hcomb_eq]
  rw [hsec_eq]; exact hnull g₀

private theorem slice_pos_of_section_null {d : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₂] (e' : Fin d ≃ ι₁ ⊕ ι₂)
    (T : Set (DyadicVec d)) (hT : MeasurableSet T) (i₀ : ι₁)
    (hnull : ∀ g₀ : DyadicVec d,
      CantorDyadicGroup.haar {u : CantorDyadicGroup |
        Function.update g₀ (e'.symm (.inl i₀)) u ∈ T} = 0)
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    0 < Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
      (sliceSet e' sΔ mΔ ξ Tᶜ J) := by
  let μ := Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
  let Box : Set (ι₁ ⊕ ↥J → CantorDyadicGroup) :=
    Set.univ.pi (Sum.elim (fun a ↦ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a))
      (fun b : ↥J ↦ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)))
  let S_T : Set (ι₁ ⊕ ↥J → CantorDyadicGroup) :=
    {y | combine e' (fun a ↦ y (.inl a))
      (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ T}
  have hBox_pos : 0 < μ Box := by
    rw [Measure.pi_pi]
    have hprod : (∏ k : ι₁ ⊕ ↥J, CantorDyadicGroup.haar
        (Sum.elim (fun a ↦ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a))
          (fun b : ↥J ↦ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) k)) =
        ∏ _k : ι₁ ⊕ ↥J, (2 : ℝ≥0∞)⁻¹ ^ sΔ :=
      Finset.prod_congr rfl fun k _ ↦ by
        cases k with
        | inl a =>
          simp [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset,
            CantorDyadicGroup.haar_dyadicCoset]
        | inr b => simp [CantorDyadicGroup.haar_dyadicCoset]
    rw [hprod, Finset.prod_const]
    exact ENNReal.pow_pos (ENNReal.pow_pos (by simp) _) _
  have hdiff_eq : sliceSet e' sΔ mΔ ξ Tᶜ J = Box \ S_T := by
    ext y; simp only [sliceSet, Box, S_T, Set.mem_sdiff, Set.mem_univ_pi, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]; tauto
  rw [hdiff_eq, measure_sdiff_null (measure_pi_slice_null_of_section_null e' T hT i₀ hnull ξ J)]
  exact hBox_pos

private theorem dyadicVecHaar_compl_pos_of_section_null {d : ℕ}
    (T : Set (DyadicVec d)) (hT : MeasurableSet T) (j₀ : Fin d)
    (hnull : ∀ g₀ : DyadicVec d,
      CantorDyadicGroup.haar {u : CantorDyadicGroup | Function.update g₀ j₀ u ∈ T} = 0) :
    0 < dyadicVecHaar d Tᶜ := by
  let e' : Fin d ≃ Fin d ⊕ Fin 0 := (Equiv.sumEmpty (Fin d) (Fin 0)).symm
  let p₀ : Fin d ≃ Fin d ⊕ ↥(∅ : Finset (Fin 0)) :=
    { toFun := Sum.inl
      invFun := Sum.elim id isEmptyElim
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ match z with
        | .inl _ => rfl
        | .inr ⟨b, hb⟩ => absurd hb (Finset.notMem_empty b) }
  let Φ := MeasurableEquiv.piCongrLeft (fun _ ↦ CantorDyadicGroup) p₀
  have hmp : MeasurePreserving Φ (dyadicVecHaar d)
      (Measure.pi (fun _ : Fin d ⊕ ↥(∅ : Finset (Fin 0)) ↦ CantorDyadicGroup.haar)) := by
    rw [dyadicVecHaar_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ CantorDyadicGroup.haar) p₀
  let S₀ : Set (Fin d ⊕ ↥(∅ : Finset (Fin 0)) → CantorDyadicGroup) :=
    {y | combine e' (fun a ↦ y (.inl a))
      (fun b ↦ if hb : b ∈ (∅ : Finset (Fin 0)) then y (.inr ⟨b, hb⟩) else 0) ∈ T}
  have hΦ_eq : ∀ g : DyadicVec d,
      combine e' (fun a ↦ Φ g (.inl a))
        (fun b ↦ if hb : b ∈ (∅ : Finset (Fin 0)) then Φ g (.inr ⟨b, hb⟩) else 0) = g :=
    fun g ↦ funext fun l ↦ by
      have hψ : Φ g (.inl l) = g l := by
        change Φ g (p₀ l) = g l; simp [Φ, MeasurableEquiv.piCongrLeft_apply_apply]
      simpa [e', combine_apply] using hψ
  have hpre : Φ ⁻¹' S₀ = T := by
    ext g; simp only [Set.mem_preimage, S₀, Set.mem_ofPred_eq, hΦ_eq]
  have hS₀_meas : MeasurableSet S₀ := hT.preimage (continuous_sliceCombine e' 0 ∅).measurable
  have hS₀_null : Measure.pi (fun _ : Fin d ⊕ ↥(∅ : Finset (Fin 0)) ↦ CantorDyadicGroup.haar)
      S₀ = 0 :=
    measure_pi_slice_null_of_section_null e' T hT j₀ (by simpa [e'] using hnull) 0 ∅
  have hT_null : dyadicVecHaar d T = 0 := by
    rw [← hpre, hmp.measure_preimage hS₀_meas.nullMeasurableSet]; exact hS₀_null
  rw [measure_compl hT (measure_ne_top _ _), hT_null, tsub_zero, measure_univ]
  exact zero_lt_one

private theorem planeP_section_null {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (x : DyadicVec d) (a₀ : Fin (d - m)) (g₀ : DyadicVec d) :
    CantorDyadicGroup.haar {u : CantorDyadicGroup |
      Function.update g₀ (e.symm (.inl a₀)) u ∈ dyadicSetCoset (dyadicPlaneP e) x} = 0 := by
  refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton (x (e.symm (.inl a₀))))
  rw [Set.mem_ofPred_eq, mem_dyadicSetCoset, mem_dyadicPlaneP] at hu
  have ha := hu a₀; rw [Pi.add_apply, Function.update_self] at ha
  simpa [add_assoc] using congrArg (· + x (e.symm (.inl a₀))) ha

private theorem planeD_section_null {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) (a₀ : Fin (d - m)) (g₀ : DyadicVec d) :
    CantorDyadicGroup.haar {u : CantorDyadicGroup |
      Function.update g₀ (e.symm (.inl a₀)) u ∈ dyadicSetCoset (dyadicPlaneD e) x} = 0 := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin (d - m), a₁ ≠ a₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin (d - m)) = a₀
    · exact ⟨⟨1, by omega⟩, fun heq ↦ by
        have := congrArg Fin.val (heq.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hne : e.symm (.inl a₁) ≠ e.symm (.inl a₀) := fun heq ↦
    ha₁ (Sum.inl.inj (e.symm.injective heq))
  let v := g₀ (e.symm (.inl a₁)) + x (e.symm (.inl a₁)) + x (e.symm (.inl a₀))
  refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton v)
  rw [Set.mem_ofPred_eq, mem_dyadicSetCoset, mem_dyadicPlaneD] at hu
  have hab := hu a₀ a₁
  rw [Pi.add_apply, Pi.add_apply, Function.update_self, Function.update_of_ne hne] at hab
  simpa [v, add_assoc] using congrArg (· + x (e.symm (.inl a₀))) hab

private theorem planeQ_section_null {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (q : Fin (d - m) → ℕ) (x : DyadicVec d)
    (a₀ : Fin (d - m)) (g₀ : DyadicVec d) :
    CantorDyadicGroup.haar {u : CantorDyadicGroup |
      Function.update g₀ (e.symm (.inl a₀)) u ∈ dyadicSetCoset (dyadicPlaneQ e q) x} = 0 := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin (d - m), a₁ ≠ a₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin (d - m)) = a₀
    · exact ⟨⟨1, by omega⟩, fun heq ↦ by
        have := congrArg Fin.val (heq.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hne : e.symm (.inl a₁) ≠ e.symm (.inl a₀) := fun heq ↦
    ha₁ (Sum.inl.inj (e.symm.injective heq))
  have hdm : 0 < d - m := by omega
  let S := {u : CantorDyadicGroup |
    Function.update g₀ (e.symm (.inl a₀)) u ∈ dyadicSetCoset (dyadicPlaneQ e q) x}
  have hfin : S.Finite := by
    let w := g₀ (e.symm (.inl a₁)) + x (e.symm (.inl a₁))
    rcases le_total (q a₀) (q a₁) with hle | hle
    · refine ((contraction_finite (q a₁ - q a₀) w).preimage
        (add_left_injective (x (e.symm (.inl a₀)))).injOn).subset fun u hu ↦ ?_
      rw [Set.mem_ofPred_eq, mem_dyadicSetCoset, mem_dyadicPlaneQ_iff hdm e q] at hu
      simpa [w, Function.update_self, Function.update_of_ne hne] using hu a₀ a₁ hle
    · refine ((contraction_preimage_finite (q a₀ - q a₁) w).preimage
        (add_left_injective (x (e.symm (.inl a₀)))).injOn).subset fun u hu ↦ ?_
      rw [Set.mem_ofPred_eq, mem_dyadicSetCoset, mem_dyadicPlaneQ_iff hdm e q] at hu
      simpa [w, Function.update_self, Function.update_of_ne hne] using hu a₁ a₀ hle
  exact hfin.measure_zero CantorDyadicGroup.haar

/-- Every slice of `(dyadicSetCoset (dyadicPlaneP e) x)ᶜ` along any split `e'` having at least
one `e.symm (.inl a₀)` coordinate in `ι₁` has positive product Haar measure (`exmpl`). -/
theorem dyadicPlaneP_slice_pos {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂] (e' : Fin d ≃ ι₁ ⊕ ι₂)
    (a₀ : Fin (d - m)) (i₀ : ι₁) (hcoord : e.symm (.inl a₀) = e'.symm (.inl i₀))
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    0 < Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : ι₁ ⊕ ↥J → CantorDyadicGroup |
        (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e' (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (dyadicPlaneP e) x)ᶜ} :=
  slice_pos_of_section_null e' _ (dyadicSetCoset_measurableSet (dyadicPlaneP_isClosed e) x) i₀
    (fun g₀ ↦ by simpa [← hcoord] using planeP_section_null e x a₀ g₀) sΔ mΔ ξ J

/-- Every slice of `(dyadicSetCoset (dyadicPlaneD e) x)ᶜ` along any split `e'` having at least
one `e.symm (.inl a₀)` coordinate in `ι₁` has positive product Haar measure (`exmpl`). -/
theorem dyadicPlaneD_slice_pos {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂] (e' : Fin d ≃ ι₁ ⊕ ι₂)
    (a₀ : Fin (d - m)) (i₀ : ι₁) (hcoord : e.symm (.inl a₀) = e'.symm (.inl i₀))
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    0 < Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : ι₁ ⊕ ↥J → CantorDyadicGroup |
        (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e' (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (dyadicPlaneD e) x)ᶜ} :=
  slice_pos_of_section_null e' _ (dyadicSetCoset_measurableSet (dyadicPlaneD_isClosed e) x) i₀
    (fun g₀ ↦ by simpa [← hcoord] using planeD_section_null hm e x a₀ g₀) sΔ mΔ ξ J

/-- Every slice of `(dyadicSetCoset (dyadicPlaneQ e q) x)ᶜ` along any split `e'` having at least
one `e.symm (.inl a₀)` coordinate in `ι₁` has positive product Haar measure (`exmpl`). -/
theorem dyadicPlaneQ_slice_pos {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (q : Fin (d - m) → ℕ) (x : DyadicVec d)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂] (e' : Fin d ≃ ι₁ ⊕ ι₂)
    (a₀ : Fin (d - m)) (i₀ : ι₁) (hcoord : e.symm (.inl a₀) = e'.symm (.inl i₀))
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    0 < Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : ι₁ ⊕ ↥J → CantorDyadicGroup |
        (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e' (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (dyadicPlaneQ e q) x)ᶜ} :=
  slice_pos_of_section_null e' _ (dyadicSetCoset_measurableSet (dyadicPlaneQ_isClosed e q) x) i₀
    (fun g₀ ↦ by simpa [← hcoord] using planeQ_section_null hm e q x a₀ g₀) sΔ mΔ ξ J

/-- Fixed-partition specialization of Example 1 (`exmpl`) for `P_m` (`e' = e`), requiring no
auxiliary coordinate-overlap hypothesis when `m < d`. -/
theorem dyadicPlaneP_slice_pos_self {d m : ℕ} (hm : m < d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d)
    (sΔ : ℕ) (mΔ : Fin (d - m) → Fin (2 ^ sΔ))
    (ξ : Fin m → CantorDyadicGroup) (J : Finset (Fin m)) :
    0 < Measure.pi (fun _ : Fin (d - m) ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : Fin (d - m) ⊕ ↥J → CantorDyadicGroup |
        (∀ a : Fin (d - m), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (dyadicPlaneP e) x)ᶜ} :=
  dyadicPlaneP_slice_pos e x e ⟨0, Nat.sub_pos_of_lt hm⟩ ⟨0, Nat.sub_pos_of_lt hm⟩ rfl
    sΔ mΔ ξ J

/-- Fixed-partition specialization of Example 1 (`exmpl`) for `D_m` (`e' = e`), requiring no
auxiliary coordinate-overlap hypothesis when `m + 2 ≤ d`. -/
theorem dyadicPlaneD_slice_pos_self {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d)
    (sΔ : ℕ) (mΔ : Fin (d - m) → Fin (2 ^ sΔ))
    (ξ : Fin m → CantorDyadicGroup) (J : Finset (Fin m)) :
    0 < Measure.pi (fun _ : Fin (d - m) ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : Fin (d - m) ⊕ ↥J → CantorDyadicGroup |
        (∀ a : Fin (d - m), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (dyadicPlaneD e) x)ᶜ} :=
  dyadicPlaneD_slice_pos hm e x e ⟨0, by omega⟩ ⟨0, by omega⟩ rfl sΔ mΔ ξ J

/-- Fixed-partition specialization of Example 1 (`exmpl`) for `Q_{m,q}` (`e' = e`), requiring no
auxiliary coordinate-overlap hypothesis when `m + 2 ≤ d`. -/
theorem dyadicPlaneQ_slice_pos_self {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (q : Fin (d - m) → ℕ) (x : DyadicVec d)
    (sΔ : ℕ) (mΔ : Fin (d - m) → Fin (2 ^ sΔ))
    (ξ : Fin m → CantorDyadicGroup) (J : Finset (Fin m)) :
    0 < Measure.pi (fun _ : Fin (d - m) ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : Fin (d - m) ⊕ ↥J → CantorDyadicGroup |
        (∀ a : Fin (d - m), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (dyadicPlaneQ e q) x)ᶜ} :=
  dyadicPlaneQ_slice_pos hm e q x e ⟨0, by omega⟩ ⟨0, by omega⟩ rfl sΔ mΔ ξ J

/-- Counterexample showing Example 1 (`exmpl`, `(3.7)`) fails when `e'` swaps blocks relative to
`e` (`d = 2`, `m = 1`, `J = ∅`, `ξ = 0`, `E = dyadicPlaneP e`): the slice plane coincides with
`P_1`, so the slice measure outside `P_1` is `0`. -/
theorem exmpl_disjoint_split_counterexample (e : Fin 2 ≃ Fin (2 - 1) ⊕ Fin 1)
    (sΔ : ℕ) (mΔ : Fin 1 → Fin (2 ^ sΔ)) :
    Measure.pi (fun _ : Fin 1 ⊕ ↥(∅ : Finset (Fin (2 - 1))) ↦ CantorDyadicGroup.haar)
      {y : Fin 1 ⊕ ↥(∅ : Finset (Fin (2 - 1))) → CantorDyadicGroup |
        (∀ a : Fin 1, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥(∅ : Finset (Fin (2 - 1))),
          y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (0 : CantorDyadicGroup)) ∧
        combine (e.trans (Equiv.sumComm (Fin (2 - 1)) (Fin 1))) (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ (∅ : Finset (Fin (2 - 1))) then y (.inr ⟨b, hb⟩) else 0) ∈
          (dyadicSetCoset (dyadicPlaneP e) 0)ᶜ} = 0 := by
  have hempty :
      {y : Fin 1 ⊕ ↥(∅ : Finset (Fin (2 - 1))) → CantorDyadicGroup |
        (∀ a : Fin 1, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥(∅ : Finset (Fin (2 - 1))),
          y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (0 : CantorDyadicGroup)) ∧
        combine (e.trans (Equiv.sumComm (Fin (2 - 1)) (Fin 1))) (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ (∅ : Finset (Fin (2 - 1))) then y (.inr ⟨b, hb⟩) else 0) ∈
          (dyadicSetCoset (dyadicPlaneP e) 0)ᶜ} = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hc⟩
    apply hc
    rw [mem_dyadicSetCoset, add_zero, mem_dyadicPlaneP]
    intro a
    simp [combine_apply]
  rw [hempty, measure_empty]

/-- The complement of a coordinate-parallel plane coset `(dyadicSetCoset (dyadicPlaneP e) x)ᶜ`
has positive `dyadicVecHaar d` measure when `m < d`. -/
theorem dyadicPlaneP_compl_haar_pos {d m : ℕ} (hm : m < d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) :
    0 < dyadicVecHaar d (dyadicSetCoset (dyadicPlaneP e) x)ᶜ :=
  dyadicVecHaar_compl_pos_of_section_null _
    (dyadicSetCoset_measurableSet (dyadicPlaneP_isClosed e) x)
    (e.symm (.inl ⟨0, Nat.sub_pos_of_lt hm⟩)) (planeP_section_null e x _)

/-- The complement of a diagonal plane coset `(dyadicSetCoset (dyadicPlaneD e) x)ᶜ`
has positive `dyadicVecHaar d` measure when `m + 2 ≤ d`. -/
theorem dyadicPlaneD_compl_haar_pos {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) :
    0 < dyadicVecHaar d (dyadicSetCoset (dyadicPlaneD e) x)ᶜ :=
  dyadicVecHaar_compl_pos_of_section_null _
    (dyadicSetCoset_measurableSet (dyadicPlaneD_isClosed e) x)
    (e.symm (.inl ⟨0, by omega⟩)) (planeD_section_null hm e x _)

/-- The complement of a shifted contraction plane coset `(dyadicSetCoset (dyadicPlaneQ e q) x)ᶜ`
has positive `dyadicVecHaar d` measure when `m + 2 ≤ d`. -/
theorem dyadicPlaneQ_compl_haar_pos {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (q : Fin (d - m) → ℕ) (x : DyadicVec d) :
    0 < dyadicVecHaar d (dyadicSetCoset (dyadicPlaneQ e q) x)ᶜ :=
  dyadicVecHaar_compl_pos_of_section_null _
    (dyadicSetCoset_measurableSet (dyadicPlaneQ_isClosed e q) x)
    (e.symm (.inl ⟨0, by omega⟩)) (planeQ_section_null hm e q x _)

end Papers.arxiv_2603_00747
