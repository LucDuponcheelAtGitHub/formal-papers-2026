module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23517.FormulaManipulation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear and Log-Linear Constraint Compression (Section 5, Lemma 13)

This module proves **Lemma 13 (`lem:threeconstraintconversion`, `main.tex` L621–641)**: every
constraint `V ∈ conjClosure (liftConstraintSet (constraintSetCq q) n)` (`q ∈ (0, 1/2]`) compresses
to a finite `ThreeConstraintSystem (n + (1 + 22 * n))` with **exactly one** `x = q` constraint and
all solutions automatically bounded inside `[-6q, 6q]^(n + 1 + 22n)`.
-/

public section

namespace Papers.arxiv_2605_23517

/-! ### Lemma 13 (`lem:threeconstraintconversion`, `main.tex` L621–641) -/

/-- Spanning subset extraction of cardinality at most `finrank`: any subset `S` of a finite type
`ι` mapped into a finite-dimensional vector space `W` has a subset list `L` of length at most
`Module.finrank K W` with the same `K`-linear span. -/
private lemma exists_list_subset_span_eq {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : ι → W) (S : Set ι) :
    ∃ L : List ι, L.length ≤ Module.finrank K W ∧ (∀ a ∈ L, a ∈ S) ∧
      Submodule.span K (f '' {a | a ∈ L}) = Submodule.span K (f '' S) := by
  let U := Submodule.span K (f '' S)
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent K (f '' S)
  have hB_fin : B.Finite := hB_li.setFinite
  let Bf : Finset W := hB_fin.toFinset
  have hcard : Bf.card ≤ Module.finrank K W := by
    let e : Bf ≃ B :=
      { toFun := fun x ↦ ⟨x.1, hB_fin.mem_toFinset.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, hB_fin.mem_toFinset.mpr x.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hli : LinearIndependent K (fun x : Bf ↦ (x : W)) := hB_li.comp e e.injective
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  have hmem : ∀ w : Bf, ∃ a ∈ S, f a = w.1 := fun w ↦ hB_sub (hB_fin.mem_toFinset.mp w.2)
  choose g hgS hgf using hmem
  let L : List ι := Bf.attach.toList.map g
  refine ⟨L, by simp [L, hcard], ?_, le_antisymm ?_ ?_⟩
  · intro a ha
    simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and] at ha
    obtain ⟨w, rfl⟩ := ha; exact hgS w
  · refine Submodule.span_mono (Set.image_mono fun a ha ↦ ?_)
    change a ∈ L at ha
    simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and] at ha
    obtain ⟨w, rfl⟩ := ha; exact hgS w
  · rw [← hB_span]
    refine Submodule.span_mono fun w hw ↦ ?_
    let wf : Bf := ⟨w, hB_fin.mem_toFinset.mpr hw⟩
    refine ⟨g wf, ?_, hgf wf⟩
    change g wf ∈ L
    exact List.mem_map.mpr ⟨wf, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩

private def cqLinForm {n : ℕ} (q : ℝ) (a : CqOp × (Fin 4 → Fin n)) :
    Module.Dual ℝ (Fin n → ℝ) :=
  let p (j : Fin 4) : Module.Dual ℝ (Fin n → ℝ) := LinearMap.proj (a.2 j)
  match a.1 with
  | .eqxy => p 0 - p 1
  | .scaleOneAdd => (1 + q) • p 0 - p 1
  | .add3 => p 0 + p 1 - p 2
  | .add4 => p 0 + p 1 - p 2 - p 3
  | _ => 0

private def cqMulLogForm {n : ℕ} (a : CqOp × (Fin 4 → Fin n)) :
    Module.Dual ℝ (Fin n → ℝ) :=
  let p (j : Fin 4) : Module.Dual ℝ (Fin n → ℝ) := LinearMap.proj (a.2 j)
  match a.1 with
  | .mul3 => p 0 + p 1 - p 2
  | .mul4 => p 0 + p 1 - p 2 - p 3
  | _ => 0

private def isLinOp : CqOp → Bool
  | .eqxy | .scaleOneAdd | .add3 | .add4 => true
  | _ => false

private def isMulOp : CqOp → Bool
  | .mul3 | .mul4 => true
  | _ => false

private def cqFinAtomSat {n : ℕ} (q : ℝ) (a : CqOp × (Fin 4 → Fin n)) (x : Fin n → RealBox) :
    Prop :=
  (CqAtom.mk a.1 (a.2 0).1 (a.2 1).1 (a.2 2).1 (a.2 3).1).SatisfiedBy q
    (fun i ↦ if h : i < n then (x ⟨i, h⟩).1 else 1)

private lemma cqFinAtomSat_lin_iff {n : ℕ} (q : ℝ) {a : CqOp × (Fin 4 → Fin n)}
    (ha : isLinOp a.1 = true) (x : Fin n → RealBox) :
    cqFinAtomSat q a x ↔ cqLinForm q a (fun i ↦ (x i).1) = 0 := by
  rcases a with ⟨op, idx⟩
  cases op <;> simp only [isLinOp, Bool.false_eq_true] at ha
  all_goals
    simp only [cqFinAtomSat, CqAtom.satisfiedBy_iff, cqLinForm, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      (idx 0).2, (idx 1).2, (idx 2).2, (idx 3).2, ↓reduceDIte]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma cqFinAtomSat_mul_iff {n : ℕ} (q : ℝ) {a : CqOp × (Fin 4 → Fin n)}
    (ha : isMulOp a.1 = true) (x : Fin n → RealBox) :
    cqFinAtomSat q a x ↔ cqMulLogForm a (fun i ↦ Real.log (x i).1) = 0 := by
  rcases a with ⟨op, idx⟩
  cases op <;> simp only [isMulOp, Bool.false_eq_true] at ha
  · simp only [cqFinAtomSat, CqAtom.satisfiedBy_iff, cqMulLogForm, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.proj_apply, (idx 0).2, (idx 1).2, (idx 2).2, ↓reduceDIte]
    rw [← Real.log_mul (x (idx 0)).ne_zero (x (idx 1)).ne_zero, sub_eq_zero,
      Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (mul_pos (x (idx 0)).pos (x (idx 1)).pos))
        (Set.mem_Ioi.mpr (x (idx 2)).pos)]
  · simp only [cqFinAtomSat, CqAtom.satisfiedBy_iff, cqMulLogForm, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.proj_apply, (idx 0).2, (idx 1).2, (idx 2).2, (idx 3).2,
      ↓reduceDIte, sub_sub]
    rw [← Real.log_mul (x (idx 0)).ne_zero (x (idx 1)).ne_zero,
      ← Real.log_mul (x (idx 2)).ne_zero (x (idx 3)).ne_zero, sub_eq_zero,
      Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (mul_pos (x (idx 0)).pos (x (idx 1)).pos))
        (Set.mem_Ioi.mpr (mul_pos (x (idx 2)).pos (x (idx 3)).pos))]

private lemma dual_zero_of_span_eq {n : ℕ} {ι : Type*} (f : ι → Module.Dual ℝ (Fin n → ℝ))
    {L : List ι} {S : Set ι}
    (hspan : Submodule.span ℝ (f '' {a | a ∈ L}) = Submodule.span ℝ (f '' S))
    (v : Fin n → ℝ) (hL : ∀ a ∈ L, f a v = 0) :
    ∀ a ∈ S, f a v = 0 := by
  let ev : Module.Dual ℝ (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsub : Submodule.span ℝ (f '' {a | a ∈ L}) ≤ LinearMap.ker ev := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact hL a ha
  rw [hspan] at hsub
  intro a ha
  exact hsub (Submodule.subset_span ⟨a, ha, rfl⟩)

private lemma flatMap_const_length {α β : Type*} {w : ℕ} (l : List α) (f : α → List β)
    (hw : ∀ a, (f a).length = w) : (l.flatMap f).length = w * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [hw a, ih]; ring

private lemma flatMap_const_getElem {α β : Type*} {w : ℕ} (l : List α) (f : α → List β)
    (hw : ∀ a, (f a).length = w) (idx j : ℕ) (hidx : idx < l.length) (hj : j < w) :
    (l.flatMap f)[w * idx + j]'(by rw [flatMap_const_length l f hw]; nlinarith) =
      (f l[idx])[j]'(by rw [hw]; exact hj) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a l ih =>
    rcases idx with _ | idx
    · simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hw]; exact hj)
    · simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hw]; nlinarith)]
      have hidx_eq : w * (idx + 1) + j - (f a).length = w * idx + j := by
        rw [hw, Nat.mul_succ]; omega
      rw [← ih idx (Nat.lt_of_succ_lt_succ hidx)]
      congr 1

/-- Canonical auxiliary variable count `m(n) = 1 + 22 * n` of Lemma 13 (`main.tex` L640, L983). -/
@[expose]
def threeConvAux (n : ℕ) : ℕ :=
  1 + 22 * n

private def shrunkListToThreeSys (N : ℕ) (idxQ : Fin N) (cs : List ShrunkConstraint) :
    ThreeConstraintSystem N where
  idxQ := idxQ
  adds := cs.filterMap fun c ↦ match c with
    | .addEq x y z =>
        if h : x < N ∧ y < N ∧ z < N then some (⟨x, h.1⟩, ⟨y, h.2.1⟩, ⟨z, h.2.2⟩) else none
    | _ => none
  muls := cs.filterMap fun c ↦ match c with
    | .oneAddMul x y z =>
        if h : x < N ∧ y < N ∧ z < N then some (⟨x, h.1⟩, ⟨y, h.2.1⟩, ⟨z, h.2.2⟩) else none
    | _ => none

private lemma shrunkListToThreeSys_sat_iff {N : ℕ} (idxQ : Fin N) (cs : List ShrunkConstraint)
    (hwf : ∀ c ∈ cs, c.WellFormed N) (hnoQ : ∀ c ∈ cs, c.isEqQ = false)
    (q : ℝ) (z : Fin N → ℝ) :
    (shrunkListToThreeSys N idxQ cs).SatisfiedBy q z ↔
      z idxQ = q ∧ ∀ c ∈ cs, c.SatisfiedBy q (extendFinZero z) := by
  refine ⟨fun ⟨hadd, hmul, hq⟩ ↦ ⟨hq, fun c hc ↦ ?_⟩, fun ⟨hq, hcs⟩ ↦ ⟨?_, ?_, hq⟩⟩
  · have hw := hwf c hc
    cases c with
    | eqQ x => exact absurd (hnoQ _ hc) (by simp)
    | addEq x y w =>
      simp only [ShrunkConstraint.wellFormed_iff] at hw
      have hm : (⟨x, hw.1⟩, ⟨y, hw.2.1⟩, ⟨w, hw.2.2⟩) ∈ (shrunkListToThreeSys N idxQ cs).adds :=
        List.mem_filterMap.mpr ⟨.addEq x y w, hc, by simp [hw]⟩
      simpa [ShrunkConstraint.satisfiedBy_iff, extendFinZero_eq_dite, hw] using hadd _ hm
    | oneAddMul x y w =>
      simp only [ShrunkConstraint.wellFormed_iff] at hw
      have hm : (⟨x, hw.1⟩, ⟨y, hw.2.1⟩, ⟨w, hw.2.2⟩) ∈ (shrunkListToThreeSys N idxQ cs).muls :=
        List.mem_filterMap.mpr ⟨.oneAddMul x y w, hc, by simp [hw]⟩
      simpa [ShrunkConstraint.satisfiedBy_iff, extendFinZero_eq_dite, hw] using hmul _ hm
  · intro t ht
    obtain ⟨c, hc, hopt⟩ := List.mem_filterMap.mp ht
    cases c with
    | eqQ _ => simp at hopt
    | oneAddMul _ _ _ => simp at hopt
    | addEq x y w =>
      dsimp only at hopt
      split_ifs at hopt with hw
      injection hopt with hopt; subst hopt
      simpa [ShrunkConstraint.satisfiedBy_iff, extendFinZero_eq_dite, hw] using hcs _ hc
  · intro t ht
    obtain ⟨c, hc, hopt⟩ := List.mem_filterMap.mp ht
    cases c with
    | eqQ _ => simp at hopt
    | addEq _ _ _ => simp at hopt
    | oneAddMul x y w =>
      dsimp only at hopt
      split_ifs at hopt with hw
      injection hopt with hopt; subst hopt
      simpa [ShrunkConstraint.satisfiedBy_iff, extendFinZero_eq_dite, hw] using hcs _ hc

private def threeConvCs (n : ℕ) (L_lin L_mul : List (CqOp × (Fin 4 → Fin n))) :
    List ShrunkConstraint :=
  let N := n + threeConvAux n
  let bBox := n + 3
  let bLin := bBox + 8 * n
  let bMul := bLin + L_lin.length
  let bEnd := bMul + 5 * L_mul.length
  [.addEq n n (n + 1), .addEq (n + 2) (n + 2) n] ++
    ((List.range n).flatMap fun i ↦ boxRangeGadget i (n + 1) (n + 2) (bBox + 8 * i)) ++
    ((List.finRange L_lin.length).flatMap fun t ↦
      let a := L_lin[t]
      opGadgetPinned a.1 (a.2 0).1 (a.2 1).1 (a.2 2).1 (a.2 3).1 n (bLin + t.1)) ++
    ((List.finRange L_mul.length).flatMap fun t ↦
      let a := L_mul[t]
      opGadgetPinned a.1 (a.2 0).1 (a.2 1).1 (a.2 2).1 (a.2 3).1 n (bMul + 5 * t.1)) ++
    ((List.range (N - bEnd)).map fun k ↦ .addEq (bEnd + k) (bEnd + k) (bEnd + k))

private lemma threeConvCs_box_sound {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (L_lin L_mul : List (CqOp × (Fin 4 → Fin n)))
    (hL_lin : L_lin.length ≤ n) (hL_mul : L_mul.length ≤ n)
    (hlin_aux : ∀ t : Fin L_lin.length, opGadgetAuxLen L_lin[t].1 = 1)
    (hmul_aux : ∀ t : Fin L_mul.length, opGadgetAuxLen L_mul[t].1 = 5)
    {σ : ℕ → ℝ} (hσq : σ n = q)
    (hcs : ∀ c ∈ threeConvCs n L_lin L_mul, c.SatisfiedBy q σ) :
    (∀ i : Fin n, inRealBox (q⁻¹ * σ i.1)) ∧ ∀ u < n + threeConvAux n, |σ u| ≤ 6 * q := by
  have hhead : ∀ c ∈ ([.addEq n n (n + 1), .addEq (n + 2) (n + 2) n] : List ShrunkConstraint),
      c.SatisfiedBy q σ := fun c hc ↦ hcs c (by
    unfold threeConvCs; simp only [List.mem_append]; left; left; left; left; exact hc)
  have hbox_s (i : ℕ) (hi : i < n) :
      ∀ c ∈ boxRangeGadget i (n + 1) (n + 2) (n + 3 + 8 * i), c.SatisfiedBy q σ := fun c hc ↦
    hcs c (by unfold threeConvCs; simp only [List.mem_append]; left; left; left; right
              exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩)
  have hlin_s (t : Fin L_lin.length) :
      ∀ c ∈ opGadgetPinned L_lin[t].1 (L_lin[t].2 0).1 (L_lin[t].2 1).1
        (L_lin[t].2 2).1 (L_lin[t].2 3).1 n (n + 3 + 8 * n + t.1), c.SatisfiedBy q σ := fun c hc ↦
    hcs c (by unfold threeConvCs; simp only [List.mem_append]; left; left; right
              exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hc⟩)
  have hmul_s (t : Fin L_mul.length) :
      ∀ c ∈ opGadgetPinned L_mul[t].1 (L_mul[t].2 0).1 (L_mul[t].2 1).1
        (L_mul[t].2 2).1 (L_mul[t].2 3).1 n (n + 3 + 8 * n + L_lin.length + 5 * t.1),
        c.SatisfiedBy q σ := fun c hc ↦
    hcs c (by unfold threeConvCs; simp only [List.mem_append]; left; right
              exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hc⟩)
  have hpad_s (k : ℕ)
      (hk : k < n + threeConvAux n - (n + 3 + 8 * n + L_lin.length + 5 * L_mul.length)) :
      (ShrunkConstraint.addEq (n + 3 + 8 * n + L_lin.length + 5 * L_mul.length + k)
        (n + 3 + 8 * n + L_lin.length + 5 * L_mul.length + k)
        (n + 3 + 8 * n + L_lin.length + 5 * L_mul.length + k)).SatisfiedBy q σ :=
    hcs _ (by unfold threeConvCs; simp only [List.mem_append]; right
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  clear hcs
  have hσq2 : σ (n + 1) = 2 * q := by
    have : σ n + σ n = σ (n + 1) := hhead (.addEq n n (n + 1)) List.mem_cons_self; linarith
  have hσqh : σ (n + 2) = q / 2 := by
    have : σ (n + 2) + σ (n + 2) = σ n :=
      hhead (.addEq (n + 2) (n + 2) n) (List.mem_cons_of_mem _ List.mem_cons_self)
    linarith
  have hbox_i (i : Fin n) : inRealBox (q⁻¹ * σ i.1) :=
    (boxRangeGadget_sound hq0 hσq2 hσqh (hbox_s i.1 i.2)).1
  have hin_abs (i : Fin n) : |σ i.1| ≤ 2 * q := by
    have ⟨hlo, hhi⟩ := hbox_i i
    have h1 := mul_le_mul_of_nonneg_left hlo hq0.le
    have h2 := mul_le_mul_of_nonneg_left hhi hq0.le
    rw [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at h1 h2
    rw [abs_le]; constructor <;> linarith
  refine ⟨hbox_i, fun u hu ↦ ?_⟩
  have hbEnd : n + 3 + 8 * n + L_lin.length + 5 * L_mul.length ≤ n + threeConvAux n := by
    unfold threeConvAux; omega
  by_cases h1 : u < n
  · linarith [hin_abs ⟨u, h1⟩]
  by_cases h2 : u < n + 3
  · rcases (show u = n ∨ u = n + 1 ∨ u = n + 2 by omega) with rfl | rfl | rfl
    · rw [hσq, abs_of_pos hq0]; linarith
    · rw [hσq2, abs_of_pos (by linarith : 0 < 2 * q)]; linarith
    · rw [hσqh, abs_of_pos (by linarith : 0 < q / 2)]; linarith
  by_cases h3 : u < n + 3 + 8 * n
  · have hb := boxRangeGadget_aux_le hq0 hq hσq2 hσqh
      (hbox_s ((u - (n + 3)) / 8) (by omega)) ((u - (n + 3)) % 8) (by omega)
    rwa [show n + 3 + 8 * ((u - (n + 3)) / 8) + (u - (n + 3)) % 8 = u by omega] at hb
  by_cases h4 : u < n + 3 + 8 * n + L_lin.length
  · let t : Fin L_lin.length := ⟨u - (n + 3 + 8 * n), by omega⟩
    have hl := opGadget_aux_le hq0 hq L_lin[t].1 hσq
      (hin_abs (L_lin[t].2 0)) (hin_abs (L_lin[t].2 1))
      (hin_abs (L_lin[t].2 2)) (hin_abs (L_lin[t].2 3))
      (hlin_s t) 0 (by rw [hlin_aux t]; omega)
    rwa [show n + 3 + 8 * n + t.1 + 0 = u by dsimp [t]; omega] at hl
  by_cases h5 : u < n + 3 + 8 * n + L_lin.length + 5 * L_mul.length
  · let t : Fin L_mul.length := ⟨(u - (n + 3 + 8 * n + L_lin.length)) / 5, by omega⟩
    let j := (u - (n + 3 + 8 * n + L_lin.length)) % 5
    have hm := opGadget_aux_le hq0 hq L_mul[t].1 hσq
      (hin_abs (L_mul[t].2 0)) (hin_abs (L_mul[t].2 1))
      (hin_abs (L_mul[t].2 2)) (hin_abs (L_mul[t].2 3))
      (hmul_s t) j (by rw [hmul_aux t]; omega)
    rwa [show n + 3 + 8 * n + L_lin.length + 5 * t.1 + j = u by dsimp [t, j]; omega] at hm
  · set bE := n + 3 + 8 * n + L_lin.length + 5 * L_mul.length
    have hp : σ (bE + (u - bE)) + σ (bE + (u - bE)) = σ (bE + (u - bE)) :=
      hpad_s (u - bE) (by omega)
    rw [show u = bE + (u - bE) by omega, show σ _ = 0 by linarith, abs_zero]; linarith

private lemma threeConvCs_wf {n : ℕ} (hn : 1 ≤ n) (L_lin L_mul : List (CqOp × (Fin 4 → Fin n)))
    (hL_lin : L_lin.length ≤ n) (hL_mul : L_mul.length ≤ n)
    (hlin_aux : ∀ t : Fin L_lin.length, opGadgetAuxLen L_lin[t].1 = 1)
    (hmul_aux : ∀ t : Fin L_mul.length, opGadgetAuxLen L_mul[t].1 = 5) :
    ∀ c ∈ threeConvCs n L_lin L_mul, c.WellFormed (n + threeConvAux n) := by
  have hbE : n + 3 + 8 * n + L_lin.length + 5 * L_mul.length ≤ n + threeConvAux n := by
    unfold threeConvAux; omega
  intro c hc
  simp only [threeConvCs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_finRange,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, true_and] at hc
  rcases hc with ((((rfl | rfl) | ⟨i, hi, hci⟩) | ⟨t, hct⟩) | ⟨t, hct⟩) | ⟨k, hk, rfl⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c hci
  · exact opGadget_wf _ ((L_lin[t].2 0).2.trans (by omega))
      ((L_lin[t].2 1).2.trans (by omega)) ((L_lin[t].2 2).2.trans (by omega))
      ((L_lin[t].2 3).2.trans (by omega)) (by omega) (by rw [hlin_aux t]; omega) c hct
  · exact opGadget_wf _ ((L_mul[t].2 0).2.trans (by omega))
      ((L_mul[t].2 1).2.trans (by omega)) ((L_mul[t].2 2).2.trans (by omega))
      ((L_mul[t].2 3).2.trans (by omega)) (by omega) (by rw [hmul_aux t]; omega) c hct
  · exact ⟨by omega, by omega, by omega⟩

private lemma threeConvCs_noQ {n : ℕ} (L_lin L_mul : List (CqOp × (Fin 4 → Fin n))) :
    ∀ c ∈ threeConvCs n L_lin L_mul, c.isEqQ = false := by
  intro c hc
  simp only [threeConvCs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_finRange,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, true_and] at hc
  rcases hc with ((((rfl | rfl) | ⟨_, _, hci⟩) | ⟨_, hct⟩) | ⟨_, hct⟩) | ⟨_, _, rfl⟩
  · rfl
  · rfl
  · exact boxRangeGadget_isEqQ_false c hci
  · exact opGadgetPinned_isEqQ_false _ c hct
  · exact opGadgetPinned_isEqQ_false _ c hct
  · rfl

private lemma threeConvCs_complete {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (L_lin L_mul : List (CqOp × (Fin 4 → Fin n)))
    (hL_lin : L_lin.length ≤ n) (hL_mul : L_mul.length ≤ n)
    (hlin_aux : ∀ t : Fin L_lin.length, opGadgetAuxLen L_lin[t].1 = 1)
    (hmul_aux : ∀ t : Fin L_mul.length, opGadgetAuxLen L_mul[t].1 = 5)
    (x : Fin n → RealBox)
    (hx_lin : ∀ a ∈ L_lin, cqFinAtomSat q a x) (hx_mul : ∀ a ∈ L_mul, cqFinAtomSat q a x) :
    ∃ y : Fin (threeConvAux n) → ℝ,
      let z := appendFin (fun i ↦ q * (x i).1) y
      z ⟨n, by unfold threeConvAux; omega⟩ = q ∧
      ∀ c ∈ threeConvCs n L_lin L_mul, c.SatisfiedBy q (extendFinZero z) := by
  let N := n + threeConvAux n
  let bBox := n + 3
  let bLin := bBox + 8 * n
  let bMul := bLin + L_lin.length
  let bEnd := bMul + 5 * L_mul.length
  have hbEnd_le : bEnd ≤ N := by dsimp only [bEnd, bMul, bLin, bBox, N, threeConvAux]; omega
  let fBox (i : ℕ) : List ℝ :=
    if h : i < n then boxRangeVals (q * (x ⟨i, h⟩).1) q else List.replicate 8 0
  let fLin (t : Fin L_lin.length) : List ℝ :=
    let a := L_lin[t]
    opGadgetVals q a.1 (q * (x (a.2 0)).1) (q * (x (a.2 1)).1)
      (q * (x (a.2 2)).1) (q * (x (a.2 3)).1)
  let fMul (t : Fin L_mul.length) : List ℝ :=
    let a := L_mul[t]
    opGadgetVals q a.1 (q * (x (a.2 0)).1) (q * (x (a.2 1)).1)
      (q * (x (a.2 2)).1) (q * (x (a.2 3)).1)
  let auxList : List ℝ := [q, 2 * q, q / 2] ++ (List.range n).flatMap fBox ++
    (List.finRange L_lin.length).flatMap fLin ++ (List.finRange L_mul.length).flatMap fMul
  have hfBox_len (i : ℕ) : (fBox i).length = 8 := by
    dsimp only [fBox]; split_ifs <;> simp
  have hbox_len : ((List.range n).flatMap fBox).length = 8 * n := by
    rw [flatMap_const_length _ _ hfBox_len, List.length_range]
  have hlin_len : ((List.finRange L_lin.length).flatMap fLin).length = L_lin.length := by
    rw [flatMap_const_length _ _ fun t ↦ (opGadgetVals_length _ _ _ _ _ _).trans (hlin_aux t),
      List.length_finRange, one_mul]
  have hmul_len : ((List.finRange L_mul.length).flatMap fMul).length = 5 * L_mul.length := by
    rw [flatMap_const_length _ _ fun t ↦ (opGadgetVals_length _ _ _ _ _ _).trans (hmul_aux t),
      List.length_finRange]
  have haux_len : n + auxList.length = bEnd := by
    simp only [auxList, List.length_append, hbox_len, hlin_len, hmul_len, List.length_cons,
      List.length_nil]
    dsimp only [bEnd, bMul, bLin, bBox]; omega
  let fullAux : List ℝ := auxList ++ List.replicate (threeConvAux n - auxList.length) 0
  have hfull_len : fullAux.length = threeConvAux n := by
    rw [List.length_append, List.length_replicate]; omega
  let y : Fin (threeConvAux n) → ℝ := fun j ↦ fullAux[j.1]'(by omega)
  refine ⟨y, ?_⟩
  set z : Fin N → ℝ := appendFin (fun i ↦ q * (x i).1) y
  have hz_in (i : Fin n) : extendFinZero z i.1 = q * (x i).1 := by
    rw [extendFinZero_lt z (by omega)]; exact appendFin_left _ y i
  have hz_aux (k : ℕ) (hk : k < auxList.length) : extendFinZero z (n + k) = auxList[k] := by
    have hlt : n + k < N := by omega
    have hn' : ¬ n + k < n := by omega
    simp only [z, extendFinZero_eq_dite, dite_eq_left hlt, appendFin_eq_dite, dite_eq_right hn', y,
      fullAux,
      show n + k - n = k by omega]
    exact List.getElem_append_left hk
  have hz_3 (j : ℕ) (hj : j < 3) :
      extendFinZero z (n + j) = ([q, 2 * q, q / 2] : List ℝ)[j] := by
    rw [hz_aux j (by omega)]; simp only [auxList, List.append_assoc]
    exact List.getElem_append_left (by simp [hj])
  have hz_q : extendFinZero z n = q := by rw [← Nat.add_zero n, hz_3 0 (by omega)]; rfl
  have hz_q2 : extendFinZero z (n + 1) = 2 * q := hz_3 1 (by omega)
  have hz_qh : extendFinZero z (n + 2) = q / 2 := hz_3 2 (by omega)
  have hinv (u : Fin n) : q⁻¹ * (q * (x u).1) = (x u).1 := by field_simp [hq0.ne']
  refine ⟨by rw [← extendFinZero_lt z (by omega : n < N)]; exact hz_q, fun c hc ↦ ?_⟩
  simp only [threeConvCs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_finRange,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, true_and] at hc
  rcases hc with ((((rfl | rfl) | ⟨i, hi, hci⟩) | ⟨t, hct⟩) | ⟨t, hct⟩) | ⟨k, hk, rfl⟩
  · simp only [ShrunkConstraint.satisfiedBy_iff, hz_q, hz_q2]; ring
  · simp only [ShrunkConstraint.satisfiedBy_iff, hz_q, hz_qh]; ring
  · have h3l : ([q, 2 * q, q / 2] : List ℝ).length = 3 := rfl
    have hslice (j : ℕ) (hj : j < 8) :
        extendFinZero z (bBox + 8 * i + j) =
          (boxRangeVals (q * (x ⟨i, hi⟩).1) q)[j]'(by simp [hj]) := by
      rw [show bBox + 8 * i + j = n + (3 + (8 * i + j)) by omega, hz_aux _ (by omega)]
      simp only [auxList, List.append_assoc]
      rw [List.getElem_append_right (by rw [h3l]; omega),
        List.getElem_append_left (by rw [h3l, hbox_len]; omega)]
      have hgf := flatMap_const_getElem (List.range n) fBox hfBox_len i j (by simp [hi]) hj
      simp only [h3l, Nat.add_sub_cancel_left]
      simpa only [List.getElem_range, fBox, dite_eq_left hi] using hgf
    have hcomp := boxRangeGadget_complete (q := q) (σ := extendFinZero z) (x := i) (q2 := n + 1)
      (qh := n + 2) (base := bBox + 8 * i)
      ⟨by omega, by omega, by omega⟩ hq0 hz_q2 hz_qh
      (by rw [hz_in ⟨i, hi⟩, hinv]; exact (x ⟨i, hi⟩).2) c hci
    have hw := boxRangeGadget_wf (N := bBox + 8 * i + 8) (by omega) (by omega) (by omega) le_rfl
      c hci
    refine (sat_congr (lo := bBox + 8 * i + 8) (hi := bBox + 8 * i + 8) ?_ fun u hu ↦ ?_).mp hcomp
    · cases c <;> simp only [ShrunkConstraint.wellFormed_iff] at hw <;>
        first | exact Or.inl hw | exact ⟨Or.inl hw.1, Or.inl hw.2.1, Or.inl hw.2.2⟩
    · rcases hu with hu' | hge
      · by_cases hlo : u < bBox + 8 * i
        · exact writeSlice_outside _ _ _ (Or.inl hlo)
        · rw [show u = (bBox + 8 * i) + (u - (bBox + 8 * i)) by omega,
            writeSlice_get _ _ _ (by simp; omega), hslice _ (by omega), hz_in ⟨i, hi⟩]
      · exact writeSlice_outside _ _ _ (Or.inr (by rw [boxRangeVals_length]; exact hge))
  · set a := L_lin[t]
    have ht_lt : t.1 < L_lin.length := t.2
    have hslice (j : ℕ) (hj : j < 1) :
        extendFinZero z (bLin + t.1 + j) = (fLin t)[j]'(by
          dsimp only [fLin]; rw [opGadgetVals_length, hlin_aux t]; exact hj) := by
      rw [show bLin + t.1 + j = n + (3 + (8 * n + (1 * t.1 + j))) by omega,
        hz_aux _ (by dsimp only [bEnd, bMul, bLin, bBox] at haux_len; omega)]
      simp only [auxList, List.append_assoc]
      have h3l : ([q, 2 * q, q / 2] : List ℝ).length = 3 := rfl
      rw [List.getElem_append_right (by rw [h3l]; omega),
        List.getElem_append_right (by rw [h3l, hbox_len]; omega),
        List.getElem_append_left (by rw [h3l, hbox_len, hlin_len]; omega)]
      simp only [h3l, hbox_len, Nat.add_sub_cancel_left]
      simpa using flatMap_const_getElem (List.finRange L_lin.length) fLin
        (fun r ↦ (opGadgetVals_length _ _ _ _ _ _).trans (hlin_aux r)) t.1 j (by simp) hj
    have hop_z : (CqAtom.mk a.1 (a.2 0).1 (a.2 1).1 (a.2 2).1 (a.2 3).1).SatisfiedBy q
        (fun i ↦ q⁻¹ * extendFinZero z i) := by
      have hs := hx_lin a (List.getElem_mem _)
      have r0 := hz_in (a.2 0); have r1 := hz_in (a.2 1)
      have r2 := hz_in (a.2 2); have r3 := hz_in (a.2 3)
      cases h : a.1 <;> simp only [cqFinAtomSat, h, CqAtom.satisfiedBy_iff,
        (a.2 0).2, (a.2 1).2, (a.2 2).2, (a.2 3).2, ↓reduceDIte] at hs ⊢ <;>
        simpa only [r0, r1, r2, r3, hinv] using hs
    have hcomp := opGadget_complete hq0 a.1
      ⟨(a.2 0).2.trans (by omega), (a.2 1).2.trans (by omega), (a.2 2).2.trans (by omega),
        (a.2 3).2.trans (by omega), by omega⟩ hz_q hop_z c hct
    have hw := opGadget_wf a.1 (N := bLin + t.1 + 1)
      ((a.2 0).2.trans (by omega)) ((a.2 1).2.trans (by omega))
      ((a.2 2).2.trans (by omega)) ((a.2 3).2.trans (by omega))
      (by omega) (by rw [hlin_aux t]) c hct
    refine (sat_congr (lo := bLin + t.1 + 1) (hi := bLin + t.1 + 1) ?_ fun u hu ↦ ?_).mp hcomp
    · cases c <;> simp only [ShrunkConstraint.wellFormed_iff] at hw <;>
        first | exact Or.inl hw | exact ⟨Or.inl hw.1, Or.inl hw.2.1, Or.inl hw.2.2⟩
    · rcases hu with hu' | hge
      · by_cases hlo : u < bLin + t.1
        · exact writeSlice_outside _ _ _ (Or.inl hlo)
        · have h0 : u = bLin + t.1 + 0 := by
            generalize bLin + t.1 = base at hu' hlo ⊢; omega
          rw [h0, writeSlice_get _ _ _ (by rw [opGadgetVals_length, hlin_aux t]; decide),
            hslice 0 (by decide), hz_in (a.2 0), hz_in (a.2 1), hz_in (a.2 2), hz_in (a.2 3)]
      · exact writeSlice_outside _ _ _ (Or.inr (by rw [opGadgetVals_length, hlin_aux t]; exact hge))
  · set a := L_mul[t]
    have ht_lt : t.1 < L_mul.length := t.2
    have hslice (j : ℕ) (hj : j < 5) :
        extendFinZero z (bMul + 5 * t.1 + j) = (fMul t)[j]'(by
          dsimp only [fMul]; rw [opGadgetVals_length, hmul_aux t]; exact hj) := by
      rw [show bMul + 5 * t.1 + j = n + (3 + (8 * n + (L_lin.length + (5 * t.1 + j)))) by omega,
        hz_aux _ (by dsimp only [bEnd, bMul, bLin, bBox] at haux_len; omega)]
      simp only [auxList, List.append_assoc]
      have h3l : ([q, 2 * q, q / 2] : List ℝ).length = 3 := rfl
      rw [List.getElem_append_right (by rw [h3l]; omega),
        List.getElem_append_right (by rw [h3l, hbox_len]; omega),
        List.getElem_append_right (by rw [h3l, hbox_len, hlin_len]; omega)]
      simp only [h3l, hbox_len, hlin_len, Nat.add_sub_cancel_left]
      simpa using flatMap_const_getElem (List.finRange L_mul.length) fMul
        (fun r ↦ (opGadgetVals_length _ _ _ _ _ _).trans (hmul_aux r)) t.1 j (by simp) hj
    have hop_z : (CqAtom.mk a.1 (a.2 0).1 (a.2 1).1 (a.2 2).1 (a.2 3).1).SatisfiedBy q
        (fun i ↦ q⁻¹ * extendFinZero z i) := by
      have hs := hx_mul a (List.getElem_mem _)
      have r0 := hz_in (a.2 0); have r1 := hz_in (a.2 1)
      have r2 := hz_in (a.2 2); have r3 := hz_in (a.2 3)
      cases h : a.1 <;> simp only [cqFinAtomSat, h, CqAtom.satisfiedBy_iff,
        (a.2 0).2, (a.2 1).2, (a.2 2).2, (a.2 3).2, ↓reduceDIte] at hs ⊢ <;>
        simpa only [r0, r1, r2, r3, hinv] using hs
    have hcomp := opGadget_complete hq0 a.1
      ⟨(a.2 0).2.trans (by omega), (a.2 1).2.trans (by omega), (a.2 2).2.trans (by omega),
        (a.2 3).2.trans (by omega), by omega⟩ hz_q hop_z c hct
    have hw := opGadget_wf a.1 (N := bMul + 5 * t.1 + 5)
      ((a.2 0).2.trans (by omega)) ((a.2 1).2.trans (by omega))
      ((a.2 2).2.trans (by omega)) ((a.2 3).2.trans (by omega))
      (by omega) (by rw [hmul_aux t]) c hct
    refine (sat_congr (lo := bMul + 5 * t.1 + 5) (hi := bMul + 5 * t.1 + 5) ?_
      fun u hu ↦ ?_).mp hcomp
    · cases c <;> simp only [ShrunkConstraint.wellFormed_iff] at hw <;>
        first | exact Or.inl hw | exact ⟨Or.inl hw.1, Or.inl hw.2.1, Or.inl hw.2.2⟩
    · rcases hu with hu' | hge
      · by_cases hlo : u < bMul + 5 * t.1
        · exact writeSlice_outside _ _ _ (Or.inl hlo)
        · have hj5 : u - (bMul + 5 * t.1) < 5 := by
            generalize bMul + 5 * t.1 = base at hu' hlo ⊢; omega
          rw [show u = (bMul + 5 * t.1) + (u - (bMul + 5 * t.1)) by
                generalize bMul + 5 * t.1 = base at hlo ⊢; omega,
            writeSlice_get _ _ _ (by rw [opGadgetVals_length, hmul_aux t]; exact hj5),
            hslice _ hj5, hz_in (a.2 0), hz_in (a.2 1), hz_in (a.2 2), hz_in (a.2 3)]
      · exact writeSlice_outside _ _ _ (Or.inr (by rw [opGadgetVals_length, hmul_aux t]; exact hge))
  · have h0 : extendFinZero z (bEnd + k) = 0 := by
      have hlt : bEnd + k < N := by omega
      have hn' : ¬ bEnd + k < n := by omega
      rw [extendFinZero_lt z hlt]
      simp only [z, appendFin_eq_dite, dite_eq_right hn', y, fullAux]
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
    change extendFinZero z (bEnd + k) + extendFinZero z (bEnd + k) = extendFinZero z (bEnd + k)
    rw [h0, add_zero]

/-- **Lemma 13 (`lem:threeconstraintconversion`, `main.tex` L621–641)**: for each `n : ℕ`, with
`m = threeConvAux n = 1 + 22 * n`, for any `q ∈ (0, 1/2]` and any
`V ∈ conjClosure (liftConstraintSet (constraintSetCq q) n)`, there is a finite
`ThreeConstraintSystem (n + m)` (cutting out `V' ⊆ ℝ^(n + m)` by `x + y = z`,
`(1 + x)(1 + y) = 1 + z`, and **exactly one** `x = q`) such that:
1. every `x ∈ V` admits `y ∈ [-6q, 6q]^m` with `(q · x, y) ∈ V'`,
2. every `(x, y) ∈ V'` satisfies `q⁻¹ · x ∈ [1/2, 2]^n` and `q⁻¹ · x ∈ V`, and
3. every `z ∈ V'` satisfies `z ∈ [-6q, 6q]^(n + m)` (`∀ i, |z i| ≤ 6 * q`). -/
theorem three_constraint_conversion (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    {V : (Fin n → RealBox) → Prop}
    (hV : V ∈ conjClosure (liftConstraintSet (constraintSetCq q) n)) :
    ∃ sys : ThreeConstraintSystem (n + threeConvAux n),
      (∀ x : Fin n → RealBox, V x →
        ∃ y : Fin (threeConvAux n) → ℝ, (∀ j, |y j| ≤ 6 * q) ∧
          sys.SatisfiedBy q (appendFin (fun i ↦ q * (x i).1) y)) ∧
      (∀ (x : Fin n → ℝ) (y : Fin (threeConvAux n) → ℝ),
        sys.SatisfiedBy q (appendFin x y) →
        ∃ hx : ∀ i : Fin n, inRealBox (q⁻¹ * x i), V (fun i ↦ ⟨q⁻¹ * x i, hx i⟩)) ∧
      (∀ z : Fin (n + threeConvAux n) → ℝ, sys.SatisfiedBy q z → ∀ i, |z i| ≤ 6 * q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- Degenerate `n = 0` (`m = 1`): `V` is either constantly `True` or constantly `False`.
    by_cases hV0 : V Fin.elim0
    · refine ⟨⟨⟨0, by decide⟩, [], []⟩, fun _ _ ↦ ⟨fun _ ↦ q, ?_, ?_, ?_, rfl⟩,
        fun x _ _ ↦ ⟨fun i ↦ i.elim0, by
          have : (fun i : Fin 0 ↦ (⟨q⁻¹ * x i, i.elim0⟩ : RealBox)) = Fin.elim0 :=
            funext fun i ↦ i.elim0
          rwa [this]⟩,
        fun z ⟨_, _, hz⟩ i ↦ ?_⟩
      · intro _; rw [abs_of_pos hq0]; linarith
      · intro _ h; cases h
      · intro _ h; cases h
      · exact (by
          have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
          change z ⟨0, by decide⟩ = q at hz
          rw [hi, hz, abs_of_pos hq0]; linarith)
    · -- Inconsistent empty-tuple constraint: enforce `z 0 = q` and `z 0 + z 0 = z 0` (`q = 0`).
      let idx0 : Fin (0 + threeConvAux 0) := ⟨0, by decide⟩
      refine ⟨⟨idx0, [(idx0, idx0, idx0)], []⟩,
        fun x hx ↦ absurd (by
          have : x = Fin.elim0 := funext fun i ↦ i.elim0
          rwa [← this]) hV0,
        fun z y ⟨hadd, _, hq'⟩ ↦ ?_, fun z ⟨hadd, _, hq'⟩ ↦ ?_⟩
      · have h1 : appendFin z y idx0 + appendFin z y idx0 = appendFin z y idx0 :=
          hadd (idx0, idx0, idx0) List.mem_cons_self
        have h2 : appendFin z y idx0 = q := hq'
        linarith
      · have h1 : z idx0 + z idx0 = z idx0 := hadd (idx0, idx0, idx0) List.mem_cons_self
        have h2 : z idx0 = q := hq'
        linarith
  -- Now `1 ≤ n`, so `3 + 14 * n ≤ 1 + 22 * n = threeConvAux n`!
  obtain ⟨S, hSC, hVS⟩ := hV
  let A_all : Set (CqOp × (Fin 4 → Fin n)) :=
    {a | ∃ c ∈ S, ∀ x : Fin n → RealBox, c x ↔ cqFinAtomSat q a x}
  have hVA : ∀ x : Fin n → RealBox, V x ↔ ∀ a ∈ A_all, cqFinAtomSat q a x := by
    intro x; rw [hVS x]
    refine ⟨fun h a ⟨c, hcS, hca⟩ ↦ (hca x).mp (h c hcS), fun h c hcS ↦ ?_⟩
    obtain ⟨r, ⟨op, hr⟩, idx, hc_iff⟩ := hSC hcS
    have hiff (y : Fin n → RealBox) : c y ↔ cqFinAtomSat q (op, idx) y :=
      (hc_iff y).trans ((hr _).trans (by
        cases op <;> simp [cqFinAtomSat, CqAtom.satisfiedBy_iff, (idx 0).2, (idx 1).2, (idx 2).2,
          (idx 3).2]))
    exact (hiff x).mpr (h (op, idx) ⟨c, hcS, hiff⟩)
  let A_lin : Set (CqOp × (Fin 4 → Fin n)) := {a ∈ A_all | isLinOp a.1 = true}
  let A_mul : Set (CqOp × (Fin 4 → Fin n)) := {a ∈ A_all | isMulOp a.1 = true}
  have hfr : Module.finrank ℝ (Module.Dual ℝ (Fin n → ℝ)) = n := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  obtain ⟨L_lin, hL_lin_len, hL_lin_sub, hL_lin_span⟩ :=
    exists_list_subset_span_eq (K := ℝ) (cqLinForm q) A_lin
  obtain ⟨L_mul, hL_mul_len, hL_mul_sub, hL_mul_span⟩ :=
    exists_list_subset_span_eq (K := ℝ) cqMulLogForm A_mul
  rw [hfr] at hL_lin_len hL_mul_len
  have hV_comp : ∀ x : Fin n → RealBox,
      V x ↔ (∀ a ∈ L_lin, cqFinAtomSat q a x) ∧ (∀ a ∈ L_mul, cqFinAtomSat q a x) := by
    intro x; rw [hVA x]
    refine ⟨fun h ↦ ⟨fun a ha ↦ h a (hL_lin_sub a ha).1, fun a ha ↦ h a (hL_mul_sub a ha).1⟩,
      fun ⟨hl, hm⟩ a ha ↦ ?_⟩
    rcases a with ⟨op, idx⟩
    by_cases hlo : isLinOp op = true
    · rw [cqFinAtomSat_lin_iff q hlo]
      exact dual_zero_of_span_eq (cqLinForm q) hL_lin_span (fun i ↦ (x i).1)
        (fun b hb ↦ (cqFinAtomSat_lin_iff q (hL_lin_sub b hb).2 x).mp (hl b hb))
        (op, idx) ⟨ha, hlo⟩
    · by_cases hmo : isMulOp op = true
      · rw [cqFinAtomSat_mul_iff q hmo]
        exact dual_zero_of_span_eq cqMulLogForm hL_mul_span (fun i ↦ Real.log (x i).1)
          (fun b hb ↦ (cqFinAtomSat_mul_iff q (hL_mul_sub b hb).2 x).mp (hm b hb))
          (op, idx) ⟨ha, hmo⟩
      · cases op <;> simp_all [isLinOp, isMulOp, cqFinAtomSat, CqAtom.satisfiedBy_iff]
  have hlin_aux (t : Fin L_lin.length) : opGadgetAuxLen L_lin[t].1 = 1 := by
    have hlo := (hL_lin_sub L_lin[t] (List.getElem_mem _)).2
    rcases h : L_lin[t].1 with _ | _ | _ | _ | _ | _ | _ <;> rw [h] at hlo
    · rfl
    · rfl
    · rfl
    · rfl
    all_goals cases hlo
  have hmul_aux (t : Fin L_mul.length) : opGadgetAuxLen L_mul[t].1 = 5 := by
    have hmo := (hL_mul_sub L_mul[t] (List.getElem_mem _)).2
    rcases h : L_mul[t].1 with _ | _ | _ | _ | _ | _ | _ <;> rw [h] at hmo
    case mul3 => rfl
    case mul4 => rfl
    all_goals cases hmo
  let N := n + threeConvAux n
  let idxQ : Fin N := ⟨n, by dsimp only [N, threeConvAux]; omega⟩
  let csAll := threeConvCs n L_lin L_mul
  have hwf_all := threeConvCs_wf hn_pos L_lin L_mul hL_lin_len hL_mul_len hlin_aux hmul_aux
  have hnoQ_all := threeConvCs_noQ L_lin L_mul
  let sys := shrunkListToThreeSys N idxQ csAll
  have hsys_box : ∀ z : Fin N → ℝ, sys.SatisfiedBy q z →
      (∀ i : Fin n, inRealBox (q⁻¹ * z ⟨i.1, by dsimp only [N, threeConvAux]; omega⟩)) ∧
        ∀ i : Fin N, |z i| ≤ 6 * q := by
    intro z hz
    obtain ⟨hzq, hcs⟩ := (shrunkListToThreeSys_sat_iff idxQ csAll hwf_all hnoQ_all q z).mp hz
    have hσq : extendFinZero z n = q := by rw [extendFinZero_lt z idxQ.2]; exact hzq
    obtain ⟨hb, ha⟩ := threeConvCs_box_sound hn_pos hq0 hq L_lin L_mul hL_lin_len hL_mul_len
      hlin_aux hmul_aux hσq hcs
    exact ⟨fun i ↦ by
        rw [← extendFinZero_lt z (by dsimp only [N, threeConvAux]; omega)]; exact hb i,
      fun idx ↦ by rw [← extendFinZero_lt z idx.2]; exact ha idx.1 idx.2⟩
  refine ⟨sys, ?_, ?_, fun z hz ↦ (hsys_box z hz).2⟩
  · intro x hx
    obtain ⟨hx_lin, hx_mul⟩ := (hV_comp x).mp hx
    obtain ⟨y, hyq, hycs⟩ := threeConvCs_complete hn_pos hq0 L_lin L_mul hL_lin_len hL_mul_len
      hlin_aux hmul_aux x hx_lin hx_mul
    have hsat : sys.SatisfiedBy q (appendFin (fun i ↦ q * (x i).1) y) :=
      (shrunkListToThreeSys_sat_iff idxQ csAll hwf_all hnoQ_all q _).mpr ⟨hyq, hycs⟩
    exact ⟨y, fun j ↦ by
      simpa using (hsys_box _ hsat).2 ⟨n + j.1, by dsimp only [N]; omega⟩, hsat⟩
  · intro x y hsat
    obtain ⟨hbox, -⟩ := hsys_box (appendFin x y) hsat
    have hbox' : ∀ i : Fin n, inRealBox (q⁻¹ * x i) := fun i ↦ by simpa using hbox i
    obtain ⟨hzq, hcs⟩ :=
      (shrunkListToThreeSys_sat_iff idxQ csAll hwf_all hnoQ_all q (appendFin x y)).mp hsat
    have haq : extendFinZero (appendFin x y) n = q := by rw [extendFinZero_lt _ idxQ.2]; exact hzq
    have hin_eq (u : Fin n) : q⁻¹ * extendFinZero (appendFin x y) u.1 = q⁻¹ * x u := by
      rw [extendFinZero_lt _ (by dsimp only [N, threeConvAux]; omega), appendFin_left]
    refine ⟨hbox', (hV_comp _).mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
    · obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem ha
      let t : Fin L_lin.length := ⟨ti, hti⟩
      change cqFinAtomSat q L_lin[t] _
      have hs := opGadget_sound hq0 L_lin[t].1 haq (fun c hc ↦ hcs c (by
        dsimp only [csAll, threeConvCs]; simp only [List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hc⟩))
      cases h : L_lin[t].1 <;> simp only [cqFinAtomSat, h, CqAtom.satisfiedBy_iff,
        (L_lin[t].2 0).2, (L_lin[t].2 1).2, (L_lin[t].2 2).2, (L_lin[t].2 3).2, ↓reduceDIte]
        at hs ⊢ <;> simpa only [hin_eq] using hs
    · obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem ha
      let t : Fin L_mul.length := ⟨ti, hti⟩
      change cqFinAtomSat q L_mul[t] _
      have hs := opGadget_sound hq0 L_mul[t].1 haq (fun c hc ↦ hcs c (by
        dsimp only [csAll, threeConvCs]; simp only [List.mem_append]; left; right
        exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hc⟩))
      cases h : L_mul[t].1 <;> simp only [cqFinAtomSat, h, CqAtom.satisfiedBy_iff,
        (L_mul[t].2 0).2, (L_mul[t].2 1).2, (L_mul[t].2 2).2, (L_mul[t].2 3).2, ↓reduceDIte]
        at hs ⊢ <;> simpa only [hin_eq] using hs

theorem threeConvAux_eq (n : ℕ) : threeConvAux n = 1 + 22 * n := rfl

end Papers.arxiv_2605_23517
