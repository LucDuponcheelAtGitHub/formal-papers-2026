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

public import Papers.arxiv_2605_23517.GapETRInv
public import Papers.arxiv_2605_23517.GapMaxETRCq
public import Papers.arxiv_2605_23517.QuadraticETRFormula

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\exists\mathbb{R}$-Hardness of `ETR-C(q)`, `ETR-INV`, and `Gap-MAX-ETR-INV` (Theorem 2)

This module proves:

1. **Lemma 11 (`lem:cqhardness`, `main.tex` L486–494)** (`etrCq_existsRHard`): for every `q > 0`,
   `ETR-C(q)` is $\exists\mathbb{R}$-hard, proved completely from scratch under standard Lean
   axioms by rescaling bounded quadratic systems (`QuadraticETR`, `QuadraticETRFormula`) into
   `[1/2, 2]` via polynomial-time repeated squaring around `1`.
2. **$\exists\mathbb{R}$-completeness of `ETR-INV`** (`main.tex` L117, `etrInv_existsRComplete`):
   `ETR-INV` belongs to $\exists\mathbb{R}$ (`etrInv_mem_ExistsR`) and is $\exists\mathbb{R}$-hard
   (`etrInv_existsRHard`).
3. **Theorem 2 (`thm:main`, `main.tex` L180–185)** (`gapMaxETRInv_existsRHard` and
   `gapMaxETRInv_existsRHard_of_mem_Ico`): there exists an explicit constant `0 < c < 1`
   (`c = mainGapC`) such that `Gap-MAX-ETR-INV_c^1` is $\exists\mathbb{R}$-hard, together with the
   `PromiseNP` collapse consequence (`ExistsR_subset_NP_of_gapMaxETRInv_mem_PromiseNP`).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Section 5, Lemma 11 (`lem:cqhardness`): Rescaling `QuadSys` into `[1/2, 2]` -/

/-- Constant-pinning gadget forcing wires `0 .. 6` to take values
`(1, 1/2, 3/2, 3/4, 5/4, 5/8, 9/8)` on `[1/2, 2]`. -/
private def cqPinConsts : List CqAtom :=
  [.mk .mul3 0 0 0 0,
   .mk .add3 1 1 0 0,
   .mk .add3 0 1 2 0,
   .mk .add3 3 3 2 0,
   .mk .add3 1 3 4 0,
   .mk .add3 5 5 4 0,
   .mk .add3 1 5 6 0]

private noncomputable def pinVal : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 3 / 2
  | 3 => 3 / 4
  | 4 => 5 / 4
  | 5 => 5 / 8
  | 6 => 9 / 8
  | _ => 1

private lemma cqPinConsts_wf {V : ℕ} (hV : 7 ≤ V) :
    ∀ a ∈ cqPinConsts, a.WellFormed V := by
  intro a ha
  simp only [cqPinConsts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [CqAtom.wellFormed_iff]; omega)

private lemma cqPinConsts_sound {q : ℝ} {σ : ℕ → ℝ} (hbox : IsBoxAssignment σ)
    (hs : ∀ a ∈ cqPinConsts, a.SatisfiedBy q σ) :
    σ 0 = 1 ∧ σ 1 = 1 / 2 ∧ σ 3 = 3 / 4 ∧ σ 6 = 1 + (2 : ℝ) ^ (-(3 : ℤ)) := by
  have c0 : σ 0 * σ 0 = σ 0 := hs (.mk .mul3 0 0 0 0) (by simp [cqPinConsts])
  have c1 : σ 1 + σ 1 = σ 0 := hs (.mk .add3 1 1 0 0) (by simp [cqPinConsts])
  have c2 : σ 0 + σ 1 = σ 2 := hs (.mk .add3 0 1 2 0) (by simp [cqPinConsts])
  have c3 : σ 3 + σ 3 = σ 2 := hs (.mk .add3 3 3 2 0) (by simp [cqPinConsts])
  have c4 : σ 1 + σ 3 = σ 4 := hs (.mk .add3 1 3 4 0) (by simp [cqPinConsts])
  have c5 : σ 5 + σ 5 = σ 4 := hs (.mk .add3 5 5 4 0) (by simp [cqPinConsts])
  have c6 : σ 1 + σ 5 = σ 6 := hs (.mk .add3 1 5 6 0) (by simp [cqPinConsts])
  have h0_pos : (1 / 2 : ℝ) ≤ σ 0 := (hbox 0).1
  have h0 : σ 0 = 1 := by nlinarith
  refine ⟨h0, by linarith, by linarith, by norm_num; linarith⟩

private lemma cqPinConsts_complete (q : ℝ) {σ : ℕ → ℝ} (h : ∀ i < 7, σ i = pinVal i) :
    (∀ i < 7, inRealBox (σ i)) ∧ ∀ a ∈ cqPinConsts, a.SatisfiedBy q σ := by
  have v0 := h 0 (by omega); have v1 := h 1 (by omega); have v2 := h 2 (by omega)
  have v3 := h 3 (by omega); have v4 := h 4 (by omega); have v5 := h 5 (by omega)
  have v6 := h 6 (by omega)
  refine ⟨fun i hi ↦ ?_, fun a ha ↦ ?_⟩
  · interval_cases i <;> simp only [v0, v1, v2, v3, v4, v5, v6, pinVal, inRealBox_iff] <;> norm_num
  · simp only [cqPinConsts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [CqAtom.satisfiedBy_iff, v0, v1, v2, v3, v4, v5, v6, pinVal] <;> norm_num

/-- Shifted-addition gadget enforcing `σ x + σ y = σ z + 1` using wires `1` (`= 1/2`) and `3`
(`= 3/4`) plus 7 fresh wires `base .. base + 6`, staying inside `[1/2, 2]` whenever
`σ x, σ y, σ z ∈ [3/4, 3/2]`. -/
private def sAddGadget (x y z base : ℕ) : List CqAtom :=
  [.mk .add3 x 1 base 0,
   .mk .add3 (base + 1) (base + 1) base 0,
   .mk .add3 y 1 (base + 2) 0,
   .mk .add3 (base + 3) (base + 3) (base + 2) 0,
   .mk .add3 z 1 (base + 4) 0,
   .mk .add3 (base + 5) (base + 5) (base + 4) 0,
   .mk .add3 (base + 5) 3 (base + 6) 0,
   .mk .add3 (base + 1) (base + 3) (base + 6) 0]

private noncomputable def sAddAux (vx vy vz : ℝ) : ℕ → ℝ
  | 0 => vx + 1 / 2
  | 1 => (vx + 1 / 2) / 2
  | 2 => vy + 1 / 2
  | 3 => (vy + 1 / 2) / 2
  | 4 => vz + 1 / 2
  | 5 => (vz + 1 / 2) / 2
  | 6 => (vz + 1 / 2) / 2 + 3 / 4
  | _ => 1

private lemma sAddGadget_wf {x y z base V : ℕ}
    (h3 : 3 < V) (hx : x < V) (hy : y < V) (hz : z < V) (hb : base + 7 ≤ V) :
    ∀ a ∈ sAddGadget x y z base, a.WellFormed V := by
  intro a ha
  simp only [sAddGadget, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [CqAtom.wellFormed_iff]; omega)

private lemma sAddGadget_sound {q : ℝ} {x y z base : ℕ} {σ : ℕ → ℝ}
    (h1 : σ 1 = 1 / 2) (h3 : σ 3 = 3 / 4)
    (hs : ∀ a ∈ sAddGadget x y z base, a.SatisfiedBy q σ) :
    σ x + σ y = σ z + 1 := by
  have c0 : σ x + σ 1 = σ base := hs (.mk .add3 x 1 base 0) (by simp [sAddGadget])
  have c1 : σ (base + 1) + σ (base + 1) = σ base :=
    hs (.mk .add3 (base + 1) (base + 1) base 0) (by simp [sAddGadget])
  have c2 : σ y + σ 1 = σ (base + 2) := hs (.mk .add3 y 1 (base + 2) 0) (by simp [sAddGadget])
  have c3 : σ (base + 3) + σ (base + 3) = σ (base + 2) :=
    hs (.mk .add3 (base + 3) (base + 3) (base + 2) 0) (by simp [sAddGadget])
  have c4 : σ z + σ 1 = σ (base + 4) := hs (.mk .add3 z 1 (base + 4) 0) (by simp [sAddGadget])
  have c5 : σ (base + 5) + σ (base + 5) = σ (base + 4) :=
    hs (.mk .add3 (base + 5) (base + 5) (base + 4) 0) (by simp [sAddGadget])
  have c6 : σ (base + 5) + σ 3 = σ (base + 6) :=
    hs (.mk .add3 (base + 5) 3 (base + 6) 0) (by simp [sAddGadget])
  have c7 : σ (base + 1) + σ (base + 3) = σ (base + 6) :=
    hs (.mk .add3 (base + 1) (base + 3) (base + 6) 0) (by simp [sAddGadget])
  linarith

private lemma sAddGadget_complete (q : ℝ) {x y z base : ℕ} {σ : ℕ → ℝ}
    (h1 : σ 1 = 1 / 2) (h3 : σ 3 = 3 / 4) (heq : σ x + σ y = σ z + 1)
    (hx : (3 / 4 : ℝ) ≤ σ x ∧ σ x ≤ 3 / 2)
    (hy : (3 / 4 : ℝ) ≤ σ y ∧ σ y ≤ 3 / 2)
    (hz : (3 / 4 : ℝ) ≤ σ z ∧ σ z ≤ 3 / 2)
    (haux : ∀ j < 7, σ (base + j) = sAddAux (σ x) (σ y) (σ z) j) :
    (∀ j < 7, inRealBox (sAddAux (σ x) (σ y) (σ z) j)) ∧
      ∀ a ∈ sAddGadget x y z base, a.SatisfiedBy q σ := by
  have a0 : σ base = sAddAux (σ x) (σ y) (σ z) 0 := by simpa using haux 0 (by omega)
  have a1 := haux 1 (by omega); have a2 := haux 2 (by omega); have a3 := haux 3 (by omega)
  have a4 := haux 4 (by omega); have a5 := haux 5 (by omega); have a6 := haux 6 (by omega)
  refine ⟨fun j hj ↦ ?_, fun a ha ↦ ?_⟩
  · have hx1 := hx.1; have hx2 := hx.2
    have hy1 := hy.1; have hy2 := hy.2
    have hz1 := hz.1; have hz2 := hz.2
    interval_cases j <;> (simp only [sAddAux, inRealBox_iff]; constructor <;> linarith)
  · simp only [sAddGadget, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [CqAtom.satisfiedBy_iff, h1, a0, sAddAux]
    · simp only [CqAtom.satisfiedBy_iff, a0, a1, sAddAux]; ring
    · simp only [CqAtom.satisfiedBy_iff, h1, a2, sAddAux]
    · simp only [CqAtom.satisfiedBy_iff, a2, a3, sAddAux]; ring
    · simp only [CqAtom.satisfiedBy_iff, h1, a4, sAddAux]
    · simp only [CqAtom.satisfiedBy_iff, a4, a5, sAddAux]; ring
    · simp only [CqAtom.satisfiedBy_iff, h3, a5, a6, sAddAux]
    · simp only [CqAtom.satisfiedBy_iff, a1, a3, a6, sAddAux]; linarith

/-- Shifted-multiplication gadget enforcing `σ z - 1 = (σ x - 1) * (σ y - 1)` using wires `1, 3`
and 16 fresh wires `base .. base + 15`. -/
private def sMulGadget (x y z base : ℕ) : List CqAtom :=
  .mk .mul3 x y base 0 ::
    sAddGadget x y (base + 1) (base + 2) ++
    sAddGadget (base + 1) z base (base + 9)

private noncomputable def sMulAux (vx vy vz : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then vx * vy
  else if j = 1 then vx + vy - 1
  else if j < 9 then sAddAux vx vy (vx + vy - 1) (j - 2)
  else sAddAux (vx + vy - 1) vz (vx * vy) (j - 9)

private lemma sMulGadget_wf {x y z base V : ℕ}
    (h3 : 3 < V) (hx : x < V) (hy : y < V) (hz : z < V) (hb : base + 16 ≤ V) :
    ∀ a ∈ sMulGadget x y z base, a.WellFormed V := by
  intro a ha
  simp only [sMulGadget, List.mem_cons, List.mem_append] at ha
  rcases ha with (rfl | ha) | ha
  · simp only [CqAtom.wellFormed_iff]; omega
  · exact sAddGadget_wf h3 hx hy (by omega) (by omega) a ha
  · exact sAddGadget_wf h3 (by omega) hz (by omega) (by omega) a ha

private lemma sMulGadget_sound {q : ℝ} {x y z base : ℕ} {σ : ℕ → ℝ}
    (h1 : σ 1 = 1 / 2) (h3 : σ 3 = 3 / 4)
    (hs : ∀ a ∈ sMulGadget x y z base, a.SatisfiedBy q σ) :
    σ z - 1 = (σ x - 1) * (σ y - 1) := by
  have hm : σ x * σ y = σ base := hs (.mk .mul3 x y base 0) (by simp [sMulGadget])
  have ha1 := sAddGadget_sound h1 h3 fun a ha ↦
    hs a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
  have ha2 := sAddGadget_sound h1 h3 fun a ha ↦
    hs a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))
  nlinarith

private lemma sMulGadget_complete (q : ℝ) {x y z base : ℕ} {σ : ℕ → ℝ}
    (h1 : σ 1 = 1 / 2) (h3 : σ 3 = 3 / 4) (heq : σ z - 1 = (σ x - 1) * (σ y - 1))
    (hx : |σ x - 1| ≤ 1 / 8) (hy : |σ y - 1| ≤ 1 / 8)
    (haux : ∀ j < 16, σ (base + j) = sMulAux (σ x) (σ y) (σ z) j) :
    (∀ j < 16, inRealBox (sMulAux (σ x) (σ y) (σ z) j)) ∧
      ∀ a ∈ sMulGadget x y z base, a.SatisfiedBy q σ := by
  have hxb := abs_le.mp hx
  have hyb := abs_le.mp hy
  have hp_bd : (3 / 4 : ℝ) ≤ σ x * σ y ∧ σ x * σ y ≤ 3 / 2 := ⟨by nlinarith, by nlinarith⟩
  have hs_bd : (3 / 4 : ℝ) ≤ σ x + σ y - 1 ∧ σ x + σ y - 1 ≤ 3 / 2 := ⟨by linarith, by linarith⟩
  have hz_bd : (3 / 4 : ℝ) ≤ σ z ∧ σ z ≤ 3 / 2 := ⟨by nlinarith, by nlinarith⟩
  have hp : σ base = σ x * σ y := by simpa [sMulAux] using haux 0 (by omega)
  have hs : σ (base + 1) = σ x + σ y - 1 := by simpa [sMulAux] using haux 1 (by omega)
  have ⟨hb1, hc1⟩ := sAddGadget_complete q (x := x) (y := y) (z := base + 1) (base := base + 2)
    h1 h3 (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by rw [hs]; exact hs_bd) fun j hj ↦ by
      rw [show base + 2 + j = base + (j + 2) by omega, haux (j + 2) (by omega), hs]
      simp [sMulAux, show j + 2 ≠ 1 by omega, show j + 2 < 9 by omega]
  have ⟨hb2, hc2⟩ := sAddGadget_complete q (x := base + 1) (y := z) (z := base) (base := base + 9)
    h1 h3 (by rw [hs, hp]; nlinarith) (by rw [hs]; exact hs_bd) hz_bd
    (by rw [hp]; exact hp_bd) fun j hj ↦ by
      rw [show base + 9 + j = base + (j + 9) by omega, haux (j + 9) (by omega), hs, hp]
      simp [sMulAux, show j + 9 ≠ 1 by omega, show ¬ j + 9 < 9 by omega]
  refine ⟨fun j hj ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases h0 : j = 0
    · subst h0; simp only [sMulAux, ↓reduceIte, inRealBox_iff]; constructor <;> linarith
    by_cases h1j : j = 1
    · subst h1j; simp only [sMulAux, one_ne_zero, ↓reduceIte,
      inRealBox_iff]; constructor <;> linarith
    by_cases h9 : j < 9
    · simp only [sMulAux, ite_eq_right h0, ite_eq_right h1j, ite_eq_left h9]
      rw [← hs]; exact hb1 (j - 2) (by omega)
    · simp only [sMulAux, ite_eq_right h0, ite_eq_right h1j, ite_eq_right h9]
      rw [← hs, ← hp]; exact hb2 (j - 9) (by omega)
  · simp only [sMulGadget, List.mem_cons, List.mem_append] at ha
    rcases ha with (rfl | ha) | ha
    · exact hp.symm
    · exact hc1 a ha
    · exact hc2 a ha

private lemma isPolyTime_sAddGadget {α : Type} {enc : α ↪ List Bool} {x y z base : α → ℕ}
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary) (hb : ComputableInPolyTime base enc encUnary) :
    ComputableInPolyTime (fun u ↦ sAddGadget (x u) (y u) (z u) (base u))
      enc (encList encCqAtom) := by
  have hop : ComputableInPolyTime (fun _ : α ↦ CqOp.add3) enc encCqOp := const CqOp.add3
  have b1 : ComputableInPolyTime (fun u ↦ base u + 1) enc encUnary := by fun_prop
  have b2 : ComputableInPolyTime (fun u ↦ base u + 2) enc encUnary := by fun_prop
  have b3 : ComputableInPolyTime (fun u ↦ base u + 3) enc encUnary := by fun_prop
  have b4 : ComputableInPolyTime (fun u ↦ base u + 4) enc encUnary := by fun_prop
  have b5 : ComputableInPolyTime (fun u ↦ base u + 5) enc encUnary := by fun_prop
  have b6 : ComputableInPolyTime (fun u ↦ base u + 6) enc encUnary := by fun_prop
  have mkA {p q r : α → ℕ} (hp : ComputableInPolyTime p enc encUnary)
      (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
      ComputableInPolyTime (fun u ↦ CqAtom.mk .add3 (p u) (q u) (r u) 0) enc encCqAtom :=
    isPolyTime_CqAtom_mk hop hp hq hr (const 0)
  unfold sAddGadget
  exact (cons encCqAtom).comp ((mkA hx (const 1) hb).prod
    ((cons encCqAtom).comp ((mkA b1 b1 hb).prod
      ((cons encCqAtom).comp ((mkA hy (const 1) b2).prod
        ((cons encCqAtom).comp ((mkA b3 b3 b2).prod
          ((cons encCqAtom).comp ((mkA hz (const 1) b4).prod
            ((cons encCqAtom).comp ((mkA b5 b5 b4).prod
              ((cons encCqAtom).comp ((mkA b5 (const 3) b6).prod
                ((cons encCqAtom).comp ((mkA b1 b3 b6).prod (const []))))))))))))))))

private lemma isPolyTime_sMulGadget {α : Type} {enc : α ↪ List Bool} {x y z base : α → ℕ}
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary) (hb : ComputableInPolyTime base enc encUnary) :
    ComputableInPolyTime (fun u ↦ sMulGadget (x u) (y u) (z u) (base u))
      enc (encList encCqAtom) := by
  have b1 : ComputableInPolyTime (fun u ↦ base u + 1) enc encUnary := by fun_prop
  have b2 : ComputableInPolyTime (fun u ↦ base u + 2) enc encUnary := by fun_prop
  have b9 : ComputableInPolyTime (fun u ↦ base u + 9) enc encUnary := by fun_prop
  have hm := isPolyTime_CqAtom_mk (const .mul3) hx hy hb (const 0)
  have ha1 := isPolyTime_sAddGadget hx hy b1 b2
  have ha2 := isPolyTime_sAddGadget b1 hz hb b9
  exact ((listAppend encCqAtom).comp
    (((cons encCqAtom).comp (hm.prod ha1)).prod ha2)).of_enc_eq fun _ ↦ rfl

private def sqWire (t : ℕ) : ℕ :=
  if t == 0 then 6 else 7 + (t - 1)

private def compileQuadC (yBase zBase epsW auxBase : ℕ) : QuadC → List CqAtom
  | .eq1 a => [.mk .eqxy (yBase + a) epsW 0 0]
  | .add a b d => sAddGadget (yBase + a) (yBase + b) (yBase + d) auxBase
  | .mul a b d => sMulGadget (yBase + a) (yBase + b) (zBase + d) auxBase

/-- Polynomial-time reduction mapping any `QuadSys` to an `ETRCqInstance` (using only `x = y`,
`x + y = z`, and `x y = z`, hence independent of `q`). -/
def quadSysToETRCq (S : QuadSys) : ETRCqInstance :=
  let L := quadSysSquaringDepth S
  let N := S.vars
  let M := S.cs.length
  let sqAux := 7 + L
  let yBase := 7 + 17 * L
  let zBase := yBase + N
  let yzAux := zBase + N
  let cAux := yzAux + 16 * N
  let epsW := sqWire (L - 1)
  let sqCs := (List.range L).flatMap fun t ↦
    sMulGadget (sqWire t) (sqWire (t)) (sqWire (t + 1)) (sqAux + 16 * t)
  let yzCs := (List.range N).flatMap fun i ↦
    sMulGadget epsW (yBase + i) (zBase + i) (yzAux + 16 * i)
  let cCs := (List.range M).flatMap fun k ↦
    S.cs[k]?.elim [] fun c ↦ compileQuadC yBase zBase epsW (cAux + 16 * k) c
  ⟨cAux + 16 * M, cqPinConsts ++ sqCs ++ yzCs ++ cCs⟩

private lemma isPolyTime_sqWire {α : Type} {enc : α ↪ List Bool} {t : α → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun u ↦ sqWire (t u)) enc encUnary := by
  have hb := unary_beq ht (const 0)
  have hbr : ComputableInPolyTime (fun u ↦ 7 + (t u - 1)) enc encUnary := by fun_prop
  exact ite hb (const 6) hbr

theorem isPolyTime_quadSysToETRCq :
    ComputableInPolyTime quadSysToETRCq encQuadSys encETRCqInstance := by
  have hL := isPolyTime_quadSysSquaringDepth
  have hN : ComputableInPolyTime QuadSys.vars encQuadSys encUnary := by fun_prop
  have hcs : ComputableInPolyTime QuadSys.cs encQuadSys (encList encQuadC) := by fun_prop
  have hM : ComputableInPolyTime (fun S : QuadSys ↦ S.cs.length) encQuadSys encUnary := by
    fun_prop
  have hyBase : ComputableInPolyTime
      (fun S : QuadSys ↦ 7 + 17 * quadSysSquaringDepth S) encQuadSys encUnary := by fun_prop
  have hzBase : ComputableInPolyTime
      (fun S : QuadSys ↦ 7 + 17 * quadSysSquaringDepth S + S.vars) encQuadSys encUnary := by
    fun_prop
  have hepsW := isPolyTime_sqWire
    (show ComputableInPolyTime (fun S : QuadSys ↦ quadSysSquaringDepth S - 1)
      encQuadSys encUnary by fun_prop)
  have hsqCs : ComputableInPolyTime
      (fun S : QuadSys ↦ (List.range (quadSysSquaringDepth S)).flatMap fun t ↦
        sMulGadget (sqWire t) (sqWire t) (sqWire (t + 1))
          (7 + quadSysSquaringDepth S + 16 * t))
      encQuadSys (encList encCqAtom) := by
    let encP := encPair encQuadSys encUnary
    have ht : ComputableInPolyTime Prod.snd encP encUnary := snd _ _
    have hLS := hL.comp (fst encQuadSys encUnary)
    have hwt := isPolyTime_sqWire ht
    have hwt1 := isPolyTime_sqWire (show ComputableInPolyTime (fun p : QuadSys × ℕ ↦ p.2 + 1)
      encP encUnary by fun_prop)
    have hb : ComputableInPolyTime
        (fun p : QuadSys × ℕ ↦ 7 + quadSysSquaringDepth p.1 + 16 * p.2) encP encUnary := by
      fun_prop
    exact flatMapWithInput (range.comp hL) (isPolyTime_sMulGadget hwt hwt hwt1 hb)
  have hyzCs : ComputableInPolyTime
      (fun S : QuadSys ↦
        let yB := 7 + 17 * quadSysSquaringDepth S
        let zB := yB + S.vars
        (List.range S.vars).flatMap fun i ↦
          sMulGadget (sqWire (quadSysSquaringDepth S - 1)) (yB + i) (zB + i)
            (zB + S.vars + 16 * i))
      encQuadSys (encList encCqAtom) := by
    let encP := encPair encQuadSys encUnary
    have hS0 := fst encQuadSys encUnary
    have hi := snd encQuadSys encUnary
    have hyB := hyBase.comp hS0
    have hzB := hzBase.comp hS0
    have hNS := hN.comp hS0
    exact flatMapWithInput (range.comp hN)
      (isPolyTime_sMulGadget (hepsW.comp hS0) (by fun_prop) (by fun_prop) (by fun_prop))
  have hcCs : ComputableInPolyTime
      (fun S : QuadSys ↦
        let yB := 7 + 17 * quadSysSquaringDepth S
        let zB := yB + S.vars
        let cA := zB + S.vars + 16 * S.vars
        (List.range S.cs.length).flatMap fun k ↦
          S.cs[k]?.elim [] fun c ↦ compileQuadC yB zB (sqWire (quadSysSquaringDepth S - 1))
            (cA + 16 * k) c)
      encQuadSys (encList encCqAtom) := by
    let encP := encPair encQuadSys encUnary
    let encQ := encPair encP encQuadC
    have hopt : ComputableInPolyTime (fun p : QuadSys × ℕ ↦ p.1.cs[p.2]?)
        encP (encOption encQuadC) := by
      have := hcs.comp (fst encQuadSys encUnary)
      have := snd encQuadSys encUnary
      fun_prop
    have hsome : ComputableInPolyTime
        (fun q : (QuadSys × ℕ) × QuadC ↦
          let yB := 7 + 17 * quadSysSquaringDepth q.1.1
          let zB := yB + q.1.1.vars
          let cA := zB + q.1.1.vars + 16 * q.1.1.vars
          compileQuadC yB zB (sqWire (quadSysSquaringDepth q.1.1 - 1)) (cA + 16 * q.1.2) q.2)
        encQ (encList encCqAtom) := by
      have hS0 := (fst encQuadSys encUnary).comp (fst encP encQuadC)
      have hk := (snd encQuadSys encUnary).comp (fst encP encQuadC)
      have htup := isPolyTime_QuadC_toTuple.comp (snd encP encQuadC)
      have hb1 := htup.fst'.fst'
      have hb2 := htup.fst'.snd'
      have ha := htup.snd'.fst'
      have hb := htup.snd'.snd'.fst'
      have hd := htup.snd'.snd'.snd'
      have hyB := hyBase.comp hS0
      have hzB := hzBase.comp hS0
      have hNS := hN.comp hS0
      have heW := hepsW.comp hS0
      have haux : ComputableInPolyTime
          (fun q : (QuadSys × ℕ) × QuadC ↦
            7 + 17 * quadSysSquaringDepth q.1.1 + q.1.1.vars + q.1.1.vars +
              16 * q.1.1.vars + 16 * q.1.2)
          encQ encUnary := by fun_prop
      have hya := unary_add.comp (hyB.prod ha)
      have hyb := unary_add.comp (hyB.prod hb)
      have hyd := unary_add.comp (hyB.prod hd)
      have hzd := unary_add.comp (hzB.prod hd)
      have heq1 := (cons encCqAtom).comp
        ((isPolyTime_CqAtom_mk (const CqOp.eqxy) hya heW (const 0) (const 0)).prod
          (const []))
      have hadd := isPolyTime_sAddGadget hya hyb hyd haux
      have hmul := isPolyTime_sMulGadget hya hyb hzd haux
      refine (ite hb1 hmul (ite hb2 hadd heq1)).of_enc_eq fun q ↦ ?_
      rcases q with ⟨_, _ | _ | _⟩ <;> rfl
    exact flatMapWithInput (range.comp hM) (optionElimWithInput hopt (const []) hsome)
  have hvars : ComputableInPolyTime
      (fun S : QuadSys ↦
        7 + 17 * quadSysSquaringDepth S + S.vars + S.vars + 16 * S.vars + 16 * S.cs.length)
      encQuadSys encUnary := by fun_prop
  have hall := (listAppend encCqAtom).comp
    (((listAppend encCqAtom).comp
      (((listAppend encCqAtom).comp ((const cqPinConsts).prod hsqCs)).prod hyzCs)).prod hcCs)
  exact isPolyTime_ETRCqInstance_mk hvars hall

theorem wellFormed_quadSysToETRCq {S : QuadSys} (hS : S.WellFormed) :
    (quadSysToETRCq S).WellFormed := by
  set L := quadSysSquaringDepth S
  have hL2 : 2 ≤ L := two_le_quadSysSquaringDepth S
  set N := S.vars
  set M := S.cs.length
  set V := 7 + 17 * L + N + N + 16 * N + 16 * M
  have hsq_lt (t : ℕ) (ht : t ≤ L) : sqWire t < V := by
    unfold sqWire; split_ifs <;> (dsimp [V]; omega)
  intro a ha
  change a.WellFormed V
  simp only [quadSysToETRCq, List.mem_append, List.mem_flatMap, List.mem_range] at ha
  rcases ha with ((ha | ⟨t, ht, ha⟩) | ⟨i, hi, ha⟩) | ⟨k, hk, ha⟩
  · exact cqPinConsts_wf (by omega) a ha
  · exact sMulGadget_wf (by omega) (hsq_lt t ht.le) (hsq_lt t ht.le)
      (hsq_lt (t + 1) (by omega)) (by omega) a ha
  · exact sMulGadget_wf (by omega) (hsq_lt (L - 1) (by omega))
      (by omega) (by omega) (by omega) a ha
  · rw [List.getElem?_eq_getElem hk, Option.elim_some] at ha
    have hc := hS S.cs[k] (List.getElem_mem hk)
    cases hck : S.cs[k] with
    | eq1 u =>
      rw [hck] at hc ha
      have hu : u < N := hc
      simp only [compileQuadC, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; simp only [CqAtom.wellFormed_iff]
      exact ⟨by omega, hsq_lt (L - 1) (by omega), by omega, by omega⟩
    | add u v w =>
      rw [hck] at hc ha
      rcases hc with ⟨hu, hv, hw⟩
      exact sAddGadget_wf (by omega) (by omega) (by omega) (by omega) (by omega) a ha
    | mul u v w =>
      rw [hck] at hc ha
      rcases hc with ⟨hu, hv, hw⟩
      exact sMulGadget_wf (by omega) (by omega) (by omega) (by omega) (by omega) a ha

private lemma sq_eps_pow (t : ℕ) :
    ((2 : ℝ) ^ (-(3 * 2 ^ t : ℤ))) * ((2 : ℝ) ^ (-(3 * 2 ^ t : ℤ))) =
      (2 : ℝ) ^ (-(3 * 2 ^ (t + 1) : ℤ)) := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

private lemma eps_le_eighth (t : ℕ) : (2 : ℝ) ^ (-(3 * 2 ^ t : ℤ)) ≤ 1 / 8 := by
  have h1 : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
  have hle : (-(3 * 2 ^ t : ℤ)) ≤ -3 := by
    have : (3 : ℤ) ≤ 3 * (2 ^ t : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 3 h1
    omega
  exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle).trans (by norm_num)

theorem satisfiable_quadSysToETRCq_iff (q : ℝ) {S : QuadSys} (hS : S.WellFormed) :
    (quadSysToETRCq S).Satisfiable q ↔ S.Satisfiable := by
  set L := quadSysSquaringDepth S
  have hL2 : 2 ≤ L := two_le_quadSysSquaringDepth S
  set N := S.vars
  set M := S.cs.length
  set sqAux := 7 + L
  set yBase := 7 + 17 * L
  set zBase := yBase + N
  set yzAux := zBase + N
  set cAux := yzAux + 16 * N
  let epsOf (t : ℕ) : ℝ := (2 : ℝ) ^ (-(3 * 2 ^ t : ℤ))
  set ε : ℝ := epsOf (L - 1)
  have hε_pos : 0 < ε := by dsimp [ε, epsOf]; positivity
  refine ⟨fun ⟨σ, hbox, hsat⟩ ↦ ?_, fun hsat ↦ ?_⟩
  · rcases cqPinConsts_sound hbox (fun a ha ↦ hsat a (by simp [quadSysToETRCq, ha])) with
      ⟨_, h1p, h3p, h6p⟩
    have hsq : ∀ t ≤ L, σ (sqWire t) = 1 + epsOf t := by
      intro t ht
      induction t with
      | zero => simpa [sqWire, epsOf] using h6p
      | succ t ih =>
        have hmul := sMulGadget_sound h1p h3p fun a ha ↦ hsat a <| by
          simp only [quadSysToETRCq, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inl (Or.inr ⟨t, by omega, ha⟩))
        rw [ih (by omega)] at hmul
        have := sq_eps_pow t
        dsimp [epsOf] at hmul ⊢; linarith
    have heps : σ (sqWire (L - 1)) = 1 + ε := hsq (L - 1) (by omega)
    let z : ℕ → ℝ := fun i ↦ ε⁻¹ * (σ (yBase + i) - 1)
    have hy (i : ℕ) : σ (yBase + i) = 1 + ε * z i := by
      dsimp [z]; rw [mul_inv_cancel_left₀ hε_pos.ne']; ring
    have hz (i : ℕ) (hi : i < N) : σ (zBase + i) = 1 + ε * ε * z i := by
      have hm := sMulGadget_sound h1p h3p fun a ha ↦ hsat a <| by
        simp only [quadSysToETRCq, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inr ⟨i, hi, ha⟩)
      rw [heps, hy i] at hm; nlinarith
    refine ⟨z, fun c hc ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hck_sat : ∀ a ∈ compileQuadC yBase zBase (sqWire (L - 1)) (cAux + 16 * k) S.cs[k],
        a.SatisfiedBy q σ := fun a ha ↦ hsat a <| by
      simp only [quadSysToETRCq, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inr ⟨k, hk, ?_⟩
      simpa [List.getElem?_eq_getElem hk] using ha
    have hwf_c := hS S.cs[k] (List.getElem_mem hk)
    cases hck : S.cs[k] <;> rw [hck] at hck_sat hwf_c
    · have heq : σ (yBase + _) = σ (sqWire (L - 1)) := hck_sat _ List.mem_cons_self
      rw [hy, heps] at heq
      exact mul_left_cancel₀ hε_pos.ne' (by linarith : ε * z _ = ε * 1)
    · have ha := sAddGadget_sound h1p h3p hck_sat
      simp only [hy] at ha
      change z _ + z _ = z _
      exact mul_left_cancel₀ hε_pos.ne' (by linarith : ε * (z _ + z _) = ε * z _)
    · have hm := sMulGadget_sound h1p h3p hck_sat
      rw [hy, hy, hz _ hwf_c.2.2] at hm
      change z _ * z _ = z _
      have hε2 : (ε * ε) ≠ 0 := mul_ne_zero hε_pos.ne' hε_pos.ne'
      exact mul_left_cancel₀ hε2 (by nlinarith : (ε * ε) * (z _ * z _) = (ε * ε) * z _)
  · obtain ⟨z, hz_bd, hz_sat⟩ := S.bounded_satisfiable_of_satisfiable hS hsat
    have hεz (i : ℕ) (hi : i < N) : |ε * z i| ≤ 1 / 16 := by
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε * |z i|
          ≤ (2 : ℝ) ^ (-(3 * 2 ^ (L - 1) : ℤ)) * (2 : ℝ) ^ (quadSysBoundExp S : ℤ) := by
            rw [zpow_natCast]
            exact mul_le_mul_of_nonneg_left (hz_bd i hi) hε_pos.le
        _ = (2 : ℝ) ^ (-(3 * 2 ^ (L - 1) : ℤ) + (quadSysBoundExp S : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
            refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
            have : (quadSysBoundExp S : ℤ) + 4 ≤ 3 * 2 ^ (L - 1) := by
              exact_mod_cast quadSysBoundExp_add_four_le S
            omega
        _ = 1 / 16 := by norm_num
    have hε2z (i : ℕ) (hi : i < N) : |ε * ε * z i| ≤ 1 / 128 := by
      rw [mul_assoc, abs_mul, abs_of_pos hε_pos]
      have h1 := eps_le_eighth (L - 1)
      have h2 := hεz i hi
      nlinarith [abs_nonneg (ε * z i)]
    let cAuxVal (k : ℕ) (j : ℕ) : ℝ :=
      if hk : k < M then
        match S.cs[k] with
        | .eq1 _ => 1
        | .add a b d => if j < 7 then sAddAux (1 + ε * z a) (1 + ε * z b) (1 + ε * z d) j else 1
        | .mul a b d => sMulAux (1 + ε * z a) (1 + ε * z b) (1 + ε * ε * z d) j
      else 1
    let σ : ℕ → ℝ := fun u ↦
      if u < 7 then pinVal u
      else if u < sqAux then 1 + epsOf (u - 7 + 1)
      else if u < yBase then
        let t := (u - sqAux) / 16
        sMulAux (1 + epsOf t) (1 + epsOf t) (1 + epsOf (t + 1)) ((u - sqAux) % 16)
      else if u < zBase then 1 + ε * z (u - yBase)
      else if u < yzAux then 1 + ε * ε * z (u - zBase)
      else if u < cAux then
        let i := (u - yzAux) / 16
        sMulAux (1 + ε) (1 + ε * z i) (1 + ε * ε * z i) ((u - yzAux) % 16)
      else if u < cAux + 16 * M then
        cAuxVal ((u - cAux) / 16) ((u - cAux) % 16)
      else 1
    have hpin_eq (i : ℕ) (hi : i < 7) : σ i = pinVal i := ite_eq_left hi
    have ⟨hpin_box, hpin_sat⟩ := cqPinConsts_complete q hpin_eq
    have h1 : σ 1 = 1 / 2 := hpin_eq 1 (by omega)
    have h3 : σ 3 = 3 / 4 := hpin_eq 3 (by omega)
    have hsq_eq (t : ℕ) (ht : t ≤ L) : σ (sqWire t) = 1 + epsOf t := by
      by_cases ht0 : t = 0
      · subst ht0
        simp only [sqWire, beq_self_eq_true, ↓reduceIte, hpin_eq 6 (by omega), pinVal, epsOf]
        norm_num
      · have hne : (t == 0) = false := beq_false_of_ne ht0
        simp only [sqWire, hne, Bool.false_eq_true, ↓reduceIte, σ,
          ite_eq_right (show ¬ 7 + (t - 1) < 7 by omega),
          ite_eq_left (show 7 + (t - 1) < sqAux by dsimp [sqAux]; omega)]
        congr 2; omega
    have hy_eq (i : ℕ) (hi : i < N) : σ (yBase + i) = 1 + ε * z i := by
      simp only [σ, ite_eq_right (show ¬ yBase + i < 7 by omega),
        ite_eq_right (show ¬ yBase + i < sqAux by omega),
        ite_eq_right (show ¬ yBase + i < yBase by omega),
        ite_eq_left (show yBase + i < zBase by omega), Nat.add_sub_cancel_left]
    have hz_eq (i : ℕ) (hi : i < N) : σ (zBase + i) = 1 + ε * ε * z i := by
      simp only [σ, ite_eq_right (show ¬ zBase + i < 7 by omega),
        ite_eq_right (show ¬ zBase + i < sqAux by omega),
        ite_eq_right (show ¬ zBase + i < yBase by omega),
        ite_eq_right (show ¬ zBase + i < zBase by omega),
        ite_eq_left (show zBase + i < yzAux by omega), Nat.add_sub_cancel_left]
    have hdiv16 (t j : ℕ) (hj : j < 16) : (16 * t + j) / 16 = t ∧ (16 * t + j) % 16 = j := by
      rw [Nat.mul_comm 16 t, Nat.add_comm]
      exact ⟨by rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hj, Nat.zero_add],
        by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩
    have hsq_blk (t : ℕ) (ht : t < L) :=
      sMulGadget_complete q (x := sqWire t) (y := sqWire t) (z := sqWire (t + 1))
        (base := sqAux + 16 * t) h1 h3
        (by rw [hsq_eq t ht.le, hsq_eq (t + 1) (by omega)]; linarith [sq_eps_pow t])
        (by rw [hsq_eq t ht.le, add_sub_cancel_left, abs_of_pos (by dsimp [epsOf]; positivity)]
            exact eps_le_eighth t)
        (by rw [hsq_eq t ht.le, add_sub_cancel_left, abs_of_pos (by dsimp [epsOf]; positivity)]
            exact eps_le_eighth t)
        fun j hj ↦ by
          rw [hsq_eq t ht.le, hsq_eq (t + 1) (by omega)]
          have ⟨hd, hm⟩ := hdiv16 t j hj
          simp only [σ, ite_eq_right (show ¬ sqAux + 16 * t + j < 7 by omega),
            ite_eq_right (show ¬ sqAux + 16 * t + j < sqAux by omega),
            ite_eq_left (show sqAux + 16 * t + j < yBase by dsimp [sqAux, yBase]; omega),
            show sqAux + 16 * t + j - sqAux = 16 * t + j by omega, hd, hm]
    have hyz_blk (i : ℕ) (hi : i < N) :=
      sMulGadget_complete q (x := sqWire (L - 1)) (y := yBase + i) (z := zBase + i)
        (base := yzAux + 16 * i) h1 h3
        (by rw [hsq_eq (L - 1) (by omega), hy_eq i hi, hz_eq i hi]; ring)
        (by rw [hsq_eq (L - 1) (by omega), add_sub_cancel_left, abs_of_pos hε_pos]
            exact eps_le_eighth (L - 1))
        (by rw [hy_eq i hi, add_sub_cancel_left]; exact (hεz i hi).trans (by norm_num))
        fun j hj ↦ by
          rw [hsq_eq (L - 1) (by omega), hy_eq i hi, hz_eq i hi]
          have ⟨hd, hm⟩ := hdiv16 i j hj
          simp only [σ, ite_eq_right (show ¬ yzAux + 16 * i + j < 7 by omega),
            ite_eq_right (show ¬ yzAux + 16 * i + j < sqAux by omega),
            ite_eq_right (show ¬ yzAux + 16 * i + j < yBase by omega),
            ite_eq_right (show ¬ yzAux + 16 * i + j < zBase by omega),
            ite_eq_right (show ¬ yzAux + 16 * i + j < yzAux by omega),
            ite_eq_left (show yzAux + 16 * i + j < cAux by dsimp [cAux]; omega),
            show yzAux + 16 * i + j - yzAux = 16 * i + j by omega, hd, hm]; rfl
    have hc_blk (k : ℕ) (hk : k < M) :
        (∀ j < 16, inRealBox (cAuxVal k j)) ∧
          ∀ a ∈ compileQuadC yBase zBase (sqWire (L - 1)) (cAux + 16 * k) S.cs[k],
            a.SatisfiedBy q σ := by
      have hwf_c := hS S.cs[k] (List.getElem_mem hk)
      have hsat_c := hz_sat S.cs[k] (List.getElem_mem hk)
      have hget (j : ℕ) (hj : j < 16) : σ (cAux + 16 * k + j) = cAuxVal k j := by
        have ⟨hd, hm⟩ := hdiv16 k j hj
        simp only [σ, ite_eq_right (show ¬ cAux + 16 * k + j < 7 by omega),
          ite_eq_right (show ¬ cAux + 16 * k + j < sqAux by omega),
          ite_eq_right (show ¬ cAux + 16 * k + j < yBase by omega),
          ite_eq_right (show ¬ cAux + 16 * k + j < zBase by omega),
          ite_eq_right (show ¬ cAux + 16 * k + j < yzAux by omega),
          ite_eq_right (show ¬ cAux + 16 * k + j < cAux by omega),
          ite_eq_left (show cAux + 16 * k + j < cAux + 16 * M by omega),
          show cAux + 16 * k + j - cAux = 16 * k + j by omega, hd, hm]
      have hy_34 (a : ℕ) (ha : a < N) :
          (3 / 4 : ℝ) ≤ σ (yBase + a) ∧ σ (yBase + a) ≤ 3 / 2 := by
        have := abs_le.mp (hεz a ha); rw [hy_eq a ha]; exact ⟨by linarith, by linarith⟩
      cases hck : S.cs[k] with
      | eq1 a =>
        rw [hck] at hwf_c hsat_c
        refine ⟨fun j _ ↦ by simp [cAuxVal, hk, hck, inRealBox_iff]; norm_num, fun c hc ↦ ?_⟩
        simp only [compileQuadC, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        change σ (yBase + a) = σ (sqWire (L - 1))
        rw [hy_eq a hwf_c, hsq_eq (L - 1) (by omega), show z a = 1 from hsat_c, mul_one]
      | add a b d =>
        rw [hck] at hwf_c hsat_c
        have hsum : z a + z b = z d := hsat_c
        have ⟨hb, hc⟩ := sAddGadget_complete q (x := yBase + a) (y := yBase + b)
          (z := yBase + d) (base := cAux + 16 * k) h1 h3
          (by rw [hy_eq a hwf_c.1, hy_eq b hwf_c.2.1, hy_eq d hwf_c.2.2, ← hsum]; ring)
          (hy_34 a hwf_c.1) (hy_34 b hwf_c.2.1) (hy_34 d hwf_c.2.2)
          fun j hj ↦ by
            rw [hget j (by omega), hy_eq a hwf_c.1, hy_eq b hwf_c.2.1, hy_eq d hwf_c.2.2]
            simp [cAuxVal, hk, hck, hj]
        refine ⟨fun j _ ↦ ?_, hc⟩
        simp only [cAuxVal, dite_eq_left hk, hck]
        by_cases hj7 : j < 7
        · rw [ite_eq_left hj7]
          simpa [hy_eq a hwf_c.1, hy_eq b hwf_c.2.1, hy_eq d hwf_c.2.2] using hb j hj7
        · rw [ite_eq_right hj7]; norm_num [inRealBox_iff]
      | mul a b d =>
        rw [hck] at hwf_c hsat_c
        have hprod : z a * z b = z d := hsat_c
        have ⟨hb, hc⟩ := sMulGadget_complete q (x := yBase + a) (y := yBase + b)
          (z := zBase + d) (base := cAux + 16 * k) h1 h3
          (by rw [hy_eq a hwf_c.1, hy_eq b hwf_c.2.1, hz_eq d hwf_c.2.2, ← hprod]; ring)
          (by rw [hy_eq a hwf_c.1, add_sub_cancel_left]
              exact (hεz a hwf_c.1).trans (by norm_num))
          (by rw [hy_eq b hwf_c.2.1, add_sub_cancel_left]
              exact (hεz b hwf_c.2.1).trans (by norm_num))
          fun j hj ↦ by
            rw [hget j hj, hy_eq a hwf_c.1, hy_eq b hwf_c.2.1, hz_eq d hwf_c.2.2]
            simp [cAuxVal, hk, hck]
        refine ⟨fun j hj ↦ ?_, hc⟩
        simpa [cAuxVal, hk, hck, hy_eq a hwf_c.1, hy_eq b hwf_c.2.1, hz_eq d hwf_c.2.2] using
          hb j hj
    refine ⟨σ, fun u ↦ ?_, fun a ha ↦ ?_⟩
    · by_cases h_7 : u < 7
      · exact hpin_box u h_7
      dsimp only [σ]; rw [ite_eq_right h_7]
      split_ifs with h_sq h_y h_z h_yz h_c h_end
      · have h0 : 0 < epsOf (u - 7 + 1) := by dsimp [epsOf]; positivity
        have h8 := eps_le_eighth (u - 7 + 1)
        exact ⟨by linarith, by linarith⟩
      · have ht : (u - sqAux) / 16 < L := by omega
        have hj : (u - sqAux) % 16 < 16 := Nat.mod_lt _ (by decide)
        have hbox_sq := (hsq_blk ((u - sqAux) / 16) ht).1 ((u - sqAux) % 16) hj
        rw [hsq_eq _ ht.le, hsq_eq _ (by omega)] at hbox_sq
        exact hbox_sq
      · have := abs_le.mp (hεz (u - yBase) (by omega))
        exact ⟨by linarith, by linarith⟩
      · have := abs_le.mp (hε2z (u - zBase) (by omega))
        exact ⟨by linarith, by linarith⟩
      · have hi : (u - yzAux) / 16 < N := by omega
        have hj : (u - yzAux) % 16 < 16 := Nat.mod_lt _ (by decide)
        have hbox_yz := (hyz_blk ((u - yzAux) / 16) hi).1 ((u - yzAux) % 16) hj
        rw [hsq_eq (L - 1) (by omega), hy_eq _ hi, hz_eq _ hi] at hbox_yz
        exact hbox_yz
      · exact (hc_blk ((u - cAux) / 16) (by omega)).1 ((u - cAux) % 16)
          (Nat.mod_lt _ (by decide))
      · norm_num [inRealBox_iff]
    · simp only [quadSysToETRCq, List.mem_append, List.mem_flatMap, List.mem_range] at ha
      rcases ha with ((ha | ⟨t, ht, ha⟩) | ⟨i, hi, ha⟩) | ⟨k, hk, ha⟩
      · exact hpin_sat a ha
      · exact (hsq_blk t ht).2 a ha
      · exact (hyz_blk i hi).2 a ha
      · rw [List.getElem?_eq_getElem hk, Option.elim_some] at ha
        exact (hc_blk k hk).2 a ha

/-- Polynomial-time many-one reduction from `Cslib.Complexity.ETR` to `ETR-C(q)` (identical for all
`q : ℝ`). -/
def reduceETRToCq (word : List Bool) : ETRCqInstance :=
  quadSysToETRCq (compileETRWord word)

theorem isPolyTime_reduceETRToCq :
    ComputableInPolyTime reduceETRToCq encBits encETRCqInstance :=
  isPolyTime_quadSysToETRCq.comp isPolyTime_compileETRWord

/-- **Lemma 11 (`lem:cqhardness`, `main.tex` L486–494)**: for every `q > 0`, the decision problem
`ETR-C(q)` is $\exists\mathbb{R}$-hard. -/
theorem etrCq_existsRHard {q : ℝ} (_hq : 0 < q) :
    ExistsRHard encETRCqInstance (ETRCq q) := by
  rw [existsRHard_iff_polyTimeReducible_ETR]
  refine ⟨reduceETRToCq, isPolyTime_reduceETRToCq, fun word ↦ ?_⟩
  have hwf := wellFormed_compileETRWord word
  simp only [mem_ETRCq_iff, reduceETRToCq,
    and_iff_right (wellFormed_quadSysToETRCq hwf),
    satisfiable_quadSysToETRCq_iff q hwf, satisfiable_compileETRWord_iff]

/-! ### $\exists\mathbb{R}$-Completeness of `ETR-INV` (`main.tex` L117) -/

private lemma encTerm_eq_encList {n : ℕ} (t : Term n) :
    encTerm n t = encList encTermToken ((encTerm_tokens n t).map TermToken.ofFin) :=
  ((termTokensDecoder.decode_eq_some_iff _ _).mp (termTokensDecoder_decode_encTerm t)).symm

private lemma encFormula_eq_encList {n : ℕ} (p : Formula n) :
    encFormula n p =
      encList encFormulaToken ((encFormula_tokens n p).map FormulaToken.encodeTerms) :=
  ((formulaTokensDecoder.decode_eq_some_iff _ _).mp (formulaTokensDecoder_decode_encFormula p)).symm

private def andTokenWord : List Bool :=
  encList encFormulaToken [.inr (.inr (.inr (.inr (.inl ()))))]

private def trueFormulaWord : List Bool :=
  encFormula 0 (.not .false)

private lemma encFormula_foldr_and {n : ℕ} (L : List (Formula n)) :
    encFormula n (L.foldr .and (.not .false)) =
      (L.flatMap fun a ↦ andTokenWord ++ encFormula n a) ++ trueFormulaWord := by
  induction L with
  | nil =>
    simp only [List.foldr_nil, List.flatMap_nil, List.nil_append, trueFormulaWord,
      encFormula_eq_encList, encFormula_tokens, List.map_cons, FormulaToken.encodeTerms]
    rfl
  | cons a L ih =>
    simp only [List.foldr_cons, List.flatMap_cons, List.append_assoc, ← ih]
    simp only [encFormula_eq_encList, andTokenWord, encFormula_tokens, List.map_cons,
      List.map_append, encList_append, encList_cons, encList_nil, List.append_nil,
      FormulaToken.encodeTerms]
    rfl

private def boxLoWord (i : ℕ) : List Bool :=
  let tw := encList encTermToken
    [.inr (.inr (.inl ())), .inr (.inr (.inr ())), .inl 2, .inr (.inl i), .inl (-1)]
  encList encFormulaToken [.inr (.inr (.inr (.inl ()))), .inr (.inr (.inl tw))]

private def boxHiWord (i : ℕ) : List Bool :=
  let tw := encList encTermToken
    [.inr (.inr (.inl ())), .inl 2, .inr (.inr (.inr ())), .inl (-1), .inr (.inl i)]
  encList encFormulaToken [.inr (.inr (.inr (.inl ()))), .inr (.inr (.inl tw))]

private def invAtomWord : ETRInvConstraint → List Bool
  | .eqOne a =>
      let tw := encList encTermToken [.inr (.inr (.inl ())), .inr (.inl a), .inl (-1)]
      encList encFormulaToken [.inr (.inl tw)]
  | .addEq a b d =>
      let tw := encList encTermToken
        [.inr (.inr (.inl ())), .inr (.inr (.inl ())), .inr (.inl a), .inr (.inl b),
         .inr (.inr (.inr ())), .inl (-1), .inr (.inl d)]
      encList encFormulaToken [.inr (.inl tw)]
  | .mulOne a b =>
      let tw := encList encTermToken
        [.inr (.inr (.inl ())), .inr (.inr (.inr ())), .inr (.inl a), .inr (.inl b), .inl (-1)]
      encList encFormulaToken [.inr (.inl tw)]

private def boxLoFormula {n : ℕ} (i : Fin n) : Formula n :=
  .not (.ltZero (.add (.mul (.const 2) (.var i)) (.const (-1))))

private def boxHiFormula {n : ℕ} (i : Fin n) : Formula n :=
  .not (.ltZero (.add (.const 2) (.mul (.const (-1)) (.var i))))

private def invAtomFormula {n : ℕ} : (c : ETRInvConstraint) → c.WellFormed n → Formula n
  | .eqOne a, h => .eqZero (.add (.var ⟨a, h⟩) (.const (-1)))
  | .addEq a b d, h =>
      .eqZero (.add (.add (.var ⟨a, h.1⟩) (.var ⟨b, h.2.1⟩))
        (.mul (.const (-1)) (.var ⟨d, h.2.2⟩)))
  | .mulOne a b, h => .eqZero (.add (.mul (.var ⟨a, h.1⟩) (.var ⟨b, h.2⟩)) (.const (-1)))

private lemma encFormula_boxLo {n : ℕ} (i : Fin n) :
    encFormula n (boxLoFormula i) = boxLoWord i.1 := by
  simp [boxLoFormula, boxLoWord, encFormula_eq_encList, encTerm_eq_encList,
    encFormula_tokens, encTerm_tokens, FormulaToken.encodeTerms, TermToken.ofFin]

private lemma encFormula_boxHi {n : ℕ} (i : Fin n) :
    encFormula n (boxHiFormula i) = boxHiWord i.1 := by
  simp [boxHiFormula, boxHiWord, encFormula_eq_encList, encTerm_eq_encList,
    encFormula_tokens, encTerm_tokens, FormulaToken.encodeTerms, TermToken.ofFin]

private lemma encFormula_invAtom {n : ℕ} (c : ETRInvConstraint) (h : c.WellFormed n) :
    encFormula n (invAtomFormula c h) = invAtomWord c := by
  cases c <;>
    simp [invAtomFormula, invAtomWord, encFormula_eq_encList, encTerm_eq_encList,
      encFormula_tokens, encTerm_tokens, FormulaToken.encodeTerms, TermToken.ofFin]

/-- Polynomial-time reduction from `ETR-INV` to `Cslib.Complexity.ETR`. -/
def reduceInvToETR (inst : ETRInvInstance) : List Bool :=
  if inst.isWellFormed then
    let boxPart := (List.range inst.vars).flatMap fun i ↦
      (andTokenWord ++ boxLoWord i) ++ (andTokenWord ++ boxHiWord i)
    let csPart := inst.constraints.flatMap fun c ↦ andTokenWord ++ invAtomWord c
    (boxPart ++ csPart) ++ trueFormulaWord
  else encFormula 0 .false

private lemma isPolyTime_termTokList {α : Type} {enc : α ↪ List Bool}
    (L : List (α → TermToken)) (hL : ∀ f ∈ L, ComputableInPolyTime f enc encTermToken) :
    ComputableInPolyTime (fun u ↦ encList encTermToken (L.map fun f ↦ f u)) enc encBits := by
  have hlist : ComputableInPolyTime (fun u ↦ L.map fun f ↦ f u) enc (encList encTermToken) := by
    induction L with
    | nil => exact const []
    | cons f L ih =>
      exact (cons encTermToken).comp
        ((hL f List.mem_cons_self).prod (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)))
  exact hlist.of_enc_eq fun _ ↦ rfl

private lemma isPolyTime_varTok {α : Type} {enc : α ↪ List Bool} {v : α → ℕ}
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun u ↦ (Sum.inr (Sum.inl (v u)) : TermToken)) enc encTermToken :=
  (sumInr encIntBin _).comp ((sumInl encUnary _).comp hv)

private lemma isPolyTime_eqZeroWrap {α : Type} {enc : α ↪ List Bool} {tw : α → List Bool}
    (htw : ComputableInPolyTime tw enc encBits) :
    ComputableInPolyTime (fun u ↦ encList encFormulaToken [.inr (.inl (tw u))]) enc encBits := by
  have htok : ComputableInPolyTime (fun u ↦ (Sum.inr (Sum.inl (tw u)) : FormulaToken))
      enc encFormulaToken :=
    (sumInr encUnit _).comp ((sumInl encBits _).comp htw)
  exact ((cons encFormulaToken).comp (htok.prod (const []))).of_enc_eq fun _ ↦ rfl

private lemma isPolyTime_notLtZeroWrap {α : Type} {enc : α ↪ List Bool} {tw : α → List Bool}
    (htw : ComputableInPolyTime tw enc encBits) :
    ComputableInPolyTime
      (fun u ↦ encList encFormulaToken [.inr (.inr (.inr (.inl ()))), .inr (.inr (.inl (tw u)))])
      enc encBits := by
  have hlt : ComputableInPolyTime (fun u ↦ (Sum.inr (Sum.inr (Sum.inl (tw u))) : FormulaToken))
      enc encFormulaToken :=
    (sumInr encUnit _).comp ((sumInr encBits _).comp ((sumInl encBits _).comp htw))
  have hnot : ComputableInPolyTime
      (fun _ : α ↦ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) : FormulaToken))
      enc encFormulaToken := const _
  exact ((cons encFormulaToken).comp
    (hnot.prod ((cons encFormulaToken).comp (hlt.prod (const []))))).of_enc_eq fun _ ↦ rfl

private lemma isPolyTime_flatMapBits {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : α → List β} {f : α → β → List Bool}
    (hlist : ComputableInPolyTime list encA (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β ↦ f p.1 p.2) (encPair encA encB) encBits) :
    ComputableInPolyTime (fun a ↦ (list a).flatMap (f a)) encA encBits := by
  have hmapped : ComputableInPolyTime
      (fun a ↦ ((list a).map (f a)).map fun w ↦ w) encA (encList (encList encBool)) :=
    mapWithInput (mapWithInput hlist hf)
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp (snd _ _))
  have hflat : ComputableInPolyTime (fun a ↦ (list a).flatMap (f a))
      encA (encList encBool) :=
    ((flatten encBool).comp hmapped).of_enc_eq fun a ↦ by
      simp [List.flatMap_def, Function.comp_def]
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hflat)

theorem isPolyTime_ETRInvInstance_isWellFormed :
    ComputableInPolyTime ETRInvInstance.isWellFormed encETRInvInstance encBool := by
  have hvars : ComputableInPolyTime ETRInvInstance.vars encETRInvInstance encUnary := by fun_prop
  have hcs : ComputableInPolyTime ETRInvInstance.constraints
      encETRInvInstance (encList encETRInvConstraint) := by fun_prop
  have hpred : ComputableInPolyTime
      (fun p : ETRInvInstance × ETRInvConstraint ↦ p.2.isWellFormed p.1.vars)
      (encPair encETRInvInstance encETRInvConstraint) encBool := by
    have hn := hvars.comp (fst encETRInvInstance encETRInvConstraint)
    have ht := isPolyTime_ETRInvConstraint_toTuple.comp (snd encETRInvInstance encETRInvConstraint)
    have hAnd : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 && q.2)
        (encPair encBool encBool) encBool := of_finite _
    have hxa := unary_lt' ht.snd'.fst' hn
    have hxb := unary_lt' ht.snd'.snd'.fst' hn
    have hxd := unary_lt' ht.snd'.snd'.snd' hn
    have hmul := hAnd.comp (hxa.prod hxb)
    have hadd := hAnd.comp (hAnd.comp (hxa.prod hxb) |>.prod hxd)
    refine (ite ht.fst'.fst' hmul (ite ht.fst'.snd' hadd hxa)).of_enc_eq fun p ↦ ?_
    rcases p with ⟨_, _ | _ | _⟩
    · rfl
    · simp only [ETRInvConstraint.isWellFormed_eq_match, ETRInvConstraint.toTuple_eq_match,
      Function.comp_apply,
        ↓reduceIte, Bool.false_eq_true, Bool.and_assoc]; rfl
    · rfl
  exact allWithInput hcs hpred

theorem isPolyTime_reduceInvToETR :
    ComputableInPolyTime reduceInvToETR encETRInvInstance encBits := by
  have hvars : ComputableInPolyTime ETRInvInstance.vars encETRInvInstance encUnary := by fun_prop
  have hcs : ComputableInPolyTime ETRInvInstance.constraints
      encETRInvInstance (encList encETRInvConstraint) := by fun_prop
  have htokMem {α : Type} {enc : α ↪ List Bool} :
      ∀ (L : List (α → TermToken)), (∀ f ∈ L, ComputableInPolyTime f enc encTermToken) →
        ComputableInPolyTime (fun u ↦ encList encTermToken (L.map fun f ↦ f u)) enc encBits :=
    isPolyTime_termTokList
  have hlo : ComputableInPolyTime boxLoWord encUnary encBits := by
    refine isPolyTime_notLtZeroWrap (htokMem
      [fun _ ↦ .inr (.inr (.inl ())), fun _ ↦ .inr (.inr (.inr ())),
       fun _ ↦ .inl 2, fun i ↦ .inr (.inl i), fun _ ↦ .inl (-1)] ?_)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact const _
    · exact const _
    · exact const _
    · exact isPolyTime_varTok id'
    · exact const _
  have hhi : ComputableInPolyTime boxHiWord encUnary encBits := by
    refine isPolyTime_notLtZeroWrap (htokMem
      [fun _ ↦ .inr (.inr (.inl ())), fun _ ↦ .inl 2,
       fun _ ↦ .inr (.inr (.inr ())), fun _ ↦ .inl (-1), fun i ↦ .inr (.inl i)] ?_)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact const _
    · exact const _
    · exact const _
    · exact const _
    · exact isPolyTime_varTok id'
  have hatom : ComputableInPolyTime invAtomWord encETRInvConstraint encBits := by
    have ht := isPolyTime_ETRInvConstraint_toTuple
    have ha := isPolyTime_varTok ht.snd'.fst'
    have hb := isPolyTime_varTok ht.snd'.snd'.fst'
    have hd := isPolyTime_varTok ht.snd'.snd'.snd'
    have heq1 := isPolyTime_eqZeroWrap (htokMem (enc := encETRInvConstraint)
      [fun _ ↦ .inr (.inr (.inl ())),
       fun c : ETRInvConstraint ↦ .inr (.inl c.toTuple.2.1), fun _ ↦ .inl (-1)]
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact const _
        · exact ha
        · exact const _)
    have hadd := isPolyTime_eqZeroWrap (htokMem (enc := encETRInvConstraint)
      [fun _ ↦ .inr (.inr (.inl ())), fun _ ↦ .inr (.inr (.inl ())),
       fun c : ETRInvConstraint ↦ .inr (.inl c.toTuple.2.1),
       fun c : ETRInvConstraint ↦ .inr (.inl c.toTuple.2.2.1),
       fun _ ↦ .inr (.inr (.inr ())), fun _ ↦ .inl (-1),
       fun c : ETRInvConstraint ↦ .inr (.inl c.toTuple.2.2.2)]
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact const _
        · exact const _
        · exact ha
        · exact hb
        · exact const _
        · exact const _
        · exact hd)
    have hmul := isPolyTime_eqZeroWrap (htokMem (enc := encETRInvConstraint)
      [fun _ ↦ .inr (.inr (.inl ())), fun _ ↦ .inr (.inr (.inr ())),
       fun c : ETRInvConstraint ↦ .inr (.inl c.toTuple.2.1),
       fun c : ETRInvConstraint ↦ .inr (.inl c.toTuple.2.2.1),
       fun _ ↦ .inl (-1)]
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact const _
        · exact const _
        · exact ha
        · exact hb
        · exact const _)
    refine (ite ht.fst'.fst' hmul (ite ht.fst'.snd' hadd heq1)).of_enc_eq fun c ↦ ?_
    cases c <;> rfl
  have hboxPart := isPolyTime_flatMapBits
    (f := fun _ i ↦ (andTokenWord ++ boxLoWord i) ++ (andTokenWord ++ boxHiWord i))
    (range.comp hvars)
    (bitsAppend
      (bitsAppend (const andTokenWord) (hlo.comp (snd encETRInvInstance encUnary)))
      (bitsAppend (const andTokenWord) (hhi.comp (snd encETRInvInstance encUnary))))
  have hcsPart := isPolyTime_flatMapBits
    (f := fun _ c ↦ andTokenWord ++ invAtomWord c) hcs
    (bitsAppend (const andTokenWord) (hatom.comp (snd encETRInvInstance encETRInvConstraint)))
  have hbody := bitsAppend (bitsAppend hboxPart hcsPart) (const trueFormulaWord)
  exact ite isPolyTime_ETRInvInstance_isWellFormed hbody (const (encFormula 0 .false))

private lemma mem_foldr_and_iff {n : ℕ} (L : List (Formula n)) (x : Fin n → ℝ) :
    x ∈ (L.foldr Formula.and (.not .false)).solutionSet ↔ ∀ p ∈ L, x ∈ p.solutionSet := by
  induction L with
  | nil => simp [Formula.solutionSet]
  | cons p L ih => simp [Formula.solutionSet, ih]

/-- `ETR-INV` belongs to $\exists\mathbb{R}$. -/
theorem etrInv_mem_ExistsR : ETRInv ∈ ExistsR encETRInvInstance := by
  refine ⟨reduceInvToETR, isPolyTime_reduceInvToETR, fun inst ↦ ?_⟩
  by_cases hwf_b : inst.isWellFormed = true
  · have hwf : inst.WellFormed := (inst.isWellFormed_eq_true).mp hwf_b
    set n := inst.vars
    let boxFs : List (Formula n) :=
      (List.finRange n).flatMap fun i ↦ [boxLoFormula i, boxHiFormula i]
    let csFs : List (Formula n) :=
      inst.constraints.attach.map fun ⟨c, hc⟩ ↦ invAtomFormula c (hwf c hc)
    have hword : reduceInvToETR inst =
        encFormula n ((boxFs ++ csFs).foldr Formula.and (.not .false)) := by
      rw [reduceInvToETR, ite_eq_left hwf_b, encFormula_foldr_and, List.flatMap_append]
      refine congrArg (· ++ trueFormulaWord) (congrArg₂ (· ++ ·) ?_ ?_)
      · have hrange : List.range n = (List.finRange n).map Fin.val := by simp
        rw [hrange, List.flatMap_map]
        dsimp only [boxFs]
        induction (List.finRange n) with
        | nil => rfl
        | cons i tl ih =>
          simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
            encFormula_boxLo, encFormula_boxHi]
          rw [ih]
      · dsimp only [csFs]
        rw [List.flatMap_map]
        have hmap : inst.constraints.attach.map Subtype.val = inst.constraints :=
          List.unattach_attach
        conv_lhs => rw [← hmap, List.flatMap_map]
        congr 1; funext ⟨c, hc⟩
        simp only [encFormula_invAtom]
    rw [hword, Cslib.Complexity.encFormula_mem_ETR, mem_ETRInv_iff, and_iff_right hwf]
    refine ⟨fun ⟨σ, hbox, hsat⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · refine ⟨fun i ↦ σ i.1, (mem_foldr_and_iff _ _).mpr fun p hp ↦ ?_⟩
      simp only [boxFs, csFs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_attach] at hp
      rcases hp with ⟨i, rfl | rfl⟩ | ⟨⟨c, hc⟩, rfl⟩
      · simp only [boxLoFormula, Formula.solutionSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
          Term.eval, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
        linarith [(hbox i.1).1]
      · simp only [boxHiFormula, Formula.solutionSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
          Term.eval, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
        linarith [(hbox i.1).2]
      · have hsc := hsat c hc
        cases c <;>
          (simp only [invAtomFormula, Formula.solutionSet, Set.mem_ofPred_eq, Term.eval,
            Int.cast_neg, Int.cast_one, ETRInvConstraint.satisfiedBy_iff] at hsc ⊢; linarith)
    · have hall := (mem_foldr_and_iff _ _).mp hx
      let σ : ℕ → ℝ := fun u ↦ if hu : u < n then x ⟨u, hu⟩ else 1
      refine ⟨σ, fun u ↦ ?_, fun c hc ↦ ?_⟩
      · dsimp only [σ]
        by_cases hu : u < n
        · rw [dite_eq_left hu]
          have hlo := hall (boxLoFormula ⟨u, hu⟩)
            (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨⟨u, hu⟩, List.mem_finRange _, List.mem_cons_self⟩))
          have hhi := hall (boxHiFormula ⟨u, hu⟩)
            (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨⟨u, hu⟩, List.mem_finRange _, List.mem_cons_of_mem _ List.mem_cons_self⟩))
          simp only [boxLoFormula, boxHiFormula, Formula.solutionSet, Set.mem_compl_iff,
            Set.mem_ofPred_eq, Term.eval, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hlo hhi
          exact ⟨by linarith, by linarith⟩
        · rw [dite_eq_right hu]; norm_num [inRealBox_iff]
      · have hca := hall (invAtomFormula c (hwf c hc))
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_attach _ ⟨c, hc⟩)))
        have hwc := hwf c hc
        cases c with
        | eqOne a =>
          simp only [invAtomFormula, Formula.solutionSet, Set.mem_ofPred_eq, Term.eval,
            Int.cast_neg, Int.cast_one] at hca
          have ha : a < n := hwc
          change σ a = 1; dsimp only [σ]; rw [dite_eq_left ha]; linarith
        | addEq a b d =>
          simp only [invAtomFormula, Formula.solutionSet, Set.mem_ofPred_eq, Term.eval,
            Int.cast_neg, Int.cast_one] at hca
          rcases hwc with ⟨ha, hb, hd⟩
          change σ a + σ b = σ d
          dsimp only [σ]; rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hd]; linarith
        | mulOne a b =>
          simp only [invAtomFormula, Formula.solutionSet, Set.mem_ofPred_eq, Term.eval,
            Int.cast_neg, Int.cast_one] at hca
          rcases hwc with ⟨ha, hb⟩
          change σ a * σ b = 1
          dsimp only [σ]; rw [dite_eq_left ha, dite_eq_left hb]; linarith
  · have hnwf : ¬ inst.WellFormed := fun h ↦ hwf_b (inst.isWellFormed_eq_true.mpr h)
    rw [reduceInvToETR, ite_eq_right hwf_b, Cslib.Complexity.encFormula_mem_ETR]
    simp [mem_ETRInv_iff, hnwf, Formula.solutionSet]

/-- `ETR-INV` is $\exists\mathbb{R}$-hard. -/
theorem etrInv_existsRHard : ExistsRHard encETRInvInstance ETRInv := by
  let q₆ : ℝ := (2 : ℝ) ^ (-(6 : ℤ))
  refine (etrCq_existsRHard (q := q₆) (by positivity)).trans
    ⟨fun φ ↦ if φ.isWellFormed then reduceCqToInv 6 φ else ⟨1, [.addEq 0 0 0]⟩, ?_, fun φ ↦ ?_⟩
  · have hwf_poly : ComputableInPolyTime ETRCqInstance.isWellFormed encETRCqInstance encBool := by
      have hv : ComputableInPolyTime ETRCqInstance.vars encETRCqInstance encUnary := by fun_prop
      have hcs : ComputableInPolyTime ETRCqInstance.constraints
          encETRCqInstance (encList encCqAtom) := by fun_prop
      have hAnd : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 && q.2)
          (encPair encBool encBool) encBool := of_finite _
      have hp1 := fst encETRCqInstance encCqAtom
      have hp2 := snd encETRCqInstance encCqAtom
      have hn := hv.comp hp1
      have hpred := hAnd.comp ((unary_lt' (isPolyTime_CqAtom_x hp2) hn).prod
        (hAnd.comp ((unary_lt' (isPolyTime_CqAtom_y hp2) hn).prod
          (hAnd.comp ((unary_lt' (isPolyTime_CqAtom_z hp2) hn).prod
            (unary_lt' (isPolyTime_CqAtom_w hp2) hn))))))
      exact allWithInput (test := fun inst a ↦ a.isWellFormed inst.vars) hcs
        (hpred.of_enc_eq fun _ ↦ by simp [CqAtom.isWellFormed_eq_decide])
    exact ite hwf_poly (isPolyTime_reduceCqToInv 6)
      (const ({ vars := 1, constraints := [.addEq 0 0 0] } : ETRInvInstance))
  · dsimp only
    by_cases hb : φ.isWellFormed = true
    · have hwf : φ.WellFormed := φ.isWellFormed_eq_true.mp hb
      rw [ite_eq_left hb]
      rcases reduceCqToInv_unsatVal_bounds (le_rfl : 6 ≤ 6) φ hwf with ⟨hlo, hhi, -⟩
      have hq6 : (2 : ℝ) ^ (-(6 : ℕ) : ℤ) = q₆ := rfl
      rw [hq6] at hlo hhi
      simp only [mem_ETRCq_iff, mem_ETRInv_iff, and_iff_right hwf,
        and_iff_right (reduceCqToInv_wellFormed le_rfl hwf),
        ← ETRCqInstance.unsatVal_eq_zero_iff q₆, ← ETRInvInstance.unsatVal_eq_zero_iff]
      refine ⟨fun h0 ↦ le_antisymm (hhi.trans_eq h0) ?_, fun h0 ↦ le_antisymm ?_ ?_⟩
      · simp only [ETRInvInstance.unsatVal_eq_one_sub]; linarith [(reduceCqToInv 6 φ).optSat_le_one]
      · exact nonpos_of_mul_nonpos_right (hlo.trans_eq h0) (by positivity)
      · simp only [ETRCqInstance.unsatVal_eq_one_sub]; linarith [φ.optSat_le_one q₆]
    · have hnwf : ¬ φ.WellFormed := fun h ↦ hb (φ.isWellFormed_eq_true.mpr h)
      rw [ite_eq_right hb]
      refine ⟨fun h ↦ absurd h.1 hnwf, fun ⟨_, σ, hbox, hs⟩ ↦ ?_⟩
      have h0 : σ 0 + σ 0 = σ 0 := hs (.addEq 0 0 0) List.mem_cons_self
      linarith [(hbox 0).1]

/-- `ETR-INV` is $\exists\mathbb{R}$-complete (`main.tex` L117, Abrahamsen–Adamaszek–Miltzow
2021). -/
theorem etrInv_existsRComplete : ExistsRComplete encETRInvInstance ETRInv :=
  ⟨etrInv_mem_ExistsR, etrInv_existsRHard⟩

/-! ### Theorem 2 (`thm:main`): PCP Theorem / Inapproximability for `MAX-ETR-INV` -/

/-- Explicit soundness threshold `c ∈ (0, 1)` of **Theorem 2 (`thm:main`)**:
`mainGapC = 1 - (1266 + gapAmpK0)⁻¹ · gapAmpAlpha`. -/
noncomputable def mainGapC : ℝ :=
  1 - (1266 + (gapAmpK0 : ℝ))⁻¹ * gapAmpAlpha

theorem six_le_gapAmpK0 : 6 ≤ gapAmpK0 :=
  le_trans (by decide : 6 ≤ 20) twenty_le_gapAmpK0

theorem mainGapC_pos : 0 < mainGapC := by
  have h1 : (1266 + (gapAmpK0 : ℝ))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) gapAmpK0])
  have hmul : (1266 + (gapAmpK0 : ℝ))⁻¹ * gapAmpAlpha < 1 := by
    nlinarith [gapAmpAlpha_pos, gapAmpAlpha_le_one]
  unfold mainGapC; linarith

theorem mainGapC_lt_one : mainGapC < 1 := by
  have hpos : 0 < (1266 + (gapAmpK0 : ℝ))⁻¹ * gapAmpAlpha :=
    mul_pos (by positivity) gapAmpAlpha_pos
  unfold mainGapC; linarith

theorem one_sub_mainGapC : 1 - mainGapC = (1266 + (gapAmpK0 : ℝ))⁻¹ * gapAmpAlpha := by
  unfold mainGapC; ring

/-- Explicit polynomial-time gap-preserving reduction from `Gap-MAX-ETR-C(gapAmpQ0)_{1 - α}^1`
to `Gap-MAX-ETR-INV_{mainGapC}^1`. -/
theorem gapMaxETRCq_reduces_to_gapMaxETRInv :
    PromiseProblem.PolyTimeReducible encETRCqInstance encETRInvInstance
      (GapMaxETRCq gapAmpQ0 (1 - gapAmpAlpha) 1) (GapMaxETRInv mainGapC 1) := by
  refine ⟨reduceCqToInv gapAmpK0, isPolyTime_reduceCqToInv gapAmpK0, ?_, ?_⟩
  · intro φ ⟨hopt, hwf⟩
    refine ⟨?_, reduceCqToInv_wellFormed six_le_gapAmpK0 hwf⟩
    rcases reduceCqToInv_unsatVal_bounds six_le_gapAmpK0 φ hwf with ⟨_, hhi, -⟩
    have hq : (2 : ℝ) ^ (-(gapAmpK0 : ℤ)) = gapAmpQ0 := gapAmpQ0_eq.symm
    rw [hq, ETRInvInstance.unsatVal_eq_one_sub, ETRCqInstance.unsatVal_eq_one_sub] at hhi
    have hopt1 : 1 ≤ φ.optSat gapAmpQ0 := hopt
    change 1 ≤ (reduceCqToInv gapAmpK0 φ).optSat
    linarith
  · intro φ hno
    rw [mem_no_GapMaxETRCq_of_lt (by linarith [gapAmpAlpha_pos])] at hno
    rcases hno with ⟨hopt, hwf⟩
    rw [mem_no_GapMaxETRInv_of_lt mainGapC_lt_one]
    refine ⟨?_, reduceCqToInv_wellFormed six_le_gapAmpK0 hwf⟩
    rcases reduceCqToInv_unsatVal_bounds six_le_gapAmpK0 φ hwf with ⟨hlo, _, -⟩
    have hq : (2 : ℝ) ^ (-(gapAmpK0 : ℤ)) = gapAmpQ0 := gapAmpQ0_eq.symm
    rw [hq, ETRInvInstance.unsatVal_eq_one_sub, ETRCqInstance.unsatVal_eq_one_sub] at hlo
    have hge : gapAmpAlpha ≤ 1 - φ.optSat gapAmpQ0 := by linarith
    have hmul : (1266 + (gapAmpK0 : ℝ))⁻¹ * gapAmpAlpha ≤
        (1266 + (gapAmpK0 : ℝ))⁻¹ * (1 - φ.optSat gapAmpQ0) :=
      mul_le_mul_of_nonneg_left hge (by positivity)
    unfold mainGapC; linarith

/-- Explicit constant-range form of **Theorem 2 (`thm:main`)**: for every `c ∈ [mainGapC, 1)`,
`Gap-MAX-ETR-INV_c^1` is $\exists\mathbb{R}$-hard. -/
theorem gapMaxETRInv_existsRHard_of_mem_Ico {c : ℝ} (hc0 : mainGapC ≤ c) (hc1 : c < 1) :
    PromiseExistsRHard encETRInvInstance (GapMaxETRInv c 1) := by
  have hcq : PromiseExistsRHard encETRCqInstance (PromiseProblem.ofSet (ETRCq gapAmpQ0)) :=
    promiseExistsRHard_ofSet_iff.mpr (etrCq_existsRHard gapAmpQ0_pos)
  have hbase : PromiseExistsRHard encETRInvInstance (GapMaxETRInv mainGapC 1) :=
    (hcq.trans (gap_max_etr_cq_explicit gapAmpQ0_pos le_rfl)).trans
      gapMaxETRCq_reduces_to_gapMaxETRInv
  refine hbase.mono (fun _ h ↦ h) (fun inst hno ↦ ?_)
  rw [mem_no_GapMaxETRInv_of_lt mainGapC_lt_one] at hno
  rw [mem_no_GapMaxETRInv_of_lt hc1]
  exact ⟨hno.1.trans hc0, hno.2⟩

/-- **Theorem 2 (`thm:main`, `main.tex` L180–182)**: there is a constant `0 < c < 1` such that
`Gap-MAX-ETR-INV_c^1` is $\exists\mathbb{R}$-hard. -/
theorem gapMaxETRInv_existsRHard :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ PromiseExistsRHard encETRInvInstance (GapMaxETRInv c 1) :=
  ⟨mainGapC, mainGapC_pos, mainGapC_lt_one,
    gapMaxETRInv_existsRHard_of_mem_Ico le_rfl mainGapC_lt_one⟩

/-- Collapse corollary of **Theorem 2** (`main.tex` L184): if `Gap-MAX-ETR-INV_c^1` belongs to
`PromiseNP` for any `c ∈ [mainGapC, 1)`, then `ExistsR enc ⊆ NP enc` for every encoding `enc` (in
particular `ETR ∈ NP`). -/
theorem ExistsR_subset_NP_of_gapMaxETRInv_mem_PromiseNP {c : ℝ}
    (hc0 : mainGapC ≤ c) (hc1 : c < 1)
    (hNP : GapMaxETRInv c 1 ∈ PromiseNP encETRInvInstance)
    {α : Type} (enc : α ↪ List Bool) :
    ExistsR enc ⊆ NP enc :=
  (gapMaxETRInv_existsRHard_of_mem_Ico hc0 hc1).ExistsR_subset_NP_of_mem_PromiseNP hNP enc

end Papers.arxiv_2605_23517
