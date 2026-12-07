module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.WordRAM.CountBlock

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Counting: Tiled Slice Counting Subroutine (`CountWeightFix`)

Tiles arbitrary vertex slices `Y` (`yLen` vertices) and `Z` (`zLen` vertices) into `s × s`
sub-blocks (for `s = |X|`) and accumulates `sliceTriCount G wt' wVal S mode X Y Z` into `rAcc`
by calling `CountBlock.code mm` (`mm : SquareIntMMCallee r`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

private theorem blockTriCount_eq {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (w S mode : ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) :
    CountBlock.blockTriCount G wt' w S mode X Y Z =
      (let _ := Classical.decRel G.Adj
      ((Finset.univ : Finset (Fin s × Fin bLen × Fin cLen)).filter fun p =>
        G.Adj (X p.1) (Y p.2.1) ∧ G.Adj (Y p.2.1) (Z p.2.2) ∧ G.Adj (X p.1) (Z p.2.2) ∧
        w + wt' (Y p.2.1) + wt' (Z p.2.2) = S ∧
        (mode = 0 ∨ (wt' (Y p.2.1) ≠ wt' (Z p.2.2) ∧ wt' (Z p.2.2) ≠ w))).card) := rfl

/-- Exact count of ordered triples `(i, j, k) ∈ Fin s × Fin yLen × Fin zLen` forming a filtered
triangle `(X i, Y j, Z k)` in `G` with weight sum `wVal + wt' (Y j) + wt' (Z k) = S` (and
pairwise distinct weights when `mode ≠ 0`). -/
@[expose] noncomputable def sliceTriCount {n s yLen zLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (wVal S mode : ℕ) (X : Fin s → Fin n)
    (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n) : ℕ :=
  let _ := Classical.decRel G.Adj
  (Finset.univ.filter fun p : Fin s × Fin yLen × Fin zLen =>
    G.Adj (X p.1) (Y p.2.1) ∧ G.Adj (Y p.2.1) (Z p.2.2) ∧ G.Adj (X p.1) (Z p.2.2) ∧
    wVal + wt' (Y p.2.1) + wt' (Z p.2.2) = S ∧
    (mode = 0 ∨ (wt' (Y p.2.1) ≠ wt' (Z p.2.2) ∧ wt' (Z p.2.2) ≠ wVal))).card

theorem sliceTriCount_eq {n s yLen zLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (wVal S mode : ℕ) (X : Fin s → Fin n)
    (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n) :
    sliceTriCount G wt' wVal S mode X Y Z =
      (let _ := Classical.decRel G.Adj
      (Finset.univ.filter fun p : Fin s × Fin yLen × Fin zLen =>
        G.Adj (X p.1) (Y p.2.1) ∧ G.Adj (Y p.2.1) (Z p.2.2) ∧ G.Adj (X p.1) (Z p.2.2) ∧
        wVal + wt' (Y p.2.1) + wt' (Z p.2.2) = S ∧
        (mode = 0 ∨ (wt' (Y p.2.1) ≠ wt' (Z p.2.2) ∧ wt' (Z p.2.2) ≠ wVal))).card) := rfl

theorem sliceTriCount_le {n s yLen zLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S mode : ℕ) (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n) :
    sliceTriCount G wt' wVal S mode X Y Z ≤ s * (yLen * zLen) := by
  classical
  unfold sliceTriCount
  exact (Finset.card_filter_le _ _).trans_eq (by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin])

private theorem sliceTriCount_zero_y {n s zLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S mode : ℕ) (X : Fin s → Fin n) (Y : Fin 0 → Fin n) (Z : Fin zLen → Fin n) :
    sliceTriCount G wt' wVal S mode X Y Z = 0 := by
  have := sliceTriCount_le G wt' wVal S mode X Y Z
  omega

private theorem sliceTriCount_zero_z {n s yLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S mode : ℕ) (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin 0 → Fin n) :
    sliceTriCount G wt' wVal S mode X Y Z = 0 := by
  have := sliceTriCount_le G wt' wVal S mode X Y Z
  omega

private theorem sliceTriCount_congr_z {n s bLen z1 z2 : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (wVal S mode : ℕ) (X : Fin s → Fin n) (Y : Fin bLen → Fin n)
    (Z1 : Fin z1 → Fin n) (Z2 : Fin z2 → Fin n) (hz : z1 = z2)
    (hval : ∀ k : ℕ, (hk1 : k < z1) → (hk2 : k < z2) → Z1 ⟨k, hk1⟩ = Z2 ⟨k, hk2⟩) :
    sliceTriCount G wt' wVal S mode X Y Z1 = sliceTriCount G wt' wVal S mode X Y Z2 := by
  subst hz
  have heq : Z1 = Z2 := funext fun k => hval k.val k.isLt k.isLt
  subst heq; rfl

private theorem sliceTriCount_congr_y {n s y1 y2 zLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (wVal S mode : ℕ) (X : Fin s → Fin n)
    (Y1 : Fin y1 → Fin n) (Y2 : Fin y2 → Fin n) (Z : Fin zLen → Fin n) (hy : y1 = y2)
    (hval : ∀ j : ℕ, (hj1 : j < y1) → (hj2 : j < y2) → Y1 ⟨j, hj1⟩ = Y2 ⟨j, hj2⟩) :
    sliceTriCount G wt' wVal S mode X Y1 Z = sliceTriCount G wt' wVal S mode X Y2 Z := by
  subst hy
  have heq : Y1 = Y2 := funext fun j => hval j.val j.isLt j.isLt
  subst heq; rfl

private theorem sliceTriCount_splitZ {n s bLen zOff cLen zLen : ℕ}
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (wVal S mode : ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin zLen → Fin n)
    (hc : cLen = min (zLen - zOff) s) (hz : zOff ≤ zLen) :
    sliceTriCount G wt' wVal S mode X Y
        (fun k : Fin (min (zOff + cLen) zLen) => Z ⟨k.val, by omega⟩) =
      sliceTriCount G wt' wVal S mode X Y
        (fun k : Fin zOff => Z ⟨k.val, by omega⟩) +
      CountBlock.blockTriCount G wt' wVal S mode X Y
        (fun k : Fin cLen => Z ⟨zOff + k.val, by omega⟩) := by
  classical
  have hmin : min (zOff + cLen) zLen = zOff + cLen := by omega
  unfold sliceTriCount
  rw [blockTriCount_eq]
  let P : Fin s × Fin bLen × Fin zLen → Prop := fun p =>
    G.Adj (X p.1) (Y p.2.1) ∧ G.Adj (Y p.2.1) (Z p.2.2) ∧ G.Adj (X p.1) (Z p.2.2) ∧
    wVal + wt' (Y p.2.1) + wt' (Z p.2.2) = S ∧
    (mode = 0 ∨ (wt' (Y p.2.1) ≠ wt' (Z p.2.2) ∧ wt' (Z p.2.2) ≠ wVal))
  let S_tot := Finset.univ.filter (fun p : Fin s × Fin bLen × Fin (min (zOff + cLen) zLen) =>
    P (p.1, p.2.1, ⟨p.2.2.val, by omega⟩))
  let S_1 := Finset.univ.filter (fun p : Fin s × Fin bLen × Fin zOff =>
    P (p.1, p.2.1, ⟨p.2.2.val, by omega⟩))
  let S_2 := Finset.univ.filter (fun p : Fin s × Fin bLen × Fin cLen =>
    P (p.1, p.2.1, ⟨zOff + p.2.2.val, by omega⟩))
  let e1 : (Fin s × Fin bLen × Fin zOff) → Fin s × Fin bLen × Fin (min (zOff + cLen) zLen) :=
    fun p => (p.1, p.2.1, ⟨p.2.2.val, by omega⟩)
  let e2 : (Fin s × Fin bLen × Fin cLen) → Fin s × Fin bLen × Fin (min (zOff + cLen) zLen) :=
    fun p => (p.1, p.2.1, ⟨zOff + p.2.2.val, by omega⟩)
  have he1_inj : Function.Injective e1 := fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have h1 := congrArg Prod.fst h; have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.2.2.val) h
    subst h1 h2; congr; exact Fin.ext h3
  have he2_inj : Function.Injective e2 := fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have h1 := congrArg Prod.fst h; have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.2.2.val) h
    subst h1 h2; congr; exact Fin.ext (by dsimp [e2] at h3; omega)
  have hpart : S_tot = S_1.image e1 ∪ S_2.image e2 := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, S_tot, S_1, S_2]
    constructor
    · intro hP
      by_cases hk : k.val < zOff
      · left; exact ⟨(i, j, ⟨k.val, hk⟩), hP, rfl⟩
      · right
        have hksub : zOff + (k.val - zOff) = k.val := by omega
        refine ⟨(i, j, ⟨k.val - zOff, by omega⟩), ?_, ?_⟩
        · dsimp only [P] at hP ⊢; simp only [hksub]; exact hP
        · dsimp [e2]; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hksub))
    · rintro (⟨⟨a, b, c⟩, hc', heq⟩ | ⟨⟨a, b, c⟩, hc', heq⟩)
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun x => x.2.1) heq
        have h3 := congrArg (fun x => x.2.2.val) heq
        dsimp [e1] at h1 h2 h3; subst h1 h2; dsimp only [P] at hc' ⊢; simp only [← h3]; exact hc'
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun x => x.2.1) heq
        have h3 := congrArg (fun x => x.2.2.val) heq
        dsimp [e2] at h1 h2 h3; subst h1 h2; dsimp only [P] at hc' ⊢; simp only [← h3]; exact hc'
  have hdisj : Disjoint (S_1.image e1) (S_2.image e2) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨⟨_, _, k1⟩, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨⟨_, _, k2⟩, _, heq⟩ := Finset.mem_image.mp hx2
    have hv := congrArg (fun y => y.2.2.val) heq
    dsimp [e1, e2] at hv; omega
  change S_tot.card = S_1.card + S_2.card
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ he1_inj,
    Finset.card_image_of_injective _ he2_inj]

private theorem sliceTriCount_splitY {n s yOff bLen yLen zLen : ℕ}
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (wVal S mode : ℕ)
    (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hb : bLen = min (yLen - yOff) s) (hy : yOff ≤ yLen) :
    sliceTriCount G wt' wVal S mode X
        (fun j : Fin (min (yOff + bLen) yLen) => Y ⟨j.val, by omega⟩) Z =
      sliceTriCount G wt' wVal S mode X
        (fun j : Fin yOff => Y ⟨j.val, by omega⟩) Z +
      sliceTriCount G wt' wVal S mode X
        (fun j : Fin bLen => Y ⟨yOff + j.val, by omega⟩) Z := by
  classical
  have hmin : min (yOff + bLen) yLen = yOff + bLen := by omega
  unfold sliceTriCount
  let P : Fin s × Fin yLen × Fin zLen → Prop := fun p =>
    G.Adj (X p.1) (Y p.2.1) ∧ G.Adj (Y p.2.1) (Z p.2.2) ∧ G.Adj (X p.1) (Z p.2.2) ∧
    wVal + wt' (Y p.2.1) + wt' (Z p.2.2) = S ∧
    (mode = 0 ∨ (wt' (Y p.2.1) ≠ wt' (Z p.2.2) ∧ wt' (Z p.2.2) ≠ wVal))
  let S_tot := Finset.univ.filter (fun p : Fin s × Fin (min (yOff + bLen) yLen) × Fin zLen =>
    P (p.1, ⟨p.2.1.val, by omega⟩, p.2.2))
  let S_1 := Finset.univ.filter (fun p : Fin s × Fin yOff × Fin zLen =>
    P (p.1, ⟨p.2.1.val, by omega⟩, p.2.2))
  let S_2 := Finset.univ.filter (fun p : Fin s × Fin bLen × Fin zLen =>
    P (p.1, ⟨yOff + p.2.1.val, by omega⟩, p.2.2))
  let e1 : (Fin s × Fin yOff × Fin zLen) → Fin s × Fin (min (yOff + bLen) yLen) × Fin zLen :=
    fun p => (p.1, ⟨p.2.1.val, by omega⟩, p.2.2)
  let e2 : (Fin s × Fin bLen × Fin zLen) → Fin s × Fin (min (yOff + bLen) yLen) × Fin zLen :=
    fun p => (p.1, ⟨yOff + p.2.1.val, by omega⟩, p.2.2)
  have he1_inj : Function.Injective e1 := fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have h1 := congrArg Prod.fst h; have h2 := congrArg (fun x => x.2.1.val) h
    have h3 := congrArg (fun x => x.2.2) h
    subst h1 h3; congr; exact Fin.ext h2
  have he2_inj : Function.Injective e2 := fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have h1 := congrArg Prod.fst h; have h2 := congrArg (fun x => x.2.1.val) h
    have h3 := congrArg (fun x => x.2.2) h
    subst h1 h3; congr; exact Fin.ext (by dsimp [e2] at h2; omega)
  have hpart : S_tot = S_1.image e1 ∪ S_2.image e2 := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, S_tot, S_1, S_2]
    constructor
    · intro hP
      by_cases hj : j.val < yOff
      · left; exact ⟨(i, ⟨j.val, hj⟩, k), hP, rfl⟩
      · right
        have hjsub : yOff + (j.val - yOff) = j.val := by omega
        refine ⟨(i, ⟨j.val - yOff, by omega⟩, k), ?_, ?_⟩
        · dsimp only [P] at hP ⊢; simp only [hjsub]; exact hP
        · dsimp [e2]; exact Prod.ext rfl (Prod.ext (Fin.ext hjsub) rfl)
    · rintro (⟨⟨a, b, c⟩, hc', heq⟩ | ⟨⟨a, b, c⟩, hc', heq⟩)
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun x => x.2.1.val) heq
        have h3 := congrArg (fun x => x.2.2) heq
        dsimp [e1] at h1 h2 h3; subst h1 h3; dsimp only [P] at hc' ⊢; simp only [← h2]; exact hc'
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun x => x.2.1.val) heq
        have h3 := congrArg (fun x => x.2.2) heq
        dsimp [e2] at h1 h2 h3; subst h1 h3; dsimp only [P] at hc' ⊢; simp only [← h2]; exact hc'
  have hdisj : Disjoint (S_1.image e1) (S_2.image e2) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨⟨_, j1, _⟩, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨⟨_, j2, _⟩, _, heq⟩ := Finset.mem_image.mp hx2
    have hv := congrArg (fun y => y.2.1.val) heq
    dsimp [e1, e2] at hv; omega
  change S_tot.card = S_1.card + S_2.card
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ he1_inj,
    Finset.card_image_of_injective _ he2_inj]

namespace CountWeightFix

/-- Caller registers (`0..13`: inputs `0..12`, accumulator `rAcc = 13`) plus scratch `14..21`. -/
abbrev callerRegs : ℕ := 22

/-- Total register count `callerRegs + (CountBlock.baseRegs + (r + 5))`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + (CountBlock.baseRegs + (r + 5))

theorem callerRegs_eq : callerRegs = 22 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + (CountBlock.baseRegs + (r + 5)) := rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: fixed uniform weight `wVal` of `X`. -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: size `s = |X|`. -/
abbrev rS {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: base address of slice `X`. -/
abbrev rX {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: base address of slice `Y`. -/
abbrev rYBase {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `8`: length `yLen` of slice `Y`. -/
abbrev rYLen {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `9`: base address of slice `Z`. -/
abbrev rZBase {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `10`: length `zLen` of slice `Z`. -/
abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `12`: counting mode (`0` all, `≠ 0` distinct weights). -/
abbrev rMode {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `13`: accumulated triangle count `rAcc`. -/
abbrev rAcc {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩

theorem rN_val {r : ℕ} : (rN (r := r)).val = 0 := rfl
theorem rAdj_val {r : ℕ} : (rAdj (r := r)).val = 1 := rfl
theorem rWt_val {r : ℕ} : (rWt (r := r)).val = 2 := rfl
theorem rW_val {r : ℕ} : (rW (r := r)).val = 3 := rfl
theorem rTarget_val {r : ℕ} : (rTarget (r := r)).val = 4 := rfl
theorem rS_val {r : ℕ} : (rS (r := r)).val = 5 := rfl
theorem rX_val {r : ℕ} : (rX (r := r)).val = 6 := rfl
theorem rYBase_val {r : ℕ} : (rYBase (r := r)).val = 7 := rfl
theorem rYLen_val {r : ℕ} : (rYLen (r := r)).val = 8 := rfl
theorem rZBase_val {r : ℕ} : (rZBase (r := r)).val = 9 := rfl
theorem rZLen_val {r : ℕ} : (rZLen (r := r)).val = 10 := rfl
theorem rMat_val {r : ℕ} : (rMat (r := r)).val = 11 := rfl
theorem rMode_val {r : ℕ} : (rMode (r := r)).val = 12 := rfl
theorem rAcc_val {r : ℕ} : (rAcc (r := r)).val = 13 := rfl

private abbrev rYOff {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
private abbrev rZOff {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
private abbrev rYRem {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
private abbrev rZRem {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
private abbrev rBLen {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
private abbrev rCLen {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
private abbrev rYCur {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
private abbrev rZCur {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `CountBlock.code mm`. -/
abbrev cbBank {r : ℕ} (k : Fin (CountBlock.baseRegs + (r + 5))) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem cbBank_injective {r : ℕ} : Function.Injective (cbBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [cbBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_cbBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (CountBlock.baseRegs + (r + 5))) : cbBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cbBank] at hv; omega

private def prepZLen {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZRem ← rZLen - rZOff;
  if rZRem < rS then [ rCLen ← rZRem ] else [ rCLen ← rS ];
  rZCur ← rZBase + rZOff ]

private def prepZCopy {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (cbBank CountBlock.rN) rN)⟫;
  ⟪.op (.copy (cbBank CountBlock.rAdj) rAdj)⟫;
  ⟪.op (.copy (cbBank CountBlock.rWt) rWt)⟫;
  ⟪.op (.copy (cbBank CountBlock.rW) rW)⟫;
  ⟪.op (.copy (cbBank CountBlock.rTarget) rTarget)⟫;
  ⟪.op (.copy (cbBank CountBlock.rS) rS)⟫;
  ⟪.op (.copy (cbBank CountBlock.rX) rX)⟫;
  ⟪.op (.copy (cbBank CountBlock.rY) rYCur)⟫;
  ⟪.op (.copy (cbBank CountBlock.rBLen) rBLen)⟫;
  ⟪.op (.copy (cbBank CountBlock.rZ) rZCur)⟫;
  ⟪.op (.copy (cbBank CountBlock.rCLen) rCLen)⟫;
  ⟪.op (.copy (cbBank CountBlock.rMat) rMat)⟫;
  ⟪.op (.copy (cbBank CountBlock.rMode) rMode)⟫;
  ⟪.op (.copy (cbBank CountBlock.rAcc) rAcc)⟫ ]

private def finZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rAcc (cbBank CountBlock.rAcc))⟫;
  rZOff ← rZOff + rS ]

private def zBody {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepZLen⟫;
  ⟪prepZCopy⟫;
  ⟪(CountBlock.code mm).rename cbBank⟫;
  ⟪finZ⟫ ]

private def prepY {r : ℕ} : Code .standard (totalRegs r) := ram[
  rYRem ← rYLen - rYOff;
  if rYRem < rS then [ rBLen ← rYRem ] else [ rBLen ← rS ];
  rYCur ← rYBase + rYOff;
  rZOff ← #0 ]

private def yBody {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepY⟫;
  while rZOff < rZLen do [ ⟪zBody mm⟫ ];
  rYOff ← rYOff + rS ]

/-- Full tiled Word-RAM counting subroutine calling `mm : SquareIntMMCallee r`:
splits `Y` (`yLen`) and `Z` (`zLen`) into `ceilDiv yLen s * ceilDiv zLen s` square blocks of
side `s = |X|` and accumulates `sliceTriCount G wt' wVal S mode X Y Z` into `rAcc`. -/
def code {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  rYOff ← #0;
  while rYOff < rYLen do [ ⟪yBody mm⟫ ] ]

private theorem time_bound_arith (s qY qZ tMM : ℕ) (hs : 1 ≤ s) :
    1 + (qY * (6 + (qZ * (5 + (14 + (tMM + 120 * (s * s) + 2)) + 2) + 2) + 1 + 2) + 2) ≤
      qY * qZ * (tMM + 150 * (s * s)) + 12 * qY + 5 := by
  have h1s : 1 ≤ s * s := Nat.mul_le_mul hs hs
  have hadd : qY * qZ * 25 ≤ qY * qZ * (30 * (s * s)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul : qY * qZ * (tMM + 120 * (s * s) + 25) ≤ qY * qZ * (tMM + 150 * (s * s)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hexp : 1 + (qY * (6 + (qZ * (5 + (14 + (tMM + 120 * (s * s) + 2)) + 2) + 2) + 1 + 2) + 2) ≤
      qY * qZ * (tMM + 120 * (s * s) + 25) + 12 * qY + 5 := by
    have hmul' : qY * (qZ * (tMM + 120 * (s * s) + 23)) =
        qY * qZ * (tMM + 120 * (s * s) + 23) := (Nat.mul_assoc _ _ _).symm
    have h23 : qY * qZ * (tMM + 120 * (s * s) + 23) ≤ qY * qZ * (tMM + 120 * (s * s) + 25) :=
      Nat.mul_le_mul_left _ (by omega)
    linarith [show qY * (6 + (qZ * (5 + (14 + (tMM + 120 * (s * s) + 2)) + 2) + 2) + 1 + 2) =
        qY * (qZ * (tMM + 120 * (s * s) + 23)) + 11 * qY by ring]
  omega

private structure RegsOK {r : ℕ}
    (n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode : ℕ)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = adjBase
  hrWt : u.regs rWt = wtBase
  hrW : u.regs rW = wVal
  hrT : u.regs rTarget = S
  hrS : u.regs rS = s
  hrX : u.regs rX = xBase
  hrYB : u.regs rYBase = yBase
  hrYL : u.regs rYLen = yLen
  hrZB : u.regs rZBase = zBase
  hrZL : u.regs rZLen = zLen
  hrMat : u.regs rMat = matBase
  hrMode : u.regs rMode = mode

private theorem RegsOK.of_agree
    {r n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode : ℕ}
    {u v : Data (totalRegs r)}
    (h : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode u)
    (hag : ∀ k : Fin (totalRegs r), k.val ≤ 12 → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrWt := by rw [hag _ (by simp)]; exact h.hrWt
  hrW := by rw [hag _ (by simp)]; exact h.hrW
  hrT := by rw [hag _ (by simp)]; exact h.hrT
  hrS := by rw [hag _ (by simp)]; exact h.hrS
  hrX := by rw [hag _ (by simp)]; exact h.hrX
  hrYB := by rw [hag _ (by simp)]; exact h.hrYB
  hrYL := by rw [hag _ (by simp)]; exact h.hrYL
  hrZB := by rw [hag _ (by simp)]; exact h.hrZB
  hrZL := by rw [hag _ (by simp)]; exact h.hrZL
  hrMat := by rw [hag _ (by simp)]; exact h.hrMat
  hrMode := by rw [hag _ (by simp)]; exact h.hrMode

private theorem RegsOK.set_scratch_iff
    {r n aB wB wV S s xB yB yL zB zL mB mode : ℕ}
    {u : Data (totalRegs r)} {k : Fin (totalRegs r)} (hk : 13 ≤ k.val) (val : ℕ) :
    RegsOK n aB wB wV S s xB yB yL zB zL mB mode (u.set k val) ↔
      RegsOK n aB wB wV S s xB yB yL zB zL mB mode u := by
  have hne : ∀ j : Fin (totalRegs r), j.val ≤ 12 → j ≠ k := fun j hj heq => by
    subst heq; omega
  exact ⟨fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

private theorem exec_prepZLen
    {r w n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode yOff zOff bLen : ℕ}
    (p : Data (totalRegs r))
    (hReg : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode p)
    (hpYO : p.regs rYOff = yOff) (hpZO : p.regs rZOff = zOff)
    (hpBL : p.regs rBLen = bLen) (hpYC : p.regs rYCur = yBase + yOff)
    (hfZRem : Fits w (zLen - zOff)) (hfZCur : Fits w (zBase + zOff)) :
    ∃ q0 : Data (totalRegs r),
      ExecWithin w prepZLen p q0 5 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode q0 ∧
      q0.regs rYOff = yOff ∧ q0.regs rZOff = zOff ∧ q0.regs rBLen = bLen ∧
      q0.regs rYCur = yBase + yOff ∧ q0.regs rAcc = p.regs rAcc ∧
      q0.regs rCLen = min (zLen - zOff) s ∧ q0.regs rZCur = zBase + zOff ∧
      q0.mem = p.mem := by
  by_cases hlt : zLen - zOff < s
  · refine WP.exists_execWithin ?_
    unfold prepZLen
    wram_exec [hReg.hrZL, hpZO, hReg.hrS, hReg.hrZB, hlt, hfZRem, hfZCur]
    exact ⟨by simpa [RegsOK.set_scratch_iff] using hReg,
      by wram_simp [hpYO], by wram_simp [hpZO], by wram_simp [hpBL], by wram_simp [hpYC],
      by wram_simp, by wram_simp; omega, by wram_simp, rfl⟩
  · refine WP.exists_execWithin ?_
    unfold prepZLen
    wram_exec [hReg.hrZL, hpZO, hReg.hrS, hReg.hrZB, hlt, hfZRem, hfZCur]
    exact ⟨by simpa [RegsOK.set_scratch_iff] using hReg,
      by wram_simp [hpYO], by wram_simp [hpZO], by wram_simp [hpBL], by wram_simp [hpYC],
      by wram_simp, by wram_simp; omega, by wram_simp, rfl⟩

private theorem exec_prepZCopy
    {r w n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode yOff zOff
      bLen cLen : ℕ}
    (q0 : Data (totalRegs r))
    (hReg : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode q0)
    (hYC : q0.regs rYCur = yBase + yOff) (hBL : q0.regs rBLen = bLen)
    (hZC : q0.regs rZCur = zBase + zOff) (hCL : q0.regs rCLen = cLen) :
    ∃ q : Data (totalRegs r),
      ExecWithin w prepZCopy q0 q 14 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = q0.regs k) ∧
      q.regs (cbBank CountBlock.rN) = n ∧
      q.regs (cbBank CountBlock.rAdj) = adjBase ∧
      q.regs (cbBank CountBlock.rWt) = wtBase ∧
      q.regs (cbBank CountBlock.rW) = wVal ∧
      q.regs (cbBank CountBlock.rTarget) = S ∧
      q.regs (cbBank CountBlock.rS) = s ∧
      q.regs (cbBank CountBlock.rX) = xBase ∧
      q.regs (cbBank CountBlock.rY) = yBase + yOff ∧
      q.regs (cbBank CountBlock.rBLen) = bLen ∧
      q.regs (cbBank CountBlock.rZ) = zBase + zOff ∧
      q.regs (cbBank CountBlock.rCLen) = cLen ∧
      q.regs (cbBank CountBlock.rMat) = matBase ∧
      q.regs (cbBank CountBlock.rMode) = mode ∧
      q.regs (cbBank CountBlock.rAcc) = q0.regs rAcc ∧
      q.mem = q0.mem := by
  refine WP.exists_execWithin ?_
  unfold prepZCopy
  wram_exec []
  have hN' : q0.regs 0 = n := hReg.hrN
  have hA' : q0.regs 1 = adjBase := hReg.hrAdj
  refine ⟨fun k hk => by
      simp only [Data.set_regs, Function.update_of_ne (caller_ne_cbBank k hk _).symm],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
  · simp [Data.set_regs, Function.update, Fin.ext_iff, cbBank, callerRegs,
      hN', hA', hReg.hrWt, hReg.hrW, hReg.hrT, hReg.hrS, hReg.hrX,
      hYC, hBL, hZC, hCL, hReg.hrMat, hReg.hrMode]

/-- Certified execution of `CountWeightFix.code mm`: tiles `Y` and `Z` into `s × s` blocks calling
`CountBlock.code mm`, adding `sliceTriCount G wt' wVal S mode X Y Z` into `rAcc` in
`≤ ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 150 * (s * s)) + 12 * ceilDiv yLen s + 5`
instructions while preserving all caller memory `< matBase` and all input protocol registers. -/
theorem exec {r w n s yLen zLen adjBase wtBase xBase yBase zBase matBase wVal S mode maxW : ℕ}
    (mm : SquareIntMMCallee r) (x : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hs : 0 < s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + yLen ≤ matBase)
    (hz_lt : zBase + zLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hfit_acc : Fits w (x.regs rAcc + s * (yLen * zLen)))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrTarget : x.regs rTarget = S) (hrS : x.regs rS = s)
    (hrX : x.regs rX = xBase) (hrYBase : x.regs rYBase = yBase) (hrYLen : x.regs rYLen = yLen)
    (hrZBase : x.regs rZBase = zBase) (hrZLen : x.regs rZLen = zLen)
    (hrMat : x.regs rMat = matBase) (hrMode : x.regs rMode = mode)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin yLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin zLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (code mm) x y
        (ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 150 * (s * s)) +
          12 * ceilDiv yLen s + 5) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rW = wVal ∧ y.regs rTarget = S ∧ y.regs rS = s ∧
      y.regs rX = xBase ∧ y.regs rYBase = yBase ∧ y.regs rYLen = yLen ∧
      y.regs rZBase = zBase ∧ y.regs rZLen = zLen ∧ y.regs rMat = matBase ∧
      y.regs rMode = mode ∧
      y.regs rAcc = x.regs rAcc + sliceTriCount G wt' wVal S mode X Y Z ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  classical
  let yPrefix (yLim : ℕ) : ℕ :=
    sliceTriCount G wt' wVal S mode X
      (fun j : Fin (min yLim yLen) => Y ⟨j.val, by omega⟩) Z
  let YInv (yOff : ℕ) (u : Data (totalRegs r)) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode u ∧
    (∀ a < matBase, u.mem a = x.mem a) ∧
    u.regs rAcc = x.regs rAcc + yPrefix yOff
  have hne_sc : ∀ (k a : Fin (totalRegs r)), k.val ≤ 12 → 13 ≤ a.val → k ≠ a :=
    fun k a hk ha h => by subst h; omega
  have hY_step : ∀ u, YInv (u.regs rYOff) u → u.regs rYOff < yLen →
      ∃ v, ExecWithin w (yBody mm) u v
          (6 + (ceilDiv zLen s * (5 + (14 + (mm.time s + 120 * (s * s) + 2)) + 2) + 2) + 1) ∧
        YInv (u.regs rYOff + s) v ∧ v.regs rYOff = u.regs rYOff + s := by
    intro u ⟨hReg, huMem, huAcc⟩ hyOff_lt
    set yOff := u.regs rYOff
    have huYO : u.regs rYOff = yOff := rfl
    let bLen := min (yLen - yOff) s
    have hbLen_le : bLen ≤ s := Nat.min_le_right _ _
    have hbLen_y : yOff + bLen ≤ yLen := by
      have := Nat.min_le_left (yLen - yOff) s; omega
    have hbLen_eq : min (yOff + s) yLen - min yOff yLen = bLen := by omega
    have hfYRem : Fits w (yLen - yOff) := hfit_mat.of_le (by omega)
    have hfYCur : Fits w (yBase + yOff) := hfit_mat.of_le (by omega)
    let Ysub : Fin bLen → Fin n := fun j => Y ⟨yOff + j.val, by omega⟩
    let ZInv (zOff : ℕ) (p : Data (totalRegs r)) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode p ∧
      p.regs rYOff = yOff ∧ p.regs rBLen = bLen ∧ p.regs rYCur = yBase + yOff ∧
      (∀ a < matBase, p.mem a = x.mem a) ∧
      p.regs rAcc = x.regs rAcc + yPrefix yOff +
        sliceTriCount G wt' wVal S mode X Ysub
          (fun k : Fin (min zOff zLen) => Z ⟨k.val, by omega⟩)
    have hZ_init : ∃ p0, ExecWithin w prepY u p0 6 ∧ ZInv 0 p0 ∧ p0.regs rZOff = 0 := by
      have hz0 : sliceTriCount G wt' wVal S mode X Ysub
          (fun k : Fin (min 0 zLen) => Z ⟨k.val, by omega⟩) = 0 := by
        unfold sliceTriCount
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ⟨_, _, k⟩ _ =>
          absurd k.isLt (by omega))
      by_cases hlt : yLen - yOff < s
      · have hb_eq : bLen = yLen - yOff := Nat.min_eq_left (by omega)
        refine WP.exists_execWithin ?_
        unfold prepY
        wram_exec [hReg.hrYL, huYO, hReg.hrS, hReg.hrYB, hlt, hfYRem, hfYCur]
        refine ⟨⟨hReg.of_agree fun k hk => by
            simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZOff hk (by simp)),
              Function.update_of_ne (hne_sc k rYCur hk (by simp)),
              Function.update_of_ne (hne_sc k rBLen hk (by simp)),
              Function.update_of_ne (hne_sc k rYRem hk (by simp))],
          by wram_simp [huYO], by wram_simp [hb_eq], by wram_simp, huMem, ?_⟩, by wram_simp⟩
        wram_simp [huAcc, hz0]
      · have hb_eq : bLen = s := Nat.min_eq_right (by omega)
        refine WP.exists_execWithin ?_
        unfold prepY
        wram_exec [hReg.hrYL, huYO, hReg.hrS, hReg.hrYB, hlt, hfYRem, hfYCur]
        refine ⟨⟨hReg.of_agree fun k hk => by
            simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZOff hk (by simp)),
              Function.update_of_ne (hne_sc k rYCur hk (by simp)),
              Function.update_of_ne (hne_sc k rBLen hk (by simp)),
              Function.update_of_ne (hne_sc k rYRem hk (by simp))],
          by wram_simp [huYO], by wram_simp [hb_eq], by wram_simp, huMem, ?_⟩, by wram_simp⟩
        wram_simp [huAcc, hz0]
    have hZ_step : ∀ p, ZInv (p.regs rZOff) p → p.regs rZOff < zLen →
        ∃ p', ExecWithin w (zBody mm) p p' (5 + (14 + (mm.time s + 120 * (s * s) + 2))) ∧
          ZInv (p.regs rZOff + s) p' ∧ p'.regs rZOff = p.regs rZOff + s := by
      intro p ⟨hpReg, hpYO, hpBL, hpYC, hpMem, hpAcc⟩ hzOff_lt
      set zOff := p.regs rZOff
      have hpZO : p.regs rZOff = zOff := rfl
      let cLen := min (zLen - zOff) s
      have hcLen_le : cLen ≤ s := Nat.min_le_right _ _
      have hcLen_z : zOff + cLen ≤ zLen := by
        have := Nat.min_le_left (zLen - zOff) s; omega
      obtain ⟨q0, eq0, hq0Reg, hq0YO, hq0ZO, hq0BL, hq0YC, hq0Acc, hq0CL, hq0ZC, hq0Mem⟩ :=
        exec_prepZLen p hpReg hpYO hpZO hpBL hpYC (hfit_mat.of_le (by omega))
          (hfit_mat.of_le (by omega))
      obtain ⟨q, eq, hqFrame, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12,
          hq13, hqMem⟩ := exec_prepZCopy q0 hq0Reg hq0YC hq0BL hq0ZC hq0CL
      let Zsub : Fin cLen → Fin n := fun k => Z ⟨zOff + k.val, by omega⟩
      have hminZ_eq : min (zOff + s) zLen = min (zOff + cLen) zLen := by omega
      have hsplitZ := sliceTriCount_splitZ G wt' wVal S mode X Ysub Z
        (rfl : cLen = min (zLen - zOff) s) (le_of_lt hzOff_lt)
      have hmin_id : min zOff zLen = zOff := Nat.min_eq_left (le_of_lt hzOff_lt)
      have hpref_le : yPrefix yOff +
          sliceTriCount G wt' wVal S mode X Ysub (fun k : Fin zOff => Z ⟨k.val, by omega⟩) +
          s * (bLen * cLen) ≤ s * (yLen * zLen) := by
        have h1 : yPrefix yOff ≤ s * (yOff * zLen) := by
          refine (sliceTriCount_le G wt' wVal S mode X _ Z).trans ?_
          exact Nat.mul_le_mul_left s (Nat.mul_le_mul_right zLen (Nat.min_le_left yOff yLen))
        have h2 : sliceTriCount G wt' wVal S mode X Ysub
            (fun k : Fin zOff => Z ⟨k.val, by omega⟩) ≤ s * (bLen * zOff) :=
          sliceTriCount_le G wt' wVal S mode X Ysub _
        have h3 : s * (yOff * zLen) + s * (bLen * zOff) + s * (bLen * cLen) ≤
            s * (yLen * zLen) := by
          have hbc : bLen * zOff + bLen * cLen ≤ bLen * zLen := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcLen_z
          have hyz : yOff * zLen + bLen * zLen ≤ yLen * zLen := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hbLen_y
          calc s * (yOff * zLen) + s * (bLen * zOff) + s * (bLen * cLen)
              = s * (yOff * zLen) + s * (bLen * zOff + bLen * cLen) := by ring
            _ ≤ s * (yOff * zLen) + s * (bLen * zLen) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left s hbc) _
            _ = s * (yOff * zLen + bLen * zLen) := by ring
            _ ≤ s * (yLen * zLen) := Nat.mul_le_mul_left s hyz
        omega
      have hqAcc_eq : (q.comap cbBank).regs CountBlock.rAcc = p.regs rAcc := hq13.trans hq0Acc
      have hfit_qAcc : Fits w ((q.comap cbBank).regs CountBlock.rAcc + s * (bLen * cLen)) := by
        have hs_eq := sliceTriCount_congr_z G wt' wVal S mode X Ysub
          (fun k : Fin (min zOff zLen) => Z ⟨k.val, by omega⟩)
          (fun k : Fin zOff => Z ⟨k.val, by omega⟩) hmin_id (fun _ _ _ => rfl)
        rw [hqAcc_eq, hpAcc, hs_eq]
        exact hfit_acc.of_le (by omega)
      obtain ⟨q2, eq2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hq2Acc, hq2Mem⟩, hq2Frame⟩ :=
        ExecWithin.rename_post cbBank_injective
          (CountBlock.exec mm (q.comap cbBank) G wt' X Ysub Zsub hs hbLen_le hcLen_le
            hadj_lt hwt_lt hx_lt (by omega) (by omega) hwt_le hwVal_le hfit_mat hfit_wt hfit_qAcc
            hw_mm hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12
            (fun u v => by
              change q.mem _ = _
              have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              rw [hqMem, hq0Mem, hpMem _ (by have := v.isLt; omega)]
              exact hmAdj u v)
            (fun v => by
              change q.mem _ = _; rw [hqMem, hq0Mem, hpMem _ (by have := v.isLt; omega)]
              exact hmWt v)
            (fun i => by
              change q.mem _ = _; rw [hqMem, hq0Mem, hpMem _ (by have := i.isLt; omega)]
              exact hmX i)
            (fun j => by
              change q.mem _ = _
              rw [hqMem, hq0Mem, hpMem _ (by have := j.isLt; omega), Nat.add_assoc]
              exact hmY ⟨yOff + j.val, by omega⟩)
            (fun k => by
              change q.mem _ = _
              rw [hqMem, hq0Mem, hpMem _ (by have := k.isLt; omega), Nat.add_assoc]
              exact hmZ ⟨zOff + k.val, by omega⟩))
      have hq2Eq : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = q0.regs k :=
        fun k hk => by rw [hq2Frame k (caller_ne_cbBank k hk), hqFrame k hk]
      have hq2Reg : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase mode q2 :=
        hq0Reg.of_agree fun k hk => hq2Eq k (by unfold callerRegs; omega)
      have hq2YO : q2.regs rYOff = yOff := by rw [hq2Eq _ (by simp [callerRegs]), hq0YO]
      have hq2ZO : q2.regs rZOff = zOff := by rw [hq2Eq _ (by simp [callerRegs]), hq0ZO]
      have hq2BL : q2.regs rBLen = bLen := by rw [hq2Eq _ (by simp [callerRegs]), hq0BL]
      have hq2YC : q2.regs rYCur = yBase + yOff := by rw [hq2Eq _ (by simp [callerRegs]), hq0YC]
      have hq2Mem' : ∀ a < matBase, q2.mem a = x.mem a := fun a ha => by
        have h1 : q2.mem a = q.mem a := hq2Mem a ha
        rw [h1, hqMem, hq0Mem]; exact hpMem a ha
      have hfZO' : Fits w (zOff + s) := hfit_mat.of_le (by omega)
      have hfinZ : ∃ p', ExecWithin w finZ q2 p' 2 ∧
          ZInv (zOff + s) p' ∧ p'.regs rZOff = zOff + s := by
        refine WP.exists_execWithin ?_
        unfold finZ
        wram_exec [hq2ZO, hq2Reg.hrS, hfZO']
        refine ⟨⟨hq2Reg.of_agree fun k hk => by
            simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZOff hk (by simp)),
              Function.update_of_ne (hne_sc k rAcc hk (by simp))],
          by wram_simp [hq2YO], by wram_simp [hq2BL], by wram_simp [hq2YC],
          hq2Mem', ?_⟩, by wram_simp⟩
        wram_simp
        rw [show q2.regs (cbBank CountBlock.rAcc) = (q2.comap cbBank).regs CountBlock.rAcc from rfl]
        rw [hq2Acc, hqAcc_eq, hpAcc]
        have hlhs := sliceTriCount_congr_z G wt' wVal S mode X Ysub
          (fun k : Fin (min (zOff + s) zLen) => Z ⟨k.val, by omega⟩)
          (fun k : Fin (min (zOff + cLen) zLen) => Z ⟨k.val, by omega⟩)
          hminZ_eq (fun _ _ _ => rfl)
        have hpref := sliceTriCount_congr_z G wt' wVal S mode X Ysub
          (fun k : Fin zOff => Z ⟨k.val, by omega⟩)
          (fun k : Fin (min zOff zLen) => Z ⟨k.val, by omega⟩)
          hmin_id.symm (fun _ _ _ => rfl)
        rw [hlhs, hsplitZ, hpref]
        ring
      obtain ⟨p', ep', hp', hp'ZO⟩ := hfinZ
      unfold zBody
      exact ⟨p', eq0.seq (eq.seq (eq2.seq ep')), hp', hp'ZO⟩
    obtain ⟨p0, ep0, hp0, hp0ZO⟩ := hZ_init
    obtain ⟨p1, ep1, hp1, hp1Lim⟩ := execWithin_while_step ZInv hs (fun _ h => h.1.hrZL)
      hZ_step (by rw [hp0ZO]; exact hp0)
    obtain ⟨h1Reg, h1YO, _, _, h1Mem, h1Acc⟩ := hp1
    have hfYO' : Fits w (yOff + s) := hfit_mat.of_le (by omega)
    have hfinY : ∃ v, ExecWithin w
        (ram[ rYOff ← rYOff + rS ] : Code .standard (totalRegs r)) p1 v 1 ∧
        YInv (yOff + s) v ∧ v.regs rYOff = yOff + s := by
      refine WP.exists_execWithin ?_
      wram_exec [h1YO, h1Reg.hrS, hfYO']
      refine ⟨⟨h1Reg.of_agree fun k hk => by
          simp only [Data.set_regs, Function.update_of_ne (hne_sc k rYOff hk (by simp))],
        h1Mem, ?_⟩, by wram_simp⟩
      wram_simp [h1Acc]
      have hsplitY := sliceTriCount_splitY G wt' wVal S mode X Y Z
        (rfl : bLen = min (yLen - yOff) s) (le_of_lt hyOff_lt)
      have hmin_y0 : min yOff yLen = yOff := Nat.min_eq_left (le_of_lt hyOff_lt)
      have hmin_y1 : min (yOff + s) yLen = min (yOff + bLen) yLen := by omega
      have hmin_p1 : min (p1.regs rZOff) zLen = zLen := Nat.min_eq_right hp1Lim
      have hlhs := sliceTriCount_congr_y G wt' wVal S mode X
        (fun j : Fin (min (yOff + s) yLen) => Y ⟨j.val, by omega⟩)
        (fun j : Fin (min (yOff + bLen) yLen) => Y ⟨j.val, by omega⟩)
        Z hmin_y1 (fun _ _ _ => rfl)
      have hp0_eq := sliceTriCount_congr_y G wt' wVal S mode X
        (fun j : Fin yOff => Y ⟨j.val, by omega⟩)
        (fun j : Fin (min yOff yLen) => Y ⟨j.val, by omega⟩)
        Z hmin_y0.symm (fun _ _ _ => rfl)
      have hz_eq := sliceTriCount_congr_z G wt' wVal S mode X Ysub
        Z (fun k : Fin (min (p1.regs rZOff) zLen) => Z ⟨k.val, by omega⟩)
        hmin_p1.symm (fun _ _ _ => rfl)
      dsimp only [yPrefix]
      rw [hlhs, hsplitY, hp0_eq, hz_eq, add_assoc]
    obtain ⟨v, ev, hv, hvYO⟩ := hfinY
    unfold yBody
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0ZO]; simp only [Nat.sub_zero]; omega),
      hv, hvYO⟩
  have hY_init : ∃ u0, ExecWithin w
      (ram[ rYOff ← #0 ] : Code .standard (totalRegs r)) x u0 1 ∧
      YInv 0 u0 ∧ u0.regs rYOff = 0 := by
    have hy0 : yPrefix 0 = 0 := by
      dsimp only [yPrefix]
      unfold sliceTriCount
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ⟨_, j, _⟩ _ =>
        absurd j.isLt (by omega))
    refine WP.exists_execWithin ?_
    wram_exec []
    refine ⟨⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrW],
      by wram_simp [hrTarget], by wram_simp [hrS], by wram_simp [hrX], by wram_simp [hrYBase],
      by wram_simp [hrYLen], by wram_simp [hrZBase], by wram_simp [hrZLen], by wram_simp [hrMat],
      by wram_simp [hrMode]⟩,
      fun _ _ => rfl, by wram_simp [hy0]⟩, by wram_simp⟩
  obtain ⟨u0, eu0, hu0, hu0YO⟩ := hY_init
  obtain ⟨y, ey, hy, hyLim⟩ := execWithin_while_step YInv hs (fun _ h => h.1.hrYL)
    hY_step (by rw [hu0YO]; exact hu0)
  obtain ⟨yReg, hyMem, hyAcc⟩ := hy
  have hyPref' : yPrefix (y.regs rYOff) = sliceTriCount G wt' wVal S mode X Y Z := by
    dsimp only [yPrefix]
    exact sliceTriCount_congr_y G wt' wVal S mode X
      (fun j : Fin (min (y.regs rYOff) yLen) => Y ⟨j.val, by omega⟩) Y Z
      (Nat.min_eq_right hyLim) (fun _ _ _ => rfl)
  unfold code
  refine ⟨y, (eu0.seq ey).mono ?_, yReg.hrN, yReg.hrAdj, yReg.hrWt, yReg.hrW, yReg.hrT, yReg.hrS,
    yReg.hrX, yReg.hrYB, yReg.hrYL, yReg.hrZB, yReg.hrZL, yReg.hrMat, yReg.hrMode,
    hyPref' ▸ hyAcc, hyMem⟩
  rw [hu0YO]
  simp only [Nat.sub_zero]
  exact time_bound_arith s (ceilDiv yLen s) (ceilDiv zLen s) (mm.time s) hs

end CountWeightFix

end Papers.arxiv_2605_08588
