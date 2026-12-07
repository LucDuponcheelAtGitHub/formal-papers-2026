module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.DecoratedPathGraph

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact Enumeration of Canonical Decorated Paths

Proves the exact counting identity `2 * ((q - 2)!)^k * |DecoratedPathCand n k q| = (n)_{(q-1)k}`
for canonical isolated decorated paths `H_k` on `Fin n` (`arXiv:2610.25391v2`,
`section/coupling-independence.tex`, lines 1494–1503).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.card_decoratedPathCand_eq`.

## Source correspondence

`section/coupling-independence.tex`, lines 1494–1503
(`prop:independence-lower-bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

/-! ### Exact Enumeration of `DecoratedPathCand` -/

private def optFinEquiv (q : ℕ) (hq : 1 ≤ q) : Option (Fin (q - 1)) ≃ Fin q where
  toFun x := Option.elim x ⟨0, hq⟩ fun j ↦ ⟨j.1 + 1, by omega⟩
  invFun i := if h : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
  left_inv x := by cases x with | none => simp | some j => simp
  right_inv i := by by_cases h : i.1 = 0 <;> ext <;> simp [h]; omega

private def revFlip {k : ℕ} (b : Bool) (i : Fin k) : Fin k :=
  if b then i.rev else i

private lemma revFlip_involutive {k : ℕ} (b : Bool) (i : Fin k) : revFlip b (revFlip b i) = i := by
  cases b <;> simp [revFlip]

private lemma revFlip_inj {k : ℕ} (b : Bool) : Function.Injective (revFlip b : Fin k → Fin k) :=
  fun _ _ h ↦ by simpa [revFlip_involutive] using congrArg (revFlip b) h

private lemma revFlip_zero_last {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (b = false → revFlip b ⟨0, hk⟩ = ⟨0, hk⟩ ∧
      revFlip b ⟨k - 1, Nat.sub_lt hk one_pos⟩ = ⟨k - 1, Nat.sub_lt hk one_pos⟩) ∧
    (b = true → revFlip b ⟨0, hk⟩ = ⟨k - 1, Nat.sub_lt hk one_pos⟩ ∧
      revFlip b ⟨k - 1, Nat.sub_lt hk one_pos⟩ = ⟨0, hk⟩) := by
  cases b
  · exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦
      ⟨Fin.ext (by simp [revFlip, Fin.rev]),
       Fin.ext (by simp [revFlip, Fin.rev]; omega)⟩⟩

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (hst : s = t) (i : Fin k) :
    (Finset.orderIsoOfFin s hs i).1 = (Finset.orderIsoOfFin t ht i).1 := by
  subst hst; rfl

private def candOrient {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) : Bool :=
  decide (f (⟨k - 1, by omega⟩, none) < f (⟨0, by omega⟩, none))

private def candOfEmb {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) : DecoratedPathCand n k q :=
  let b := candOrient hk f
  { spine := fun i ↦ f (revFlip b i, none)
    leaves := fun i ↦ Finset.univ.image fun j : Fin (q - 2) ↦ f (revFlip b i, some j)
    spine_inj := fun _ _ h ↦ revFlip_inj b (Prod.mk.inj (f.injective h)).1
    spine_orient := fun hk' ↦ by
      have hne : f (⟨0, hk'⟩, none) ≠ f (⟨k - 1, Nat.sub_lt hk' one_pos⟩, none) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj (f.injective h)).1; dsimp at this; omega
      by_cases hb : f (⟨k - 1, by omega⟩, none) < f (⟨0, by omega⟩, none)
      · have hbt : b = true := decide_eq_true hb
        have hz := (revFlip_zero_last hk' true).2 rfl
        rw [hbt, hz.1, hz.2]; exact hb
      · have hbf : b = false := decide_eq_false hb
        have hz := (revFlip_zero_last hk' false).1 rfl
        rw [hbf, hz.1, hz.2]; exact lt_of_le_of_ne (not_lt.mp hb) hne
    leaves_card := fun i ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        simpa using (Prod.mk.inj (f.injective h)).2), Finset.card_univ, Fintype.card_fin]
    leaves_disjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv1
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hv2
      exact hij (revFlip_inj b (Prod.mk.inj (f.injective (ha.trans hd.symm))).1)
    disjoint_leaves_spine := fun i ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
      cases (Prod.mk.inj (f.injective (ha.trans hj.symm))).2 }

private lemma candOfEmb_spine {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) (i : Fin k) :
    (candOfEmb hk f).spine i = f (revFlip (candOrient hk f) i, none) := rfl

private lemma candOfEmb_leaves {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) (i : Fin k) :
    (candOfEmb hk f).leaves i =
      Finset.univ.image fun j : Fin (q - 2) ↦ f (revFlip (candOrient hk f) i, some j) := rfl

private noncomputable def candLeafBij {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) (i : Fin k) :
    Fin (q - 2) ≃ ↥((candOfEmb hk f).leaves (revFlip (candOrient hk f) i)) :=
  Equiv.ofBijective (fun j ↦ ⟨f (i, some j), by
    rw [candOfEmb_leaves, revFlip_involutive]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ by simpa using (Prod.mk.inj (f.injective (congrArg Subtype.val h))).2,
     fun ⟨_, hy⟩ ↦ by
      rw [candOfEmb_leaves, revFlip_involutive] at hy
      obtain ⟨j, _, hyj⟩ := Finset.mem_image.mp hy
      exact ⟨j, Subtype.ext hyj⟩⟩

private noncomputable def candPermOfEmb {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) (i : Fin k) : Equiv.Perm (Fin (q - 2)) :=
  let b := candOrient hk f
  let c := candOfEmb hk f
  let iso := Finset.orderIsoOfFin (c.leaves (revFlip b i)) (c.leaves_card (revFlip b i))
  (candLeafBij hk f i).trans iso.toEquiv.symm

private lemma candPermOfEmb_apply {n k q : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Option (Fin (q - 2)) ↪ Fin n) (i : Fin k) (j : Fin (q - 2)) :
    (Finset.orderIsoOfFin ((candOfEmb hk f).leaves (revFlip (candOrient hk f) i))
      ((candOfEmb hk f).leaves_card (revFlip (candOrient hk f) i))
      (candPermOfEmb hk f i j)).1 = f (i, some j) := by
  let iso := Finset.orderIsoOfFin ((candOfEmb hk f).leaves (revFlip (candOrient hk f) i))
    ((candOfEmb hk f).leaves_card (revFlip (candOrient hk f) i))
  exact congrArg Subtype.val (iso.apply_symm_apply (candLeafBij hk f i j))

private noncomputable def candInv {n k q : ℕ}
    (x : DecoratedPathCand n k q × Bool × (Fin k → Equiv.Perm (Fin (q - 2)))) :
    Fin k × Option (Fin (q - 2)) ↪ Fin n :=
  let c := x.1; let b := x.2.1; let perm := x.2.2
  { toFun := fun p ↦ match p.2 with
      | none => c.spine (revFlip b p.1)
      | some j =>
          (Finset.orderIsoOfFin (c.leaves (revFlip b p.1))
            (c.leaves_card (revFlip b p.1)) (perm p.1 j)).1
    inj' := fun p₁ p₂ h ↦ by
      rcases p₁ with ⟨i₁, o₁⟩; rcases p₂ with ⟨i₂, o₂⟩
      cases o₁ with
      | none => cases o₂ with
        | none => exact Prod.ext (revFlip_inj b (c.spine_inj h)) rfl
        | some j₂ =>
            dsimp only at h
            have hm := (Finset.orderIsoOfFin (c.leaves (revFlip b i₂))
              (c.leaves_card (revFlip b i₂)) (perm i₂ j₂)).2
            exact absurd (h ▸ Finset.mem_image.mpr ⟨revFlip b i₁, Finset.mem_univ _, rfl⟩)
              (Finset.disjoint_left.mp (c.disjoint_leaves_spine (revFlip b i₂)) hm)
      | some j₁ => cases o₂ with
        | none =>
            dsimp only at h
            have hm := (Finset.orderIsoOfFin (c.leaves (revFlip b i₁))
              (c.leaves_card (revFlip b i₁)) (perm i₁ j₁)).2
            exact absurd (h.symm ▸ Finset.mem_image.mpr ⟨revFlip b i₂, Finset.mem_univ _, rfl⟩)
              (Finset.disjoint_left.mp (c.disjoint_leaves_spine (revFlip b i₁)) hm)
        | some j₂ =>
            dsimp only at h
            have hm₁ := (Finset.orderIsoOfFin (c.leaves (revFlip b i₁))
              (c.leaves_card (revFlip b i₁)) (perm i₁ j₁)).2
            have hm₂ := (Finset.orderIsoOfFin (c.leaves (revFlip b i₂))
              (c.leaves_card (revFlip b i₂)) (perm i₂ j₂)).2
            have hi : revFlip b i₁ = revFlip b i₂ := by
              by_contra hne; exact Finset.disjoint_left.mp (c.leaves_disjoint hne) hm₁ (h ▸ hm₂)
            have hieq : i₁ = i₂ := revFlip_inj b hi; subst hieq
            have hj := (Finset.orderIsoOfFin (c.leaves (revFlip b i₁))
              (c.leaves_card (revFlip b i₁))).injective (Subtype.ext h)
            exact Prod.ext rfl (congrArg some ((perm i₁).injective hj)) }

private lemma candInv_none {n k q : ℕ} (c : DecoratedPathCand n k q) (b : Bool)
    (perm : Fin k → Equiv.Perm (Fin (q - 2))) (i : Fin k) :
    candInv (c, b, perm) (i, none) = c.spine (revFlip b i) := rfl

private lemma candInv_some {n k q : ℕ} (c : DecoratedPathCand n k q) (b : Bool)
    (perm : Fin k → Equiv.Perm (Fin (q - 2))) (i : Fin k) (j : Fin (q - 2)) :
    candInv (c, b, perm) (i, some j) =
      (Finset.orderIsoOfFin (c.leaves (revFlip b i))
        (c.leaves_card (revFlip b i)) (perm i j)).1 := rfl

/-- Exact enumeration of canonical decorated path candidates:
`2 * ((q - 2)!) ^ k * |DecoratedPathCand n k q| = (n)_{(q - 1) * k}` whenever `2 ≤ k` and `2 ≤ q`
(`arXiv:2610.25391v2`, `eq:decorated-path-first-moment`). -/
theorem card_decoratedPathCand_eq {n k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    2 * ((q - 2).factorial) ^ k * Fintype.card (DecoratedPathCand n k q) =
      n.descFactorial ((q - 1) * k) := by
  classical
  have hk0 : 0 < k := by omega
  let e : (Fin k × Option (Fin (q - 2)) ↪ Fin n) ≃
      DecoratedPathCand n k q × Bool × (Fin k → Equiv.Perm (Fin (q - 2))) :=
    { toFun := fun f ↦ (candOfEmb hk f, candOrient hk f, candPermOfEmb hk f)
      invFun := candInv
      left_inv := fun f ↦ by
        ext p; rcases p with ⟨i, o⟩
        cases o with
        | none => rw [candInv_none, candOfEmb_spine, revFlip_involutive]
        | some j => rw [candInv_some, candPermOfEmb_apply]
      right_inv := fun ⟨c, b, perm⟩ ↦ by
        have hb' : candOrient hk (candInv (c, b, perm)) = b := by
          rw [candOrient, candInv_none, candInv_none]
          cases b
          · have hz := (revFlip_zero_last hk0 false).1 rfl
            rw [hz.1, hz.2]
            exact decide_eq_false (c.spine_orient hk0).not_gt
          · have hz := (revFlip_zero_last hk0 true).2 rfl
            rw [hz.1, hz.2]
            exact decide_eq_true (c.spine_orient hk0)
        have hc : candOfEmb hk (candInv (c, b, perm)) = c := by
          refine DecoratedPathCand.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · rw [candOfEmb_spine, candInv_none, hb', revFlip_involutive]
          · ext v
            rw [candOfEmb_leaves]
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj⟩
              rw [← hj, hb', candInv_some]
              rw [orderIsoOfFin_val_congr _ (c.leaves_card i)
                (congrArg c.leaves (revFlip_involutive b i)) _]
              exact (Finset.orderIsoOfFin (c.leaves i) (c.leaves_card i)
                (perm (revFlip b i) j)).2
            · intro hv
              let iso := Finset.orderIsoOfFin (c.leaves i) (c.leaves_card i)
              refine ⟨(perm (revFlip b i)).symm (iso.symm ⟨v, hv⟩), ?_⟩
              rw [hb', candInv_some]
              calc (Finset.orderIsoOfFin (c.leaves (revFlip b (revFlip b i)))
                      (c.leaves_card _) (perm (revFlip b i)
                        ((perm (revFlip b i)).symm (iso.symm ⟨v, hv⟩)))).1
                  = (iso (perm (revFlip b i)
                      ((perm (revFlip b i)).symm (iso.symm ⟨v, hv⟩)))).1 :=
                      orderIsoOfFin_val_congr _ (c.leaves_card i)
                        (congrArg c.leaves (revFlip_involutive b i)) _
                _ = v := by simp [iso]
        refine Prod.ext hc (Prod.ext hb' (funext fun i ↦ Equiv.ext fun j ↦ ?_))
        let iso := Finset.orderIsoOfFin
          ((candOfEmb hk (candInv (c, b, perm))).leaves
            (revFlip (candOrient hk (candInv (c, b, perm))) i))
          ((candOfEmb hk (candInv (c, b, perm))).leaves_card _)
        refine iso.injective (Subtype.ext ?_)
        change (iso (candPermOfEmb hk (candInv (c, b, perm)) i j)).1 = (iso (perm i j)).1
        rw [candPermOfEmb_apply, candInv_some]
        exact (orderIsoOfFin_val_congr _ (c.leaves_card (revFlip b i))
          (by rw [hb', hc]) (perm i j)).symm }
  have hcard := Fintype.card_congr e
  have hdom : Fin k × Option (Fin (q - 2)) ≃ Fin ((q - 1) * k) :=
    (Equiv.prodCongr (Equiv.refl (Fin k)) (optFinEquiv (q - 1) (by omega))).trans
      (finProdFinEquiv.trans (finCongr (by rw [mul_comm])))
  have hemb : Fintype.card (Fin k × Option (Fin (q - 2)) ↪ Fin n) =
      n.descFactorial ((q - 1) * k) := by
    rw [Fintype.card_congr (Equiv.embeddingCongr hdom (Equiv.refl (Fin n))),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hemb, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin] at hcard
  linarith

end Papers.arxiv_2610_25391
