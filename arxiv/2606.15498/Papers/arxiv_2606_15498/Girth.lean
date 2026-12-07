module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15498.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases

/-!
# Girth Classification for the Inclusion Graph of Annihilators

This module formalizes the Section 2 girth trichotomy and commutative-ring classification for
$\Gamma'(R)$ from `arXiv:2606.15498v1` (*Inclusion graph of annihilators in a commutative ring* by
Hana Safari, Farzad Shaveisi, and Reza Nikandish) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_15498.inclusionAnnGraphZMod2CubeIso`: explicit isomorphism
  $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2) \simeq_g C_6$, plus
  `egirth_inclusionAnnGraph_zmod2Cube`, `girth_inclusionAnnGraph_zmod2Cube`,
  `enatCard_zeroDivisors_zmod2Cube`, `egirth_inclusionAnnGraph_zmod2_prod_zmod2`,
  `egirth_inclusionAnnGraph_zmod2_prod_zmod3`, `egirth_inclusionAnnGraph_zmod3_prod_zmod3`, and
  `egirth_inclusionAnnGraph_eq_top_of_card_zeroDivisors_le_three`.
* `Papers.arxiv_2606_15498.egirth_inclusionAnnGraph_mem` and
  `Papers.arxiv_2606_15498.girth_inclusionAnnGraph_mem`: trichotomy
  $\mathrm{gr}(\Gamma'(R)) \in \{3, 6, \infty\}$.
* `Papers.arxiv_2606_15498.egirth_inclusionAnnGraph_eq_six_iff`,
  `Papers.arxiv_2606_15498.girth_inclusionAnnGraph_eq_six_iff`,
  `Papers.arxiv_2606_15498.egirth_inclusionAnnGraph_eq_top_iff`,
  `Papers.arxiv_2606_15498.girth_inclusionAnnGraph_eq_zero_iff`,
  `Papers.arxiv_2606_15498.egirth_inclusionAnnGraph_eq_three_iff`, and
  `Papers.arxiv_2606_15498.girth_inclusionAnnGraph_eq_three_iff`: full girth classification.

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  Theorem 2.4 (lines 216–233) and Corollary 2.1 (lines 236–250).
-/

public section

namespace Papers.arxiv_2606_15498

open SimpleGraph

universe u

/-! ### 1. Triangle Helpers and Small Zero-Divisor Acyclicity -/

section Helpers

private lemma enat_le_two_of_add_one_le_three {a : ℕ∞} (h : a + 1 ≤ 3) : a ≤ 2 := by
  cases a using ENat.recTopCoe with | top => simp at h | coe n => norm_cast at h ⊢; omega

private lemma enat_four_le_iff_not_le_three {a : ℕ∞} : 4 ≤ a ↔ ¬ a ≤ 3 := by
  cases a using ENat.recTopCoe with | top => simp | coe n => norm_cast; omega

private lemma egirth_eq_three_of_adj_triangle {V : Type*} {G : SimpleGraph V}
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : G.egirth = 3 := by
  have h12 : s(u, v) ≠ s(v, w) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ huv.ne h1) (fun ⟨h1, _⟩ ↦ hwu.ne.symm h1)
  have h13 : s(u, v) ≠ s(w, u) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ huv.ne.symm h2) (fun ⟨_, h2⟩ ↦ hvw.ne h2)
  have h23 : s(v, w) ≠ s(w, u) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hvw.ne h1) (fun ⟨h1, _⟩ ↦ huv.ne.symm h1)
  let p : G.Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
  have hp : p.IsCycle :=
    { edges_nodup := by simp [p, h12, h13, h23]
      ne_nil := by simp [p]
      support_nodup := by simp [p, hvw.ne, hwu.ne, huv.ne.symm] }
  exact le_antisymm (by simpa [p] using hp.egirth_le_length) SimpleGraph.three_le_egirth

private lemma egirth_inclusionAnnGraph_eq_three_of_chain {R : Type*} [CommSemiring R]
    {a b c : R} (ha : a ∈ Ring.nonZeroZeroDivisors R) (hb : b ∈ Ring.nonZeroZeroDivisors R)
    (hc : c ∈ Ring.nonZeroZeroDivisors R) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : elemAnn R a ≤ elemAnn R b) (h2 : elemAnn R b ≤ elemAnn R c) :
    (inclusionAnnGraph R).egirth = 3 :=
  egirth_eq_three_of_adj_triangle (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) (w := ⟨c, hc⟩)
    (inclusionAnnGraph_adj_iff_val_ne.mpr ⟨hab, Or.inl h1⟩)
    (inclusionAnnGraph_adj_iff_val_ne.mpr ⟨hbc, Or.inl h2⟩)
    (inclusionAnnGraph_adj_iff_val_ne.mpr ⟨hac.symm, Or.inr (h1.trans h2)⟩)

private lemma enatCard_nonZeroZeroDivisors_add_one_eq (R : Type*) [CommSemiring R]
    [Nontrivial R] :
    ENat.card (Ring.nonZeroZeroDivisors R) + 1 = ENat.card (Ring.zeroDivisors R) := by
  classical
  let e : Ring.nonZeroZeroDivisors R ⊕ Unit ≃ Ring.zeroDivisors R :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.2⟩) (fun _ ↦ ⟨0, Ring.zero_mem_zeroDivisors⟩)
      invFun := fun y ↦ if hy : y.1 = 0 then Sum.inr () else Sum.inl ⟨y.1, hy, y.2⟩
      left_inv := fun x ↦ match x with | .inl x => by simp [x.2.1] | .inr () => by simp
      right_inv := fun ⟨y, _⟩ ↦ by by_cases hy : y = 0 <;> simp [hy] }
  exact (by simp [ENat.card_sum] : ENat.card (Ring.nonZeroZeroDivisors R) + 1 =
    ENat.card (Ring.nonZeroZeroDivisors R ⊕ Unit)).trans (ENat.card_congr e)

/-- If $\lvert Z(R)\rvert \le 3$, then $\Gamma'(R)$ has extended girth `⊤`.
Source correspondence: Corollary 2.1 (`InclusionGraph-Annihilators.tex:241`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_eq_top_of_card_zeroDivisors_le_three {R : Type*}
    [CommSemiring R] (hcard : ENat.card (Ring.zeroDivisors R) ≤ 3) :
    (inclusionAnnGraph R).egirth = ⊤ := by
  refine SimpleGraph.egirth_eq_top.mpr (SimpleGraph.IsAcyclic.of_card_le_two ?_)
  rcases subsingleton_or_nontrivial R with _ | _
  · have : IsEmpty (Ring.nonZeroZeroDivisors R) := ⟨fun x ↦ x.2.1 (Subsingleton.elim x.1 0)⟩; simp
  · exact enat_le_two_of_add_one_le_three
      ((enatCard_nonZeroZeroDivisors_add_one_eq R).trans_le hcard)

end Helpers

/-! ### 2. Small Concrete Products and the Cube `ZMod 2 × ZMod 2 × ZMod 2` -/

section ConcreteGraphs

private lemma isAcyclic_of_no_len2_path {V : Type*} {G : SimpleGraph V}
    (h : ∀ u v w : V, G.Adj u v → G.Adj v w → u = w) : G.IsAcyclic := by
  intro u p hp; have hlen := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ v _ huv q1 => cases q1 with
    | nil => simp at hlen
    | @cons _ w _ hvw q2 => cases q2 with
      | nil => simp at hlen
      | @cons _ _ _ _ q3 =>
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (h u v w huv hvw ▸ Walk.end_mem_support q3)

private lemma egirth_prod_domains_eq_top {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B]
    (hA : ∀ x y z : A, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → y ≠ z → x = z)
    (hB : ∀ x y z : B, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → y ≠ z → x = z) :
    (inclusionAnnGraph (A × B)).egirth = ⊤ := by
  have hmul : ∀ u : Ring.nonZeroZeroDivisors (A × B), u.1.1 = 0 ∨ u.1.2 = 0 := fun u ↦ by
    obtain ⟨_, ⟨r, s⟩, hrs, h0⟩ := u.2; by_contra! hc
    exact hrs (Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hc.1)
      ((mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hc.2))
  have hle0 : ∀ {p q : Ring.nonZeroZeroDivisors (A × B)},
      elemAnn (A × B) p.1 ≤ elemAnn (A × B) q.1 →
      (p.1.1 = 0 → q.1.1 = 0) ∧ (p.1.2 = 0 → q.1.2 = 0) := fun {p q} hle ↦
    ⟨fun h1 ↦ by simpa using congrArg Prod.fst (mem_elemAnn_iff.mp
      (hle (mem_elemAnn_iff.mpr (Prod.ext (by simp [h1]) (zero_mul _)) :
        ((1 : A), (0 : B)) ∈ elemAnn (A × B) p.1))),
     fun h2 ↦ by simpa using congrArg Prod.snd (mem_elemAnn_iff.mp
      (hle (mem_elemAnn_iff.mpr (Prod.ext (zero_mul _) (by simp [h2])) :
        ((0 : A), (1 : B)) ∈ elemAnn (A × B) p.1)))⟩
  have hadj : ∀ {p q : Ring.nonZeroZeroDivisors (A × B)},
      (inclusionAnnGraph (A × B)).Adj p q → (p.1.2 = 0 ↔ q.1.2 = 0) := fun {p q} h ↦
    (inclusionAnnGraph_adj_iff_val_ne.mp h).2.elim
      (fun hle ↦ ⟨(hle0 hle).2, fun hq2 ↦
        (hmul p).elim (fun hp1 ↦ absurd (Prod.ext ((hle0 hle).1 hp1) hq2) q.2.1) id⟩)
      fun hle ↦ ⟨fun hp2 ↦
        (hmul q).elim (fun hq1 ↦ absurd (Prod.ext ((hle0 hle).1 hq1) hp2) p.2.1) id,
        (hle0 hle).2⟩
  refine SimpleGraph.egirth_eq_top.mpr
    (isAcyclic_of_no_len2_path fun u v w huv hvw ↦ Subtype.ext ?_)
  by_cases hu2 : u.1.2 = 0
  · have hv2 := (hadj huv).mp hu2; have hw2 := (hadj hvw).mp hv2
    exact Prod.ext (hA _ _ _ (fun h ↦ u.2.1 (Prod.ext h hu2)) (fun h ↦ v.2.1 (Prod.ext h hv2))
      (fun h ↦ w.2.1 (Prod.ext h hw2))
      (fun h ↦ huv.ne (Subtype.ext (Prod.ext h (hu2.trans hv2.symm))))
      (fun h ↦ hvw.ne (Subtype.ext (Prod.ext h (hv2.trans hw2.symm))))) (hu2.trans hw2.symm)
  · have hv2 := mt (hadj huv).mpr hu2; have hw2 := mt (hadj hvw).mpr hv2
    have hu1 := (hmul u).resolve_right hu2; have hv1 := (hmul v).resolve_right hv2
    have hw1 := (hmul w).resolve_right hw2
    exact Prod.ext (hu1.trans hw1.symm) (hB _ _ _ hu2 hv2 hw2
      (fun h ↦ huv.ne (Subtype.ext (Prod.ext (hu1.trans hv1.symm) h)))
      (fun h ↦ hvw.ne (Subtype.ext (Prod.ext (hv1.trans hw1.symm) h))))

private lemma zmod_three_ne_zero {n : ℕ} (hn : n ≤ 2) (x y z : ZMod (n + 1)) :
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → y ≠ z → x = z := by
  intro hx hy hz hxy hyz; change Fin (n + 1) at x y z; apply Fin.ext
  have : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h); have : y.1 ≠ 0 := fun h ↦ hy (Fin.ext h)
  have : z.1 ≠ 0 := fun h ↦ hz (Fin.ext h); have : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h); omega

/-- The inclusion graph $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2)$ has extended girth `⊤`.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:231, 241`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_zmod2_prod_zmod2 :
    (inclusionAnnGraph (ZMod 2 × ZMod 2)).egirth = ⊤ :=
  egirth_prod_domains_eq_top (zmod_three_ne_zero (by omega)) (zmod_three_ne_zero (by omega))

/-- The inclusion graph $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_3)$ has extended girth `⊤`.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:231, 241`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_zmod2_prod_zmod3 :
    (inclusionAnnGraph (ZMod 2 × ZMod 3)).egirth = ⊤ :=
  egirth_prod_domains_eq_top (zmod_three_ne_zero (by omega)) (zmod_three_ne_zero (by omega))

/-- The inclusion graph $\Gamma'(\mathbb{Z}_3 \times \mathbb{Z}_3)$ has extended girth `⊤`.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:231, 241`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_zmod3_prod_zmod3 :
    (inclusionAnnGraph (ZMod 3 × ZMod 3)).egirth = ⊤ :=
  egirth_prod_domains_eq_top (zmod_three_ne_zero (by omega)) (zmod_three_ne_zero (by omega))

private lemma adj_iff_forall_mul_eq_zero {R : Type*} [CommSemiring R]
    {x y : Ring.nonZeroZeroDivisors R} :
    (inclusionAnnGraph R).Adj x y ↔ x.1 ≠ y.1 ∧
      ((∀ r : R, r * x.1 = 0 → r * y.1 = 0) ∨ (∀ r : R, r * y.1 = 0 → r * x.1 = 0)) := by
  have hle : ∀ a b : R, elemAnn R a ≤ elemAnn R b ↔ ∀ r : R, r * a = 0 → r * b = 0 := fun a b ↦
    ⟨fun h r hr ↦ mem_elemAnn_iff.mp (h (mem_elemAnn_iff.mpr hr)),
      fun h r hr ↦ mem_elemAnn_iff.mpr (h r (mem_elemAnn_iff.mp hr))⟩
  rw [inclusionAnnGraph_adj_iff_val_ne, hle, hle]

private def cubeVert : Fin 6 → ZMod 2 × ZMod 2 × ZMod 2
  | 0 => (1, 0, 0) | 1 => (1, 1, 0) | 2 => (0, 1, 0)
  | 3 => (0, 1, 1) | 4 => (0, 0, 1) | 5 => (1, 0, 1)

private lemma cubeVert_mem (i : Fin 6) :
    cubeVert i ∈ Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]; fin_cases i <;> decide

private def cubeInv (x : Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2)) : Fin 6 :=
  if x.1 = (1, 0, 0) then 0 else if x.1 = (1, 1, 0) then 1
  else if x.1 = (0, 1, 0) then 2 else if x.1 = (0, 1, 1) then 3
  else if x.1 = (0, 0, 1) then 4 else 5

private def cycle6ToInclusionAnnCubeIso :
    SimpleGraph.cycleGraph 6 ≃g inclusionAnnGraph (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun i := ⟨cubeVert i, cubeVert_mem i⟩
  invFun := cubeInv
  left_inv i := by fin_cases i <;> decide
  right_inv x := by
    rcases x with ⟨⟨a, b, c⟩, hx0, s, hs0, hxs⟩
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    apply Subtype.ext
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
      rcases hz2 c with rfl | rfl <;>
        first | rfl | exact absurd rfl hx0 | exact absurd (by
          simpa [show ((1 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)) = 1 from rfl] using hxs) hs0
  map_rel_iff' {i j} := by
    rw [adj_iff_forall_mul_eq_zero]; dsimp; fin_cases i <;> fin_cases j <;> decide

/-- Explicit graph isomorphism $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2)
\simeq_g C_6$.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:228, 239`,
`arXiv:2606.15498v1`). -/
def inclusionAnnGraphZMod2CubeIso :
    inclusionAnnGraph (ZMod 2 × ZMod 2 × ZMod 2) ≃g SimpleGraph.cycleGraph 6 :=
  cycle6ToInclusionAnnCubeIso.symm

/-- The inclusion graph $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2)$ has
extended girth `6`.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:228, 239`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_zmod2Cube :
    (inclusionAnnGraph (ZMod 2 × ZMod 2 × ZMod 2)).egirth = 6 :=
  inclusionAnnGraphZMod2CubeIso.egirth_eq.trans
    (SimpleGraph.egirth_cycleGraph_of_three_le (by omega))

/-- The inclusion graph $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2)$ has
girth `6`.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:228, 239`,
`arXiv:2606.15498v1`). -/
theorem girth_inclusionAnnGraph_zmod2Cube :
    (inclusionAnnGraph (ZMod 2 × ZMod 2 × ZMod 2)).girth = 6 :=
  inclusionAnnGraphZMod2CubeIso.girth_eq.trans
    (SimpleGraph.girth_cycleGraph_of_three_le (by omega))

/-- The ring $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$ has `7` zero divisors.
Source correspondence: Corollary 2.1 (`InclusionGraph-Annihilators.tex:239-244`,
`arXiv:2606.15498v1`). -/
theorem enatCard_zeroDivisors_zmod2Cube :
    ENat.card (Ring.zeroDivisors (ZMod 2 × ZMod 2 × ZMod 2)) = 7 := by
  have hnz : ENat.card (Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2)) = 6 := by
    simpa using ENat.card_congr inclusionAnnGraphZMod2CubeIso.toEquiv
  rw [← enatCard_nonZeroZeroDivisors_add_one_eq, hnz]; norm_num

end ConcreteGraphs

/-! ### 3. Non-Reduced Commutative Rings -/

section NonReduced

private lemma mem_zeroDivisors_of_isNilpotent {R : Type*} [CommRing R] [Nontrivial R]
    {x : R} (hx : IsNilpotent x) : x ∈ Ring.zeroDivisors R := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Ring.zero_mem_zeroDivisors
  · refine ⟨x ^ (nilpotencyClass x - 1), pow_pred_nilpotencyClass hx, ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel (pos_nilpotencyClass_iff.mpr hx), pow_nilpotencyClass hx]

private lemma egirth_prod_eq_three_of_not_isReduced {A B : Type*}
    [CommRing A] [CommRing B] [Nontrivial B] (hA : ¬ IsReduced A) :
    (inclusionAnnGraph (A × B)).egirth = 3 := by
  obtain ⟨a, ha0, haNil⟩ := exists_isNilpotent_of_not_isReduced hA
  have : Nontrivial A := ⟨⟨a, 0, ha0⟩⟩
  have hu2 : IsUnit (1 + a) := haNil.isUnit_one_add
  have hmem : ∀ u : A, u ≠ 0 → (u, (0 : B)) ∈ Ring.nonZeroZeroDivisors (A × B) :=
    fun u hu0 ↦ ⟨fun h ↦ hu0 (congrArg Prod.fst h), (0, 1), by simp, by ext <;> simp⟩
  have ha_bot : elemAnn A (1 + a) = ⊥ :=
    elemAnn_eq_bot_iff_notMem_zeroDivisors.mpr (Ring.notMem_zeroDivisors_of_isUnit hu2)
  exact egirth_inclusionAnnGraph_eq_three_of_chain (hmem 1 one_ne_zero)
    (hmem (1 + a) hu2.ne_zero) (hmem a ha0)
    (fun h ↦ ha0 (add_eq_left.mp (congrArg Prod.fst h).symm))
    (fun h ↦ let heq : 1 + a = a := congrArg Prod.fst h; haNil.not_isUnit (heq ▸ hu2))
    (fun h ↦ let heq : (1 : A) = a := congrArg Prod.fst h; haNil.not_isUnit (heq ▸ isUnit_one))
    (by simp only [elemAnn_prod_mk, elemAnn_one, elemAnn_zero, ha_bot, le_rfl])
    (by simp only [elemAnn_prod_mk, elemAnn_zero, ha_bot]; exact Ideal.prod_mono bot_le le_rfl)

private lemma egirth_eq_three_of_isIndecomposable_of_not_nil {R : Type*}
    [CommRing R] (hind : IsIndecomposableRing R)
    (hx : ∃ x ∈ Ring.zeroDivisors R, ¬ IsNilpotent x) :
    (inclusionAnnGraph R).egirth = 3 := by
  obtain ⟨x, hxZ, hxnil⟩ := hx
  obtain ⟨_, hidem⟩ := (CommSemiring.isIndecomposableRing_iff R).mp hind
  have hx0 : x ≠ 0 := fun h ↦ hxnil (h ▸ IsNilpotent.zero)
  have hx20 : x ^ 2 ≠ 0 := fun h ↦ hxnil ⟨2, h⟩
  have hx2_mem : x ^ 2 ∈ Ring.nonZeroZeroDivisors R :=
    ⟨hx20, by rw [sq]; exact Ring.mul_mem_zeroDivisors_right x hxZ⟩
  have hx3_mem : x ^ 3 ∈ Ring.nonZeroZeroDivisors R :=
    ⟨fun h ↦ hxnil ⟨3, h⟩,
      by rw [show x ^ 3 = x ^ 2 * x by ring]; exact Ring.mul_mem_zeroDivisors_right x hx2_mem.2⟩
  have hx2_ni : ¬ IsIdempotentElem (x ^ 2) := fun h ↦
    (hidem (x ^ 2) h).elim hx20 fun h1 ↦ Ring.notMem_zeroDivisors_of_isUnit
      ⟨⟨x, x, by simpa [sq] using h1, by simpa [sq] using h1⟩, rfl⟩ hxZ
  have h12 : x ≠ x ^ 2 := fun h ↦
    (hidem x (by simpa [IsIdempotentElem, sq] using h.symm)).elim hx0
      fun h1 ↦ Ring.notMem_zeroDivisors_of_isUnit (h1 ▸ isUnit_one) hxZ
  exact egirth_inclusionAnnGraph_eq_three_of_chain ⟨hx0, hxZ⟩ hx2_mem hx3_mem h12
    (fun h ↦ hx2_ni (by
      rw [IsIdempotentElem]; calc x ^ 2 * x ^ 2 = x ^ 3 * x := by ring
        _ = x ^ 2 := by rw [← h]; exact (by ring : x ^ 2 * x = x ^ 3).trans h.symm))
    (fun h ↦ hx2_ni (by
      rw [IsIdempotentElem]; calc x ^ 2 * x ^ 2 = x ^ 3 * x := by ring
        _ = x ^ 2 := by rw [← h]; ring))
    (by rw [sq]; exact elemAnn_le_elemAnn_mul_right x x)
    (by rw [show x ^ 3 = x ^ 2 * x by ring]; exact elemAnn_le_elemAnn_mul_right (x ^ 2) x)

private lemma egirth_eq_three_of_nil_cube {R : Type*} [CommRing R] [Nontrivial R]
    {x y z : R} (hx : IsNilpotent x) (hy : IsNilpotent y) (hz : IsNilpotent z)
    (hxyz : x * y * z ≠ 0) : (inclusionAnnGraph R).egirth = 3 := by
  have hx0 : x ≠ 0 := fun h ↦ hxyz (by simp [h])
  have hxy0 : x * y ≠ 0 := fun h ↦ hxyz (by simp [h])
  have hxyNil := (Commute.all x y).isNilpotent_mul_right hx
  have hxyzNil := (Commute.all (x * y) z).isNilpotent_mul_right hxyNil
  have hyzNil := (Commute.all y z).isNilpotent_mul_right hy
  exact egirth_inclusionAnnGraph_eq_three_of_chain
    ⟨hx0, mem_zeroDivisors_of_isNilpotent hx⟩ ⟨hxy0, mem_zeroDivisors_of_isNilpotent hxyNil⟩
    ⟨hxyz, mem_zeroDivisors_of_isNilpotent hxyzNil⟩
    (fun h ↦ hx0 (hy.isUnit_one_sub.mul_left_eq_zero.mp
      (by rw [mul_sub, mul_one, ← h, sub_self])))
    (fun h ↦ hxy0 (hz.isUnit_one_sub.mul_left_eq_zero.mp
      (by rw [mul_sub, mul_one, ← h, sub_self])))
    (fun h ↦ hx0 (hyzNil.isUnit_one_sub.mul_left_eq_zero.mp
      (by rw [mul_sub, mul_one, ← mul_assoc, ← h, sub_self])))
    (elemAnn_le_elemAnn_mul_right x y) (elemAnn_le_elemAnn_mul_right (x * y) z)

private lemma egirth_eq_three_of_nil_sq {R : Type*} [CommRing R] [Nontrivial R]
    (hZ : ∀ x ∈ Ring.zeroDivisors R, IsNilpotent x)
    (h3 : ∀ x y z : R, IsNilpotent x → IsNilpotent y → IsNilpotent z → x * y * z = 0)
    {y z : R} (hy : IsNilpotent y) (hz : IsNilpotent z) (hyz : y * z ≠ 0) :
    (inclusionAnnGraph R).egirth = 3 := by
  have hz0 : z ≠ 0 := fun h ↦ hyz (by simp [h])
  have hwNil := (Commute.all y z).isNilpotent_mul_right hy
  have hzwNil := (Commute.all z (y * z)).isNilpotent_add hz hwNil
  have hzw0 : z + y * z ≠ 0 := fun h ↦ hz0 (hy.isUnit_one_add.mul_right_eq_zero.mp
    ((by ring : (1 + y) * z = z + y * z).trans h))
  exact egirth_inclusionAnnGraph_eq_three_of_chain
    ⟨hz0, mem_zeroDivisors_of_isNilpotent hz⟩ ⟨hzw0, mem_zeroDivisors_of_isNilpotent hzwNil⟩
    ⟨hyz, mem_zeroDivisors_of_isNilpotent hwNil⟩
    (fun h ↦ hyz (add_eq_left.mp h.symm)) (fun h ↦ hz0 (add_eq_right.mp h))
    (fun h ↦ hz0 (hy.isUnit_one_sub.mul_right_eq_zero.mp
      ((by ring : (1 - y) * z = z - y * z).trans (sub_eq_zero.mpr h))))
    (fun r hr ↦ mem_elemAnn_iff.mpr (by
      rw [mul_add, mem_elemAnn_iff.mp hr, zero_add, ← mul_assoc]
      exact h3 r y z (hZ r ⟨z, hz0, mem_elemAnn_iff.mp hr⟩) hy hz))
    (fun r hr ↦ mem_elemAnn_iff.mpr (by
      rw [← mul_assoc]; exact h3 r y z (hZ r ⟨z + y * z, hzw0, mem_elemAnn_iff.mp hr⟩) hy hz))

private lemma egirth_inclusionAnnGraph_of_not_isReduced {R : Type*} [CommRing R]
    (hred : ¬ IsReduced R) :
    ((inclusionAnnGraph R).egirth = ⊤ ∧ ENat.card (Ring.zeroDivisors R) ≤ 3) ∨
      (inclusionAnnGraph R).egirth = 3 := by
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun _ ↦ hred inferInstance
  by_cases hind : IsIndecomposableRing R
  · by_cases hnotnil : ∃ x ∈ Ring.zeroDivisors R, ¬ IsNilpotent x
    · exact Or.inr (egirth_eq_three_of_isIndecomposable_of_not_nil hind hnotnil)
    · push Not at hnotnil
      by_cases h3 : ∃ x y z : R, IsNilpotent x ∧ IsNilpotent y ∧ IsNilpotent z ∧ x * y * z ≠ 0
      · obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h3
        exact Or.inr (egirth_eq_three_of_nil_cube hx hy hz hxyz)
      · push Not at h3
        by_cases h2 : ∃ y z : R, IsNilpotent y ∧ IsNilpotent z ∧ y * z ≠ 0
        · obtain ⟨y, z, hy, hz, hyz⟩ := h2
          exact Or.inr (egirth_eq_three_of_nil_sq hnotnil h3 hy hz hyz)
        · push Not at h2
          rcases le_or_gt (ENat.card (Ring.zeroDivisors R)) 3 with hle | hgt
          · exact Or.inl ⟨egirth_inclusionAnnGraph_eq_top_of_card_zeroDivisors_le_three hle, hle⟩
          · right
            have h4 : 4 ≤ ENat.card (Ring.zeroDivisors R) :=
              (ENat.add_one_le_iff (by simp)).mpr hgt
            have htop : inclusionAnnGraph R = ⊤ := by
              ext x y; simp only [inclusionAnnGraph_adj, top_adj]
              exact ⟨(·.1), fun hne ↦ ⟨hne, Or.inl fun r hr ↦ mem_elemAnn_iff.mpr
                (h2 r y.1 (hnotnil r ⟨x.1, x.2.1, mem_elemAnn_iff.mp hr⟩) (hnotnil y.1 y.2.2))⟩⟩
            have hnz3 : 3 ≤ ENat.card (Ring.nonZeroZeroDivisors R) := by
              have hsum := enatCard_nonZeroZeroDivisors_add_one_eq R
              cases h : ENat.card (Ring.nonZeroZeroDivisors R) using ENat.recTopCoe with
              | top => simp
              | coe n => rw [h] at hsum; rw [← hsum] at h4; norm_cast at h4 ⊢; omega
            rw [htop, SimpleGraph.egirth_top hnz3]
  · right
    obtain ⟨R₁, R₂, _, _, _, _, ⟨e⟩⟩ := exists_prod_of_not_isIndecomposableRing hind
    have hred12 : ¬ IsReduced (R₁ × R₂) := fun _ ↦ hred
      ⟨fun x hx ↦ e.injective (map_zero e ▸ IsReduced.eq_zero (e x) (hx.map e))⟩
    rw [(inclusionAnnGraphIso e).egirth_eq]
    by_cases hred1 : IsReduced R₁
    · rw [(inclusionAnnGraphIso (RingEquiv.prodComm : R₁ × R₂ ≃+* R₂ × R₁)).egirth_eq]
      exact egirth_prod_eq_three_of_not_isReduced (fun _ ↦ hred12 inferInstance)
    · exact egirth_prod_eq_three_of_not_isReduced hred1

end NonReduced

/-! ### 4. Reduced Commutative Rings -/

section Reduced

private lemma elemAnn_sq_eq {R : Type*} [CommRing R] [IsReduced R] (x : R) :
    elemAnn R (x ^ 2) = elemAnn R x := by
  ext r; simp only [mem_elemAnn_iff]
  refine ⟨fun h ↦ IsReduced.eq_zero (r * x) ⟨2, ?_⟩, fun h ↦ ?_⟩
  · calc (r * x) ^ 2 = r * (r * x ^ 2) := by ring
      _ = 0 := by rw [h, mul_zero]
  · calc r * x ^ 2 = (r * x) * x := by ring
      _ = 0 := by rw [h, zero_mul]

private lemma egirth_eq_three_of_cube_ne {R : Type*} [CommRing R] [IsReduced R]
    {x : R} (hx : x ∈ Ring.nonZeroZeroDivisors R) (h3 : x ^ 3 ≠ x) :
    (inclusionAnnGraph R).egirth = 3 := by
  have hx2_mem : x ^ 2 ∈ Ring.nonZeroZeroDivisors R :=
    ⟨fun h ↦ hx.1 (IsReduced.eq_zero x ⟨2, h⟩),
      by rw [sq]; exact Ring.mul_mem_zeroDivisors_right x hx.2⟩
  have hx3_mem : x ^ 3 ∈ Ring.nonZeroZeroDivisors R :=
    ⟨fun h ↦ hx.1 (IsReduced.eq_zero x ⟨3, h⟩),
      by rw [show x ^ 3 = x ^ 2 * x by ring]; exact Ring.mul_mem_zeroDivisors_right x hx2_mem.2⟩
  have h12 : x ≠ x ^ 2 := fun h ↦ h3 (by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ = x := by rw [← h, ← sq, ← h])
  have h23 : x ^ 2 ≠ x ^ 3 := fun h ↦ h12 (sub_eq_zero.mp (IsReduced.eq_zero (x ^ 2 - x) ⟨2, by
    calc (x ^ 2 - x) ^ 2 = x * x ^ 3 - 2 * x ^ 3 + x ^ 2 := by ring
      _ = x * x ^ 2 - 2 * x ^ 3 + x ^ 2 := by rw [← h]
      _ = x ^ 2 - x ^ 3 := by ring
      _ = 0 := sub_eq_zero.mpr h⟩)).symm
  exact egirth_inclusionAnnGraph_eq_three_of_chain hx hx2_mem hx3_mem h12 h23 h3.symm
    (by rw [elemAnn_sq_eq])
    (by rw [show x ^ 3 = x ^ 2 * x by ring]; exact elemAnn_le_elemAnn_mul_right (x ^ 2) x)

private lemma equiv_zmod2_of_forall_eq_zero_or_one {K : Type*} [CommRing K] [Nontrivial K]
    (h01 : ∀ k : K, k = 0 ∨ k = 1) : Nonempty (K ≃+* ZMod 2) := by
  have h2 : (2 : K) = 0 := (h01 2).resolve_right fun h21 ↦
    one_ne_zero (add_left_cancel
      ((by norm_num : (1 : K) + 1 = 2).trans (h21.trans (add_zero 1).symm)))
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  let f : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  exact ⟨(RingEquiv.ofBijective f ⟨ZMod.castHom_injective K,
    fun k ↦ (h01 k).elim (fun hk ↦ ⟨0, hk ▸ map_zero f⟩) (fun hk ↦ ⟨1, hk ▸ map_one f⟩)⟩).symm⟩

private lemma equiv_zmod2_or_zmod3 {A : Type*} [CommRing A]
    (hind : IsIndecomposableRing A) (hcube : ∀ a : A, a ^ 3 = a) :
    Nonempty (A ≃+* ZMod 2) ∨ Nonempty (A ≃+* ZMod 3) := by
  obtain ⟨hnt, hidem⟩ := (CommSemiring.isIndecomposableRing_iff A).mp hind
  have : Nontrivial A := hnt
  have hsq : ∀ a : A, a ≠ 0 → a ^ 2 = 1 := fun a ha0 ↦
    (hidem (a ^ 2) (by
      rw [IsIdempotentElem]; calc a ^ 2 * a ^ 2 = a ^ 3 * a := by ring
        _ = a ^ 2 := by rw [hcube a]; ring)).resolve_left fun h0 ↦ ha0 (by
      calc a = a ^ 3 := (hcube a).symm
        _ = a * a ^ 2 := by ring
        _ = 0 := by rw [h0, mul_zero])
  have : NoZeroDivisors A := ⟨fun {a b} hab ↦ by
    by_contra! hne
    have hab1 : (a * b) ^ 2 = 1 := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ = 1 := by rw [hsq a hne.1, hsq b hne.2, one_mul]
    rw [hab, zero_pow (by decide)] at hab1; exact zero_ne_one hab1⟩
  by_cases h2 : (2 : A) = 0
  · refine Or.inl (equiv_zmod2_of_forall_eq_zero_or_one fun a ↦ or_iff_not_imp_left.mpr fun ha0 ↦
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
        calc (a - 1) ^ 2 = a ^ 2 - 2 * a + 1 := by ring
          _ = 1 - 0 * a + 1 := by rw [hsq a ha0, h2]
          _ = 2 := by ring
          _ = 0 := h2 : (a - 1) ^ 2 = 0)))
  · right
    have h30 : (3 : A) = 0 := by
      calc (3 : A) = (2 : A) ^ 2 - 1 := by norm_num
        _ = 0 := by rw [hsq 2 h2, sub_self]
    have : CharP A 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by simpa using h30)
    let f : ZMod 3 →+* A := ZMod.castHom (dvd_refl 3) A
    refine ⟨(RingEquiv.ofBijective f ⟨ZMod.castHom_injective A, fun a ↦ ?_⟩).symm⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, map_zero f⟩
    · have hprod : (a - 1) * (a + 1) = 0 := by
        calc (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
          _ = 0 := by rw [hsq a ha0, sub_self]
      exact (mul_eq_zero.mp hprod).elim (fun h1 ↦ ⟨1, (sub_eq_zero.mp h1) ▸ map_one f⟩)
        fun hneg1 ↦ ⟨-1, by rw [map_neg, map_one, eq_neg_of_add_eq_zero_left hneg1]⟩

private lemma egirth_triple_of_ne_zero_ne_one {A B C : Type*} [CommSemiring A] [CommSemiring B]
    [CommSemiring C] [Nontrivial A] [Nontrivial B] [Nontrivial C] {c : C} (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) : (inclusionAnnGraph (A × B × C)).egirth = 3 := by
  have hmem : ∀ (b : B) {z : C}, z ≠ 0 →
      ((0 : A), b, z) ∈ Ring.nonZeroZeroDivisors (A × B × C) := fun b {z} hz ↦
    ⟨fun h ↦ hz (congrArg (·.2.2) h), ((1 : A), 0, 0),
      fun h ↦ one_ne_zero (congrArg Prod.fst h), by ext <;> simp⟩
  exact egirth_inclusionAnnGraph_eq_three_of_chain (hmem 1 one_ne_zero) (hmem 0 one_ne_zero)
    (hmem 0 hc0) (fun h ↦ one_ne_zero (congrArg (·.2.1) h))
    (fun h ↦ hc1.symm (congrArg (·.2.2) h)) (fun h ↦ one_ne_zero (congrArg (·.2.1) h))
    (by simp only [elemAnn_prod_mk, elemAnn_one, elemAnn_zero]
        exact Ideal.prod_mono le_rfl (Ideal.prod_mono bot_le le_rfl))
    (by simp only [elemAnn_prod_mk, elemAnn_one, elemAnn_zero]
        exact Ideal.prod_mono le_rfl (Ideal.prod_mono le_rfl bot_le))

private def prodCycleEquiv (A B C : Type*) [CommSemiring A] [CommSemiring B]
    [CommSemiring C] : A × B × C ≃+* B × C × A where
  toFun p := (p.2.1, p.2.2, p.1); invFun p := (p.2.2, p.1, p.2.1)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private lemma egirth_tripleProd {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Nontrivial A] [Nontrivial B] [Nontrivial C] :
    (inclusionAnnGraph (A × B × C)).egirth = 3 ∨
      Nonempty (A × B × C ≃+* ZMod 2 × ZMod 2 × ZMod 2) := by
  by_cases hA : ∃ a : A, a ≠ 0 ∧ a ≠ 1
  · obtain ⟨a, ha0, ha1⟩ := hA
    exact Or.inl ((inclusionAnnGraphIso (prodCycleEquiv A B C)).egirth_eq.trans
      (egirth_triple_of_ne_zero_ne_one ha0 ha1))
  · by_cases hB : ∃ b : B, b ≠ 0 ∧ b ≠ 1
    · obtain ⟨b, hb0, hb1⟩ := hB
      exact Or.inl ((inclusionAnnGraphIso ((RingEquiv.refl A).prodCongr
        (RingEquiv.prodComm : B × C ≃+* C × B))).egirth_eq.trans
        (egirth_triple_of_ne_zero_ne_one hb0 hb1))
    · by_cases hC : ∃ c : C, c ≠ 0 ∧ c ≠ 1
      · obtain ⟨c, hc0, hc1⟩ := hC
        exact Or.inl (egirth_triple_of_ne_zero_ne_one hc0 hc1)
      · push Not at hA hB hC
        obtain ⟨eA⟩ := equiv_zmod2_of_forall_eq_zero_or_one fun a ↦ or_iff_not_imp_left.mpr (hA a)
        obtain ⟨eB⟩ := equiv_zmod2_of_forall_eq_zero_or_one fun b ↦ or_iff_not_imp_left.mpr (hB b)
        obtain ⟨eC⟩ := equiv_zmod2_of_forall_eq_zero_or_one fun c ↦ or_iff_not_imp_left.mpr (hC c)
        exact Or.inr ⟨eA.prodCongr (eB.prodCongr eC)⟩

private lemma egirth_pairProd_right_not_indecomp {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Nontrivial R₁] [Nontrivial R₂] (hi2 : ¬ IsIndecomposableRing R₂) :
    ((inclusionAnnGraph (R₁ × R₂)).egirth = 6 ∧
        Nonempty (R₁ × R₂ ≃+* ZMod 2 × ZMod 2 × ZMod 2)) ∨
      (inclusionAnnGraph (R₁ × R₂)).egirth = 3 := by
  obtain ⟨A, B, _, _, _, _, ⟨e2⟩⟩ := exists_prod_of_not_isIndecomposableRing hi2
  let e : R₁ × R₂ ≃+* R₁ × A × B := (RingEquiv.refl R₁).prodCongr e2
  rcases egirth_tripleProd (A := R₁) (B := A) (C := B) with hg3 | ⟨⟨ec⟩⟩
  · exact Or.inr ((inclusionAnnGraphIso e).egirth_eq.trans hg3)
  · exact Or.inl ⟨(inclusionAnnGraphIso (e.trans ec)).egirth_eq.trans
      egirth_inclusionAnnGraph_zmod2Cube, ⟨e.trans ec⟩⟩

private abbrev GirthClass (R : Type*) [CommSemiring R] : Prop :=
  ((inclusionAnnGraph R).egirth = 6 ∧ Nonempty (R ≃+* ZMod 2 × ZMod 2 × ZMod 2)) ∨
    ((inclusionAnnGraph R).egirth = ⊤ ∧
      (ENat.card (Ring.zeroDivisors R) ≤ 3 ∨ Nonempty (R ≃+* ZMod 3 × ZMod 3) ∨
        Nonempty (R ≃+* ZMod 2 × ZMod 3) ∨ Nonempty (R ≃+* ZMod 2 × ZMod 2))) ∨
    (inclusionAnnGraph R).egirth = 3

private lemma girthClass_of_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (h : GirthClass S) : GirthClass R := by
  have hg := (inclusionAnnGraphIso e).egirth_eq
  have hzd : ENat.card (Ring.zeroDivisors R) = ENat.card (Ring.zeroDivisors S) :=
    ENat.card_congr (Equiv.subtypeEquiv e.toEquiv fun _ ↦ e.toMulEquiv.mem_zeroDivisors_iff.symm)
  rcases h with ⟨h6, ⟨ec⟩⟩ | ⟨htop, hle | ⟨⟨e33⟩⟩ | ⟨⟨e23⟩⟩ | ⟨⟨e22⟩⟩⟩ | h3
  · exact Or.inl ⟨hg.trans h6, ⟨e.trans ec⟩⟩
  · exact Or.inr (Or.inl ⟨hg.trans htop, Or.inl (hzd.trans_le hle)⟩)
  · exact Or.inr (Or.inl ⟨hg.trans htop, Or.inr (Or.inl ⟨e.trans e33⟩)⟩)
  · exact Or.inr (Or.inl ⟨hg.trans htop, Or.inr (Or.inr (Or.inl ⟨e.trans e23⟩))⟩)
  · exact Or.inr (Or.inl ⟨hg.trans htop, Or.inr (Or.inr (Or.inr ⟨e.trans e22⟩))⟩)
  · exact Or.inr (Or.inr (hg.trans h3))

private lemma egirth_pairProd_of_cube_eq {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Nontrivial R₁] [Nontrivial R₂] (h1 : ∀ a : R₁, a ^ 3 = a) (h2 : ∀ b : R₂, b ^ 3 = b) :
    GirthClass (R₁ × R₂) := by
  by_cases hi1 : IsIndecomposableRing R₁
  · by_cases hi2 : IsIndecomposableRing R₂
    · right; left
      rcases equiv_zmod2_or_zmod3 hi1 h1 with ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩ <;>
        rcases equiv_zmod2_or_zmod3 hi2 h2 with ⟨⟨e2⟩⟩ | ⟨⟨e2⟩⟩
      · exact ⟨(inclusionAnnGraphIso (e1.prodCongr e2)).egirth_eq.trans
          egirth_inclusionAnnGraph_zmod2_prod_zmod2, Or.inr (Or.inr (Or.inr ⟨e1.prodCongr e2⟩))⟩
      · exact ⟨(inclusionAnnGraphIso (e1.prodCongr e2)).egirth_eq.trans
          egirth_inclusionAnnGraph_zmod2_prod_zmod3, Or.inr (Or.inr (Or.inl ⟨e1.prodCongr e2⟩))⟩
      · let e := (e1.prodCongr e2).trans RingEquiv.prodComm
        exact ⟨(inclusionAnnGraphIso e).egirth_eq.trans egirth_inclusionAnnGraph_zmod2_prod_zmod3,
          Or.inr (Or.inr (Or.inl ⟨e⟩))⟩
      · exact ⟨(inclusionAnnGraphIso (e1.prodCongr e2)).egirth_eq.trans
          egirth_inclusionAnnGraph_zmod3_prod_zmod3, Or.inr (Or.inl ⟨e1.prodCongr e2⟩)⟩
    · exact (egirth_pairProd_right_not_indecomp hi2).imp id Or.inr
  · refine girthClass_of_ringEquiv (RingEquiv.prodComm : R₁ × R₂ ≃+* R₂ × R₁) ?_
    exact (egirth_pairProd_right_not_indecomp (R₁ := R₂) hi1).imp id Or.inr

private lemma cube_eq_of_prod_right {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (h : ∀ x ∈ Ring.nonZeroZeroDivisors (A × B), x ^ 3 = x) (a : A) : a ^ 3 = a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · ring
  · exact congrArg Prod.fst (h (a, 0) ⟨fun h0 ↦ ha0 (congrArg Prod.fst h0),
      (0, 1), by simp, by ext <;> simp⟩)

private lemma egirth_inclusionAnnGraph_of_isReduced {R : Type u} [CommRing R] [IsReduced R] :
    GirthClass R := by
  by_cases hcube : ∃ x ∈ Ring.nonZeroZeroDivisors R, x ^ 3 ≠ x
  · obtain ⟨x, hx, h3⟩ := hcube; exact Or.inr (Or.inr (egirth_eq_three_of_cube_ne hx h3))
  · have hcube' : ∀ x ∈ Ring.nonZeroZeroDivisors R, x ^ 3 = x := by push Not at hcube; exact hcube
    rcases Set.eq_empty_or_nonempty (Ring.nonZeroZeroDivisors R) with hemp | ⟨x₀, hx₀0, hx₀Z⟩
    · right; left
      have hcard : ENat.card (Ring.zeroDivisors R) ≤ 3 := by
        rcases subsingleton_or_nontrivial R with _ | _
        · simp [Ring.zeroDivisors_of_subsingleton]
        · have hsum := enatCard_nonZeroZeroDivisors_add_one_eq R
          rw [hemp] at hsum; simpa using hsum.symm.le.trans (by norm_num)
      exact ⟨egirth_inclusionAnnGraph_eq_top_of_card_zeroDivisors_le_three hcard, Or.inl hcard⟩
    · have : Nontrivial R := ⟨⟨x₀, 0, hx₀0⟩⟩
      have hind : ¬ IsIndecomposableRing R := by
        rw [CommSemiring.isIndecomposableRing_iff]; push Not
        refine fun _ ↦ ⟨x₀ ^ 2, ?_, fun h0 ↦ hx₀0 (IsReduced.eq_zero x₀ ⟨2, h0⟩), fun h1 ↦
          Ring.notMem_zeroDivisors_of_isUnit
            ⟨⟨x₀, x₀, by simpa [sq] using h1, by simpa [sq] using h1⟩, rfl⟩ hx₀Z⟩
        rw [IsIdempotentElem]; calc x₀ ^ 2 * x₀ ^ 2 = x₀ ^ 3 * x₀ := by ring
          _ = x₀ ^ 2 := by rw [hcube' x₀ ⟨hx₀0, hx₀Z⟩]; ring
      obtain ⟨R₁, R₂, _, _, _, _, ⟨e⟩⟩ := exists_prod_of_not_isIndecomposableRing hind
      have he_cube : ∀ x ∈ Ring.nonZeroZeroDivisors (R₁ × R₂), x ^ 3 = x := fun x hx ↦
        e.symm.injective ((map_pow e.symm x 3).trans
          (hcube' (e.symm x) (e.symm.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr hx)))
      exact girthClass_of_ringEquiv e (egirth_pairProd_of_cube_eq (cube_eq_of_prod_right he_cube)
        (cube_eq_of_prod_right fun x hx ↦ congrArg Prod.swap
          (he_cube x.swap (RingEquiv.prodComm.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr hx))))

end Reduced

/-! ### 5. Main Girth Trichotomy and Classification Theorems -/

section MainTheorems

private lemma egirth_inclusionAnnGraph_cases (R : Type*) [CommRing R] : GirthClass R := by
  by_cases hred : IsReduced R
  · exact egirth_inclusionAnnGraph_of_isReduced
  · exact (egirth_inclusionAnnGraph_of_not_isReduced hred).elim
      (fun ⟨htop, hle⟩ ↦ Or.inr (Or.inl ⟨htop, Or.inl hle⟩)) (Or.inr ∘ Or.inr)

/-- **Girth trichotomy** for the inclusion graph of annihilators: for every commutative ring $R$,
$\mathrm{gr}(\Gamma'(R)) \in \{3, 6, \infty\}$.
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:216-233`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_mem (R : Type*) [CommRing R] :
    (inclusionAnnGraph R).egirth ∈ ({3, 6, ⊤} : Set ℕ∞) := by
  rcases egirth_inclusionAnnGraph_cases R with ⟨h, _⟩ | ⟨h, _⟩ | h <;> simp [h]

/-- Finite-valued girth trichotomy: for every commutative ring $R$,
`(inclusionAnnGraph R).girth ∈ {0, 3, 6}` (where `0` represents an acyclic graph).
Source correspondence: Theorem 2.4 (`InclusionGraph-Annihilators.tex:216-233`,
`arXiv:2606.15498v1`). -/
theorem girth_inclusionAnnGraph_mem (R : Type*) [CommRing R] :
    (inclusionAnnGraph R).girth ∈ ({0, 3, 6} : Set ℕ) := by
  rcases egirth_inclusionAnnGraph_cases R with ⟨h, _⟩ | ⟨h, _⟩ | h <;> simp [SimpleGraph.girth, h]

/-- Characterization of extended girth `6`: $\mathrm{gr}(\Gamma'(R)) = 6$ if and only if
$R \simeq \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$.
Source correspondence: Corollary 2.1 part `(1)` (`InclusionGraph-Annihilators.tex:239`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_eq_six_iff {R : Type*} [CommRing R] :
    (inclusionAnnGraph R).egirth = 6 ↔ Nonempty (R ≃+* ZMod 2 × ZMod 2 × ZMod 2) := by
  refine ⟨fun h6 ↦ ?_, fun ⟨e⟩ ↦
    (inclusionAnnGraphIso e).egirth_eq.trans egirth_inclusionAnnGraph_zmod2Cube⟩
  rcases egirth_inclusionAnnGraph_cases R with ⟨_, h⟩ | ⟨htop, _⟩ | h3
  · exact h
  · exact absurd (htop.symm.trans h6) (by decide)
  · exact absurd (h3.symm.trans h6) (by decide)

/-- Characterization of girth `6`: `(inclusionAnnGraph R).girth = 6` if and only if
$R \simeq \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$.
Source correspondence: Corollary 2.1 part `(1)` (`InclusionGraph-Annihilators.tex:239`,
`arXiv:2606.15498v1`). -/
theorem girth_inclusionAnnGraph_eq_six_iff {R : Type*} [CommRing R] :
    (inclusionAnnGraph R).girth = 6 ↔ Nonempty (R ≃+* ZMod 2 × ZMod 2 × ZMod 2) := by
  rw [SimpleGraph.girth, ENat.toNat_eq_iff (by decide)]
  exact egirth_inclusionAnnGraph_eq_six_iff

/-- Characterization of acyclic inclusion graphs ($\mathrm{gr}(\Gamma'(R)) = \infty$):
`(inclusionAnnGraph R).egirth = ⊤` iff $\lvert Z(R)\rvert \le 3$ or $R$ is isomorphic to
$\mathbb{Z}_3 \times \mathbb{Z}_3$, $\mathbb{Z}_2 \times \mathbb{Z}_3$, or
$\mathbb{Z}_2 \times \mathbb{Z}_2$.
Source correspondence: Corollary 2.1 part `(2)` (`InclusionGraph-Annihilators.tex:241`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_eq_top_iff {R : Type*} [CommRing R] :
    (inclusionAnnGraph R).egirth = ⊤ ↔
      ENat.card (Ring.zeroDivisors R) ≤ 3 ∨ Nonempty (R ≃+* ZMod 3 × ZMod 3) ∨
        Nonempty (R ≃+* ZMod 2 × ZMod 3) ∨ Nonempty (R ≃+* ZMod 2 × ZMod 2) := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · rcases egirth_inclusionAnnGraph_cases R with ⟨h6, _⟩ | ⟨_, hor⟩ | h3
    · exact absurd (h6.symm.trans htop) (by decide)
    · exact hor
    · exact absurd (h3.symm.trans htop) (by decide)
  · rintro (hle | ⟨⟨e33⟩⟩ | ⟨⟨e23⟩⟩ | ⟨⟨e22⟩⟩)
    · exact egirth_inclusionAnnGraph_eq_top_of_card_zeroDivisors_le_three hle
    · exact (inclusionAnnGraphIso e33).egirth_eq.trans egirth_inclusionAnnGraph_zmod3_prod_zmod3
    · exact (inclusionAnnGraphIso e23).egirth_eq.trans egirth_inclusionAnnGraph_zmod2_prod_zmod3
    · exact (inclusionAnnGraphIso e22).egirth_eq.trans egirth_inclusionAnnGraph_zmod2_prod_zmod2

/-- Characterization of acyclic inclusion graphs via `SimpleGraph.girth` (`girth = 0`).
Source correspondence: Corollary 2.1 part `(2)` (`InclusionGraph-Annihilators.tex:241`,
`arXiv:2606.15498v1`). -/
theorem girth_inclusionAnnGraph_eq_zero_iff {R : Type*} [CommRing R] :
    (inclusionAnnGraph R).girth = 0 ↔
      ENat.card (Ring.zeroDivisors R) ≤ 3 ∨ Nonempty (R ≃+* ZMod 3 × ZMod 3) ∨
        Nonempty (R ≃+* ZMod 2 × ZMod 3) ∨ Nonempty (R ≃+* ZMod 2 × ZMod 2) := by
  rw [SimpleGraph.girth_eq_zero, ← SimpleGraph.egirth_eq_top, egirth_inclusionAnnGraph_eq_top_iff]

/-- Characterization of girth `3`: $\mathrm{gr}(\Gamma'(R)) = 3$ iff $\lvert Z(R)\rvert \ge 4$
and $R$ is not isomorphic to $\mathbb{Z}_3 \times \mathbb{Z}_3$,
$\mathbb{Z}_2 \times \mathbb{Z}_3$, $\mathbb{Z}_2 \times \mathbb{Z}_2$, or
$\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$.
Source correspondence: Corollary 2.1 part `(3)` (`InclusionGraph-Annihilators.tex:243-244`,
`arXiv:2606.15498v1`). -/
theorem egirth_inclusionAnnGraph_eq_three_iff {R : Type*} [CommRing R] :
    (inclusionAnnGraph R).egirth = 3 ↔
      4 ≤ ENat.card (Ring.zeroDivisors R) ∧ ¬ Nonempty (R ≃+* ZMod 3 × ZMod 3) ∧
        ¬ Nonempty (R ≃+* ZMod 2 × ZMod 3) ∧ ¬ Nonempty (R ≃+* ZMod 2 × ZMod 2) ∧
        ¬ Nonempty (R ≃+* ZMod 2 × ZMod 2 × ZMod 2) := by
  refine ⟨fun h3 ↦ ?_, fun ⟨h4, h33, h23, h22, h222⟩ ↦ ?_⟩
  · have hnotTop : (inclusionAnnGraph R).egirth ≠ ⊤ := by rw [h3]; decide
    have hnot6 : (inclusionAnnGraph R).egirth ≠ 6 := by rw [h3]; decide
    rw [ne_eq, egirth_inclusionAnnGraph_eq_top_iff] at hnotTop
    rw [ne_eq, egirth_inclusionAnnGraph_eq_six_iff] at hnot6
    exact ⟨enat_four_le_iff_not_le_three.mpr fun h ↦ hnotTop (Or.inl h),
      fun h ↦ hnotTop (Or.inr (Or.inl h)), fun h ↦ hnotTop (Or.inr (Or.inr (Or.inl h))),
      fun h ↦ hnotTop (Or.inr (Or.inr (Or.inr h))), hnot6⟩
  · rcases egirth_inclusionAnnGraph_cases R with ⟨_, h⟩ | ⟨_, hle | h | h | h⟩ | h3
    · exact absurd h h222
    · exact absurd hle (enat_four_le_iff_not_le_three.mp h4)
    · exact absurd h h33
    · exact absurd h h23
    · exact absurd h h22
    · exact h3

/-- Characterization of finite-valued girth `3`: `(inclusionAnnGraph R).girth = 3` iff
$\lvert Z(R)\rvert \ge 4$ and $R$ is not isomorphic to $\mathbb{Z}_3 \times \mathbb{Z}_3$,
$\mathbb{Z}_2 \times \mathbb{Z}_3$, $\mathbb{Z}_2 \times \mathbb{Z}_2$, or
$\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$.
Source correspondence: Corollary 2.1 part `(3)` (`InclusionGraph-Annihilators.tex:243-244`,
`arXiv:2606.15498v1`). -/
theorem girth_inclusionAnnGraph_eq_three_iff {R : Type*} [CommRing R] :
    (inclusionAnnGraph R).girth = 3 ↔
      4 ≤ ENat.card (Ring.zeroDivisors R) ∧ ¬ Nonempty (R ≃+* ZMod 3 × ZMod 3) ∧
        ¬ Nonempty (R ≃+* ZMod 2 × ZMod 3) ∧ ¬ Nonempty (R ≃+* ZMod 2 × ZMod 2) ∧
        ¬ Nonempty (R ≃+* ZMod 2 × ZMod 2 × ZMod 2) := by
  rw [SimpleGraph.girth, ENat.toNat_eq_iff (by decide)]
  exact egirth_inclusionAnnGraph_eq_three_iff

end MainTheorems

end Papers.arxiv_2606_15498
