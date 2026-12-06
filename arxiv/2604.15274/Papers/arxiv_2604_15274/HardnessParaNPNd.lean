module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.HardnessPCS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# `para-NP`-Hardness of Mixed Coloring for Neighborhood Diversity (`arXiv:2604.15274`)

This module formalizes **Theorem 21** (`\label{thm:paraNP-ndu}`), **Claim 21**
(`\label{claim:correctness-pcs}`), and **Claim 22** (`\label{claim:nd-tc-pcs}`) of Section 3
(`paper.tex:859–920`, Appendix `paper.tex:1459–1476`) under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».pcsToMixedColoring`: polynomial-time reduction from
  `PrecedenceConstrainedScheduling` to `MixedColoring` with `nd(G) ≤ 8` and `nd(G⁺) ≤ 8`
  (`paper.tex:878–900`).

## Main results

* `Papers.«arxiv-2604.15274».claim_correctness_pcs`: **Claim 21** (`\label{claim:correctness-pcs}`,
  `paper.tex:909–912, 1459–1468`).
* `Papers.«arxiv-2604.15274».claim_nd_tc_pcs`: **Claim 22** (`\label{claim:nd-tc-pcs}`,
  `paper.tex:914–917, 1470–1476`) — `nd(G⁺) ≤ 8` and `nd(G) ≤ 8` unconditionally, and `nd(G⁺) = 8`
  on every disjoint instance with `D ≥ 2`, `T₁ ≠ ∅`, `T₂ ≠ ∅`.
* `Papers.«arxiv-2604.15274».thm_paraNP_ndu`: **Theorem 21** (`\label{thm:paraNP-ndu}`,
  `paper.tex:859–864`) — `MixedColoring` is `para-NP`-hard w.r.t. `nd` and w.r.t. `nd⁺`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM ComputableInPolyTime

private def pcsCapBinaryToUnary (cap val : ℕ) : ℕ :=
  Cslib.BitString.boundedBinaryValue cap (encNat val).reverse

private theorem pcsCapBinaryToUnary_eq (cap val : ℕ) :
    pcsCapBinaryToUnary cap val = min cap val := by
  simp [pcsCapBinaryToUnary, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

private theorem computableInPolyTime_pcsCapBinaryToUnary {γ : Type} {enc : γ ↪ List Bool}
    {cap val : γ → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hval : ComputableInPolyTime val enc encNat) :
    ComputableInPolyTime (fun x ↦ pcsCapBinaryToUnary (cap x) (val x)) enc encUnary := by
  have hbits : ComputableInPolyTime (fun x ↦ (encNat (val x)).reverse) enc encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp hval)
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits

private def dedupList (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

private theorem mem_dedupList (l : List ℕ) (a : ℕ) : a ∈ dedupList l ↔ a ∈ l :=
  mem_selectDistinct_replicate

private theorem computableInPolyTime_dedupList :
    ComputableInPolyTime dedupList (encList encNat) (encList encNat) := by
  unfold dedupList
  have hrep : ComputableInPolyTime (fun l : List ℕ ↦ List.replicate l.length true)
      (encList encNat) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
      (ComputableInPolyTime.length_list encNat)
  exact (computableInPolyTime_selectDistinct encNat).comp (ComputableInPolyTime.id'.prod hrep)

/-! ### 3. Reduction from `PrecedenceConstrainedScheduling` to `MixedColoring` -/

private def pcsPathVert (i : ℕ) : ℕ := 3 * i
private def pcsStartVert (t : ℕ) : ℕ := 3 * t + 1
private def pcsEndVert (t : ℕ) : ℕ := 3 * t + 2

private theorem pcsPathVert_injective : Function.Injective pcsPathVert := fun _ _ h ↦ by
  unfold pcsPathVert at h; omega

private theorem pcsStartVert_injective : Function.Injective pcsStartVert := fun _ _ h ↦ by
  unfold pcsStartVert at h; omega

private theorem pcsEndVert_injective : Function.Injective pcsEndVert := fun _ _ h ↦ by
  unfold pcsEndVert at h; omega

private theorem pcsPathVert_ne_start (i t : ℕ) : pcsPathVert i ≠ pcsStartVert t := by
  unfold pcsPathVert pcsStartVert; omega

private theorem pcsPathVert_ne_end (i t : ℕ) : pcsPathVert i ≠ pcsEndVert t := by
  unfold pcsPathVert pcsEndVert; omega

private theorem pcsStartVert_ne_end (t₁ t₂ : ℕ) : pcsStartVert t₁ ≠ pcsEndVert t₂ := by
  unfold pcsStartVert pcsEndVert; omega

/-- Polynomial-time reduction from `PrecedenceConstrainedScheduling` to `MixedColoring`
(`paper.tex:878–900`): using the transitive tournament on the `4D`-vertex backbone `P` yields the
exact same transitive closure `G⁺` and proper `4D`-colorings as a bare directed path `P` while
simultaneously ensuring both `nd(G) ≤ 8` and `nd(G⁺) ≤ 8`. -/
def pcsToMixedColoring (x : PCSInstance) : MixedColoringInstance :=
  let t1 := dedupList x.tasks1
  let t2 := dedupList x.tasks2
  if t1.any fun t ↦ decide (t ∈ t2) then
    ⟨⟨[0], [], []⟩, 0⟩
  else
    let D := pcsCapBinaryToUnary (t1.length + t2.length) x.deadline
    let allT := t1 ++ t2
    let pVerts := (List.range (4 * D)).map pcsPathVert
    let tVerts := allT.flatMap fun t ↦ [pcsStartVert t, pcsEndVert t]
    let pathArcs := (List.range (4 * D)).flatMap fun i ↦
      ((List.range (4 * D)).filter fun j ↦ decide (i < j)).map fun j ↦
        (pcsPathVert i, pcsPathVert j)
    let taskArcs := allT.map fun t ↦ (pcsStartVert t, pcsEndVert t)
    let precArcs := (x.prec.filter fun p ↦ decide (p.1 ∈ allT) && decide (p.2 ∈ allT)).map
      fun p ↦ (pcsEndVert p.1, pcsStartVert p.2)
    let e1Start := t1.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 0)).map fun i ↦
        (pcsStartVert t, pcsPathVert i)
    let e1End := t1.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 2)).map fun i ↦
        (pcsEndVert t, pcsPathVert i)
    let e2Start := t2.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 1)).map fun i ↦
        (pcsStartVert t, pcsPathVert i)
    let e2End := t2.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 3)).map fun i ↦
        (pcsEndVert t, pcsPathVert i)
    let cliqueEdges := tVerts.flatMap fun u ↦ tVerts.map fun v ↦ (u, v)
    ⟨⟨pVerts ++ tVerts, e1Start ++ e1End ++ e2Start ++ e2End ++ cliqueEdges,
      pathArcs ++ taskArcs ++ precArcs⟩, 4 * D⟩

/-- Compressing distinct used time slots shows a schedule within makespan `D` exists iff one exists
within makespan `min (|T₁| + |T₂|) D`. -/
private theorem pcs_schedule_compress (x : PCSInstance)
    (hdisj : ∀ t, ¬ (t ∈ x.tasks1 ∧ t ∈ x.tasks2)) :
    x ∈ PrecedenceConstrainedScheduling ↔
      ∃ σ : ℕ → ℕ,
        (∀ t ∈ dedupList x.tasks1,
          σ t < min ((dedupList x.tasks1).length + (dedupList x.tasks2).length) x.deadline) ∧
        (∀ t ∈ dedupList x.tasks2,
          σ t < min ((dedupList x.tasks1).length + (dedupList x.tasks2).length) x.deadline) ∧
        (∀ t₁ ∈ dedupList x.tasks1, ∀ t₂ ∈ dedupList x.tasks1, t₁ ≠ t₂ → σ t₁ ≠ σ t₂) ∧
        (∀ t₁ ∈ dedupList x.tasks2, ∀ t₂ ∈ dedupList x.tasks2, t₁ ≠ t₂ → σ t₁ ≠ σ t₂) ∧
        (∀ p ∈ x.prec, (p.1 ∈ dedupList x.tasks1 ∨ p.1 ∈ dedupList x.tasks2) →
          (p.2 ∈ dedupList x.tasks1 ∨ p.2 ∈ dedupList x.tasks2) → σ p.1 < σ p.2) := by
  classical
  rw [mem_PCS_iff]
  set t1 := dedupList x.tasks1
  set t2 := dedupList x.tasks2
  have hm1 : ∀ t, t ∈ t1 ↔ t ∈ x.tasks1 := mem_dedupList x.tasks1
  have hm2 : ∀ t, t ∈ t2 ↔ t ∈ x.tasks2 := mem_dedupList x.tasks2
  constructor
  · rintro ⟨_, σ, h1, h2, hi1, hi2, hp⟩
    let U : Finset ℕ := (t1 ++ t2).toFinset.image σ
    let σ' : ℕ → ℕ := fun t ↦ (U.filter (· < σ t)).card
    have hU_card : U.card ≤ t1.length + t2.length := by
      calc U.card ≤ (t1 ++ t2).toFinset.card := Finset.card_image_le
        _ ≤ (t1 ++ t2).length := List.toFinset_card_le _
        _ = t1.length + t2.length := List.length_append
    have hlt_min : ∀ t ∈ t1 ++ t2, σ' t < min (t1.length + t2.length) x.deadline := by
      intro t ht
      have hmemU : σ t ∈ U := Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩
      have hssub : U.filter (· < σ t) ⊂ U := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
        have hmemF : σ t ∈ U.filter (· < σ t) := by rw [heq]; exact hmemU
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmemF).2
      have hltU : σ' t < U.card := Finset.card_lt_card hssub
      have hsub_rng : U.filter (· < σ t) ⊆ Finset.range (σ t) := fun s hs ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      have hle_σ : σ' t ≤ σ t := by
        simpa [Finset.card_range] using Finset.card_le_card hsub_rng
      have hσ_lt : σ t < x.deadline := by
        rcases List.mem_append.mp ht with h | h
        · exact h1 t ((hm1 t).mp h)
        · exact h2 t ((hm2 t).mp h)
      exact lt_min (lt_of_lt_of_le hltU hU_card) (lt_of_le_of_lt hle_σ hσ_lt)
    have hmono : ∀ a ∈ t1 ++ t2, ∀ b ∈ t1 ++ t2, σ a < σ b → σ' a < σ' b := by
      intro a ha b hb hlt
      have hmemU : σ a ∈ U := Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs ↦ ?_, fun heq ↦ ?_⟩)
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
          lt_trans (Finset.mem_filter.mp hs).2 hlt⟩
      · have : σ a ∈ U.filter (· < σ b) := Finset.mem_filter.mpr ⟨hmemU, hlt⟩
        rw [← heq] at this
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp this).2
    refine ⟨σ', fun t ht ↦ hlt_min t (List.mem_append_left _ ht),
      fun t ht ↦ hlt_min t (List.mem_append_right _ ht),
      fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_, fun p hpm h1p h2p ↦ ?_⟩
    · rcases lt_or_gt_of_ne (hi1 a ((hm1 a).mp ha) b ((hm1 b).mp hb) hab) with hlt | hgt
      · exact Nat.ne_of_lt (hmono a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) hlt)
      · exact (Nat.ne_of_lt
          (hmono b (List.mem_append_left _ hb) a (List.mem_append_left _ ha) hgt)).symm
    · rcases lt_or_gt_of_ne (hi2 a ((hm2 a).mp ha) b ((hm2 b).mp hb) hab) with hlt | hgt
      · exact Nat.ne_of_lt (hmono a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) hlt)
      · exact (Nat.ne_of_lt
          (hmono b (List.mem_append_right _ hb) a (List.mem_append_right _ ha) hgt)).symm
    · exact hmono p.1 (List.mem_append.mpr h1p) p.2 (List.mem_append.mpr h2p)
        (hp p hpm (h1p.imp (hm1 _).mp (hm2 _).mp) (h2p.imp (hm1 _).mp (hm2 _).mp))
  · rintro ⟨σ, h1, h2, hi1, hi2, hp⟩
    refine ⟨hdisj, σ,
      fun t ht ↦ lt_of_lt_of_le (h1 t ((hm1 t).mpr ht)) (Nat.min_le_right _ _),
      fun t ht ↦ lt_of_lt_of_le (h2 t ((hm2 t).mpr ht)) (Nat.min_le_right _ _),
      fun a ha b hb ↦ hi1 a ((hm1 a).mpr ha) b ((hm1 b).mpr hb),
      fun a ha b hb ↦ hi2 a ((hm2 a).mpr ha) b ((hm2 b).mpr hb),
      fun p hpm h1p h2p ↦ hp p hpm (h1p.imp (hm1 _).mpr (hm2 _).mpr)
        (h2p.imp (hm1 _).mpr (hm2 _).mpr)⟩

/-- **Claim 21 (`\label{claim:correctness-pcs}`, `paper.tex:909–912, 1459–1468`)**:
`pcsToMixedColoring x` admits a proper `4D`-coloring if and only if `x` is a yes-instance of
`PrecedenceConstrainedScheduling`. -/
theorem claim_correctness_pcs (x : PCSInstance) :
    x ∈ PrecedenceConstrainedScheduling ↔ pcsToMixedColoring x ∈ MixedColoring := by
  classical
  set t1 := dedupList x.tasks1
  set t2 := dedupList x.tasks2
  have hm1 : ∀ t, t ∈ t1 ↔ t ∈ x.tasks1 := mem_dedupList x.tasks1
  have hm2 : ∀ t, t ∈ t2 ↔ t ∈ x.tasks2 := mem_dedupList x.tasks2
  by_cases hov : (t1.any fun t ↦ decide (t ∈ t2)) = true
  · have hout : pcsToMixedColoring x = ⟨⟨[0], [], []⟩, 0⟩ := by
      unfold pcsToMixedColoring; dsimp only
      change (if (t1.any fun t ↦ decide (t ∈ t2)) = true then _ else _) = _
      simp only [hov, ↓reduceIte]
    rw [hout, mem_PCS_iff, mem_MixedColoring_iff]
    obtain ⟨t₀, ht₀1, ht₀2⟩ := List.any_eq_true.mp hov
    have ht₀2' : t₀ ∈ t2 := decide_eq_true_eq.mp ht₀2
    constructor
    · rintro ⟨hdisj, _⟩
      exact (hdisj t₀ ⟨(hm1 t₀).mp ht₀1, (hm2 t₀).mp ht₀2'⟩).elim
    · rintro ⟨c⟩; exact Fin.elim0 (c.color ⟨0, by simp⟩)
  · have hov_f : (t1.any fun t ↦ decide (t ∈ t2)) = false := Bool.eq_false_iff.mpr hov
    have hdisj_t : ∀ t, ¬ (t ∈ t1 ∧ t ∈ t2) := fun t ⟨h1, h2⟩ ↦
      hov (List.any_eq_true.mpr ⟨t, h1, decide_eq_true h2⟩)
    have hdisj : ∀ t, ¬ (t ∈ x.tasks1 ∧ t ∈ x.tasks2) := fun t ⟨h1, h2⟩ ↦
      hdisj_t t ⟨(hm1 t).mpr h1, (hm2 t).mpr h2⟩
    set D := pcsCapBinaryToUnary (t1.length + t2.length) x.deadline
    have hD_eq : D = min (t1.length + t2.length) x.deadline := pcsCapBinaryToUnary_eq _ _
    set allT := t1 ++ t2
    set pVerts := (List.range (4 * D)).map pcsPathVert
    set tVerts := allT.flatMap fun t ↦ [pcsStartVert t, pcsEndVert t]
    set pathArcs := (List.range (4 * D)).flatMap fun i ↦
      ((List.range (4 * D)).filter fun j ↦ decide (i < j)).map fun j ↦
        (pcsPathVert i, pcsPathVert j)
    set taskArcs := allT.map fun t ↦ (pcsStartVert t, pcsEndVert t)
    set precArcs := (x.prec.filter fun p ↦ decide (p.1 ∈ allT) && decide (p.2 ∈ allT)).map
      fun p ↦ (pcsEndVert p.1, pcsStartVert p.2)
    set e1Start := t1.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 0)).map fun i ↦
        (pcsStartVert t, pcsPathVert i)
    set e1End := t1.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 2)).map fun i ↦
        (pcsEndVert t, pcsPathVert i)
    set e2Start := t2.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 1)).map fun i ↦
        (pcsStartVert t, pcsPathVert i)
    set e2End := t2.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 3)).map fun i ↦
        (pcsEndVert t, pcsPathVert i)
    set cliqueEdges := tVerts.flatMap fun u ↦ tVerts.map fun v ↦ (u, v)
    set G : MixedGraphInstance :=
      ⟨pVerts ++ tVerts, e1Start ++ e1End ++ e2Start ++ e2End ++ cliqueEdges,
        pathArcs ++ taskArcs ++ precArcs⟩
    have hout : pcsToMixedColoring x = ⟨G, 4 * D⟩ := by
      unfold pcsToMixedColoring; dsimp only
      change (if (t1.any fun t ↦ decide (t ∈ t2)) = true then _ else _) = _
      simp only [hov_f, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hout, pcs_schedule_compress x hdisj, ← hD_eq, mem_MixedColoring_iff]
    have hmem_p : ∀ i, pcsPathVert i ∈ G.vertices ↔ i < 4 * D := fun i ↦ by
      simp only [G, pVerts, tVerts, List.mem_append, List.mem_map, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨j, hj, heq⟩ | ⟨t, _, h | h⟩)
        · exact pcsPathVert_injective heq ▸ hj
        · exact (pcsPathVert_ne_start i t h).elim
        · exact (pcsPathVert_ne_end i t h).elim
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    have hmem_s : ∀ t, pcsStartVert t ∈ G.vertices ↔ t ∈ allT := fun t ↦ by
      simp only [G, pVerts, tVerts, List.mem_append, List.mem_map, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨i, _, heq⟩ | ⟨t', ht', h | h⟩)
        · exact (pcsPathVert_ne_start i t heq).elim
        · exact pcsStartVert_injective h.symm ▸ ht'
        · exact (pcsStartVert_ne_end t t' h).elim
      · intro ht; exact Or.inr ⟨t, ht, Or.inl rfl⟩
    have hmem_e : ∀ t, pcsEndVert t ∈ G.vertices ↔ t ∈ allT := fun t ↦ by
      simp only [G, pVerts, tVerts, List.mem_append, List.mem_map, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨i, _, heq⟩ | ⟨t', ht', h | h⟩)
        · exact (pcsPathVert_ne_end i t heq).elim
        · exact (pcsStartVert_ne_end t' t h.symm).elim
        · exact pcsEndVert_injective h.symm ▸ ht'
      · intro ht; exact Or.inr ⟨t, ht, Or.inr rfl⟩
    have harc_mem : ∀ a b, (a, b) ∈ G.arcs ↔
        (∃ i < 4 * D, ∃ j < 4 * D, i < j ∧ a = pcsPathVert i ∧ b = pcsPathVert j) ∨
        (∃ t ∈ allT, a = pcsStartVert t ∧ b = pcsEndVert t) ∨
        (∃ p ∈ x.prec, p.1 ∈ allT ∧ p.2 ∈ allT ∧ a = pcsEndVert p.1 ∧ b = pcsStartVert p.2) := by
      intro a b
      simp only [G, pathArcs, taskArcs, precArcs, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Prod.mk.injEq]
      constructor
      · rintro ((⟨i, hi, j, ⟨hj, hlt⟩, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨p, ⟨hp, h1, h2⟩, rfl, rfl⟩)
        · exact Or.inl ⟨i, hi, j, hj, hlt, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨t, ht, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨p, hp, h1, h2, rfl, rfl⟩)
      · rintro (⟨i, hi, j, hj, hlt, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨p, hp, h1, h2, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨i, hi, j, ⟨hj, hlt⟩, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨t, ht, rfl, rfl⟩)
        · exact Or.inr ⟨p, ⟨hp, h1, h2⟩, rfl, rfl⟩
    have hno_cross_arc : ∀ a b, (a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (a % 3 ≠ 0 ∧ b % 3 = 0) →
        (a, b) ∉ G.arcs := by
      intro a b h hmem
      rcases (harc_mem a b).mp hmem with ⟨i, _, j, _, _, rfl, rfl⟩ | ⟨t, _, rfl, rfl⟩ |
          ⟨p, _, _, _, rfl, rfl⟩ <;>
        (simp only [pcsPathVert, pcsStartVert, pcsEndVert] at h; omega)
    constructor
    · rintro ⟨σ, h1, h2, hi1, hi2, hprec⟩
      by_cases hD0 : D = 0
      · have ht1_nil : t1 = [] := by
          cases h : t1 with
          | nil => rfl
          | cons a _ => have := h1 a (by change a ∈ t1; rw [h]; exact List.mem_cons_self ..); omega
        have ht2_nil : t2 = [] := by
          cases h : t2 with
          | nil => rfl
          | cons a _ => have := h2 a (by change a ∈ t2; rw [h]; exact List.mem_cons_self ..); omega
        have hV_nil : G.vertices = [] := by
          simp [G, pVerts, tVerts, allT, hD0, ht1_nil, ht2_nil]
        have hno_v : ∀ v : {w // w ∈ G.vertices}, False := fun ⟨_, hw⟩ ↦ by
          rw [hV_nil] at hw; exact List.not_mem_nil hw
        exact ⟨⟨fun v ↦ (hno_v v).elim, fun {u _} _ ↦ (hno_v u).elim,
          fun {u _} _ ↦ (hno_v u).elim⟩⟩
      · have h4D_pos : 0 < 4 * D := by omega
        let f : {v // v ∈ G.vertices} → Fin (4 * D) := fun v ↦
          if v.1 % 3 = 0 then
            if h : v.1 / 3 < 4 * D then ⟨v.1 / 3, h⟩ else ⟨0, h4D_pos⟩
          else if v.1 % 3 = 1 then
            let t := v.1 / 3
            if ht1 : t ∈ t1 then
              let c := 4 * σ t
              if hc : c < 4 * D then ⟨c, hc⟩ else ⟨0, h4D_pos⟩
            else
              let c := 4 * σ t + 1
              if hc : c < 4 * D then ⟨c, hc⟩ else ⟨0, h4D_pos⟩
          else
            let t := v.1 / 3
            if ht1 : t ∈ t1 then
              let c := 4 * σ t + 2
              if hc : c < 4 * D then ⟨c, hc⟩ else ⟨0, h4D_pos⟩
            else
              let c := 4 * σ t + 3
              if hc : c < 4 * D then ⟨c, hc⟩ else ⟨0, h4D_pos⟩
        have hf_p : ∀ i (hi : i < 4 * D) (hm : pcsPathVert i ∈ G.vertices),
            (f ⟨pcsPathVert i, hm⟩).1 = i := by
          intro i hi hm
          have h0 : pcsPathVert i % 3 = 0 := by unfold pcsPathVert; omega
          have hd : pcsPathVert i / 3 = i := by unfold pcsPathVert; omega
          simp [f, h0, hd, hi]
        have hf_s1 : ∀ t (ht : t ∈ t1) (hm : pcsStartVert t ∈ G.vertices),
            (f ⟨pcsStartVert t, hm⟩).1 = 4 * σ t := by
          intro t ht hm
          have h1m : pcsStartVert t % 3 = 1 := by unfold pcsStartVert; omega
          have hd : pcsStartVert t / 3 = t := by unfold pcsStartVert; omega
          have hlt : σ t < D := h1 t ht
          simp [f, h1m, hd, ht, hlt]
        have hf_s2 : ∀ t (ht : t ∈ t2) (hm : pcsStartVert t ∈ G.vertices),
            (f ⟨pcsStartVert t, hm⟩).1 = 4 * σ t + 1 := by
          intro t ht hm
          have h1m : pcsStartVert t % 3 = 1 := by unfold pcsStartVert; omega
          have hd : pcsStartVert t / 3 = t := by unfold pcsStartVert; omega
          have hnt1 : t ∉ t1 := fun h ↦ hdisj_t t ⟨h, ht⟩
          have hlt : 4 * σ t + 1 < 4 * D := by have := h2 t ht; omega
          simp [f, h1m, hd, hnt1, hlt]
        have hf_e1 : ∀ t (ht : t ∈ t1) (hm : pcsEndVert t ∈ G.vertices),
            (f ⟨pcsEndVert t, hm⟩).1 = 4 * σ t + 2 := by
          intro t ht hm
          have h0 : pcsEndVert t % 3 ≠ 0 := by unfold pcsEndVert; omega
          have h1m : pcsEndVert t % 3 ≠ 1 := by unfold pcsEndVert; omega
          have hd : pcsEndVert t / 3 = t := by unfold pcsEndVert; omega
          have hlt : 4 * σ t + 2 < 4 * D := by have := h1 t ht; omega
          simp [f, h0, h1m, hd, ht, hlt]
        have hf_e2 : ∀ t (ht : t ∈ t2) (hm : pcsEndVert t ∈ G.vertices),
            (f ⟨pcsEndVert t, hm⟩).1 = 4 * σ t + 3 := by
          intro t ht hm
          have h0 : pcsEndVert t % 3 ≠ 0 := by unfold pcsEndVert; omega
          have h1m : pcsEndVert t % 3 ≠ 1 := by unfold pcsEndVert; omega
          have hd : pcsEndVert t / 3 = t := by unfold pcsEndVert; omega
          have hnt1 : t ∉ t1 := fun h ↦ hdisj_t t ⟨h, ht⟩
          have hlt : 4 * σ t + 3 < 4 * D := by have := h2 t ht; omega
          simp [f, h0, h1m, hd, hnt1, hlt]
        have htask_val : ∀ u : {v // v ∈ G.vertices}, u.1 ∈ tVerts →
            (∃ t ∈ t1, u.1 = pcsStartVert t ∧ (f u).1 = 4 * σ t) ∨
            (∃ t ∈ t1, u.1 = pcsEndVert t ∧ (f u).1 = 4 * σ t + 2) ∨
            (∃ t ∈ t2, u.1 = pcsStartVert t ∧ (f u).1 = 4 * σ t + 1) ∨
            (∃ t ∈ t2, u.1 = pcsEndVert t ∧ (f u).1 = 4 * σ t + 3) := by
          intro u hu
          obtain ⟨t, ht, hcase⟩ := List.mem_flatMap.mp hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcase
          rcases List.mem_append.mp ht with ht1 | ht2 <;> rcases hcase with h | h
          · left; refine ⟨t, ht1, h, ?_⟩
            have hu' : u = ⟨pcsStartVert t, h ▸ u.2⟩ := Subtype.ext h
            rw [hu', hf_s1 t ht1]
          · right; left; refine ⟨t, ht1, h, ?_⟩
            have hu' : u = ⟨pcsEndVert t, h ▸ u.2⟩ := Subtype.ext h
            rw [hu', hf_e1 t ht1]
          · right; right; left; refine ⟨t, ht2, h, ?_⟩
            have hu' : u = ⟨pcsStartVert t, h ▸ u.2⟩ := Subtype.ext h
            rw [hu', hf_s2 t ht2]
          · right; right; right; refine ⟨t, ht2, h, ?_⟩
            have hu' : u = ⟨pcsEndVert t, h ▸ u.2⟩ := Subtype.ext h
            rw [hu', hf_e2 t ht2]
        refine ⟨⟨f, fun {u v} hE ↦ ?_, fun {u v} hA ↦ ?_⟩⟩
        · rw [MixedGraphInstance.toMixedGraph_edge_iff] at hE
          have hstep : ∀ (a b : {w // w ∈ G.vertices}), a ≠ b → (a.1, b.1) ∈ G.edges →
              f a ≠ f b := by
            intro a b hab hmem hfeq
            have hval := congrArg Fin.val hfeq
            simp only [G, List.mem_append] at hmem
            rcases hmem with (((h1s | h1e) | h2s) | h2e) | hcl
            · obtain ⟨t, ht, h'⟩ := List.mem_flatMap.mp h1s
              obtain ⟨i, hi, heq⟩ := List.mem_map.mp h'
              simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
                beq_eq_false_iff_ne] at hi
              obtain ⟨ha, hb⟩ := Prod.mk.inj heq
              have ha' : a = ⟨pcsStartVert t, ha ▸ a.2⟩ := Subtype.ext ha.symm
              have hb' : b = ⟨pcsPathVert i, hb ▸ b.2⟩ := Subtype.ext hb.symm
              rw [ha', hb', hf_s1 t ht, hf_p i hi.1] at hval; omega
            · obtain ⟨t, ht, h'⟩ := List.mem_flatMap.mp h1e
              obtain ⟨i, hi, heq⟩ := List.mem_map.mp h'
              simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
                beq_eq_false_iff_ne] at hi
              obtain ⟨ha, hb⟩ := Prod.mk.inj heq
              have ha' : a = ⟨pcsEndVert t, ha ▸ a.2⟩ := Subtype.ext ha.symm
              have hb' : b = ⟨pcsPathVert i, hb ▸ b.2⟩ := Subtype.ext hb.symm
              rw [ha', hb', hf_e1 t ht, hf_p i hi.1] at hval; omega
            · obtain ⟨t, ht, h'⟩ := List.mem_flatMap.mp h2s
              obtain ⟨i, hi, heq⟩ := List.mem_map.mp h'
              simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
                beq_eq_false_iff_ne] at hi
              obtain ⟨ha, hb⟩ := Prod.mk.inj heq
              have ha' : a = ⟨pcsStartVert t, ha ▸ a.2⟩ := Subtype.ext ha.symm
              have hb' : b = ⟨pcsPathVert i, hb ▸ b.2⟩ := Subtype.ext hb.symm
              rw [ha', hb', hf_s2 t ht, hf_p i hi.1] at hval; omega
            · obtain ⟨t, ht, h'⟩ := List.mem_flatMap.mp h2e
              obtain ⟨i, hi, heq⟩ := List.mem_map.mp h'
              simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
                beq_eq_false_iff_ne] at hi
              obtain ⟨ha, hb⟩ := Prod.mk.inj heq
              have ha' : a = ⟨pcsEndVert t, ha ▸ a.2⟩ := Subtype.ext ha.symm
              have hb' : b = ⟨pcsPathVert i, hb ▸ b.2⟩ := Subtype.ext hb.symm
              rw [ha', hb', hf_e2 t ht, hf_p i hi.1] at hval; omega
            · obtain ⟨u₀, hu₀, h'⟩ := List.mem_flatMap.mp hcl
              obtain ⟨v₀, hv₀, heq⟩ := List.mem_map.mp h'
              obtain ⟨ha, hb⟩ := Prod.mk.inj heq
              have haT : a.1 ∈ tVerts := ha ▸ hu₀
              have hbT : b.1 ∈ tVerts := hb ▸ hv₀
              rcases htask_val a haT with ⟨t₁, ht₁, ha1, hfa⟩ | ⟨t₁, ht₁, ha1, hfa⟩ |
                  ⟨t₁, ht₁, ha1, hfa⟩ | ⟨t₁, ht₁, ha1, hfa⟩ <;>
                rcases htask_val b hbT with ⟨t₂, ht₂, hb1, hfb⟩ | ⟨t₂, ht₂, hb1, hfb⟩ |
                  ⟨t₂, ht₂, hb1, hfb⟩ | ⟨t₂, ht₂, hb1, hfb⟩ <;>
                rw [hfa, hfb] at hval
              all_goals try omega
              · exact hi1 t₁ ht₁ t₂ ht₂ (fun h ↦ hab (Subtype.ext (by rw [ha1, hb1, h]))) (by omega)
              · exact hi1 t₁ ht₁ t₂ ht₂ (fun h ↦ hab (Subtype.ext (by rw [ha1, hb1, h]))) (by omega)
              · exact hi2 t₁ ht₁ t₂ ht₂ (fun h ↦ hab (Subtype.ext (by rw [ha1, hb1, h]))) (by omega)
              · exact hi2 t₁ ht₁ t₂ ht₂ (fun h ↦ hab (Subtype.ext (by rw [ha1, hb1, h]))) (by omega)
          rcases hE.2.1 with h | h
          · exact hstep u v hE.1 h
          · exact (hstep v u hE.1.symm h).symm
        · rw [MixedGraphInstance.toMixedGraph_arc_iff] at hA
          rw [Fin.lt_def]
          rcases (harc_mem u.1 v.1).mp hA.2 with ⟨i, hi, j, hj, hlt, hu, hv⟩ |
              ⟨t, ht, hu, hv⟩ | ⟨p, hp, h1p, h2p, hu, hv⟩
          · have hu' : u = ⟨pcsPathVert i, hu ▸ u.2⟩ := Subtype.ext hu
            have hv' : v = ⟨pcsPathVert j, hv ▸ v.2⟩ := Subtype.ext hv
            rw [hu', hv', hf_p i hi, hf_p j hj]; exact hlt
          · have hu' : u = ⟨pcsStartVert t, hu ▸ u.2⟩ := Subtype.ext hu
            have hv' : v = ⟨pcsEndVert t, hv ▸ v.2⟩ := Subtype.ext hv
            rcases List.mem_append.mp ht with ht1 | ht2
            · rw [hu', hv', hf_s1 t ht1, hf_e1 t ht1]; omega
            · rw [hu', hv', hf_s2 t ht2, hf_e2 t ht2]; omega
          · have hlt := hprec p hp (List.mem_append.mp h1p) (List.mem_append.mp h2p)
            have hu' : u = ⟨pcsEndVert p.1, hu ▸ u.2⟩ := Subtype.ext hu
            have hv' : v = ⟨pcsStartVert p.2, hv ▸ v.2⟩ := Subtype.ext hv
            rcases List.mem_append.mp h1p with h1a | h1b <;>
              rcases List.mem_append.mp h2p with h2a | h2b
            · rw [hu', hv', hf_e1 p.1 h1a, hf_s1 p.2 h2a]; omega
            · rw [hu', hv', hf_e1 p.1 h1a, hf_s2 p.2 h2b]; omega
            · rw [hu', hv', hf_e2 p.1 h1b, hf_s1 p.2 h2a]; omega
            · rw [hu', hv', hf_e2 p.1 h1b, hf_s2 p.2 h2b]; omega
    · rintro ⟨c⟩
      -- Every vertex `pcsPathVert i` (`i < 4 * D`) receives color `i`:
      have hpath_col : ∀ (i : ℕ) (hi : i < 4 * D),
          (c.color ⟨pcsPathVert i, (hmem_p i).mpr hi⟩).1 = i := by
        intro i hi
        have hstep : ∀ a b, (hab : a < b) → (hb : b < 4 * D) →
            (c.color ⟨pcsPathVert a, (hmem_p a).mpr (by omega)⟩).1 <
            (c.color ⟨pcsPathVert b, (hmem_p b).mpr hb⟩).1 := fun a b hab hb ↦ by
          have harc : G.toMixedGraph.Arc ⟨pcsPathVert a, (hmem_p a).mpr (by omega)⟩
              ⟨pcsPathVert b, (hmem_p b).mpr hb⟩ :=
            (MixedGraphInstance.toMixedGraph_arc_iff _ _ _).mpr
              ⟨fun h ↦ Nat.ne_of_lt hab (pcsPathVert_injective (congrArg Subtype.val h)),
                (harc_mem _ _).mpr (Or.inl ⟨a, by omega, b, hb, hab, rfl, rfl⟩)⟩
          exact c.valid_arc harc
        have hge : ∀ k, (hk : k < 4 * D) → k ≤ (c.color ⟨pcsPathVert k, (hmem_p k).mpr hk⟩).1 := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih => have := ih (by omega); have := hstep k (k + 1) (by omega) hk; omega
        have hle_diff : ∀ d, ∀ a, (had : a + d < 4 * D) →
            (c.color ⟨pcsPathVert a, (hmem_p a).mpr (by omega)⟩).1 + d ≤
            (c.color ⟨pcsPathVert (a + d), (hmem_p (a + d)).mpr had⟩).1 := by
          intro d
          induction d with
          | zero => intro a _; simp
          | succ d ih =>
            intro a had
            have h1 := ih a (by omega)
            have h2 := hstep (a + d) (a + d + 1) (by omega) (by omega)
            have heq : a + (d + 1) = a + d + 1 := by omega
            simp only [heq]; omega
        have h1 := hge i hi
        have h2 := hle_diff (4 * D - 1 - i) i (by omega)
        have h3 := (c.color ⟨pcsPathVert (i + (4 * D - 1 - i)), (hmem_p _).mpr (by omega)⟩).2
        dsimp only at h3
        omega
      -- Modulo-4 congruence of task vertex colors:
      have hmod_s1 : ∀ t (ht : t ∈ t1),
          (c.color ⟨pcsStartVert t, (hmem_s t).mpr (List.mem_append_left _ ht)⟩).1 % 4 = 0 := by
        intro t ht
        set val := (c.color ⟨pcsStartVert t, (hmem_s t).mpr (List.mem_append_left _ ht)⟩).1
        have hlt : val < 4 * D := (c.color _).2
        by_contra hne
        have hE : G.toMixedGraph.Edge ⟨pcsStartVert t, (hmem_s t).mpr (List.mem_append_left _ ht)⟩
            ⟨pcsPathVert val, (hmem_p val).mpr hlt⟩ := by
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          refine ⟨fun h ↦ pcsPathVert_ne_start val t (congrArg Subtype.val h).symm, Or.inl ?_,
            hno_cross_arc _ _ (Or.inr ⟨by dsimp only [pcsStartVert]; omega,
              by dsimp only [pcsPathVert]; omega⟩),
            hno_cross_arc _ _ (Or.inl ⟨by dsimp only [pcsPathVert]; omega,
              by dsimp only [pcsStartVert]; omega⟩)⟩
          simp only [G, e1Start, List.mem_append]
          left; left; left; left
          refine List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨val, ?_, rfl⟩⟩
          simp [List.mem_filter, List.mem_range, hlt, hne]
        exact c.valid_edge hE (Fin.ext (hpath_col val hlt).symm)
      have hmod_e1 : ∀ t (ht : t ∈ t1),
          (c.color ⟨pcsEndVert t, (hmem_e t).mpr (List.mem_append_left _ ht)⟩).1 % 4 = 2 := by
        intro t ht
        set val := (c.color ⟨pcsEndVert t, (hmem_e t).mpr (List.mem_append_left _ ht)⟩).1
        have hlt : val < 4 * D := (c.color _).2
        by_contra hne
        have hE : G.toMixedGraph.Edge ⟨pcsEndVert t, (hmem_e t).mpr (List.mem_append_left _ ht)⟩
            ⟨pcsPathVert val, (hmem_p val).mpr hlt⟩ := by
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          refine ⟨fun h ↦ pcsPathVert_ne_end val t (congrArg Subtype.val h).symm, Or.inl ?_,
            hno_cross_arc _ _ (Or.inr ⟨by dsimp only [pcsEndVert]; omega,
              by dsimp only [pcsPathVert]; omega⟩),
            hno_cross_arc _ _ (Or.inl ⟨by dsimp only [pcsPathVert]; omega,
              by dsimp only [pcsEndVert]; omega⟩)⟩
          simp only [G, e1End, List.mem_append]
          left; left; left; right
          refine List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨val, ?_, rfl⟩⟩
          simp [List.mem_filter, List.mem_range, hlt, hne]
        exact c.valid_edge hE (Fin.ext (hpath_col val hlt).symm)
      have hmod_s2 : ∀ t (ht : t ∈ t2),
          (c.color ⟨pcsStartVert t, (hmem_s t).mpr (List.mem_append_right _ ht)⟩).1 % 4 = 1 := by
        intro t ht
        set val := (c.color ⟨pcsStartVert t, (hmem_s t).mpr (List.mem_append_right _ ht)⟩).1
        have hlt : val < 4 * D := (c.color _).2
        by_contra hne
        have hE : G.toMixedGraph.Edge ⟨pcsStartVert t, (hmem_s t).mpr (List.mem_append_right _ ht)⟩
            ⟨pcsPathVert val, (hmem_p val).mpr hlt⟩ := by
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          refine ⟨fun h ↦ pcsPathVert_ne_start val t (congrArg Subtype.val h).symm, Or.inl ?_,
            hno_cross_arc _ _ (Or.inr ⟨by dsimp only [pcsStartVert]; omega,
              by dsimp only [pcsPathVert]; omega⟩),
            hno_cross_arc _ _ (Or.inl ⟨by dsimp only [pcsPathVert]; omega,
              by dsimp only [pcsStartVert]; omega⟩)⟩
          simp only [G, e2Start, List.mem_append]
          left; left; right
          refine List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨val, ?_, rfl⟩⟩
          simp [List.mem_filter, List.mem_range, hlt, hne]
        exact c.valid_edge hE (Fin.ext (hpath_col val hlt).symm)
      have hmod_e2 : ∀ t (ht : t ∈ t2),
          (c.color ⟨pcsEndVert t, (hmem_e t).mpr (List.mem_append_right _ ht)⟩).1 % 4 = 3 := by
        intro t ht
        set val := (c.color ⟨pcsEndVert t, (hmem_e t).mpr (List.mem_append_right _ ht)⟩).1
        have hlt : val < 4 * D := (c.color _).2
        by_contra hne
        have hE : G.toMixedGraph.Edge ⟨pcsEndVert t, (hmem_e t).mpr (List.mem_append_right _ ht)⟩
            ⟨pcsPathVert val, (hmem_p val).mpr hlt⟩ := by
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          refine ⟨fun h ↦ pcsPathVert_ne_end val t (congrArg Subtype.val h).symm, Or.inl ?_,
            hno_cross_arc _ _ (Or.inr ⟨by dsimp only [pcsEndVert]; omega,
              by dsimp only [pcsPathVert]; omega⟩),
            hno_cross_arc _ _ (Or.inl ⟨by dsimp only [pcsPathVert]; omega,
              by dsimp only [pcsEndVert]; omega⟩)⟩
          simp only [G, e2End, List.mem_append]
          left; right
          refine List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨val, ?_, rfl⟩⟩
          simp [List.mem_filter, List.mem_range, hlt, hne]
        exact c.valid_edge hE (Fin.ext (hpath_col val hlt).symm)
      -- Distinct start vertices receive distinct colors (they are adjacent by an edge in `G`):
      have hstart_ne : ∀ a b, (ha : a ∈ allT) → (hb : b ∈ allT) → a ≠ b →
          (c.color ⟨pcsStartVert a, (hmem_s a).mpr ha⟩).1 ≠
          (c.color ⟨pcsStartVert b, (hmem_s b).mpr hb⟩).1 := by
        intro a b ha hb hab
        have hno_arc : ∀ x y, (pcsStartVert x, pcsStartVert y) ∉ G.arcs := by
          intro x y hmem
          rcases (harc_mem _ _).mp hmem with ⟨_, _, _, _, _, h1, _⟩ | ⟨_, _, _, h2⟩ |
              ⟨_, _, _, _, h1, _⟩
          · exact pcsPathVert_ne_start _ _ h1.symm
          · exact pcsStartVert_ne_end _ _ h2
          · exact pcsStartVert_ne_end _ _ h1
        have hE : G.toMixedGraph.Edge ⟨pcsStartVert a, (hmem_s a).mpr ha⟩
            ⟨pcsStartVert b, (hmem_s b).mpr hb⟩ := by
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          refine ⟨fun h ↦ hab (pcsStartVert_injective (congrArg Subtype.val h)), Or.inl ?_,
            hno_arc a b, hno_arc b a⟩
          simp only [G, cliqueEdges, List.mem_append]
          right
          exact List.mem_flatMap.mpr ⟨pcsStartVert a,
            List.mem_flatMap.mpr ⟨a, ha, by simp⟩,
            List.mem_map.mpr ⟨pcsStartVert b, List.mem_flatMap.mpr ⟨b, hb, by simp⟩, rfl⟩⟩
        exact Fin.val_ne_of_ne (c.valid_edge hE)
      let σ : ℕ → ℕ := fun t ↦
        if ht : t ∈ allT then (c.color ⟨pcsStartVert t, (hmem_s t).mpr ht⟩).1 / 4 else 0
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        have hall : t ∈ allT := List.mem_append_left _ ht
        simp only [σ, hall, ↓reduceDIte]
        have hlt := (c.color ⟨pcsStartVert t, (hmem_s t).mpr hall⟩).2
        dsimp only at hlt
        omega
      · intro t ht
        have hall : t ∈ allT := List.mem_append_right _ ht
        simp only [σ, hall, ↓reduceDIte]
        have hlt := (c.color ⟨pcsStartVert t, (hmem_s t).mpr hall⟩).2
        dsimp only at hlt
        omega
      · intro a ha b hb hab
        have ha' : a ∈ allT := List.mem_append_left _ ha
        have hb' : b ∈ allT := List.mem_append_left _ hb
        simp only [σ, ha', hb', ↓reduceDIte]
        have hma := hmod_s1 a ha
        have hmb := hmod_s1 b hb
        have hne := hstart_ne a b ha' hb' hab
        omega
      · intro a ha b hb hab
        have ha' : a ∈ allT := List.mem_append_right _ ha
        have hb' : b ∈ allT := List.mem_append_right _ hb
        simp only [σ, ha', hb', ↓reduceDIte]
        have hma := hmod_s2 a ha
        have hmb := hmod_s2 b hb
        have hne := hstart_ne a b ha' hb' hab
        omega
      · intro p hp h1p h2p
        have ha' : p.1 ∈ allT := List.mem_append.mpr h1p
        have hb' : p.2 ∈ allT := List.mem_append.mpr h2p
        simp only [σ, ha', hb', ↓reduceDIte]
        have hlt1 : (c.color ⟨pcsStartVert p.1, (hmem_s p.1).mpr ha'⟩).1 <
            (c.color ⟨pcsEndVert p.1, (hmem_e p.1).mpr ha'⟩).1 :=
          c.valid_arc ((MixedGraphInstance.toMixedGraph_arc_iff _ _ _).mpr
            ⟨fun h ↦ pcsStartVert_ne_end _ _ (congrArg Subtype.val h),
              (harc_mem _ _).mpr (Or.inr (Or.inl ⟨p.1, ha', rfl, rfl⟩))⟩)
        have hlt2 : (c.color ⟨pcsEndVert p.1, (hmem_e p.1).mpr ha'⟩).1 <
            (c.color ⟨pcsStartVert p.2, (hmem_s p.2).mpr hb'⟩).1 :=
          c.valid_arc ((MixedGraphInstance.toMixedGraph_arc_iff _ _ _).mpr
            ⟨fun h ↦ pcsStartVert_ne_end _ _ (congrArg Subtype.val h).symm,
              (harc_mem _ _).mpr (Or.inr (Or.inr ⟨p, hp, ha', hb', rfl, rfl⟩))⟩)
        rcases h1p with h1a | h1b <;> rcases h2p with h2a | h2b
        · have := hmod_s1 p.1 h1a; have := hmod_e1 p.1 h1a; have := hmod_s1 p.2 h2a; omega
        · have := hmod_s1 p.1 h1a; have := hmod_e1 p.1 h1a; have := hmod_s2 p.2 h2b; omega
        · have := hmod_s2 p.1 h1b; have := hmod_e2 p.1 h1b; have := hmod_s1 p.2 h2a; omega
        · have := hmod_s2 p.1 h1b; have := hmod_e2 p.1 h1b; have := hmod_s2 p.2 h2b; omega

/-- **Claim 22 (`\label{claim:nd-tc-pcs}`, `paper.tex:914–917, 1470–1476`)**:
for every `PCSInstance x`, both `nd(G) ≤ 8` and `nd(G⁺) ≤ 8`; moreover, on every disjoint
instance with `D ≥ 2`, `T₁ ≠ ∅`, and `T₂ ≠ ∅`, the transitive closure has exact neighborhood
diversity `nd(G⁺) = 8`. -/
theorem claim_nd_tc_pcs (x : PCSInstance) :
    ndInstParam (pcsToMixedColoring x) ≤ 8 ∧
    ndTcInstParam (pcsToMixedColoring x) ≤ 8 ∧
    ((∀ t, ¬ (t ∈ x.tasks1 ∧ t ∈ x.tasks2)) → 2 ≤ x.deadline →
      x.tasks1 ≠ [] → x.tasks2 ≠ [] →
      ndTcInstParam (pcsToMixedColoring x) = 8) := by
  classical
  set t1 := dedupList x.tasks1
  set t2 := dedupList x.tasks2
  have hm1 : ∀ t, t ∈ t1 ↔ t ∈ x.tasks1 := mem_dedupList x.tasks1
  have hm2 : ∀ t, t ∈ t2 ↔ t ∈ x.tasks2 := mem_dedupList x.tasks2
  by_cases hov : (t1.any fun t ↦ decide (t ∈ t2)) = true
  · have hout : pcsToMixedColoring x = ⟨⟨[0], [], []⟩, 0⟩ := by
      unfold pcsToMixedColoring; dsimp only
      change (if (t1.any fun t ↦ decide (t ∈ t2)) = true then _ else _) = _
      simp only [hov, ↓reduceIte]
    have hnd1 : ndInstParam ⟨⟨[0], [], []⟩, 0⟩ ≤ 8 := by
      rw [ndInstParam_eq, MixedGraph.neighborhoodDiversity_eq_underlying]
      refine le_trans ?_ (by decide : 1 ≤ 8)
      refine (SimpleGraph.hasNeighborhoodDiversity_iff.mpr
        ⟨fun (_ : Fin 1) ↦ Set.univ, ?_⟩).neighborhoodDiversity_le
      rw [SimpleGraph.isTwinPartition_iff]
      refine ⟨fun i j h ↦ (h (Subsingleton.elim i j)).elim, Set.iUnion_const Set.univ, fun _ ↦
        SimpleGraph.isTwinClass_iff.mpr fun a b _ _ hab ↦ by
          have h1 := List.mem_singleton.mp a.2
          have h2 := List.mem_singleton.mp b.2
          exact (hab (Subtype.ext (h1.trans h2.symm))).elim⟩
    have hnd1_tc : ndTcInstParam ⟨⟨[0], [], []⟩, 0⟩ ≤ 8 := by
      rw [ndTcInstParam_eq, MixedGraph.neighborhoodDiversity_eq_underlying]
      refine le_trans ?_ (by decide : 1 ≤ 8)
      refine (SimpleGraph.hasNeighborhoodDiversity_iff.mpr
        ⟨fun (_ : Fin 1) ↦ Set.univ, ?_⟩).neighborhoodDiversity_le
      rw [SimpleGraph.isTwinPartition_iff]
      refine ⟨fun i j h ↦ (h (Subsingleton.elim i j)).elim, Set.iUnion_const Set.univ, fun _ ↦
        SimpleGraph.isTwinClass_iff.mpr fun a b _ _ hab ↦ by
          have h1 := List.mem_singleton.mp a.2
          have h2 := List.mem_singleton.mp b.2
          exact (hab (Subtype.ext (h1.trans h2.symm))).elim⟩
    rw [hout]
    refine ⟨hnd1, hnd1_tc, fun hdisj _ _ _ ↦ ?_⟩
    obtain ⟨t₀, ht₀1, ht₀2⟩ := List.any_eq_true.mp hov
    exact (hdisj t₀ ⟨(hm1 t₀).mp ht₀1, (hm2 t₀).mp (decide_eq_true_eq.mp ht₀2)⟩).elim
  · have hov_f : (t1.any fun t ↦ decide (t ∈ t2)) = false := Bool.eq_false_iff.mpr hov
    have hdisj_t : ∀ t, ¬ (t ∈ t1 ∧ t ∈ t2) := fun t ⟨h1, h2⟩ ↦
      hov (List.any_eq_true.mpr ⟨t, h1, decide_eq_true h2⟩)
    set D := pcsCapBinaryToUnary (t1.length + t2.length) x.deadline
    have hD_eq : D = min (t1.length + t2.length) x.deadline := pcsCapBinaryToUnary_eq _ _
    set allT := t1 ++ t2
    set pVerts := (List.range (4 * D)).map pcsPathVert
    set tVerts := allT.flatMap fun t ↦ [pcsStartVert t, pcsEndVert t]
    set pathArcs := (List.range (4 * D)).flatMap fun i ↦
      ((List.range (4 * D)).filter fun j ↦ decide (i < j)).map fun j ↦
        (pcsPathVert i, pcsPathVert j)
    set taskArcs := allT.map fun t ↦ (pcsStartVert t, pcsEndVert t)
    set precArcs := (x.prec.filter fun p ↦ decide (p.1 ∈ allT) && decide (p.2 ∈ allT)).map
      fun p ↦ (pcsEndVert p.1, pcsStartVert p.2)
    set e1Start := t1.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 0)).map fun i ↦
        (pcsStartVert t, pcsPathVert i)
    set e1End := t1.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 2)).map fun i ↦
        (pcsEndVert t, pcsPathVert i)
    set e2Start := t2.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 1)).map fun i ↦
        (pcsStartVert t, pcsPathVert i)
    set e2End := t2.flatMap fun t ↦
      ((List.range (4 * D)).filter fun i ↦ !(i % 4 == 3)).map fun i ↦
        (pcsEndVert t, pcsPathVert i)
    set cliqueEdges := tVerts.flatMap fun u ↦ tVerts.map fun v ↦ (u, v)
    set G : MixedGraphInstance :=
      ⟨pVerts ++ tVerts, e1Start ++ e1End ++ e2Start ++ e2End ++ cliqueEdges,
        pathArcs ++ taskArcs ++ precArcs⟩
    have hout : pcsToMixedColoring x = ⟨G, 4 * D⟩ := by
      unfold pcsToMixedColoring; dsimp only
      change (if (t1.any fun t ↦ decide (t ∈ t2)) = true then _ else _) = _
      simp only [hov_f, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hout]
    -- Classify every vertex of `G` into 8 types `Fin 8`:
    -- `0..3`: path vertices `pcsPathVert i` with `i % 4 = 0, 1, 2, 3`;
    -- `4`: `pcsStartVert t` (`t ∈ t1`), `5`: `pcsStartVert t` (`t ∈ t2`),
    -- `6`: `pcsEndVert t` (`t ∈ t1`), `7`: `pcsEndVert t` (`t ∈ t2`).
    let grp : {v // v ∈ G.vertices} → Fin 8 := fun v ↦
      if v.1 % 3 = 0 then
        ⟨(v.1 / 3) % 4, by omega⟩
      else if v.1 % 3 = 1 then
        if v.1 / 3 ∈ t1 then 4 else 5
      else
        if v.1 / 3 ∈ t1 then 6 else 7
    have hv_class : ∀ v : {w // w ∈ G.vertices},
        (∃ i < 4 * D, v.1 = pcsPathVert i) ∨
        (∃ t ∈ t1, v.1 = pcsStartVert t) ∨
        (∃ t ∈ t2, v.1 = pcsStartVert t) ∨
        (∃ t ∈ t1, v.1 = pcsEndVert t) ∨
        (∃ t ∈ t2, v.1 = pcsEndVert t) := by
      intro v
      rcases List.mem_append.mp v.2 with hp | ht
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hp
        exact Or.inl ⟨i, List.mem_range.mp hi, heq.symm⟩
      · obtain ⟨t, ht', hmem⟩ := List.mem_flatMap.mp ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases List.mem_append.mp ht' with h1 | h2 <;> rcases hmem with h | h
        · exact Or.inr (Or.inl ⟨t, h1, h⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h1, h⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨t, h2, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, h2, h⟩)))
    have hno_cross_arc : ∀ a b : {w // w ∈ G.vertices},
        (a.1 % 3 = 0 ∧ b.1 % 3 ≠ 0) ∨ (a.1 % 3 ≠ 0 ∧ b.1 % 3 = 0) →
        ¬ G.toMixedGraph.Arc a b := by
      intro a b h hA
      rw [MixedGraphInstance.toMixedGraph_arc_iff] at hA
      simp only [G, pathArcs, taskArcs, precArcs, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hA
      rcases hA.2 with (⟨i, _, j, _, h1, h2⟩ | ⟨t, _, h1, h2⟩) | ⟨p, _, h1, h2⟩
      · rw [← h1, ← h2] at h; unfold pcsPathVert at h; omega
      · rw [← h1, ← h2] at h; unfold pcsStartVert pcsEndVert at h; omega
      · rw [← h1, ← h2] at h; unfold pcsStartVert pcsEndVert at h; omega
    -- No directed path in `G` crosses between `P` (`v % 3 = 0`) and task vertices (`v % 3 ≠ 0`):
    have hno_cross_tc : ∀ a b : {w // w ∈ G.vertices},
        Relation.TransGen G.toMixedGraph.Arc a b → (a.1 % 3 = 0 ↔ b.1 % 3 = 0) := by
      intro a b h
      induction h with
      | single hab =>
        constructor
        · intro ha; by_contra hb; exact hno_cross_arc _ _ (Or.inl ⟨ha, hb⟩) hab
        · intro hb; by_contra ha; exact hno_cross_arc _ _ (Or.inr ⟨ha, hb⟩) hab
      | @tail y z _ hbc ih =>
        have hstep : y.1 % 3 = 0 ↔ z.1 % 3 = 0 := by
          constructor
          · intro ha; by_contra hb; exact hno_cross_arc _ _ (Or.inl ⟨ha, hb⟩) hbc
          · intro hb; by_contra ha; exact hno_cross_arc _ _ (Or.inr ⟨ha, hb⟩) hbc
        exact ih.trans hstep
    -- Exact characterization of adjacency in `U(G)` (AND in `U(G⁺)` — they are IDENTICAL!!):
    have hadj_U : ∀ a b : {w // w ∈ G.vertices},
        G.toMixedGraph.underlyingGraph.Adj a b ↔
          a ≠ b ∧ (
            (a.1 % 3 = 0 ∧ b.1 % 3 = 0) ∨
            (a.1 % 3 ≠ 0 ∧ b.1 % 3 ≠ 0) ∨
            ((grp a).1 < 4 ∧ 4 ≤ (grp b).1 ∧ (grp a).1 ≠ (grp b).1 - 4) ∨
            (4 ≤ (grp a).1 ∧ (grp b).1 < 4 ∧ (grp b).1 ≠ (grp a).1 - 4)) := by
      have hgrp_p : ∀ (v : {w // w ∈ G.vertices}) i, v.1 = pcsPathVert i →
          (grp v).1 = i % 4 := fun v i hv ↦ by
        have hm : v.1 % 3 = 0 := by rw [hv]; unfold pcsPathVert; omega
        have hd : v.1 / 3 = i := by rw [hv]; unfold pcsPathVert; omega
        simp [grp, hm, hd]
      have hgrp_s1 : ∀ (v : {w // w ∈ G.vertices}) t, t ∈ t1 → v.1 = pcsStartVert t →
          (grp v).1 = 4 := fun v t ht hv ↦ by
        have hm : v.1 % 3 = 1 := by rw [hv]; unfold pcsStartVert; omega
        have hd : v.1 / 3 = t := by rw [hv]; unfold pcsStartVert; omega
        simp [grp, hm, hd, ht]
      have hgrp_s2 : ∀ (v : {w // w ∈ G.vertices}) t, t ∈ t2 → v.1 = pcsStartVert t →
          (grp v).1 = 5 := fun v t ht hv ↦ by
        have hm : v.1 % 3 = 1 := by rw [hv]; unfold pcsStartVert; omega
        have hd : v.1 / 3 = t := by rw [hv]; unfold pcsStartVert; omega
        have hnt : t ∉ t1 := fun h ↦ hdisj_t t ⟨h, ht⟩
        simp [grp, hm, hd, hnt]
      have hgrp_e1 : ∀ (v : {w // w ∈ G.vertices}) t, t ∈ t1 → v.1 = pcsEndVert t →
          (grp v).1 = 6 := fun v t ht hv ↦ by
        have hm0 : v.1 % 3 ≠ 0 := by rw [hv]; unfold pcsEndVert; omega
        have hm1 : v.1 % 3 ≠ 1 := by rw [hv]; unfold pcsEndVert; omega
        have hd : v.1 / 3 = t := by rw [hv]; unfold pcsEndVert; omega
        simp [grp, hm0, hm1, hd, ht]
      have hgrp_e2 : ∀ (v : {w // w ∈ G.vertices}) t, t ∈ t2 → v.1 = pcsEndVert t →
          (grp v).1 = 7 := fun v t ht hv ↦ by
        have hm0 : v.1 % 3 ≠ 0 := by rw [hv]; unfold pcsEndVert; omega
        have hm1 : v.1 % 3 ≠ 1 := by rw [hv]; unfold pcsEndVert; omega
        have hd : v.1 / 3 = t := by rw [hv]; unfold pcsEndVert; omega
        have hnt : t ∉ t1 := fun h ↦ hdisj_t t ⟨h, ht⟩
        simp [grp, hm0, hm1, hd, hnt]
      have hcross_edge : ∀ (a b : {w // w ∈ G.vertices}),
          4 ≤ (grp a).1 → (grp b).1 < 4 →
          ((a.1, b.1) ∈ G.edges ∨ (b.1, a.1) ∈ G.edges ↔ (grp b).1 ≠ (grp a).1 - 4) := by
        have hnot_path_tVerts : ∀ i, pcsPathVert i ∉ tVerts := fun i h ↦ by
          obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hc | hc
          · exact pcsPathVert_ne_start _ _ hc
          · exact pcsPathVert_ne_end _ _ hc
        have hno_rev : ∀ i (u : ℕ), (pcsPathVert i, u) ∉ G.edges := fun i u h ↦ by
          simp only [G, e1Start, e1End, e2Start, e2End, cliqueEdges, List.mem_append,
            List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at h
          rcases h with (((⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩) |
              ⟨_, _, _, _, h1, _⟩) | ⟨_, _, _, _, h1, _⟩) | ⟨_, hv1, _, _, h1, _⟩
          · exact pcsPathVert_ne_start _ _ h1.symm
          · exact pcsPathVert_ne_end _ _ h1.symm
          · exact pcsPathVert_ne_start _ _ h1.symm
          · exact pcsPathVert_ne_end _ _ h1.symm
          · exact hnot_path_tVerts i (h1 ▸ hv1)
        intro a b ha hb
        rcases hv_class b with
            ⟨i, hi, hbv⟩ | ⟨t, ht, hbv⟩ | ⟨t, ht, hbv⟩ | ⟨t, ht, hbv⟩ | ⟨t, ht, hbv⟩
        · have hgb := hgrp_p b i hbv
          rw [or_iff_left (by rw [hbv]; exact hno_rev i a.1)]
          rcases hv_class a with
              ⟨j, _, hav⟩ | ⟨t, ht, hav⟩ | ⟨t, ht, hav⟩ | ⟨t, ht, hav⟩ | ⟨t, ht, hav⟩
          · have := hgrp_p a j hav; omega
          · have hga := hgrp_s1 a t ht hav
            rw [hga, hgb]; simp only [G, e1Start, e1End, e2Start, e2End, cliqueEdges,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Bool.not_eq_true', beq_eq_false_iff_ne, Prod.mk.injEq]
            constructor
            · rintro ((((⟨_, _, i', ⟨_, hne⟩, _, h2⟩ | ⟨_, _, _, _, h1, _⟩) |
                  ⟨t', ht', _, _, h1, _⟩) | ⟨_, _, _, _, h1, _⟩) | ⟨_, _, _, hv2, _, h2⟩)
              · have hi' : i' = i := pcsPathVert_injective (h2.trans hbv); subst hi'; omega
              · exact (pcsStartVert_ne_end _ _ (hav.symm.trans h1.symm)).elim
              · exact (hdisj_t t ⟨ht, pcsStartVert_injective (hav.symm.trans h1.symm) ▸ ht'⟩).elim
              · exact (pcsStartVert_ne_end _ _ (hav.symm.trans h1.symm)).elim
              · exact (hnot_path_tVerts i (hbv ▸ h2 ▸ hv2)).elim
            · intro hne; left; left; left; left
              exact ⟨t, ht, i, ⟨hi, by omega⟩, hav.symm, hbv.symm⟩
          · have hga := hgrp_s2 a t ht hav
            rw [hga, hgb]; simp only [G, e1Start, e1End, e2Start, e2End, cliqueEdges,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Bool.not_eq_true', beq_eq_false_iff_ne, Prod.mk.injEq]
            constructor
            · rintro ((((⟨t', ht', _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩) |
                  ⟨_, _, i', ⟨_, hne⟩, _, h2⟩) | ⟨_, _, _, _, h1, _⟩) | ⟨_, _, _, hv2, _, h2⟩)
              · exact (hdisj_t t ⟨pcsStartVert_injective (hav.symm.trans h1.symm) ▸ ht', ht⟩).elim
              · exact (pcsStartVert_ne_end _ _ (hav.symm.trans h1.symm)).elim
              · have hi' : i' = i := pcsPathVert_injective (h2.trans hbv); subst hi'; omega
              · exact (pcsStartVert_ne_end _ _ (hav.symm.trans h1.symm)).elim
              · exact (hnot_path_tVerts i (hbv ▸ h2 ▸ hv2)).elim
            · intro hne; left; left; right; exact ⟨t, ht, i, ⟨hi, by omega⟩, hav.symm, hbv.symm⟩
          · have hga := hgrp_e1 a t ht hav
            rw [hga, hgb]; simp only [G, e1Start, e1End, e2Start, e2End, cliqueEdges,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Bool.not_eq_true', beq_eq_false_iff_ne, Prod.mk.injEq]
            constructor
            · rintro ((((⟨_, _, _, _, h1, _⟩ | ⟨_, _, i', ⟨_, hne⟩, _, h2⟩) |
                  ⟨_, _, _, _, h1, _⟩) | ⟨t', ht', _, _, h1, _⟩) | ⟨_, _, _, hv2, _, h2⟩)
              · exact (pcsStartVert_ne_end _ _ (h1.trans hav)).elim
              · have hi' : i' = i := pcsPathVert_injective (h2.trans hbv); subst hi'; omega
              · exact (pcsStartVert_ne_end _ _ (h1.trans hav)).elim
              · exact (hdisj_t t ⟨ht, pcsEndVert_injective (hav.symm.trans h1.symm) ▸ ht'⟩).elim
              · exact (hnot_path_tVerts i (hbv ▸ h2 ▸ hv2)).elim
            · intro hne; left; left; left; right
              exact ⟨t, ht, i, ⟨hi, by omega⟩, hav.symm, hbv.symm⟩
          · have hga := hgrp_e2 a t ht hav
            rw [hga, hgb]; simp only [G, e1Start, e1End, e2Start, e2End, cliqueEdges,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Bool.not_eq_true', beq_eq_false_iff_ne, Prod.mk.injEq]
            constructor
            · rintro ((((⟨_, _, _, _, h1, _⟩ | ⟨t', ht', _, _, h1, _⟩) |
                  ⟨_, _, _, _, h1, _⟩) | ⟨_, _, i', ⟨_, hne⟩, _, h2⟩) | ⟨_, _, _, hv2, _, h2⟩)
              · exact (pcsStartVert_ne_end _ _ (h1.trans hav)).elim
              · exact (hdisj_t t ⟨pcsEndVert_injective (hav.symm.trans h1.symm) ▸ ht', ht⟩).elim
              · exact (pcsStartVert_ne_end _ _ (h1.trans hav)).elim
              · have hi' : i' = i := pcsPathVert_injective (h2.trans hbv); subst hi'; omega
              · exact (hnot_path_tVerts i (hbv ▸ h2 ▸ hv2)).elim
            · intro hne; left; right; exact ⟨t, ht, i, ⟨hi, by omega⟩, hav.symm, hbv.symm⟩
        · have := hgrp_s1 b t ht hbv; omega
        · have := hgrp_s2 b t ht hbv; omega
        · have := hgrp_e1 b t ht hbv; omega
        · have := hgrp_e2 b t ht hbv; omega
      intro a b
      rw [MixedGraph.underlyingGraph_adj]
      have hga_iff : a.1 % 3 = 0 ↔ (grp a).1 < 4 := by
        simp only [grp]; split_ifs <;> simp <;> omega
      have hgb_iff : b.1 % 3 = 0 ↔ (grp b).1 < 4 := by
        simp only [grp]; split_ifs <;> simp <;> omega
      constructor
      · intro hadj
        have hne : a ≠ b := by
          rcases hadj with h | h | h
          · exact ((MixedGraphInstance.toMixedGraph_edge_iff _ _ _).mp h).1
          · exact ((MixedGraphInstance.toMixedGraph_arc_iff _ _ _).mp h).1
          · exact ((MixedGraphInstance.toMixedGraph_arc_iff _ _ _).mp h).1.symm
        refine ⟨hne, ?_⟩
        by_cases ha : a.1 % 3 = 0 <;> by_cases hb : b.1 % 3 = 0
        · exact Or.inl ⟨ha, hb⟩
        · right; right; left
          have hga := hga_iff.mp ha
          have hgb : 4 ≤ (grp b).1 := by have := hgb_iff.not.mp hb; omega
          refine ⟨hga, hgb, ?_⟩
          rcases hadj with hE | hA | hA
          · exact (hcross_edge b a hgb hga).mp
              (((MixedGraphInstance.toMixedGraph_edge_iff _ _ _).mp hE).2.1.symm)
          · exact (hno_cross_arc a b (Or.inl ⟨ha, hb⟩) hA).elim
          · exact (hno_cross_arc b a (Or.inr ⟨hb, ha⟩) hA).elim
        · right; right; right
          have hgb := hgb_iff.mp hb
          have hga : 4 ≤ (grp a).1 := by have := hga_iff.not.mp ha; omega
          refine ⟨hga, hgb, ?_⟩
          rcases hadj with hE | hA | hA
          · exact (hcross_edge a b hga hgb).mp
              (((MixedGraphInstance.toMixedGraph_edge_iff _ _ _).mp hE).2.1)
          · exact (hno_cross_arc a b (Or.inr ⟨ha, hb⟩) hA).elim
          · exact (hno_cross_arc b a (Or.inl ⟨hb, ha⟩) hA).elim
        · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · rintro ⟨hne, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hga, hgb, hneq⟩ | ⟨hga, hgb, hneq⟩⟩
        · rcases hv_class a with
              ⟨i, hi, hav⟩ | ⟨_, _, hav⟩ | ⟨_, _, hav⟩ | ⟨_, _, hav⟩ | ⟨_, _, hav⟩
          · rcases hv_class b with
                ⟨j, hj, hbv⟩ | ⟨_, _, hbv⟩ | ⟨_, _, hbv⟩ | ⟨_, _, hbv⟩ | ⟨_, _, hbv⟩
            · have hij : i ≠ j := fun h ↦ hne (Subtype.ext (by rw [hav, hbv, h]))
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · right; left
                rw [MixedGraphInstance.toMixedGraph_arc_iff]
                refine ⟨hne, ?_⟩
                simp only [G, pathArcs, List.mem_append, List.mem_flatMap, List.mem_map,
                  List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
                left; left; exact ⟨i, hi, j, ⟨hj, hlt⟩, hav.symm, hbv.symm⟩
              · right; right
                rw [MixedGraphInstance.toMixedGraph_arc_iff]
                refine ⟨hne.symm, ?_⟩
                simp only [G, pathArcs, List.mem_append, List.mem_flatMap, List.mem_map,
                  List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
                left; left; exact ⟨j, hj, i, ⟨hi, hgt⟩, hbv.symm, hav.symm⟩
            all_goals (rw [hbv] at hb; simp only [pcsStartVert, pcsEndVert] at hb; omega)
          all_goals (rw [hav] at ha; simp only [pcsStartVert, pcsEndVert] at ha; omega)
        · by_cases hA1 : (a.1, b.1) ∈ G.arcs
          · exact Or.inr (Or.inl ((MixedGraphInstance.toMixedGraph_arc_iff G a b).mpr ⟨hne, hA1⟩))
          · by_cases hA2 : (b.1, a.1) ∈ G.arcs
            · exact Or.inr (Or.inr
                ((MixedGraphInstance.toMixedGraph_arc_iff G b a).mpr ⟨hne.symm, hA2⟩))
            · left
              rw [MixedGraphInstance.toMixedGraph_edge_iff]
              refine ⟨hne, Or.inl ?_, hA1, hA2⟩
              have haT : a.1 ∈ tVerts := (List.mem_append.mp a.2).resolve_left fun hp ↦ by
                obtain ⟨i, _, heq⟩ := List.mem_map.mp hp
                rw [← heq] at ha; unfold pcsPathVert at ha; omega
              have hbT : b.1 ∈ tVerts := (List.mem_append.mp b.2).resolve_left fun hp ↦ by
                obtain ⟨i, _, heq⟩ := List.mem_map.mp hp
                rw [← heq] at hb; unfold pcsPathVert at hb; omega
              simp only [G, cliqueEdges, List.mem_append]
              exact Or.inr (List.mem_flatMap.mpr ⟨a.1, haT, List.mem_map.mpr ⟨b.1, hbT, rfl⟩⟩)
        · left
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          have ha0 := hga_iff.mpr hga
          have hb0 : b.1 % 3 ≠ 0 := by intro h; have := hgb_iff.mp h; omega
          refine ⟨hne, ((hcross_edge b a hgb hga).mpr hneq).symm,
            fun h ↦ hno_cross_arc a b (Or.inl ⟨ha0, hb0⟩)
              ((MixedGraphInstance.toMixedGraph_arc_iff G a b).mpr ⟨hne, h⟩),
            fun h ↦ hno_cross_arc b a (Or.inr ⟨hb0, ha0⟩)
              ((MixedGraphInstance.toMixedGraph_arc_iff G b a).mpr ⟨hne.symm, h⟩)⟩
        · left
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          have hb0 := hgb_iff.mpr hgb
          have ha0 : a.1 % 3 ≠ 0 := by intro h; have := hga_iff.mp h; omega
          refine ⟨hne, (hcross_edge a b hga hgb).mpr hneq,
            fun h ↦ hno_cross_arc a b (Or.inr ⟨ha0, hb0⟩)
              ((MixedGraphInstance.toMixedGraph_arc_iff G a b).mpr ⟨hne, h⟩),
            fun h ↦ hno_cross_arc b a (Or.inl ⟨hb0, ha0⟩)
              ((MixedGraphInstance.toMixedGraph_arc_iff G b a).mpr ⟨hne.symm, h⟩)⟩
    -- Notice `U(G⁺) = U(G)` because `U(G)` already contains every pair within `P` and within `T`!
    have hU_tc_eq : G.toMixedGraph.transitiveClosure.underlyingGraph =
        G.toMixedGraph.underlyingGraph := by
      ext a b
      constructor
      · intro h
        rw [MixedGraph.underlyingGraph_adj] at h
        rcases h with hE | hA | hA
        · exact Or.inl hE.1
        · obtain ⟨hne, htr⟩ := MixedGraph.transitiveClosure_arc.mp hA
          have hiff := hno_cross_tc a b htr
          rw [hadj_U]
          by_cases ha : a.1 % 3 = 0
          · exact ⟨hne, Or.inl ⟨ha, hiff.mp ha⟩⟩
          · exact ⟨hne, Or.inr (Or.inl ⟨ha, fun hb ↦ ha (hiff.mpr hb)⟩)⟩
        · obtain ⟨hne, htr⟩ := MixedGraph.transitiveClosure_arc.mp hA
          have hiff := hno_cross_tc b a htr
          rw [hadj_U]
          by_cases ha : a.1 % 3 = 0
          · exact ⟨hne.symm, Or.inl ⟨ha, hiff.mpr ha⟩⟩
          · exact ⟨hne.symm, Or.inr (Or.inl ⟨ha, fun hb ↦ ha (hiff.mp hb)⟩)⟩
      · intro h
        exact MixedGraph.underlyingGraph_le_transitiveClosure _ h
    -- Prove `nd(U(G)) ≤ 8` using the partition into the 8 `grp`-fibers:
    have hnd_le : G.toMixedGraph.neighborhoodDiversity ≤ 8 := by
      refine (SimpleGraph.hasNeighborhoodDiversity_iff.mpr
        ⟨fun k : Fin 8 ↦ {v | grp v = k}, ?_⟩).neighborhoodDiversity_le
      rw [SimpleGraph.isTwinPartition_iff]
      refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun v hv1 hv2 ↦ hij (hv1.symm.trans hv2),
        by ext v; simp, fun k ↦ SimpleGraph.isTwinClass_iff.mpr fun a b ha hb hab ↦ ?_⟩
      rw [SimpleGraph.areTwins_iff]
      have hgab : grp a = grp b := ha.trans hb.symm
      have hmod_eq : a.1 % 3 = 0 ↔ b.1 % 3 = 0 := by
        have hga : a.1 % 3 = 0 ↔ (grp a).1 < 4 := by simp only [grp]; split_ifs <;> simp <;> omega
        have hgb : b.1 % 3 = 0 ↔ (grp b).1 < 4 := by simp only [grp]; split_ifs <;> simp <;> omega
        rw [hga, hgb, hgab]
      refine ⟨hab, fun w hwa hwb ↦ ?_⟩
      rw [hadj_U a w, hadj_U b w]
      simp only [hwa.symm, hwb.symm, ne_eq, not_false_eq_true, true_and, hgab, hmod_eq]
    have hnd_tc_eq : G.toMixedGraph.transitiveClosure.neighborhoodDiversity =
        G.toMixedGraph.neighborhoodDiversity := by
      rw [MixedGraph.neighborhoodDiversity_eq_underlying,
        MixedGraph.neighborhoodDiversity_eq_underlying, hU_tc_eq]
    refine ⟨by rw [ndInstParam_eq]; exact hnd_le,
      by rw [ndTcInstParam_eq, hnd_tc_eq]; exact hnd_le,
      fun _ hD1 ht1_ne ht2_ne ↦ ?_⟩
    rw [ndTcInstParam_eq, hnd_tc_eq]
    refine le_antisymm hnd_le ?_
    -- Show `8 ≤ G.toMixedGraph.neighborhoodDiversity` by exhibiting 8 pairwise non-twin vertices!
    obtain ⟨u1, hu1⟩ := List.exists_mem_of_ne_nil x.tasks1 ht1_ne
    obtain ⟨u2, hu2⟩ := List.exists_mem_of_ne_nil x.tasks2 ht2_ne
    have hu1' : u1 ∈ t1 := (hm1 u1).mpr hu1
    have hu2' : u2 ∈ t2 := (hm2 u2).mpr hu2
    have hD_ge2 : 2 ≤ D := by
      have hlen1 : 1 ≤ t1.length := List.length_pos_of_mem hu1'
      have hlen2 : 1 ≤ t2.length := List.length_pos_of_mem hu2'
      rw [hD_eq]; omega
    have h4D : 8 ≤ 4 * D := by omega
    have hmem_p : ∀ i < 4 * D, pcsPathVert i ∈ G.vertices := fun i hi ↦
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hmem_s : ∀ t ∈ allT, pcsStartVert t ∈ G.vertices := fun t ht ↦
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    have hmem_e : ∀ t ∈ allT, pcsEndVert t ∈ G.vertices := fun t ht ↦
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    let rep : Fin 8 → {w // w ∈ G.vertices} := fun k ↦
      match k with
      | ⟨0, _⟩ => ⟨pcsPathVert 0, hmem_p 0 (by omega)⟩
      | ⟨1, _⟩ => ⟨pcsPathVert 1, hmem_p 1 (by omega)⟩
      | ⟨2, _⟩ => ⟨pcsPathVert 2, hmem_p 2 (by omega)⟩
      | ⟨3, _⟩ => ⟨pcsPathVert 3, hmem_p 3 (by omega)⟩
      | ⟨4, _⟩ => ⟨pcsStartVert u1, hmem_s u1 (List.mem_append_left _ hu1')⟩
      | ⟨5, _⟩ => ⟨pcsStartVert u2, hmem_s u2 (List.mem_append_right _ hu2')⟩
      | ⟨6, _⟩ => ⟨pcsEndVert u1, hmem_e u1 (List.mem_append_left _ hu1')⟩
      | ⟨7, _⟩ => ⟨pcsEndVert u2, hmem_e u2 (List.mem_append_right _ hu2')⟩
    have hrep_grp : ∀ k : Fin 8, grp (rep k) = k := by
      intro k
      fin_cases k
      · simp [rep, grp, pcsPathVert]
      · simp [rep, grp, pcsPathVert]
      · simp [rep, grp, pcsPathVert]
      · simp [rep, grp, pcsPathVert]
      · have hm : pcsStartVert u1 % 3 = 1 := by unfold pcsStartVert; omega
        have hd : pcsStartVert u1 / 3 = u1 := by unfold pcsStartVert; omega
        simp [rep, grp, hm, hd, hu1']
      · have hm : pcsStartVert u2 % 3 = 1 := by unfold pcsStartVert; omega
        have hd : pcsStartVert u2 / 3 = u2 := by unfold pcsStartVert; omega
        have hnt : u2 ∉ t1 := fun h ↦ hdisj_t u2 ⟨h, hu2'⟩
        simp [rep, grp, hm, hd, hnt]
      · have hm0 : pcsEndVert u1 % 3 ≠ 0 := by unfold pcsEndVert; omega
        have hm1 : pcsEndVert u1 % 3 ≠ 1 := by unfold pcsEndVert; omega
        have hd : pcsEndVert u1 / 3 = u1 := by unfold pcsEndVert; omega
        simp [rep, grp, hm0, hm1, hd, hu1']
      · have hm0 : pcsEndVert u2 % 3 ≠ 0 := by unfold pcsEndVert; omega
        have hm1 : pcsEndVert u2 % 3 ≠ 1 := by unfold pcsEndVert; omega
        have hd : pcsEndVert u2 / 3 = u2 := by unfold pcsEndVert; omega
        have hnt : u2 ∉ t1 := fun h ↦ hdisj_t u2 ⟨h, hu2'⟩
        simp [rep, grp, hm0, hm1, hd, hnt]
    -- No two distinct `rep k₁`, `rep k₂` are twins in `U(G)`:
    have hnot_twins : ∀ k₁ k₂ : Fin 8, k₁ ≠ k₂ →
        ¬ G.toMixedGraph.underlyingGraph.AreTwins (rep k₁) (rep k₂) := by
      intro k₁ k₂ hne htw
      have hiff := (SimpleGraph.areTwins_iff.mp htw).2
      have hrep_inj : Function.Injective rep := fun a b h ↦ by
        have := congrArg grp h; rwa [hrep_grp, hrep_grp] at this
      have hadj_rep : ∀ a b : Fin 8,
          G.toMixedGraph.underlyingGraph.Adj (rep a) (rep b) ↔
            a ≠ b ∧ ((a.1 < 4 ∧ b.1 < 4) ∨ (4 ≤ a.1 ∧ 4 ≤ b.1) ∨
              (a.1 < 4 ∧ 4 ≤ b.1 ∧ a.1 ≠ b.1 - 4) ∨ (4 ≤ a.1 ∧ b.1 < 4 ∧ b.1 ≠ a.1 - 4)) := by
        intro a b
        rw [hadj_U, hrep_grp, hrep_grp]
        have hma : (rep a).1 % 3 = 0 ↔ a.1 < 4 := by
          have : (rep a).1 % 3 = 0 ↔ (grp (rep a)).1 < 4 := by
            simp only [grp]; split_ifs <;> simp <;> omega
          rwa [hrep_grp] at this
        have hmb : (rep b).1 % 3 = 0 ↔ b.1 < 4 := by
          have : (rep b).1 % 3 = 0 ↔ (grp (rep b)).1 < 4 := by
            simp only [grp]; split_ifs <;> simp <;> omega
          rwa [hrep_grp] at this
        constructor
        · rintro ⟨hab, h⟩
          refine ⟨fun heq ↦ hab (congrArg rep heq), ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
          · exact Or.inl ⟨hma.mp h1, hmb.mp h2⟩
          · exact Or.inr (Or.inl ⟨by have := hma.not.mp h1; omega, by have := hmb.not.mp h2; omega⟩)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro ⟨hab, h⟩
          refine ⟨fun heq ↦ hab (hrep_inj heq), ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
          · exact Or.inl ⟨hma.mpr h1, hmb.mpr h2⟩
          · exact Or.inr (Or.inl ⟨fun h' ↦ by have := hma.mp h'; omega,
              fun h' ↦ by have := hmb.mp h'; omega⟩)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      -- Helper for the matching-complement case `k₁ < 4` and `k₂ = k₁ + 4`: use second path copy
      -- `pcsPathVert (k₁.1 + 4)` (which exists since `4 * D ≥ 8`).
      have hpair_dist : ∀ (r : Fin 8), (hr : r.1 < 4) →
          ¬ G.toMixedGraph.underlyingGraph.AreTwins (rep r) (rep ⟨r.1 + 4, by omega⟩) := by
        intro r hr htw'
        have hiff' := (SimpleGraph.areTwins_iff.mp htw').2
        let w : {z // z ∈ G.vertices} := ⟨pcsPathVert (r.1 + 4), hmem_p (r.1 + 4) (by omega)⟩
        have hw_ne1 : w ≠ rep r := by
          intro h; have := congrArg Subtype.val h
          fin_cases r <;> first | (dsimp only at hr; omega) | simp [w, rep, pcsPathVert] at this
        have hw_ne2 : w ≠ rep ⟨r.1 + 4, by omega⟩ := by
          intro h; have := congrArg grp h
          have hgw : grp w = r := by
            have hm : w.1 % 3 = 0 := by simp [w, pcsPathVert]
            have hd : w.1 / 3 = r.1 + 4 := by simp [w, pcsPathVert]
            apply Fin.ext; simp [grp, hm, hd]; omega
          rw [hgw, hrep_grp] at this
          have hval := congrArg Fin.val this; simp only at hval; omega
        have h1 : G.toMixedGraph.underlyingGraph.Adj (rep r) w := by
          rw [hadj_U]
          refine ⟨hw_ne1.symm, Or.inl ⟨?_, by simp [w, pcsPathVert]⟩⟩
          have : (rep r).1 % 3 = 0 ↔ (grp (rep r)).1 < 4 := by
            simp only [grp]; split_ifs <;> simp <;> omega
          rw [hrep_grp] at this; exact this.mpr hr
        have h2 : ¬ G.toMixedGraph.underlyingGraph.Adj (rep ⟨r.1 + 4, by omega⟩) w := by
          rw [hadj_U, hrep_grp]
          have hgw : (grp w).1 = r.1 := by
            have hm : w.1 % 3 = 0 := by simp [w, pcsPathVert]
            have hd : w.1 / 3 = r.1 + 4 := by simp [w, pcsPathVert]
            simp [grp, hm, hd]; omega
          have hm1 : (rep ⟨r.1 + 4, by omega⟩).1 % 3 ≠ 0 := by
            intro h
            have : (rep ⟨r.1 + 4, by omega⟩).1 % 3 = 0 ↔
                (grp (rep ⟨r.1 + 4, by omega⟩)).1 < 4 := by
              simp only [grp]; split_ifs <;> simp <;> omega
            rw [hrep_grp] at this; have hlt := this.mp h; simp only at hlt; omega
          have hm2 : w.1 % 3 = 0 := by simp [w, pcsPathVert]
          rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩⟩
          · exact hm1 h
          · exact h hm2
          · simp only at h; omega
          · simp only at h; omega
        exact h2 ((hiff' w hw_ne1 hw_ne2).mp h1)
      have hne_val : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hne
      by_cases h1 : k₁.1 < 4 <;> by_cases h2 : k₂.1 < 4
      · let w : Fin 8 := ⟨k₁.1 + 4, by omega⟩
        have hw1 : w ≠ k₁ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
        have hw2 : w ≠ k₂ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
        have hdist := hiff (rep w) (fun h ↦ hw1 (hrep_inj h)) (fun h ↦ hw2 (hrep_inj h))
        rw [hadj_rep, hadj_rep] at hdist
        have hright : k₂ ≠ w ∧ ((k₂.1 < 4 ∧ w.1 < 4) ∨ (4 ≤ k₂.1 ∧ 4 ≤ w.1) ∨
            (k₂.1 < 4 ∧ 4 ≤ w.1 ∧ k₂.1 ≠ w.1 - 4) ∨ (4 ≤ k₂.1 ∧ w.1 < 4 ∧ w.1 ≠ k₂.1 - 4)) :=
          ⟨hw2.symm, Or.inr (Or.inr (Or.inl ⟨h2, by dsimp [w]; omega, by dsimp [w]; omega⟩))⟩
        have hleft := hdist.mpr hright
        rcases hleft.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ <;>
          (try dsimp [w] at h) <;> omega
      · by_cases hcomp : k₂.1 = k₁.1 + 4
        · have hk2_eq : k₂ = ⟨k₁.1 + 4, by omega⟩ := Fin.ext hcomp
          rw [hk2_eq] at htw
          exact hpair_dist k₁ h1 htw
        · let w : Fin 8 := ⟨k₁.1 + 4, by omega⟩
          have hw1 : w ≠ k₁ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
          have hw2 : w ≠ k₂ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
          have hdist := hiff (rep w) (fun h ↦ hw1 (hrep_inj h)) (fun h ↦ hw2 (hrep_inj h))
          rw [hadj_rep, hadj_rep] at hdist
          have hright : k₂ ≠ w ∧ ((k₂.1 < 4 ∧ w.1 < 4) ∨ (4 ≤ k₂.1 ∧ 4 ≤ w.1) ∨
              (k₂.1 < 4 ∧ 4 ≤ w.1 ∧ k₂.1 ≠ w.1 - 4) ∨ (4 ≤ k₂.1 ∧ w.1 < 4 ∧ w.1 ≠ k₂.1 - 4)) :=
            ⟨hw2.symm, Or.inr (Or.inl ⟨by omega, by dsimp [w]; omega⟩)⟩
          have hleft := hdist.mpr hright
          rcases hleft.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ <;>
            (try dsimp [w] at h) <;> omega
      · by_cases hcomp : k₁.1 = k₂.1 + 4
        · have hk1_eq : k₁ = ⟨k₂.1 + 4, by omega⟩ := Fin.ext hcomp
          rw [hk1_eq] at htw
          exact hpair_dist k₂ h2 htw.symm
        · let w : Fin 8 := ⟨k₂.1 + 4, by omega⟩
          have hw1 : w ≠ k₁ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
          have hw2 : w ≠ k₂ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
          have hdist := hiff (rep w) (fun h ↦ hw1 (hrep_inj h)) (fun h ↦ hw2 (hrep_inj h))
          rw [hadj_rep, hadj_rep] at hdist
          have hleft : k₁ ≠ w ∧ ((k₁.1 < 4 ∧ w.1 < 4) ∨ (4 ≤ k₁.1 ∧ 4 ≤ w.1) ∨
              (k₁.1 < 4 ∧ 4 ≤ w.1 ∧ k₁.1 ≠ w.1 - 4) ∨ (4 ≤ k₁.1 ∧ w.1 < 4 ∧ w.1 ≠ k₁.1 - 4)) :=
            ⟨hw1.symm, Or.inr (Or.inl ⟨by omega, by dsimp [w]; omega⟩)⟩
          have hright := hdist.mp hleft
          rcases hright.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ <;>
            (try dsimp [w] at h) <;> omega
      · let w : Fin 8 := ⟨k₁.1 - 4, by omega⟩
        have hw1 : w ≠ k₁ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
        have hw2 : w ≠ k₂ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [w] at hval; omega
        have hdist := hiff (rep w) (fun h ↦ hw1 (hrep_inj h)) (fun h ↦ hw2 (hrep_inj h))
        rw [hadj_rep, hadj_rep] at hdist
        have hright : k₂ ≠ w ∧ ((k₂.1 < 4 ∧ w.1 < 4) ∨ (4 ≤ k₂.1 ∧ 4 ≤ w.1) ∨
            (k₂.1 < 4 ∧ 4 ≤ w.1 ∧ k₂.1 ≠ w.1 - 4) ∨ (4 ≤ k₂.1 ∧ w.1 < 4 ∧ w.1 ≠ k₂.1 - 4)) :=
          ⟨hw2.symm, Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp [w]; omega, by dsimp [w]; omega⟩))⟩
        have hleft := hdist.mpr hright
        rcases hleft.2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ <;>
          (try dsimp [w] at h) <;> omega
    obtain ⟨P, hP, _⟩ := G.toMixedGraph.underlyingGraph.exists_isTwinPartition_neighborhoodDiversity
    obtain ⟨_, hcov, hcl⟩ := SimpleGraph.isTwinPartition_iff.mp hP
    have hex_idx : ∀ k : Fin 8, ∃ i : Fin G.toMixedGraph.neighborhoodDiversity, rep k ∈ P i := by
      intro k
      have : rep k ∈ ⋃ i, P i := by rw [hcov]; trivial
      exact Set.mem_iUnion.mp this
    choose idx hidx using hex_idx
    have hinj : Function.Injective idx := by
      intro k₁ k₂ heq
      by_contra hne
      have htw := SimpleGraph.isTwinClass_iff.mp (hcl (idx k₁)) (hidx k₁) (heq ▸ hidx k₂)
        (fun h ↦ hne (by have := congrArg grp h; rwa [hrep_grp, hrep_grp] at this))
      exact hnot_twins k₁ k₂ hne htw
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective idx hinj

private theorem computableInPolyTime_pcsPathVert_unary :
    ComputableInPolyTime pcsPathVert encUnary encNat := by
  unfold pcsPathVert
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
    ComputableInPolyTime.unary_to_binary

private theorem computableInPolyTime_pcsStartVert :
    ComputableInPolyTime pcsStartVert encNat encNat := by
  unfold pcsStartVert
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) ComputableInPolyTime.id')
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_pcsEndVert :
    ComputableInPolyTime pcsEndVert encNat encNat := by
  unfold pcsEndVert
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) ComputableInPolyTime.id')
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_mod4_eq (r : ℕ) (hr : r < 4) :
    ComputableInPolyTime (fun i : ℕ ↦ !(i % 4 == r)) encUnary encBool := by
  have heq : (fun i : ℕ ↦ !((List.range (i + 1)).any fun q ↦ decide (4 * q + r = i))) =
      fun i : ℕ ↦ !(i % 4 == r) := by
    funext i
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun ⟨q, _, hq⟩ ↦ by omega, fun h ↦ ⟨i / 4, by omega, by omega⟩⟩
  rw [← heq]
  refine ComputableInPolyTime.bool_not.comp ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))) ?_
  have hlhs := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.snd encUnary encUnary))
    (ComputableInPolyTime.const r)
  have hbeq := ComputableInPolyTime.unary_beq hlhs (ComputableInPolyTime.fst encUnary encUnary)
  refine Eq.mp ?_ hbeq
  exact congrArg (fun f ↦ ComputableInPolyTime f (encPair encUnary encUnary) encBool)
    (funext fun p ↦ Bool.eq_iff_iff.mpr (by simp))

private theorem computableInPolyTime_pcsToMixedColoring :
    ComputableInPolyTime pcsToMixedColoring encPCSInstance encMixedColoringInstance := by
  have ht1 : ComputableInPolyTime (fun x : PCSInstance ↦ dedupList x.tasks1)
      encPCSInstance (encList encNat) :=
    computableInPolyTime_dedupList.comp (by fun_prop)
  have ht2 : ComputableInPolyTime (fun x : PCSInstance ↦ dedupList x.tasks2)
      encPCSInstance (encList encNat) :=
    computableInPolyTime_dedupList.comp (by fun_prop)
  have hov : ComputableInPolyTime
      (fun x : PCSInstance ↦ (dedupList x.tasks1).any fun t ↦ decide (t ∈ dedupList x.tasks2))
      encPCSInstance encBool := by
    refine ComputableInPolyTime.anyWithInput ht1 ?_
    exact ComputableInPolyTime.decide_mem (ht2.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hD : ComputableInPolyTime
      (fun x : PCSInstance ↦
        pcsCapBinaryToUnary ((dedupList x.tasks1).length + (dedupList x.tasks2).length) x.deadline)
      encPCSInstance encUnary :=
    computableInPolyTime_pcsCapBinaryToUnary
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list encNat).comp ht1)
        ((ComputableInPolyTime.length_list encNat).comp ht2))
      (by fun_prop)
  have h4D : ComputableInPolyTime
      (fun x : PCSInstance ↦
        4 * pcsCapBinaryToUnary ((dedupList x.tasks1).length + (dedupList x.tasks2).length)
          x.deadline)
      encPCSInstance encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hD
  have hrange4D := ComputableInPolyTime.range.comp h4D
  have hallT : ComputableInPolyTime
      (fun x : PCSInstance ↦ dedupList x.tasks1 ++ dedupList x.tasks2)
      encPCSInstance (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (ht1.prod ht2)
  have hpVerts : ComputableInPolyTime
      (fun x : PCSInstance ↦
        (List.range (4 * pcsCapBinaryToUnary ((dedupList x.tasks1).length +
          (dedupList x.tasks2).length) x.deadline)).map pcsPathVert)
      encPCSInstance (encList encNat) :=
    (ComputableInPolyTime.map computableInPolyTime_pcsPathVert_unary).comp hrange4D
  have htVerts : ComputableInPolyTime
      (fun x : PCSInstance ↦
        (dedupList x.tasks1 ++ dedupList x.tasks2).flatMap fun t ↦ [pcsStartVert t, pcsEndVert t])
      encPCSInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hallT ?_
    exact (computableInPolyTime_pcsStartVert.comp (ComputableInPolyTime.snd _ _)).cons'
      ((computableInPolyTime_pcsEndVert.comp (ComputableInPolyTime.snd _ _)).cons'
        (ComputableInPolyTime.const []))
  have hpathArcs : ComputableInPolyTime
      (fun x : PCSInstance ↦
        let D := pcsCapBinaryToUnary ((dedupList x.tasks1).length + (dedupList x.tasks2).length)
          x.deadline
        (List.range (4 * D)).flatMap fun i ↦
          ((List.range (4 * D)).filter fun j ↦ decide (i < j)).map fun j ↦
            (pcsPathVert i, pcsPathVert j))
      encPCSInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrange4D ?_
    have hfilt : ComputableInPolyTime
        (fun p : PCSInstance × ℕ ↦
          (List.range (4 * pcsCapBinaryToUnary ((dedupList p.1.tasks1).length +
            (dedupList p.1.tasks2).length) p.1.deadline)).filter fun j ↦ decide (p.2 < j))
        (encPair encPCSInstance encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrange4D.comp (ComputableInPolyTime.fst _ _)) ?_
      exact ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (computableInPolyTime_pcsPathVert_unary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (computableInPolyTime_pcsPathVert_unary.comp (ComputableInPolyTime.snd _ _))
  have htaskArcs : ComputableInPolyTime
      (fun x : PCSInstance ↦
        (dedupList x.tasks1 ++ dedupList x.tasks2).map fun t ↦ (pcsStartVert t, pcsEndVert t))
      encPCSInstance (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map
      (computableInPolyTime_pcsStartVert.prod computableInPolyTime_pcsEndVert)).comp hallT
  have hprecArcs : ComputableInPolyTime
      (fun x : PCSInstance ↦
        let allT := dedupList x.tasks1 ++ dedupList x.tasks2
        (x.prec.filter fun p ↦ decide (p.1 ∈ allT) && decide (p.2 ∈ allT)).map fun p ↦
          (pcsEndVert p.1, pcsStartVert p.2))
      encPCSInstance (encList (encPair encNat encNat)) := by
    refine (ComputableInPolyTime.map
      ((computableInPolyTime_pcsEndVert.comp (ComputableInPolyTime.fst encNat encNat)).prod
        (computableInPolyTime_pcsStartVert.comp (ComputableInPolyTime.snd encNat encNat)))).comp ?_
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have h1 := ComputableInPolyTime.decide_mem (hallT.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
    have h2 := ComputableInPolyTime.decide_mem (hallT.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.bool_and.comp (h1.prod h2)
  have hmkCross : ∀ (ht : PCSInstance → List ℕ) (hv : ℕ → ℕ) (r : ℕ), r < 4 →
      ComputableInPolyTime ht encPCSInstance (encList encNat) →
      ComputableInPolyTime hv encNat encNat →
      ComputableInPolyTime
        (fun x : PCSInstance ↦
          (ht x).flatMap fun t ↦
            ((List.range (4 * pcsCapBinaryToUnary ((dedupList x.tasks1).length +
              (dedupList x.tasks2).length) x.deadline)).filter fun i ↦ !(i % 4 == r)).map
              fun i ↦ (hv t, pcsPathVert i))
        encPCSInstance (encList (encPair encNat encNat)) := by
    intro ht hv r hr hht hhv
    refine ComputableInPolyTime.flatMapWithInput hht ?_
    have hfilt : ComputableInPolyTime
        (fun p : PCSInstance × ℕ ↦
          (List.range (4 * pcsCapBinaryToUnary ((dedupList p.1.tasks1).length +
            (dedupList p.1.tasks2).length) p.1.deadline)).filter fun i ↦ !(i % 4 == r))
        (encPair encPCSInstance encNat) (encList encUnary) :=
      (ComputableInPolyTime.filter (computableInPolyTime_mod4_eq r hr)).comp
        (hrange4D.comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (hhv.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (computableInPolyTime_pcsPathVert_unary.comp (ComputableInPolyTime.snd _ _))
  have he1s := hmkCross _ pcsStartVert 0 (by decide) ht1 computableInPolyTime_pcsStartVert
  have he1e := hmkCross _ pcsEndVert 2 (by decide) ht1 computableInPolyTime_pcsEndVert
  have he2s := hmkCross _ pcsStartVert 1 (by decide) ht2 computableInPolyTime_pcsStartVert
  have he2e := hmkCross _ pcsEndVert 3 (by decide) ht2 computableInPolyTime_pcsEndVert
  have hclE : ComputableInPolyTime
      (fun x : PCSInstance ↦
        let tV := (dedupList x.tasks1 ++ dedupList x.tasks2).flatMap fun t ↦
          [pcsStartVert t, pcsEndVert t]
        tV.flatMap fun u ↦ tV.map fun v ↦ (u, v))
      encPCSInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput htVerts ?_
    refine ComputableInPolyTime.mapWithInput (htVerts.comp (ComputableInPolyTime.fst _ _)) ?_
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hV := (ComputableInPolyTime.listAppend encNat).comp (hpVerts.prod htVerts)
  have hE12 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (he1s.prod he1e)
  have hE123 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hE12.prod he2s)
  have hE1234 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hE123.prod he2e)
  have hE := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hE1234.prod hclE)
  have hA12 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hpathArcs.prod htaskArcs)
  have hA := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hA12.prod hprecArcs)
  have hG := encMixedGraphInstance_mk_polyTime hV hE hA
  have hmain := encMixedColoringInstance_mk_polyTime hG
    (ComputableInPolyTime.unary_to_binary.comp h4D)
  have hite := ComputableInPolyTime.ite' hov
    (ComputableInPolyTime.const (⟨⟨[0], [], []⟩, 0⟩ : MixedColoringInstance)) hmain
  refine Eq.mp ?_ hite
  exact congrArg (fun f ↦ ComputableInPolyTime f encPCSInstance encMixedColoringInstance)
    (funext fun x ↦ by dsimp only [Function.comp_def, pcsToMixedColoring])

/-- **Theorem 21 (`\label{thm:paraNP-ndu}`, `paper.tex:859–864`)**: `MixedColoring` is
`para-NP`-hard parameterized by neighborhood diversity, even when considering the neighborhood
diversity of the transitive closure. -/
theorem thm_paraNP_ndu :
    ParaNPHard encMixedColoringInstance ndInstParam MixedColoring ∧
    ParaNPHard encMixedColoringInstance ndTcInstParam MixedColoring :=
  ⟨ParaNPHard.of_polyTimeReducible PrecedenceConstrainedScheduling_npHard
      computableInPolyTime_pcsToMixedColoring (K := 8)
      (fun x ↦ (claim_nd_tc_pcs x).1) claim_correctness_pcs,
   ParaNPHard.of_polyTimeReducible PrecedenceConstrainedScheduling_npHard
      computableInPolyTime_pcsToMixedColoring (K := 8)
      (fun x ↦ (claim_nd_tc_pcs x).2.1) claim_correctness_pcs⟩

end Papers.arxiv_2604_15274
