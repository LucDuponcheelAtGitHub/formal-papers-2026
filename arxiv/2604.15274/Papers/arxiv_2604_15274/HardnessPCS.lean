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

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2604_15274.ComplexityDefs

import CslibFrontier.Computability.Complexity.NatCodec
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
(`paper.tex:859–920`, Appendix `paper.tex:1459–1476`) under standard Lean axioms, including a
self-contained `NP`-hardness proof of two-dedicated-machine **Precedence-Constrained Scheduling**
from `Clique`.

## Main definitions

* `Papers.«arxiv-2604.15274».PCSInstance`, `encPCSInstance`,
  `Papers.«arxiv-2604.15274».PrecedenceConstrainedScheduling`: two-machine unit-time
  precedence-constrained scheduling (`paper.tex:869–876`).
* `Papers.«arxiv-2604.15274».cliqueToPCS`: polynomial-time reduction from `Clique` to
  `PrecedenceConstrainedScheduling`.
* `Papers.«arxiv-2604.15274».pcsToMixedColoring`: polynomial-time reduction from
  `PrecedenceConstrainedScheduling` to `MixedColoring` with `nd(G) ≤ 8` and `nd(G⁺) ≤ 8`
  (`paper.tex:878–900`).

## Main results

* `Papers.«arxiv-2604.15274».PrecedenceConstrainedScheduling_npHard`:
  `PrecedenceConstrainedScheduling` is `NP`-hard.
* `Papers.«arxiv-2604.15274».claim_correctness_pcs`: **Claim 21** (`\label{claim:correctness-pcs}`,
  `paper.tex:909–912, 1459–1468`).
* `Papers.«arxiv-2604.15274».claim_nd_tc_pcs`: **Claim 22** (`\label{claim:nd-tc-pcs}`,
  `paper.tex:914–917, 1470–1476`) — `nd(G⁺) ≤ 8` and `nd(G) ≤ 8` unconditionally, and `nd(G⁺) = 8`
  on every disjoint instance with `D ≥ 1`, `T₁ ≠ ∅`, `T₂ ≠ ∅`.
* `Papers.«arxiv-2604.15274».thm_paraNP_ndu`: **Theorem 21** (`\label{thm:paraNP-ndu}`,
  `paper.tex:859–864`) — `MixedColoring` is `para-NP`-hard w.r.t. `nd` and w.r.t. `nd⁺`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Precedence-Constrained Scheduling on Two Dedicated Machines -/

/-- An instance `(T₁, T₂, ≺, D)` of **Precedence-Constrained Scheduling** on two dedicated
parallel machines `M₁, M₂` (`paper.tex:869–876`). -/
@[ext]
structure PCSInstance where
  /-- Unit-length tasks assigned to machine `M₁`. -/
  tasks1 : List ℕ
  /-- Unit-length tasks assigned to machine `M₂`. -/
  tasks2 : List ℕ
  /-- Precedence constraints `(t, t')` meaning `t ≺ t'`. -/
  prec : List (ℕ × ℕ)
  /-- Target makespan `D`. -/
  deadline : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `PCSInstance`. -/
enc_structure encPCSInstance : PCSInstance where
  tasks1 : (encList encNat),
  tasks2 : (encList encNat),
  prec : (encList (encPair encNat encNat)),
  deadline : encNat

attribute [scoped fun_prop] encPCSInstance_tasks1_polyTime encPCSInstance_tasks2_polyTime
  encPCSInstance_prec_polyTime encPCSInstance_deadline_polyTime encPCSInstance_mk_polyTime

/-- **Precedence-Constrained Scheduling** (`paper.tex:869–876`): `T₁` and `T₂` are disjoint task
sets admitting a unit-time schedule `σ : ℕ → ℕ` within makespan `D` (`σ t < D`), with at most one
task per machine per time unit and `σ t < σ t'` whenever `(t, t') ∈ prec` links declared tasks. -/
def PrecedenceConstrainedScheduling : Set PCSInstance :=
  {x | (∀ t, ¬ (t ∈ x.tasks1 ∧ t ∈ x.tasks2)) ∧
    ∃ σ : ℕ → ℕ,
      (∀ t ∈ x.tasks1, σ t < x.deadline) ∧
      (∀ t ∈ x.tasks2, σ t < x.deadline) ∧
      (∀ t₁ ∈ x.tasks1, ∀ t₂ ∈ x.tasks1, t₁ ≠ t₂ → σ t₁ ≠ σ t₂) ∧
      (∀ t₁ ∈ x.tasks2, ∀ t₂ ∈ x.tasks2, t₁ ≠ t₂ → σ t₁ ≠ σ t₂) ∧
      (∀ p ∈ x.prec, (p.1 ∈ x.tasks1 ∨ p.1 ∈ x.tasks2) →
        (p.2 ∈ x.tasks1 ∨ p.2 ∈ x.tasks2) → σ p.1 < σ p.2)}

theorem mem_PCS_iff {x : PCSInstance} :
    x ∈ PrecedenceConstrainedScheduling ↔
      (∀ t, ¬ (t ∈ x.tasks1 ∧ t ∈ x.tasks2)) ∧
      ∃ σ : ℕ → ℕ,
        (∀ t ∈ x.tasks1, σ t < x.deadline) ∧
        (∀ t ∈ x.tasks2, σ t < x.deadline) ∧
        (∀ t₁ ∈ x.tasks1, ∀ t₂ ∈ x.tasks1, t₁ ≠ t₂ → σ t₁ ≠ σ t₂) ∧
        (∀ t₁ ∈ x.tasks2, ∀ t₂ ∈ x.tasks2, t₁ ≠ t₂ → σ t₁ ≠ σ t₂) ∧
        (∀ p ∈ x.prec, (p.1 ∈ x.tasks1 ∨ p.1 ∈ x.tasks2) →
          (p.2 ∈ x.tasks1 ∨ p.2 ∈ x.tasks2) → σ p.1 < σ p.2) := Iff.rfl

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

private def pcsPairCodec : NatCodec (ℕ × ℕ) :=
  NatCodec.nat.pair NatCodec.nat

private def dedupList (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

private theorem mem_dedupList (l : List ℕ) (a : ℕ) : a ∈ dedupList l ↔ a ∈ l :=
  mem_selectDistinct_replicate

private theorem nodup_dedupList (l : List ℕ) : (dedupList l).Nodup :=
  nodup_selectDistinct _ _

private theorem computableInPolyTime_dedupList :
    ComputableInPolyTime dedupList (encList encNat) (encList encNat) := by
  unfold dedupList
  have hrep : ComputableInPolyTime (fun l : List ℕ ↦ List.replicate l.length true)
      (encList encNat) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
      (ComputableInPolyTime.length_list encNat)
  exact (computableInPolyTime_selectDistinct encNat).comp (ComputableInPolyTime.id'.prod hrep)

/-! ### 2. `NP`-Hardness of `PrecedenceConstrainedScheduling` from `Clique` -/

private def chooseTwoList (k : ℕ) : ℕ :=
  ((List.range k).flatMap List.range).length

private theorem chooseTwoList_eq (k : ℕ) : chooseTwoList k = k.choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold chooseTwoList at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_range, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_comm]

private def bbTask (t : ℕ) : ℕ := 3 * t
private def vertTask (v : ℕ) : ℕ := 3 * v + 1
private def edgeTask (u v : ℕ) : ℕ := 3 * Nat.pair u v + 2

private theorem bbTask_injective : Function.Injective bbTask := fun _ _ h ↦ by
  unfold bbTask at h; omega

private theorem vertTask_injective : Function.Injective vertTask := fun _ _ h ↦ by
  unfold vertTask at h; omega

private theorem edgeTask_injective {u₁ v₁ u₂ v₂ : ℕ}
    (h : edgeTask u₁ v₁ = edgeTask u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  unfold edgeTask at h; exact Nat.pair_eq_pair.mp (by omega)

private theorem bbTask_ne_vertTask (t v : ℕ) : bbTask t ≠ vertTask v := by
  unfold bbTask vertTask; omega

private theorem bbTask_ne_edgeTask (t u v : ℕ) : bbTask t ≠ edgeTask u v := by
  unfold bbTask edgeTask; omega

private theorem vertTask_ne_edgeTask (w u v : ℕ) : vertTask w ≠ edgeTask u v := by
  unfold vertTask edgeTask; omega

/-- Polynomial-time reduction from `Clique` to `PrecedenceConstrainedScheduling`: a length-`(n+m)`
backbone chain pins four alternating machine windows `[0, k)` (vertex slots on `M₁`), `[k, k+b)`
(edge slots on `M₂`), `[k+b, n+b)` (remaining vertex slots on `M₁`), and `[n+b, n+m)` (remaining
edge slots on `M₂`), where `b = C(k, 2)`. Precedence `u_v ≺ y_e` (`v ∈ e`) forces the `b` early
edges to have all endpoints among the `k` early vertices, forming a `k`-clique. -/
def cliqueToPCS (x : CliqueInstance) : PCSInstance :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let k := pcsCapBinaryToUnary (n + 1) x.m
  let b := chooseTwoList k
  let edges := vs.flatMap fun u ↦
    (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
  let m := edges.length
  if decide (n < k) || decide (m < b) then
    ⟨[0, 1], [], [], 1⟩
  else
    let D := n + m
    let bb1 := ((List.range D).filter fun t ↦
      (decide (k ≤ t) && decide (t < k + b)) || decide (n + b ≤ t)).map bbTask
    let bb2 := ((List.range D).filter fun t ↦
      decide (t < k) || (decide (k + b ≤ t) && decide (t < n + b))).map bbTask
    let tasks1 := bb1 ++ vs.map vertTask
    let tasks2 := bb2 ++ edges.map fun e ↦ edgeTask e.1 e.2
    let bbPrec := (List.range (D - 1)).map fun t ↦ (bbTask t, bbTask (t + 1))
    let vePrec := edges.flatMap fun e ↦
      [(vertTask e.1, edgeTask e.1 e.2), (vertTask e.2, edgeTask e.1 e.2)]
    ⟨tasks1, tasks2, bbPrec ++ vePrec, D⟩

private theorem cliqueToPCS_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToPCS x ∈ PrecedenceConstrainedScheduling := by
  classical
  set vs := x.graph.distinctVertices
  set n := vs.length
  set k := pcsCapBinaryToUnary (n + 1) x.m
  set b := chooseTwoList k
  set edges := vs.flatMap fun u ↦
    (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
  set m := edges.length
  have hk_eq : k = min (n + 1) x.m := pcsCapBinaryToUnary_eq _ _
  have hb_eq : b = k.choose 2 := chooseTwoList_eq k
  have hedges_mem : ∀ u v, (u, v) ∈ edges ↔
      u ∈ vs ∧ v ∈ vs ∧ u < v ∧ x.graph.toSimpleGraph.Adj u v := by
    intro u v
    simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', v', ⟨hv', hlt, hadj⟩, rfl, rfl⟩; exact ⟨hu', hv', hlt, hadj⟩
    · rintro ⟨hu, hv, hlt, hadj⟩; exact ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩
  have hedges_nodup : edges.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ ↦
      (x.graph.nodup_distinctVertices.filter _).map fun a b h ↦ (Prod.mk.inj h).2, ?_⟩
    refine x.graph.nodup_distinctVertices.imp fun {u₁ u₂} hne ↦
      List.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
    exact hne (Prod.mk.inj heq).1.symm
  by_cases hbad : n < k ∨ m < b
  · have hcond : (decide (n < k) || decide (m < b)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
    have hout : cliqueToPCS x = ⟨[0, 1], [], [], 1⟩ := by
      unfold cliqueToPCS; dsimp only
      change (if (decide (n < k) || decide (m < b)) = true then _ else _) = _
      simp only [hcond, ↓reduceIte]
    rw [hout, mem_Clique_iff, mem_PCS_iff]
    constructor
    · rintro ⟨S, hSV, hScl, hScard⟩
      have hSsub : S ⊆ x.graph.vertices.toFinset := fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
      have hle_n : x.m ≤ n := by
        have h1 := Finset.card_le_card hSsub
        rw [← x.graph.length_distinctVertices] at h1
        dsimp only [n, vs]; omega
      have hk_m : k = x.m := by rw [hk_eq]; omega
      rcases hbad with hnk | hmb
      · omega
      · -- Count pairs in `S` with `u < v`: there are `S.card.choose 2 = b` of them in `edges`.
        let pairOf : Finset ℕ → ℕ × ℕ := fun P ↦
          if hne : P.Nonempty then (P.min' hne, P.max' hne) else (0, 0)
        have hpair_mem : ∀ P ∈ S.powersetCard 2, pairOf P ∈ edges.toFinset := by
          intro P hP
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
          have hPsub := (Finset.mem_powersetCard.mp hP).1
          have huS : u ∈ S := hPsub (by simp)
          have hvS : v ∈ S := hPsub (by simp)
          have hne : ({u, v} : Finset ℕ).Nonempty := ⟨u, by simp⟩
          rw [List.mem_toFinset]
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · have hmin : ({u, v} : Finset ℕ).min' hne = u := by
              refine le_antisymm (Finset.min'_le _ _ (by simp)) ?_
              rw [Finset.le_min'_iff]; intro z hz
              simp only [Finset.mem_insert,
                Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> omega
            have hmax : ({u, v} : Finset ℕ).max' hne = v := by
              refine le_antisymm ?_ (Finset.le_max' _ _ (by simp))
              rw [Finset.max'_le_iff]; intro z hz
              simp only [Finset.mem_insert,
                Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> omega
            simp only [pairOf, hne, ↓reduceDIte, hmin, hmax]
            exact (hedges_mem u v).mpr ⟨Graph.mem_distinctVertices.mpr (hSV u huS),
              Graph.mem_distinctVertices.mpr (hSV v hvS), hlt, hScl huS hvS huv⟩
          · have hmin : ({u, v} : Finset ℕ).min' hne = v := by
              refine le_antisymm (Finset.min'_le _ _ (by simp)) ?_
              rw [Finset.le_min'_iff]; intro z hz
              simp only [Finset.mem_insert,
                Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> omega
            have hmax : ({u, v} : Finset ℕ).max' hne = u := by
              refine le_antisymm ?_ (Finset.le_max' _ _ (by simp))
              rw [Finset.max'_le_iff]; intro z hz
              simp only [Finset.mem_insert,
                Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> omega
            simp only [pairOf, hne, ↓reduceDIte, hmin, hmax]
            exact (hedges_mem v u).mpr ⟨Graph.mem_distinctVertices.mpr (hSV v hvS),
              Graph.mem_distinctVertices.mpr (hSV u huS), hgt, hScl hvS huS huv.symm⟩
        have hpair_inj : Set.InjOn pairOf (S.powersetCard 2 : Set (Finset ℕ)) := by
          intro P₁ hP₁ P₂ hP₂ heq
          obtain ⟨u₁, v₁, huv₁, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP₁).2
          obtain ⟨u₂, v₂, huv₂, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP₂).2
          have hne₁ : ({u₁, v₁} : Finset ℕ).Nonempty := ⟨u₁, by simp⟩
          have hne₂ : ({u₂, v₂} : Finset ℕ).Nonempty := ⟨u₂, by simp⟩
          simp only [pairOf, hne₁, hne₂, ↓reduceDIte, Prod.mk.injEq] at heq
          have hrec : ∀ a b : ℕ, a ≠ b →
              ({({a, b} : Finset ℕ).min' ⟨a, by simp⟩,
                ({a, b} : Finset ℕ).max' ⟨a, by simp⟩} : Finset ℕ) = {a, b} := by
            intro a b hab
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · have h1 : ({a, b} : Finset ℕ).min' ⟨a, by simp⟩ = a :=
                le_antisymm (Finset.min'_le _ _ (by simp))
                  (Finset.le_min' _ _ _ fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> omega)
              have h2 : ({a, b} : Finset ℕ).max' ⟨a, by simp⟩ = b :=
                le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> omega)
                  (Finset.le_max' _ _ (by simp))
              rw [h1, h2]
            · have h1 : ({a, b} : Finset ℕ).min' ⟨a, by simp⟩ = b :=
                le_antisymm (Finset.min'_le _ _ (by simp))
                  (Finset.le_min' _ _ _ fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> omega)
              have h2 : ({a, b} : Finset ℕ).max' ⟨a, by simp⟩ = a :=
                le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> omega)
                  (Finset.le_max' _ _ (by simp))
              rw [h1, h2, Finset.pair_comm]
          rw [← hrec u₁ v₁ huv₁, ← hrec u₂ v₂ huv₂, heq.1, heq.2]
        have hcard_le : (S.powersetCard 2).card ≤ edges.toFinset.card :=
          Finset.card_le_card_of_injOn pairOf hpair_mem hpair_inj
        rw [Finset.card_powersetCard, hScard, List.toFinset_card_of_nodup hedges_nodup] at hcard_le
        dsimp only [m] at hmb
        rw [hb_eq, hk_m] at hmb
        omega
    · rintro ⟨_, σ, h1, _, hinj1, _, _⟩
      have h0 : σ 0 < 1 := h1 0 (by simp)
      have h1' : σ 1 < 1 := h1 1 (by simp)
      have hne := hinj1 0 (by simp) 1 (by simp) (by decide)
      omega
  · push Not at hbad
    obtain ⟨hk_le_n, hb_le_m⟩ := hbad
    have hcond : (decide (n < k) || decide (m < b)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk_m : k = x.m := by rw [hk_eq] at hk_le_n ⊢; omega
    set D := n + m
    have hD_def : D = n + m := rfl
    set bb1 := ((List.range D).filter fun t ↦
      (decide (k ≤ t) && decide (t < k + b)) || decide (n + b ≤ t)).map bbTask
    set bb2 := ((List.range D).filter fun t ↦
      decide (t < k) || (decide (k + b ≤ t) && decide (t < n + b))).map bbTask
    set tasks1 := bb1 ++ vs.map vertTask
    set tasks2 := bb2 ++ edges.map fun e ↦ edgeTask e.1 e.2
    set bbPrec := (List.range (D - 1)).map fun t ↦ (bbTask t, bbTask (t + 1))
    set vePrec := edges.flatMap fun e ↦
      [(vertTask e.1, edgeTask e.1 e.2), (vertTask e.2, edgeTask e.1 e.2)]
    have hout : cliqueToPCS x = ⟨tasks1, tasks2, bbPrec ++ vePrec, D⟩ := by
      unfold cliqueToPCS; dsimp only
      change (if (decide (n < k) || decide (m < b)) = true then _ else _) = _
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hout, mem_Clique_iff, mem_PCS_iff]
    have hbb1_mem : ∀ t, bbTask t ∈ bb1 ↔ t < D ∧ ((k ≤ t ∧ t < k + b) ∨ n + b ≤ t) := by
      intro t
      simp only [bb1, List.mem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨t', ht', heq⟩; rw [← bbTask_injective heq]; exact ht'
      · intro ht; exact ⟨t, ht, rfl⟩
    have hbb2_mem : ∀ t, bbTask t ∈ bb2 ↔ t < D ∧ (t < k ∨ (k + b ≤ t ∧ t < n + b)) := by
      intro t
      simp only [bb2, List.mem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨t', ht', heq⟩; rw [← bbTask_injective heq]; exact ht'
      · intro ht; exact ⟨t, ht, rfl⟩
    have hdisj : ∀ z, ¬ (z ∈ tasks1 ∧ z ∈ tasks2) := by
      rintro z ⟨h1, h2⟩
      rcases List.mem_append.mp h1 with hb1 | hv1 <;> rcases List.mem_append.mp h2 with hb2 | he2
      · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hb1
        obtain ⟨t₂, _, heq⟩ := List.mem_map.mp hb2
        have h1' := (hbb1_mem t₁).mp hb1
        have h2' := (hbb2_mem t₁).mp hb2
        omega
      · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hb1
        obtain ⟨e, _, heq⟩ := List.mem_map.mp he2
        exact bbTask_ne_edgeTask t₁ e.1 e.2 heq.symm
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv1
        obtain ⟨t₂, _, heq⟩ := List.mem_map.mp hb2
        exact bbTask_ne_vertTask t₂ v heq
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv1
        obtain ⟨e, _, heq⟩ := List.mem_map.mp he2
        exact vertTask_ne_edgeTask v e.1 e.2 heq.symm
    constructor
    · rintro ⟨S, hSV, hScl, hScard⟩
      refine ⟨hdisj, ?_⟩
      -- Partition `vs` into `S` (`k` elements) and `vs \ S` (`n - k` elements), and `edges` into
      -- clique edges (`b` elements) and remaining edges (`m - b` elements).
      let vsIn : Finset ℕ := S
      let vsOut : Finset ℕ := vs.toFinset \ S
      have hSsub : S ⊆ vs.toFinset := fun v hv ↦
        List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr (hSV v hv))
      have hcard_vsIn : vsIn.card = k := by rw [hScard, hk_m]
      have hcard_vsOut : vsOut.card = n - k := by
        rw [Finset.card_sdiff_of_subset hSsub,
          List.toFinset_card_of_nodup x.graph.nodup_distinctVertices, hScard, hk_m]
      let eqIn : vsIn ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_vsIn])
      let eqOut : vsOut ≃ Fin (n - k) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_vsOut])
      let eIn : Finset (ℕ × ℕ) := edges.toFinset.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S
      let eOut : Finset (ℕ × ℕ) := edges.toFinset \ eIn
      have heIn_card : eIn.card = b := by
        -- Bijection between `eIn` and `S.powersetCard 2`:
        have hbij : eIn.card = (S.powersetCard 2).card := by
          refine Finset.card_bij (fun e _ ↦ ({e.1, e.2} : Finset ℕ)) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter, List.mem_toFinset] at he
            obtain ⟨_, _, hlt, _⟩ := (hedges_mem e.1 e.2).mp he.1
            rw [Finset.mem_powersetCard]
            exact ⟨fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> tauto,
              Finset.card_pair (Nat.ne_of_lt hlt)⟩
          · intro e₁ he₁ e₂ he₂ heq
            rw [Finset.mem_filter, List.mem_toFinset] at he₁ he₂
            have hlt₁ := ((hedges_mem e₁.1 e₁.2).mp he₁.1).2.2.1
            have hlt₂ := ((hedges_mem e₂.1 e₂.2).mp he₂.1).2.2.1
            have h1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset ℕ) := heq ▸ by simp
            have h2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset ℕ) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
            · omega
            · exact Prod.ext h1a h2b
            · omega
            · omega
          · intro P hP
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
            have hPsub := (Finset.mem_powersetCard.mp hP).1
            have huS : u ∈ S := hPsub (by simp)
            have hvS : v ∈ S := hPsub (by simp)
            rcases lt_or_gt_of_ne huv with hlt | hgt
            · refine ⟨(u, v), ?_, rfl⟩
              rw [Finset.mem_filter, List.mem_toFinset]
              exact ⟨(hedges_mem u v).mpr ⟨Graph.mem_distinctVertices.mpr (hSV u huS),
                Graph.mem_distinctVertices.mpr (hSV v hvS), hlt, hScl huS hvS huv⟩, huS, hvS⟩
            · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩
              rw [Finset.mem_filter, List.mem_toFinset]
              exact ⟨(hedges_mem v u).mpr ⟨Graph.mem_distinctVertices.mpr (hSV v hvS),
                Graph.mem_distinctVertices.mpr (hSV u huS), hgt, hScl hvS huS huv.symm⟩, hvS, huS⟩
        rw [hbij, Finset.card_powersetCard, hScard, hb_eq, hk_m]
      have heOut_card : eOut.card = m - b := by
        have hsub : eIn ⊆ edges.toFinset := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hedges_nodup, heIn_card]
      let eqEIn : eIn ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, heIn_card])
      let eqEOut : eOut ≃ Fin (m - b) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, heOut_card])
      let σ : ℕ → ℕ := fun z ↦
        if z % 3 = 0 then z / 3
        else if z % 3 = 1 then
          let v := z / 3
          if hv : v ∈ vsIn then (eqIn ⟨v, hv⟩).1
          else if hv' : v ∈ vsOut then k + b + (eqOut ⟨v, hv'⟩).1
          else 0
        else
          let e := Nat.unpair (z / 3)
          if he : e ∈ eIn then k + (eqEIn ⟨e, he⟩).1
          else if he' : e ∈ eOut then n + b + (eqEOut ⟨e, he'⟩).1
          else 0
      have hσ_bb : ∀ t, σ (bbTask t) = t := fun t ↦ by
        have hm : bbTask t % 3 = 0 := by unfold bbTask; omega
        have hd : bbTask t / 3 = t := by unfold bbTask; omega
        simp [σ, hm, hd]
      have hσ_vert_in : ∀ (v : ℕ) (hv : v ∈ vsIn), σ (vertTask v) = (eqIn ⟨v, hv⟩).1 := by
        intro v hv
        have hm : vertTask v % 3 = 1 := by unfold vertTask; omega
        have hd : vertTask v / 3 = v := by unfold vertTask; omega
        simp [σ, hm, hd, hv]
      have hσ_vert_out : ∀ (v : ℕ) (hv : v ∈ vsOut),
          σ (vertTask v) = k + b + (eqOut ⟨v, hv⟩).1 := by
        intro v hv
        have hm : vertTask v % 3 = 1 := by unfold vertTask; omega
        have hd : vertTask v / 3 = v := by unfold vertTask; omega
        have hnot : v ∉ vsIn := (Finset.mem_sdiff.mp hv).2
        simp [σ, hm, hd, hnot, hv]
      have hσ_edge_in : ∀ (u v : ℕ) (he : (u, v) ∈ eIn),
          σ (edgeTask u v) = k + (eqEIn ⟨(u, v), he⟩).1 := by
        intro u v he
        have hm0 : edgeTask u v % 3 ≠ 0 := by unfold edgeTask; omega
        have hm1 : edgeTask u v % 3 ≠ 1 := by unfold edgeTask; omega
        have hd : edgeTask u v / 3 = Nat.pair u v := by unfold edgeTask; omega
        simp [σ, hm0, hm1, hd, Nat.unpair_pair, he]
      have hσ_edge_out : ∀ (u v : ℕ) (he : (u, v) ∈ eOut),
          σ (edgeTask u v) = n + b + (eqEOut ⟨(u, v), he⟩).1 := by
        intro u v he
        have hm0 : edgeTask u v % 3 ≠ 0 := by unfold edgeTask; omega
        have hm1 : edgeTask u v % 3 ≠ 1 := by unfold edgeTask; omega
        have hd : edgeTask u v / 3 = Nat.pair u v := by unfold edgeTask; omega
        have hnot : (u, v) ∉ eIn := (Finset.mem_sdiff.mp he).2
        simp [σ, hm0, hm1, hd, Nat.unpair_pair, hnot, he]
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hb1 | hv1
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb1
          rw [hσ_bb]; exact List.mem_range.mp (List.mem_filter.mp ht).1
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv1
          by_cases hvS : v ∈ vsIn
          · rw [hσ_vert_in v hvS]; have := (eqIn ⟨v, hvS⟩).2; dsimp only; omega
          · have hvO : v ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv, hvS⟩
            rw [hσ_vert_out v hvO]; have := (eqOut ⟨v, hvO⟩).2; dsimp only; omega
      · intro z hz
        rcases List.mem_append.mp hz with hb2 | he2
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb2
          rw [hσ_bb]; exact List.mem_range.mp (List.mem_filter.mp ht).1
        · obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp he2
          by_cases heI : (u, v) ∈ eIn
          · rw [hσ_edge_in u v heI]; have := (eqEIn ⟨(u, v), heI⟩).2; dsimp only; omega
          · have heO : (u, v) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, heI⟩
            rw [hσ_edge_out u v heO]; have := (eqEOut ⟨(u, v), heO⟩).2; dsimp only; omega
      · intro z₁ hz₁ z₂ hz₂ hne heq
        rcases List.mem_append.mp hz₁ with hb1 | hv1 <;>
          rcases List.mem_append.mp hz₂ with hb2 | hv2
        · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hb1
          obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hb2
          rw [hσ_bb, hσ_bb] at heq; exact hne (congrArg bbTask heq)
        · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hb1
          obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hv2
          have ht₁ := (hbb1_mem t₁).mp hb1
          rw [hσ_bb] at heq
          by_cases hvS : v₂ ∈ vsIn
          · rw [hσ_vert_in v₂ hvS] at heq; have := (eqIn ⟨v₂, hvS⟩).2; omega
          · have hvO : v₂ ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv₂, hvS⟩
            rw [hσ_vert_out v₂ hvO] at heq; have := (eqOut ⟨v₂, hvO⟩).2; omega
        · obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hb2
          have ht₂ := (hbb1_mem t₂).mp hb2
          rw [hσ_bb] at heq
          by_cases hvS : v₁ ∈ vsIn
          · rw [hσ_vert_in v₁ hvS] at heq; have := (eqIn ⟨v₁, hvS⟩).2; omega
          · have hvO : v₁ ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv₁, hvS⟩
            rw [hσ_vert_out v₁ hvO] at heq; have := (eqOut ⟨v₁, hvO⟩).2; omega
        · obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hv2
          by_cases h1S : v₁ ∈ vsIn <;> by_cases h2S : v₂ ∈ vsIn
          · rw [hσ_vert_in v₁ h1S, hσ_vert_in v₂ h2S] at heq
            exact hne (congrArg vertTask (congrArg Subtype.val (eqIn.injective (Fin.ext heq))))
          · have h2O : v₂ ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv₂, h2S⟩
            rw [hσ_vert_in v₁ h1S, hσ_vert_out v₂ h2O] at heq
            have := (eqIn ⟨v₁, h1S⟩).2; omega
          · have h1O : v₁ ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv₁, h1S⟩
            rw [hσ_vert_out v₁ h1O, hσ_vert_in v₂ h2S] at heq
            have := (eqIn ⟨v₂, h2S⟩).2; omega
          · have h1O : v₁ ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv₁, h1S⟩
            have h2O : v₂ ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv₂, h2S⟩
            rw [hσ_vert_out v₁ h1O, hσ_vert_out v₂ h2O] at heq
            have hfin : eqOut ⟨v₁, h1O⟩ = eqOut ⟨v₂, h2O⟩ := Fin.ext (by omega)
            exact hne (congrArg vertTask (congrArg Subtype.val (eqOut.injective hfin)))
      · intro z₁ hz₁ z₂ hz₂ hne heq
        rcases List.mem_append.mp hz₁ with hb1 | he1 <;>
          rcases List.mem_append.mp hz₂ with hb2 | he2
        · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hb1
          obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hb2
          rw [hσ_bb, hσ_bb] at heq; exact hne (congrArg bbTask heq)
        · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hb1
          obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp he2
          have ht₁ := (hbb2_mem t₁).mp hb1
          rw [hσ_bb] at heq
          by_cases heI : (u, v) ∈ eIn
          · rw [hσ_edge_in u v heI] at heq; have := (eqEIn ⟨(u, v), heI⟩).2; omega
          · have heO : (u, v) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, heI⟩
            rw [hσ_edge_out u v heO] at heq; have := (eqEOut ⟨(u, v), heO⟩).2; omega
        · obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp he1
          obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hb2
          have ht₂ := (hbb2_mem t₂).mp hb2
          rw [hσ_bb] at heq
          by_cases heI : (u, v) ∈ eIn
          · rw [hσ_edge_in u v heI] at heq; have := (eqEIn ⟨(u, v), heI⟩).2; omega
          · have heO : (u, v) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, heI⟩
            rw [hσ_edge_out u v heO] at heq; have := (eqEOut ⟨(u, v), heO⟩).2; omega
        · obtain ⟨⟨u₁, v₁⟩, he₁, rfl⟩ := List.mem_map.mp he1
          obtain ⟨⟨u₂, v₂⟩, he₂, rfl⟩ := List.mem_map.mp he2
          by_cases h1I : (u₁, v₁) ∈ eIn <;> by_cases h2I : (u₂, v₂) ∈ eIn
          · rw [hσ_edge_in u₁ v₁ h1I, hσ_edge_in u₂ v₂ h2I] at heq
            have hfin : eqEIn ⟨(u₁, v₁), h1I⟩ = eqEIn ⟨(u₂, v₂), h2I⟩ := Fin.ext (by omega)
            have hpeq := congrArg Subtype.val (eqEIn.injective hfin)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
            exact hne rfl
          · have h2O : (u₂, v₂) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he₂, h2I⟩
            rw [hσ_edge_in u₁ v₁ h1I, hσ_edge_out u₂ v₂ h2O] at heq
            have := (eqEIn ⟨(u₁, v₁), h1I⟩).2; omega
          · have h1O : (u₁, v₁) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he₁, h1I⟩
            rw [hσ_edge_out u₁ v₁ h1O, hσ_edge_in u₂ v₂ h2I] at heq
            have := (eqEIn ⟨(u₂, v₂), h2I⟩).2; omega
          · have h1O : (u₁, v₁) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he₁, h1I⟩
            have h2O : (u₂, v₂) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he₂, h2I⟩
            rw [hσ_edge_out u₁ v₁ h1O, hσ_edge_out u₂ v₂ h2O] at heq
            have hfin : eqEOut ⟨(u₁, v₁), h1O⟩ = eqEOut ⟨(u₂, v₂), h2O⟩ := Fin.ext (by omega)
            have hpeq := congrArg Subtype.val (eqEOut.injective hfin)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
            exact hne rfl
      · intro p hp _ _
        rcases List.mem_append.mp hp with hbb | hve
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hbb
          rw [hσ_bb, hσ_bb]; omega
        · obtain ⟨⟨u, v⟩, he, hmem⟩ := List.mem_flatMap.mp hve
          have ⟨hu_vs, hv_vs, _, _⟩ := (hedges_mem u v).mp he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · by_cases heI : (u, v) ∈ eIn
            · have huS : u ∈ vsIn := (Finset.mem_filter.mp heI).2.1
              rw [hσ_vert_in u huS, hσ_edge_in u v heI]
              have := (eqIn ⟨u, huS⟩).2; omega
            · have heO : (u, v) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, heI⟩
              rw [hσ_edge_out u v heO]
              by_cases huS : u ∈ vsIn
              · rw [hσ_vert_in u huS]; have := (eqIn ⟨u, huS⟩).2; omega
              · have huO : u ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hu_vs, huS⟩
                rw [hσ_vert_out u huO]; have := (eqOut ⟨u, huO⟩).2; omega
          · by_cases heI : (u, v) ∈ eIn
            · have hvS : v ∈ vsIn := (Finset.mem_filter.mp heI).2.2
              rw [hσ_vert_in v hvS, hσ_edge_in u v heI]
              have := (eqIn ⟨v, hvS⟩).2; omega
            · have heO : (u, v) ∈ eOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, heI⟩
              rw [hσ_edge_out u v heO]
              by_cases hvS : v ∈ vsIn
              · rw [hσ_vert_in v hvS]; have := (eqIn ⟨v, hvS⟩).2; omega
              · have hvO : v ∈ vsOut := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv_vs, hvS⟩
                rw [hσ_vert_out v hvO]; have := (eqOut ⟨v, hvO⟩).2; omega
    · rintro ⟨_, σ, h1_lt, h2_lt, hinj1, hinj2, hprec⟩
      -- Every `bbTask t` (`t < D`) belongs to `tasks1 ∪ tasks2`:
      have hbb_mem : ∀ t < D, bbTask t ∈ tasks1 ∨ bbTask t ∈ tasks2 := fun t ht ↦ by
        by_cases hcase : (k ≤ t ∧ t < k + b) ∨ n + b ≤ t
        · exact Or.inl (List.mem_append_left _ ((hbb1_mem t).mpr ⟨ht, hcase⟩))
        · exact Or.inr (List.mem_append_left _ ((hbb2_mem t).mpr ⟨ht, by omega⟩))
      -- Pin `σ (bbTask t) = t` for every `t < D`:
      have hbb_lt : ∀ t < D, σ (bbTask t) < D := fun t ht ↦ by
        rcases hbb_mem t ht with h | h
        · exact h1_lt _ h
        · exact h2_lt _ h
      have hbb_step : ∀ t, t + 1 < D → σ (bbTask t) < σ (bbTask (t + 1)) := fun t ht ↦
        hprec (bbTask t, bbTask (t + 1))
          (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩))
          (hbb_mem t (by omega)) (hbb_mem (t + 1) ht)
      have hbb_ge : ∀ t < D, t ≤ σ (bbTask t) := fun t ht ↦ by
        induction t with
        | zero => omega
        | succ t ih => have := ih (by omega); have := hbb_step t ht; omega
      have hbb_le : ∀ d, ∀ t, t + d < D → σ (bbTask t) + d ≤ σ (bbTask (t + d)) := by
        intro d
        induction d with
        | zero => intro t _; simp only [Nat.add_zero, le_refl]
        | succ d ih =>
          intro t htd
          have h1 := ih t (by omega)
          have h2 := hbb_step (t + d) (by omega)
          have heq : t + (d + 1) = t + d + 1 := by omega
          rw [heq]; omega
      have hbb_pin : ∀ t < D, σ (bbTask t) = t := fun t ht ↦ by
        have hlo := hbb_ge t ht
        have hhi := hbb_le (D - 1 - t) t (by omega)
        have hlast := hbb_lt (t + (D - 1 - t)) (by omega)
        omega
      -- Every vertex task avoids `[k, k+b)` and `[n+b, D)`:
      have hvert_slot : ∀ v ∈ vs, σ (vertTask v) < k ∨
          (k + b ≤ σ (vertTask v) ∧ σ (vertTask v) < n + b) := by
        intro v hv
        have hm1 : vertTask v ∈ tasks1 := List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
        have hlt := h1_lt _ hm1
        by_contra hnot
        have hblk : (k ≤ σ (vertTask v) ∧ σ (vertTask v) < k + b) ∨ n + b ≤ σ (vertTask v) := by
          omega
        have hbb1 : bbTask (σ (vertTask v)) ∈ tasks1 :=
          List.mem_append_left _ ((hbb1_mem _).mpr ⟨hlt, hblk⟩)
        exact hinj1 _ hm1 _ hbb1 (bbTask_ne_vertTask _ _).symm (hbb_pin _ hlt).symm
      -- Every edge task avoids `[0, k)` and `[k+b, n+b)`:
      have hedge_slot : ∀ e ∈ edges,
          (k ≤ σ (edgeTask e.1 e.2) ∧ σ (edgeTask e.1 e.2) < k + b) ∨
          (n + b ≤ σ (edgeTask e.1 e.2) ∧ σ (edgeTask e.1 e.2) < D) := by
        intro e he
        have hm2 : edgeTask e.1 e.2 ∈ tasks2 :=
          List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        have hlt : σ (edgeTask e.1 e.2) < D := h2_lt _ hm2
        by_contra hnot
        have hblk : σ (edgeTask e.1 e.2) < k ∨
            (k + b ≤ σ (edgeTask e.1 e.2) ∧ σ (edgeTask e.1 e.2) < n + b) := by omega
        have hbb2 : bbTask (σ (edgeTask e.1 e.2)) ∈ tasks2 :=
          List.mem_append_left _ ((hbb2_mem _).mpr ⟨hlt, hblk⟩)
        exact hinj2 _ hm2 _ hbb2 (bbTask_ne_edgeTask _ _ _).symm (hbb_pin _ hlt).symm
      -- Extract the early vertex set `S` (`card = k`) and early edge set `F` (`card = b`):
      let S : Finset ℕ := vs.toFinset.filter fun v ↦ σ (vertTask v) < k
      let S_late : Finset ℕ := vs.toFinset.filter fun v ↦ ¬ (σ (vertTask v) < k)
      have hS_card : S.card = k := by
        have hsum : S.card + S_late.card = n := by
          have h1 := Finset.card_filter_add_card_filter_not (s := vs.toFinset)
            (p := fun v ↦ σ (vertTask v) < k)
          rw [List.toFinset_card_of_nodup x.graph.nodup_distinctVertices] at h1
          exact h1
        have hS_le : S.card ≤ k := by
          have hinj : Set.InjOn (fun v ↦ σ (vertTask v)) (S : Set ℕ) := by
            intro v₁ hv₁ v₂ hv₂ heq
            by_contra hne
            have h1 := List.mem_toFinset.mp (Finset.mem_filter.mp hv₁).1
            have h2 := List.mem_toFinset.mp (Finset.mem_filter.mp hv₂).1
            exact hinj1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨v₁, h1, rfl⟩))
              _ (List.mem_append_right _ (List.mem_map.mpr ⟨v₂, h2, rfl⟩))
              (fun h ↦ hne (vertTask_injective h)) heq
          have himg : S.image (fun v ↦ σ (vertTask v)) ⊆ Finset.range k := fun t ht ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          simpa [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_le_card himg
        have hSlate_le : S_late.card ≤ n - k := by
          have hinj : Set.InjOn (fun v ↦ σ (vertTask v) - (k + b)) (S_late : Set ℕ) := by
            intro v₁ hv₁ v₂ hv₂ heq
            dsimp only at heq
            have h1 := List.mem_toFinset.mp (Finset.mem_filter.mp hv₁).1
            have h2 := List.mem_toFinset.mp (Finset.mem_filter.mp hv₂).1
            have hn1 := (Finset.mem_filter.mp hv₁).2
            have hn2 := (Finset.mem_filter.mp hv₂).2
            have hs1 := (hvert_slot v₁ h1).resolve_left hn1
            have hs2 := (hvert_slot v₂ h2).resolve_left hn2
            by_contra hne
            exact hinj1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨v₁, h1, rfl⟩))
              _ (List.mem_append_right _ (List.mem_map.mpr ⟨v₂, h2, rfl⟩))
              (fun h ↦ hne (vertTask_injective h)) (by omega)
          have himg : S_late.image (fun v ↦ σ (vertTask v) - (k + b)) ⊆ Finset.range (n - k) := by
            intro t ht
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
            have h1 := List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
            have hs := (hvert_slot v h1).resolve_left (Finset.mem_filter.mp hv).2
            exact Finset.mem_range.mpr (by omega)
          simpa [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_le_card himg
        omega
      let F : Finset (ℕ × ℕ) := edges.toFinset.filter fun e ↦ σ (edgeTask e.1 e.2) < k + b
      let F_late : Finset (ℕ × ℕ) := edges.toFinset.filter fun e ↦ ¬ (σ (edgeTask e.1 e.2) < k + b)
      have hF_card : F.card = b := by
        have hsum : F.card + F_late.card = m := by
          simpa [F, F_late, m, List.toFinset_card_of_nodup hedges_nodup] using
            Finset.card_filter_add_card_filter_not (s := edges.toFinset)
              (p := fun e ↦ σ (edgeTask e.1 e.2) < k + b)
        have hF_le : F.card ≤ b := by
          have hinj : Set.InjOn (fun e : ℕ × ℕ ↦ σ (edgeTask e.1 e.2) - k) (F : Set (ℕ × ℕ)) := by
            intro e₁ he₁ e₂ he₂ heq
            dsimp only at heq
            have h1 := List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
            have h2 := List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
            have hs1 := (hedge_slot e₁ h1).resolve_right
              (by have := (Finset.mem_filter.mp he₁).2; omega)
            have hs2 := (hedge_slot e₂ h2).resolve_right
              (by have := (Finset.mem_filter.mp he₂).2; omega)
            by_contra hne
            exact hinj2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨e₁, h1, rfl⟩))
              _ (List.mem_append_right _ (List.mem_map.mpr ⟨e₂, h2, rfl⟩))
              (fun h ↦ hne (Prod.ext (edgeTask_injective h).1 (edgeTask_injective h).2))
              (by omega)
          have himg : F.image (fun e : ℕ × ℕ ↦ σ (edgeTask e.1 e.2) - k) ⊆ Finset.range b := by
            intro t ht
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
            have hlt := (Finset.mem_filter.mp he).2
            have hs :=
              (hedge_slot e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).resolve_right
                (by omega)
            exact Finset.mem_range.mpr (by omega)
          simpa [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_le_card himg
        have hFlate_le : F_late.card ≤ m - b := by
          have hinj : Set.InjOn (fun e : ℕ × ℕ ↦ σ (edgeTask e.1 e.2) - (n + b))
              (F_late : Set (ℕ × ℕ)) := by
            intro e₁ he₁ e₂ he₂ heq
            dsimp only at heq
            have h1 := List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
            have h2 := List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
            have hn1 := (Finset.mem_filter.mp he₁).2
            have hn2 := (Finset.mem_filter.mp he₂).2
            have hs1 := (hedge_slot e₁ h1).resolve_left (by omega)
            have hs2 := (hedge_slot e₂ h2).resolve_left (by omega)
            by_contra hne
            exact hinj2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨e₁, h1, rfl⟩))
              _ (List.mem_append_right _ (List.mem_map.mpr ⟨e₂, h2, rfl⟩))
              (fun h ↦ hne (Prod.ext (edgeTask_injective h).1 (edgeTask_injective h).2))
              (by omega)
          have himg : F_late.image (fun e : ℕ × ℕ ↦ σ (edgeTask e.1 e.2) - (n + b)) ⊆
              Finset.range (m - b) := by
            intro t ht
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
            have h1 := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
            have hs := (hedge_slot e h1).resolve_left
              (by have := (Finset.mem_filter.mp he).2; omega)
            exact Finset.mem_range.mpr (by omega)
          simpa [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_le_card himg
        omega
      -- Every edge `e ∈ F` has both endpoints in `S`:
      have hF_in_S : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S := by
        intro e he
        have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
        have hlt := (Finset.mem_filter.mp he).2
        obtain ⟨hu_vs, hv_vs, _, _⟩ := (hedges_mem e.1 e.2).mp hmem
        have hp1 : σ (vertTask e.1) < σ (edgeTask e.1 e.2) :=
          hprec (vertTask e.1, edgeTask e.1 e.2)
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hmem, by simp⟩))
            (Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e.1, hu_vs, rfl⟩)))
            (Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨e, hmem, rfl⟩)))
        have hp2 : σ (vertTask e.2) < σ (edgeTask e.1 e.2) :=
          hprec (vertTask e.2, edgeTask e.1 e.2)
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hmem, by simp⟩))
            (Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e.2, hv_vs, rfl⟩)))
            (Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨e, hmem, rfl⟩)))
        have hsu := hvert_slot e.1 hu_vs
        have hsv := hvert_slot e.2 hv_vs
        exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_vs, by omega⟩,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_vs, by omega⟩⟩
      -- Map `F` injectively into `S.powersetCard 2`; equal cardinality forces surjectivity!
      let toPair : ℕ × ℕ → Finset ℕ := fun e ↦ {e.1, e.2}
      have htoPair_sub : F.image toPair ⊆ S.powersetCard 2 := by
        intro P hP
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
        have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
        have hlt := ((hedges_mem e.1 e.2).mp hmem).2.2.1
        obtain ⟨huS, hvS⟩ := hF_in_S e he
        rw [Finset.mem_powersetCard]
        exact ⟨fun z hz ↦ (by
          simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption), Finset.card_pair (Nat.ne_of_lt hlt)⟩
      have htoPair_inj : Set.InjOn toPair (F : Set (ℕ × ℕ)) := by
        intro e₁ he₁ e₂ he₂ heq
        have hlt₁ :=
          ((hedges_mem e₁.1 e₁.2).mp (List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1)).2.2.1
        have hlt₂ :=
          ((hedges_mem e₂.1 e₂.2).mp (List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1)).2.2.1
        dsimp only [toPair] at heq
        have h1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset ℕ) := by rw [← heq]; simp
        have h2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · omega
        · exact Prod.ext h1a h2b
        · omega
        · omega
      have htoPair_eq : F.image toPair = S.powersetCard 2 := by
        refine Finset.eq_of_subset_of_card_le htoPair_sub ?_
        rw [Finset.card_image_of_injOn htoPair_inj, hF_card, Finset.card_powersetCard,
          hS_card, hb_eq]
      refine ⟨S, fun v hv ↦ Graph.mem_distinctVertices.mp (List.mem_toFinset.mp
        (Finset.mem_filter.mp hv).1), fun u hu v hv huv ↦ ?_, by rw [hS_card, hk_m]⟩
      have hpair_mem : ({u, v} : Finset ℕ) ∈ F.image toPair := by
        rw [htoPair_eq, Finset.mem_powersetCard]
        exact ⟨fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_coe.mp hu
            · exact Finset.mem_coe.mp hv,
          Finset.card_pair huv⟩
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hpair_mem
      have hadj :=
        ((hedges_mem e.1 e.2).mp (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).2.2.2
      dsimp only [toPair] at heq
      have h1 : u ∈ ({e.1, e.2} : Finset ℕ) := by rw [heq]; simp
      have h2 : v ∈ ({e.1, e.2} : Finset ℕ) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (huv rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (huv rfl).elim

private theorem computableInPolyTime_bbTask_unary :
    ComputableInPolyTime bbTask encUnary encNat := by
  unfold bbTask
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
    ComputableInPolyTime.unary_to_binary

private theorem computableInPolyTime_vertTask :
    ComputableInPolyTime vertTask encNat encNat := by
  unfold vertTask
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) ComputableInPolyTime.id')
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_edgeTask :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ edgeTask p.1 p.2) (encPair encNat encNat) encNat := by
  unfold edgeTask
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ pcsPairCodec p)
      (encPair encNat encNat) encNat := by
    unfold pcsPairCodec; fun_prop
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hpair)
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_chooseTwoList :
    ComputableInPolyTime chooseTwoList encUnary encUnary := by
  unfold chooseTwoList
  refine (ComputableInPolyTime.length_list encUnary).comp ?_
  refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
  exact ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)

private theorem computableInPolyTime_cliqueToPCS :
    ComputableInPolyTime cliqueToPCS encCliqueInstance encPCSInstance := by
  have hvs : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (ComputableInPolyTime.length_list encNat).comp hvs
  have hk : ComputableInPolyTime
      (fun x : CliqueInstance ↦ pcsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)
      encCliqueInstance encUnary :=
    computableInPolyTime_pcsCapBinaryToUnary
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)) (by fun_prop)
  have hb : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        chooseTwoList (pcsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.m))
      encCliqueInstance encUnary := computableInPolyTime_chooseTwoList.comp hk
  have hedges : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        x.graph.distinctVertices.flatMap fun u ↦
          (x.graph.distinctVertices.filter fun v ↦
            decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hvs ?_
    have hfilt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ ↦
          p.1.graph.distinctVertices.filter fun v ↦ decide (p.2 < v) && p.1.graph.adjBool p.2 v)
        (encPair encCliqueInstance encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hvs.comp (ComputableInPolyTime.fst _ _)) ?_
      have hlt : ComputableInPolyTime
          (fun q : (CliqueInstance × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
          (encPair (encPair encCliqueInstance encNat) encNat) encBool :=
        ComputableInPolyTime.binary_lt'
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      have hadj : ComputableInPolyTime
          (fun q : (CliqueInstance × ℕ) × ℕ ↦ q.1.1.graph.adjBool q.1.2 q.2)
          (encPair (encPair encCliqueInstance encNat) encNat) encBool :=
        Graph.computableInPolyTime_adjBool_comp
          (encCliqueInstance_graph_polyTime
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.bool_and.comp (hlt.prod hadj)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hm : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (x.graph.distinctVertices.flatMap fun u ↦
          (x.graph.distinctVertices.filter fun v ↦
            decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)).length)
      encCliqueInstance encUnary := (ComputableInPolyTime.length_list _).comp hedges
  have hcond : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        decide (x.graph.distinctVertices.length <
            pcsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.m) ||
        decide ((x.graph.distinctVertices.flatMap fun u ↦
          (x.graph.distinctVertices.filter fun v ↦
            decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)).length <
            chooseTwoList (pcsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)))
      encCliqueInstance encBool :=
    ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.unary_lt' hn hk).prod (ComputableInPolyTime.unary_lt' hm hb))
  have hD : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        x.graph.distinctVertices.length +
          (x.graph.distinctVertices.flatMap fun u ↦
            (x.graph.distinctVertices.filter fun v ↦
              decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)).length)
      encCliqueInstance encUnary := ComputableInPolyTime.unary_add' hn hm
  have hrangeD := ComputableInPolyTime.range.comp hD
  have hbb1 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let vs := x.graph.distinctVertices
        let n := vs.length
        let k := pcsCapBinaryToUnary (n + 1) x.m
        let b := chooseTwoList k
        let edges := vs.flatMap fun u ↦
          (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
        ((List.range (n + edges.length)).filter fun t ↦
          (decide (k ≤ t) && decide (t < k + b)) || decide (n + b ≤ t)).map bbTask)
      encCliqueInstance (encList encNat) := by
    refine (ComputableInPolyTime.map computableInPolyTime_bbTask_unary).comp ?_
    refine ComputableInPolyTime.filterWithInput hrangeD ?_
    have hk1 := hk.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have hb1 := hb.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have hn1 := hn.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have ht1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ ↦ p.2)
        (encPair encCliqueInstance encUnary) encUnary :=
      ComputableInPolyTime.snd encCliqueInstance encUnary
    have h1 := ComputableInPolyTime.unary_le' hk1 ht1
    have h2 := ComputableInPolyTime.unary_lt' ht1 (ComputableInPolyTime.unary_add' hk1 hb1)
    have h3 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_add' hn1 hb1) ht1
    exact ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  have hbb2 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let vs := x.graph.distinctVertices
        let n := vs.length
        let k := pcsCapBinaryToUnary (n + 1) x.m
        let b := chooseTwoList k
        let edges := vs.flatMap fun u ↦
          (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
        ((List.range (n + edges.length)).filter fun t ↦
          decide (t < k) || (decide (k + b ≤ t) && decide (t < n + b))).map bbTask)
      encCliqueInstance (encList encNat) := by
    refine (ComputableInPolyTime.map computableInPolyTime_bbTask_unary).comp ?_
    refine ComputableInPolyTime.filterWithInput hrangeD ?_
    have hk1 := hk.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have hb1 := hb.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have hn1 := hn.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have ht1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ ↦ p.2)
        (encPair encCliqueInstance encUnary) encUnary :=
      ComputableInPolyTime.snd encCliqueInstance encUnary
    have h1 := ComputableInPolyTime.unary_lt' ht1 hk1
    have h2 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_add' hk1 hb1) ht1
    have h3 := ComputableInPolyTime.unary_lt' ht1 (ComputableInPolyTime.unary_add' hn1 hb1)
    exact ComputableInPolyTime.bool_or.comp
      (h1.prod (ComputableInPolyTime.bool_and.comp (h2.prod h3)))
  have ht1 := (ComputableInPolyTime.listAppend encNat).comp
    (hbb1.prod ((ComputableInPolyTime.map computableInPolyTime_vertTask).comp hvs))
  have ht2 := (ComputableInPolyTime.listAppend encNat).comp
    (hbb2.prod ((ComputableInPolyTime.map computableInPolyTime_edgeTask).comp hedges))
  have hbbPrec : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let vs := x.graph.distinctVertices
        let edges := vs.flatMap fun u ↦
          (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
        (List.range (vs.length + edges.length - 1)).map fun t ↦ (bbTask t, bbTask (t + 1)))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine (ComputableInPolyTime.map ?_).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub' hD (ComputableInPolyTime.const 1)))
    exact computableInPolyTime_bbTask_unary.prod
      (computableInPolyTime_bbTask_unary.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)))
  have hvePrec : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let vs := x.graph.distinctVertices
        let edges := vs.flatMap fun u ↦
          (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
        edges.flatMap fun e ↦
          [(vertTask e.1, edgeTask e.1 e.2), (vertTask e.2, edgeTask e.1 e.2)])
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hedges ?_
    have he := ComputableInPolyTime.snd encCliqueInstance (encPair encNat encNat)
    have hp1 := (computableInPolyTime_vertTask.comp
        ((ComputableInPolyTime.fst encNat encNat).comp he)).prod
      (computableInPolyTime_edgeTask.comp he)
    have hp2 := (computableInPolyTime_vertTask.comp
        ((ComputableInPolyTime.snd encNat encNat).comp he)).prod
      (computableInPolyTime_edgeTask.comp he)
    exact hp1.cons' (hp2.cons' (ComputableInPolyTime.const []))
  have hprec := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hbbPrec.prod hvePrec)
  have hmain := encPCSInstance_mk_polyTime ht1 ht2 hprec
    (ComputableInPolyTime.unary_to_binary.comp hD)
  have hite := ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.const (⟨[0, 1], [], [], 1⟩ : PCSInstance)) hmain
  have heq : (fun x : CliqueInstance ↦
      if (decide (x.graph.distinctVertices.length <
            pcsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.m) ||
          decide ((x.graph.distinctVertices.flatMap fun u ↦
            (x.graph.distinctVertices.filter fun v ↦
              decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)).length <
            chooseTwoList (pcsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.m))) = true
      then (⟨[0, 1], [], [], 1⟩ : PCSInstance)
      else
        let vs := x.graph.distinctVertices
        let n := vs.length
        let k := pcsCapBinaryToUnary (n + 1) x.m
        let b := chooseTwoList k
        let edges := vs.flatMap fun u ↦
          (vs.filter fun v ↦ decide (u < v) && x.graph.adjBool u v).map fun v ↦ (u, v)
        let D := n + edges.length
        ⟨((List.range D).filter fun t ↦
            (decide (k ≤ t) && decide (t < k + b)) || decide (n + b ≤ t)).map bbTask ++
            vs.map vertTask,
         ((List.range D).filter fun t ↦
            decide (t < k) || (decide (k + b ≤ t) && decide (t < n + b))).map bbTask ++
            edges.map fun e ↦ edgeTask e.1 e.2,
         (List.range (D - 1)).map (fun t ↦ (bbTask t, bbTask (t + 1))) ++
            edges.flatMap (fun e ↦
              [(vertTask e.1, edgeTask e.1 e.2), (vertTask e.2, edgeTask e.1 e.2)]),
         D⟩) = cliqueToPCS := by
    funext x; dsimp only [cliqueToPCS]
  rw [← heq]
  exact hite

/-- Two-dedicated-machine unit-time **Precedence-Constrained Scheduling** is `NP`-hard
(`paper.tex:866–876`). -/
theorem PrecedenceConstrainedScheduling_npHard :
    NPHard encPCSInstance PrecedenceConstrainedScheduling :=
  Clique_npHard.trans ⟨cliqueToPCS, computableInPolyTime_cliqueToPCS, cliqueToPCS_mem_iff⟩

end Papers.arxiv_2604_15274
