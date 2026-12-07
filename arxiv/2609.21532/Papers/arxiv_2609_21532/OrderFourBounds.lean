module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21532.Defs
public import Papers.arxiv_2609_21532.PowersAndOrbits

import Mathlib.Tactic.FinCases

/-!
# Order-`4` Bounds, Order-`3` Classification, and Appendix Table Witnesses

Formalization of the representative Latin squares, small-order classification, Line 151
discrepancy, class `c_{3.10}` / Algorithm 1 (`k = 0`) witness, and class `c_{4.2.12}` table
witness from `arXiv:2609.21532v1` (*Critical sets of Latin squares based on autoparatopisms*),
proved under standard Lean axioms inside `namespace Papers.arxiv_2609_21532`:

- Representative Latin squares `latinSquare3`, `latinSquare4_1`, `latinSquare4_2` (`Figure 1`).
- Exact evaluation `latinSquare4_1.scs = 5` and explicit counterexample
  `not_forall_scsTheta_le_scsOrder_four` to the Line 151 claim that Table 1 (`scsOrder n`)
  upper-bounds `scsTheta Θ L`.
- Complete classification `fin3Square` / `latinSquare_fin_three_mem` of all `12` order-`3` Latin
  squares on `Fin 3`.
- Class `c_{3.10}` (Table 10, line 1383): empty critical set witness (`scsTheta = lcsTheta = 0`),
  Type II `(123)` vs `(132)` convention note, and `alg1PosSizes ≠ alg1Sizes` witness for
  Algorithm 1 (`k = 0`).
- Class `c_{4.2.12}` (Table 7, line 1162): printed `(13)(24)` non-membership witness and verified
  repaired autoparatopism `theta4212Repair` with size-`1` critical set `{![0, 0, 0]}`.
- Class `c_{4.1.6}` (Table 5, line 972): proof that every `L ∈ fixedLatinSquares theta416` is
  paratopic to `latinSquare4_1` and has `L.scs = 5`, witnessing
  `scsThetaOrder 4 (theta416 ^ 0) <`
  `sInf ((scsTheta (theta416 ^ 0)) '' fixedLatinSquares theta416)`.
- Order-`3` Proposition 2.5 bound `scsThetaOrder_le_scsThetaOrder_pow_of_le_three`.

## Main declarations

- `Papers.arxiv_2609_21532.latinSquare3`, `Papers.arxiv_2609_21532.latinSquare4_1`,
  `Papers.arxiv_2609_21532.latinSquare4_2`.
- `Papers.arxiv_2609_21532.latinSquare4_1_scs_eq_five`,
  `Papers.arxiv_2609_21532.not_forall_scsTheta_le_scsOrder_four`.
- `Papers.arxiv_2609_21532.fin3Square`, `Papers.arxiv_2609_21532.fin3Square_apply`,
  `Papers.arxiv_2609_21532.latinSquare_fin_three_mem`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_scsThetaOrder_pow_of_le_three`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_inf'_pow_of_le_three`.
- `Papers.arxiv_2609_21532.theta310Printed`, `Papers.arxiv_2609_21532.theta310`,
  `Papers.arxiv_2609_21532.fixedLatinSquares_theta3_10`,
  `Papers.arxiv_2609_21532.thetaCriticalSets_theta3_10`,
  `Papers.arxiv_2609_21532.scsTheta_theta3_10`, `Papers.arxiv_2609_21532.lcsTheta_theta3_10`,
  `Papers.arxiv_2609_21532.alg1PosSizes_ne_alg1Sizes_theta3_10`.
- `Papers.arxiv_2609_21532.cycle0213`, `Papers.arxiv_2609_21532.theta4212Printed`,
  `Papers.arxiv_2609_21532.theta4212Repair`,
  `Papers.arxiv_2609_21532.criticalSet_theta4_2_12_repair`.
- `Papers.arxiv_2609_21532.cycle132`, `Papers.arxiv_2609_21532.theta416`,
  `Papers.arxiv_2609_21532.scsThetaOrder_lt_sInf_pow_image_theta416`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Line 151 (Table 1 upper-bound claim) and Figure 1 (`L_{4.1}`):
  `latinSquare4_1`, `latinSquare4_1_scs_eq_five`, `not_forall_scsTheta_le_scsOrder_four`.
- Proposition 2.5 (lines 151--155) and Table 5 (`c_{4.1.6}`, line 972):
  `scsThetaOrder_le_scsThetaOrder_pow_of_le_three`, `theta416`,
  `scsThetaOrder_lt_sInf_pow_image_theta416`.
- Algorithm 1 (`k = 0`) and Table 10 (`c_{3.10}`, line 1383):
  `latinSquare3`, `theta310Printed`, `theta3_10_printed_not_mem`, `theta310`,
  `fixedLatinSquares_theta3_10`, `isThetaCriticalSet_none_theta3_10`,
  `thetaCriticalSets_theta3_10`, `scsTheta_theta3_10`, `lcsTheta_theta3_10`,
  `alg1PosSizes_ne_alg1Sizes_theta3_10`.
- Table 7 (`c_{4.2.12}`, line 1162) and Figure 1
  (`L_{4.2}`): `latinSquare4_2`, `theta4212Printed`, `theta4_2_12_printed_not_mem`,
  `theta4212Repair`, `theta4_2_12_repair_mem_fixedLatinSquares`,
  `criticalSet_theta4_2_12_repair`.

## Formalization Notes

See `README.md#formalization-notes`:
- Line 151 fails at `n = 4` (`not_forall_scsTheta_le_scsOrder_four`).
- Proposition 2.5's order-level deduction from Lemma 2.4 via `sInf ((scsTheta (Θ ^ 0)) '' L(Θ))`
  fails strictly at `n = 4` on `theta416` (`scsThetaOrder_lt_sInf_pow_image_theta416`).
- Algorithm 1 (line 188) starts at `k = 1`, missing `k = 0` on `c_{3.10}`
  (`alg1PosSizes_ne_alg1Sizes_theta3_10`).
- Table 7 (line 1162) prints `((23); ((13)(24), (34), (14)(23)))` for
  `c_{4.2.12}`, which is not an autoparatopism of `L_{4.2}` (`theta4_2_12_printed_not_mem`);
  the repaired permutation `(1324)` fixes `L_{4.2}` and admits `{![0, 0, 0]}`.
- Table 10 (line 1383) reverses `3`-cycle notation relative to equation `(1)`
  (`theta3_10_printed_not_mem` vs `theta310`).
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Computable step-triple helpers -/

private def stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α)
    (e : Fin 3 → α) : Fin 3 → α :=
  fun i ↦ f (π i) (e (π i))

private lemma ofPair_smul_eq_stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (e : Fin 3 → α) :
    Paratopism.ofPair π f • e = stepTriple3 π f e := by
  ext i; exact Paratopism.ofPair_smul_triple_apply π f e i

private lemma ofPair_pow_smul_eq_iterate3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (k : ℕ) (e : Fin 3 → α) :
    (Paratopism.ofPair π f ^ k) • e = (stepTriple3 π f)^[k] e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, ofPair_smul_eq_stepTriple3, Function.iterate_succ_apply']

private lemma ofPair_pow_eq_one_of_stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (k : ℕ) (hπ : ∀ i : Fin 3, (π ^ k) i = i)
    (hf : ∀ (a : α) (i : Fin 3), ((stepTriple3 π f)^[k] ![a, a, a]) i = a) :
    Paratopism.ofPair π f ^ k = 1 := by
  have hcoord : (Paratopism.ofPair π f ^ k).coordPerm = 1 := by
    rw [Paratopism.coordPerm_pow, Paratopism.coordPerm_ofPair]
    exact Equiv.ext hπ
  apply Paratopism.ext_pair
  · simp [hcoord]
  · refine funext fun i ↦ Equiv.ext fun a ↦ ?_
    simp only [Paratopism.compPerm_one, Pi.one_apply, Equiv.Perm.coe_one, id_eq]
    have hsmul := hf a i
    rw [← ofPair_pow_smul_eq_iterate3, Paratopism.smul_triple_apply, hcoord] at hsmul
    have hvec : (![a, a, a] : Fin 3 → α) i = a := by
      rcases i with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
    simpa [hvec] using hsmul

private lemma mem_fixedLatinSquares_iff_forall_step {α : Type*} [Finite α]
    (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) (L : LatinSquare α) :
    L ∈ fixedLatinSquares (Paratopism.ofPair π f) ↔
      ∀ r c : α,
        L (stepTriple3 π f ![r, c, L r c] 0) (stepTriple3 π f ![r, c, L r c] 1) =
          stepTriple3 π f ![r, c, L r c] 2 := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  constructor
  · intro h r c
    have hm : Paratopism.ofPair π f • ![r, c, L r c] ∈
        (Paratopism.ofPair π f • ·) '' L.tripleSet :=
      ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, rfl⟩
    rw [h, LatinSquare.mem_tripleSet_iff, ofPair_smul_eq_stepTriple3] at hm
    exact hm
  · intro h
    refine Set.eq_of_subset_of_ncard_le ?_
      (by rw [Set.ncard_image_of_injective _ (MulAction.injective _)]) (Set.toFinite _)
    rintro _ ⟨e, he, rfl⟩
    have he' : e = ![e 0, e 1, L (e 0) (e 1)] :=
      finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp he).symm
    dsimp only
    rw [he', LatinSquare.mem_tripleSet_iff, ofPair_smul_eq_stepTriple3]
    exact h (e 0) (e 1)

private lemma mem_autoparatopismGroup_iff_step {α : Type*} [Finite α]
    (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) (L : LatinSquare α) :
    Paratopism.ofPair π f ∈ autoparatopismGroup L ↔
      ∀ r c : α,
        L (stepTriple3 π f ![r, c, L r c] 0) (stepTriple3 π f ![r, c, L r c] 1) =
          stepTriple3 π f ![r, c, L r c] 2 :=
  (mem_fixedLatinSquares_iff).symm.trans (mem_fixedLatinSquares_iff_forall_step π f L)

/-! ### Representative Latin squares of orders $3$ and $4$ and the Line 151 discrepancy -/

/-- The cyclic order-`3` Latin square $L_3 = \mathbb{Z}_3$ on `Fin 3`. -/
def latinSquare3 : LatinSquare (Fin 3) :=
  LatinSquare.ofIsLatinRectangle (L := ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare3_apply (r c : Fin 3) :
    latinSquare3 r c = (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) r c := by
  rfl

/-- The Klein-four order-`4` Latin square $L_{4.1} = \mathbb{Z}_2 \times \mathbb{Z}_2$ on
`Fin 4`. -/
def latinSquare4_1 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare4_1_apply (r c : Fin 4) :
    latinSquare4_1 r c =
      (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] :
        Fin 4 → Fin 4 → Fin 4) r c := by
  rfl

/-- The non-group representative order-`4` Latin square $L_{4.2}$ on `Fin 4`. -/
def latinSquare4_2 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare4_2_apply (r c : Fin 4) :
    latinSquare4_2 r c =
      (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] :
        Fin 4 → Fin 4 → Fin 4) r c := by
  rfl

private def interSwapPairs : Fin 12 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 0, 1) | 1 => (0, 1, 2, 3) | 2 => (0, 2, 0, 2) | 3 => (0, 2, 1, 3)
  | 4 => (0, 3, 0, 3) | 5 => (0, 3, 1, 2) | 6 => (1, 2, 0, 3) | 7 => (1, 2, 1, 2)
  | 8 => (1, 3, 0, 2) | 9 => (1, 3, 1, 3) | 10 => (2, 3, 0, 1) | 11 => (2, 3, 2, 3)

private def interTable4_1 (i : Fin 12) (r c : Fin 4) : Fin 4 :=
  let (r₁, r₂, c₁, c₂) := interSwapPairs i
  if (r = r₁ ∨ r = r₂) ∧ (c = c₁ ∨ c = c₂) then
    latinSquare4_1 r (if c = c₁ then c₂ else c₁)
  else latinSquare4_1 r c

private def witnessTable4_1 (i : Fin 20) : Fin 4 → Fin 4 → Fin 4 :=
  match i.val with
  | 0 => interTable4_1 0 | 1 => interTable4_1 1 | 2 => interTable4_1 2
  | 3 => interTable4_1 3 | 4 => interTable4_1 4 | 5 => interTable4_1 5
  | 6 => interTable4_1 6 | 7 => interTable4_1 7 | 8 => interTable4_1 8
  | 9 => interTable4_1 9 | 10 => interTable4_1 10 | 11 => interTable4_1 11
  | 12 => ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]
  | 13 => ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]
  | 14 => ![![1, 2, 0, 3], ![3, 0, 2, 1], ![2, 1, 3, 0], ![0, 3, 1, 2]]
  | 15 => ![![1, 3, 2, 0], ![2, 0, 1, 3], ![0, 2, 3, 1], ![3, 1, 0, 2]]
  | 16 => ![![2, 0, 1, 3], ![1, 3, 2, 0], ![3, 1, 0, 2], ![0, 2, 3, 1]]
  | 17 => ![![2, 1, 3, 0], ![0, 3, 1, 2], ![1, 2, 0, 3], ![3, 0, 2, 1]]
  | 18 => ![![3, 0, 2, 1], ![1, 2, 0, 3], ![0, 3, 1, 2], ![2, 1, 3, 0]]
  | _ => ![![3, 1, 0, 2], ![0, 2, 3, 1], ![2, 0, 1, 3], ![1, 3, 2, 0]]

private lemma witnessTable4_1_isLatinRectangle (i : Fin 20) :
    IsLatinRectangle (witnessTable4_1 i) := by
  have hall : ∀ k : Fin 20, IsLatinRectangle (witnessTable4_1 k) := by
    simp only [isLatinRectangle_iff]; decide
  exact hall i

private def witnessSquare4_1 (i : Fin 20) : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle (witnessTable4_1_isLatinRectangle i)

private lemma witnessSquare4_1_ne (i : Fin 20) : witnessSquare4_1 i ≠ latinSquare4_1 := by
  have hne : ∀ k : Fin 20,
      ∃ r c : Fin 4, witnessTable4_1 k r c ≠ latinSquare4_1 r c := by decide
  obtain ⟨r, c, hrc⟩ := hne i
  intro hEq
  exact hrc (congrFun (congrFun (congrArg LatinSquare.toFun hEq) r) c)

private def interHit (p : Fin 4 × Fin 4) : Finset (Fin 12) :=
  Finset.univ.filter fun i ↦ interTable4_1 i p.1 p.2 ≠ latinSquare4_1 p.1 p.2

private lemma interHit_card_eq_three (p : Fin 4 × Fin 4) : (interHit p).card = 3 := by
  have hall : ∀ q : Fin 4 × Fin 4, (interHit q).card = 3 := by decide
  exact hall p

private lemma interHit_union_card_le_five (r c₁ c₂ : Fin 4) (hc : c₁ ≠ c₂) :
    (interHit (r, c₁) ∪ interHit (r, c₂)).card ≤ 5 := by
  have hall : ∀ a b₁ b₂ : Fin 4,
      b₁ ≠ b₂ → (interHit (a, b₁) ∪ interHit (a, b₂)).card ≤ 5 := by decide
  exact hall r c₁ c₂ hc

private lemma witnessTable4_1_covers_tuple (a b c d : Fin 4) :
    ∃ i : Fin 20,
      witnessTable4_1 i 0 a = latinSquare4_1 0 a ∧
      witnessTable4_1 i 1 b = latinSquare4_1 1 b ∧
      witnessTable4_1 i 2 c = latinSquare4_1 2 c ∧
      witnessTable4_1 i 3 d = latinSquare4_1 3 d := by
  have hcov : ((List.finRange 4).all fun x₀ ↦
      (List.finRange 4).all fun x₁ ↦
      (List.finRange 4).all fun x₂ ↦
      (List.finRange 4).all fun x₃ ↦
      (List.finRange 20).any fun i ↦
        witnessTable4_1 i 0 x₀ == latinSquare4_1 0 x₀ &&
        witnessTable4_1 i 1 x₁ == latinSquare4_1 1 x₁ &&
        witnessTable4_1 i 2 x₂ == latinSquare4_1 2 x₂ &&
        witnessTable4_1 i 3 x₃ == latinSquare4_1 3 x₃) = true := by decide
  simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    beq_iff_eq, and_assoc, true_and, true_implies] at hcov
  exact hcov a b c d

private lemma five_le_filledCellCount_of_isDefiningSet_4_1
    {P : Fin 4 → Fin 4 → Option (Fin 4)} (hP : LatinSquare.IsDefiningSet P latinSquare4_1) :
    5 ≤ LatinSquare.filledCellCount P := by
  by_contra hlt
  have hcard_le : (LatinSquare.filledCells P).card ≤ 4 := by
    rw [← LatinSquare.filledCellCount_def]; omega
  obtain ⟨_, hExt, hUniq⟩ := LatinSquare.isDefiningSet_iff.mp hP
  have hcov : (LatinSquare.filledCells P).biUnion interHit = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    by_contra hnot
    have hExtI : PartialExtends P (witnessSquare4_1 ⟨i.val, by omega⟩) := fun r c s hs ↦ by
      have hL := hExt r c s hs
      have hni : i ∉ interHit (r, c) := fun hi ↦
        hnot (Finset.mem_biUnion.mpr ⟨(r, c), LatinSquare.mem_filledCells_iff.mpr (by simp [hs]),
          hi⟩)
      simp only [interHit, Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hni
      have htab : witnessTable4_1 ⟨i.val, by omega⟩ r c = interTable4_1 i r c := by
        rcases i with ⟨v, hv⟩
        match v with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
        | _ + 12 => omega
      exact (htab.trans hni).trans hL
    exact witnessSquare4_1_ne ⟨i.val, by omega⟩ (hUniq _ hExtI)
  have hrow_uniq : ∀ r c₁ c₂ : Fin 4,
      (r, c₁) ∈ LatinSquare.filledCells P → (r, c₂) ∈ LatinSquare.filledCells P → c₁ = c₂ := by
    intro r c₁ c₂ h₁ h₂
    by_contra hcne
    have hsub : LatinSquare.filledCells P ⊆
        {(r, c₁), (r, c₂)} ∪ (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}) := by
      intro x hx
      by_cases hx1 : x = (r, c₁) ∨ x = (r, c₂)
      · exact Finset.mem_union_left _ (by simp [hx1])
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, by simp [hx1]⟩)
    have hrem : (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).card ≤ 2 := by
      have hpair : ({(r, c₁), (r, c₂)} : Finset (Fin 4 × Fin 4)) ⊆ LatinSquare.filledCells P := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : ({(r, c₁), (r, c₂)} : Finset (Fin 4 × Fin 4)).card = 2 :=
        Finset.card_pair (fun h ↦ hcne (congrArg Prod.snd h))
      rw [Finset.card_sdiff_of_subset hpair, h2]; omega
    have hle12 : (Finset.univ : Finset (Fin 12)).card ≤ 11 := by
      calc
        (Finset.univ : Finset (Fin 12)).card
            = ((LatinSquare.filledCells P).biUnion interHit).card := by rw [hcov]
        _ ≤ (({(r, c₁), (r, c₂)} ∪
              (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)})).biUnion interHit).card :=
            Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hsub)
        _ ≤ (interHit (r, c₁) ∪ interHit (r, c₂)).card +
              ((LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).biUnion interHit).card := by
            rw [Finset.union_biUnion, Finset.biUnion_insert, Finset.singleton_biUnion]
            exact Finset.card_union_le _ _
        _ ≤ 5 + (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).card * 3 := by
            refine Nat.add_le_add (interHit_union_card_le_five r c₁ c₂ hcne) ?_
            calc
              ((LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).biUnion interHit).card
                  ≤ ∑ p ∈ LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}, (interHit p).card :=
                  Finset.card_biUnion_le
              _ = (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).card * 3 := by
                  simp [interHit_card_eq_three]
        _ ≤ 11 := by omega
    have h12 : (Finset.univ : Finset (Fin 12)).card = 12 := by decide
    omega
  have hrow_ex : ∀ r : Fin 4, ∃ c : Fin 4, (r, c) ∈ LatinSquare.filledCells P := by
    intro r
    by_contra hno
    push Not at hno
    have hsub : (LatinSquare.filledCells P).image Prod.fst ⊆ Finset.univ.erase r := by
      intro x hx
      simp only [Finset.mem_image, Prod.exists] at hx
      obtain ⟨a, c, hx, rfl⟩ := hx
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hno c (hEq ▸ hx), Finset.mem_univ _⟩
    have hinj : Set.InjOn Prod.fst (LatinSquare.filledCells P : Set (Fin 4 × Fin 4)) := by
      intro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ hrEq
      dsimp only at hrEq
      subst hrEq
      exact Prod.ext rfl (hrow_uniq r₁ c₁ c₂ h₁ h₂)
    have hcard3 : (LatinSquare.filledCells P).card ≤ 3 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle12 : (Finset.univ : Finset (Fin 12)).card ≤ 9 := by
      calc
        (Finset.univ : Finset (Fin 12)).card
            = ((LatinSquare.filledCells P).biUnion interHit).card := by rw [hcov]
        _ ≤ ∑ p ∈ LatinSquare.filledCells P, (interHit p).card := Finset.card_biUnion_le
        _ = (LatinSquare.filledCells P).card * 3 := by simp [interHit_card_eq_three]
        _ ≤ 9 := by omega
    have h12 : (Finset.univ : Finset (Fin 12)).card = 12 := by decide
    omega
  choose f hf using hrow_ex
  obtain ⟨k, h0, h1, h2, h3⟩ := witnessTable4_1_covers_tuple (f 0) (f 1) (f 2) (f 3)
  have hExtW : PartialExtends P (witnessSquare4_1 k) := fun r c s hs ↦ by
    have hmem : (r, c) ∈ LatinSquare.filledCells P :=
      LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
    have hc : c = f r := hrow_uniq r c (f r) hmem (hf r)
    subst hc
    have hL : latinSquare4_1 r (f r) = s := hExt r (f r) s hs
    rw [← hL]
    change witnessTable4_1 k r (f r) = latinSquare4_1 r (f r)
    rcases r with ⟨v, hv⟩
    match v with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega
  exact witnessSquare4_1_ne k (hUniq (witnessSquare4_1 k) hExtW)

private def defSet5Table4_1 : Fin 4 → Fin 4 → Option (Fin 4) :=
  fun r c ↦ match r.val, c.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 1, 2 => some 3 | 2, 0 => some 2 | 3, 3 => some 0
  | _, _ => none

private lemma fin4_eq_of_ne :
    ∀ x s a b c : Fin 4, (s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      x ≠ a → x ≠ b → x ≠ c → x = s := by
  decide

private lemma isDefiningSet_defSet5Table4_1 :
    LatinSquare.IsDefiningSet defSet5Table4_1 latinSquare4_1 := by
  rw [LatinSquare.isDefiningSet_iff_partialExtends]
  refine ⟨?_, fun L' hExt ↦ ?_⟩
  · intro r c s hs
    revert hs; fin_cases r <;> fin_cases c <;> simp [defSet5Table4_1]
  · have e00 : L' 0 0 = 0 := hExt 0 0 0 rfl
    have e01 : L' 0 1 = 1 := hExt 0 1 1 rfl
    have e12 : L' 1 2 = 3 := hExt 1 2 3 rfl
    have e20 : L' 2 0 = 2 := hExt 2 0 2 rfl
    have e33 : L' 3 3 = 0 := hExt 3 3 0 rfl
    have e10 : L' 1 0 = 1 := fin4_eq_of_ne (L' 1 0) 1 0 2 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e20.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e12.symm)) (by decide))
    have e30 : L' 3 0 = 3 := fin4_eq_of_ne (L' 3 0) 3 0 1 2 (by decide)
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e10.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e20.symm)) (by decide))
    have e02 : L' 0 2 = 2 := fin4_eq_of_ne (L' 0 2) 2 0 1 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e01.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e12.symm)) (by decide))
    have e03 : L' 0 3 = 3 := fin4_eq_of_ne (L' 0 3) 3 0 1 2 (by decide)
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e01.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e02.symm)) (by decide))
    have e32 : L' 3 2 = 1 := fin4_eq_of_ne (L' 3 2) 1 0 2 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e02.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e30.symm)) (by decide))
    have e31 : L' 3 1 = 2 := fin4_eq_of_ne (L' 3 1) 2 0 1 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e32.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e30.symm)) (by decide))
    have e22 : L' 2 2 = 0 := fin4_eq_of_ne (L' 2 2) 0 1 2 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e32.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e02.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e12.symm)) (by decide))
    have e23 : L' 2 3 = 1 := fin4_eq_of_ne (L' 2 3) 1 0 2 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e20.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e03.symm)) (by decide))
    have e13 : L' 1 3 = 2 := fin4_eq_of_ne (L' 1 3) 2 0 1 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e23.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e03.symm)) (by decide))
    have e11 : L' 1 1 = 0 := fin4_eq_of_ne (L' 1 1) 0 1 2 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e10.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e13.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e12.symm)) (by decide))
    have e21 : L' 2 1 = 3 := fin4_eq_of_ne (L' 2 1) 3 0 1 2 (by decide)
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e22.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e23.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e20.symm)) (by decide))
    refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
    match r, c with
    | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02 | 0, 3 => exact e03
    | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
    | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
    | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
    | _ + 4, _ | _, _ + 4 => omega

/-- Exact smallest critical-set size of $L_{4.1} = \mathbb{Z}_2 \times \mathbb{Z}_2$:
`latinSquare4_1.scs = 5`. -/
theorem latinSquare4_1_scs_eq_five : latinSquare4_1.scs = 5 := by
  have hle : latinSquare4_1.scs ≤ 5 := by
    obtain ⟨Q, _, hQ, hcnt⟩ :=
      exists_partialRefines_isThetaCriticalSet
        (isUniquelyThetaCompletableTo_one_iff.mpr isDefiningSet_defSet5Table4_1)
    have hcnt5 : LatinSquare.filledCellCount defSet5Table4_1 = 5 := by
      rw [LatinSquare.filledCellCount_def]
      decide
    rw [← scsTheta_one_eq_scs]
    exact (scsTheta_le_filledCellCount (mem_thetaCriticalSets_iff.mpr hQ)).trans
      (hcnt.trans_eq hcnt5)
  have hge : 5 ≤ latinSquare4_1.scs := by
    obtain ⟨P, hP, hcnt⟩ := LatinSquare.exists_isCriticalSet_filledCellCount_eq_scs latinSquare4_1
    rw [← hcnt]
    exact five_le_filledCellCount_of_isDefiningSet_4_1 (LatinSquare.isCriticalSet_iff.mp hP).1
  omega

/-- Counterexample showing that `LatinSquare.scsOrder 4` does not upper-bound `scsTheta 1 L` for
all order-`4` Latin squares: `LatinSquare.scsOrder 4 ≤ 4 < 5 = scsTheta 1 latinSquare4_1`. -/
theorem not_forall_scsTheta_le_scsOrder_four :
    ¬ (∀ L : LatinSquare (Fin 4),
        scsTheta (1 : Paratopism (Fin 4)) L ≤ LatinSquare.scsOrder 4) := by
  intro h
  have h5 : scsTheta (1 : Paratopism (Fin 4)) latinSquare4_1 ≤ LatinSquare.scsOrder 4 :=
    h latinSquare4_1
  rw [scsTheta_one_eq_scs, latinSquare4_1_scs_eq_five] at h5
  have h4 : LatinSquare.scsOrder 4 ≤ 4 := by
    simpa using LatinSquare.scsOrder_two_mul_le 2
  omega

/-! ### Complete classification of order-$3$ Latin squares -/

private def fin3Tables : Fin 12 → Fin 3 → Fin 3 → Fin 3
  | 0 => ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]
  | 1 => ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]
  | 2 => ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]
  | 3 => ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]
  | 4 => ![![1, 0, 2], ![0, 2, 1], ![2, 1, 0]]
  | 5 => ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]]
  | 6 => ![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]]
  | 7 => ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]
  | 8 => ![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]]
  | 9 => ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]
  | 10 => ![![2, 1, 0], ![0, 2, 1], ![1, 0, 2]]
  | 11 => ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]]

private lemma fin3Tables_isLatinRectangle (i : Fin 12) :
    IsLatinRectangle (fin3Tables i) := by
  have hall : ∀ k : Fin 12, IsLatinRectangle (fin3Tables k) := by
    simp only [isLatinRectangle_iff]; decide
  exact hall i

/-- Complete indexed enumeration of all `12` Latin squares on `Fin 3`. -/
def fin3Square (i : Fin 12) : LatinSquare (Fin 3) :=
  LatinSquare.ofIsLatinRectangle (fin3Tables_isLatinRectangle i)

/-- Explicit matrix evaluation of `fin3Square i r c`. -/
@[simp]
lemma fin3Square_apply (i : Fin 12) (r c : Fin 3) :
    fin3Square i r c =
      (match i.val with
      | 0 => ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]
      | 1 => ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]
      | 2 => ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]
      | 3 => ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]
      | 4 => ![![1, 0, 2], ![0, 2, 1], ![2, 1, 0]]
      | 5 => ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]]
      | 6 => ![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]]
      | 7 => ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]
      | 8 => ![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]]
      | 9 => ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]
      | 10 => ![![2, 1, 0], ![0, 2, 1], ![1, 0, 2]]
      | _ => ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]] : Fin 3 → Fin 3 → Fin 3) r c := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | _ + 12 => omega

private lemma fin3_third_eq :
    ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide

private lemma fin3_eq_of_corners (A B : LatinSquare (Fin 3))
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) : A = B := by
  have h02 : A 0 2 = B 0 2 := fin3_third_eq (A 0 0) (A 0 1) (A 0 2) (B 0 2)
    (fun h ↦ absurd (A.row_injective 0 h) (by decide))
    (fun h ↦ absurd (A.row_injective 0 h.symm) (by decide))
    (fun h ↦ absurd (A.row_injective 0 h.symm) (by decide))
    (h00 ▸ fun h ↦ absurd (B.row_injective 0 h.symm) (by decide))
    (h01 ▸ fun h ↦ absurd (B.row_injective 0 h.symm) (by decide))
  have h20 : A 2 0 = B 2 0 := fin3_third_eq (A 0 0) (A 1 0) (A 2 0) (B 2 0)
    (fun h ↦ absurd (A.col_injective 0 h) (by decide))
    (fun h ↦ absurd (A.col_injective 0 h.symm) (by decide))
    (fun h ↦ absurd (A.col_injective 0 h.symm) (by decide))
    (h00 ▸ fun h ↦ absurd (B.col_injective 0 h.symm) (by decide))
    (h10 ▸ fun h ↦ absurd (B.col_injective 0 h.symm) (by decide))
  have h11 : A 1 1 = B 1 1 := by
    by_cases hcb : A 1 0 = A 0 1
    · have ha12 : A 1 2 = A 0 0 := fin3_third_eq (A 0 1) (A 0 2) (A 1 2) (A 0 0)
        (fun e ↦ absurd (A.row_injective 0 e) (by decide))
        (hcb ▸ fun e ↦ absurd (A.row_injective 1 e) (by decide))
        (fun e ↦ absurd (A.col_injective 2 e) (by decide))
        (fun e ↦ absurd (A.row_injective 0 e.symm) (by decide))
        (fun e ↦ absurd (A.row_injective 0 e.symm) (by decide))
      have hb12 : B 1 2 = B 0 0 := fin3_third_eq (B 0 1) (B 0 2) (B 1 2) (B 0 0)
        (fun e ↦ absurd (B.row_injective 0 e) (by decide))
        ((h10 ▸ h01 ▸ hcb) ▸ fun e ↦ absurd (B.row_injective 1 e) (by decide))
        (fun e ↦ absurd (B.col_injective 2 e) (by decide))
        (fun e ↦ absurd (B.row_injective 0 e.symm) (by decide))
        (fun e ↦ absurd (B.row_injective 0 e.symm) (by decide))
      exact fin3_third_eq (A 0 0) (A 0 1) (A 1 1) (B 1 1)
        (fun h ↦ absurd (A.row_injective 0 h) (by decide))
        (fun h ↦ absurd (A.row_injective 1 (h.trans ha12.symm)) (by decide))
        (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
        (h00 ▸ fun h ↦ absurd (B.row_injective 1 (h.trans hb12.symm)) (by decide))
        (h01 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
    · exact fin3_third_eq (A 1 0) (A 0 1) (A 1 1) (B 1 1) hcb
        (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
        (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
        (h10 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
        (h01 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
  have h12 : A 1 2 = B 1 2 := fin3_third_eq (A 1 0) (A 1 1) (A 1 2) (B 1 2)
    (fun h ↦ absurd (A.row_injective 1 h) (by decide))
    (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
    (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
    (h10 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
    (h11 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
  have h21 : A 2 1 = B 2 1 := fin3_third_eq (A 0 1) (A 1 1) (A 2 1) (B 2 1)
    (fun h ↦ absurd (A.col_injective 1 h) (by decide))
    (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
    (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
    (h01 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
    (h11 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
  have h22 : A 2 2 = B 2 2 := fin3_third_eq (A 2 0) (A 2 1) (A 2 2) (B 2 2)
    (fun h ↦ absurd (A.row_injective 2 h) (by decide))
    (fun h ↦ absurd (A.row_injective 2 h.symm) (by decide))
    (fun h ↦ absurd (A.row_injective 2 h.symm) (by decide))
    (h20 ▸ fun h ↦ absurd (B.row_injective 2 h.symm) (by decide))
    (h21 ▸ fun h ↦ absurd (B.row_injective 2 h.symm) (by decide))
  refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
  match r, c with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22
  | _ + 3, _ | _, _ + 3 => omega

/-- Every `L : LatinSquare (Fin 3)` equals `fin3Square i` for some `i : Fin 12`. -/
theorem latinSquare_fin_three_mem (L : LatinSquare (Fin 3)) :
    ∃ i : Fin 12, L = fin3Square i := by
  have h01_ne : L 0 0 ≠ L 0 1 := fun h ↦ absurd (L.row_injective 0 h) (by decide)
  have h10_ne : L 0 0 ≠ L 1 0 := fun h ↦ absurd (L.col_injective 0 h) (by decide)
  rcases h0 : L 0 0 with ⟨a, ha⟩
  rcases h1 : L 0 1 with ⟨b, hb⟩
  rcases h2 : L 1 0 with ⟨c, hc⟩
  have h0' : L 0 0 = ⟨a, ha⟩ := h0
  have h1' : L 0 1 = ⟨b, hb⟩ := h1
  have h2' : L 1 0 = ⟨c, hc⟩ := h2
  match a, b, c with
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact absurd (h0'.trans h1'.symm) h01_ne
  | 0, _, 0 | 1, _, 1 | 2, _, 2 => exact absurd (h0'.trans h2'.symm) h10_ne
  | 0, 1, 1 => exact ⟨0, fin3_eq_of_corners L (fin3Square 0) h0' h1' h2'⟩
  | 0, 1, 2 => exact ⟨1, fin3_eq_of_corners L (fin3Square 1) h0' h1' h2'⟩
  | 0, 2, 1 => exact ⟨2, fin3_eq_of_corners L (fin3Square 2) h0' h1' h2'⟩
  | 0, 2, 2 => exact ⟨3, fin3_eq_of_corners L (fin3Square 3) h0' h1' h2'⟩
  | 1, 0, 0 => exact ⟨4, fin3_eq_of_corners L (fin3Square 4) h0' h1' h2'⟩
  | 1, 0, 2 => exact ⟨5, fin3_eq_of_corners L (fin3Square 5) h0' h1' h2'⟩
  | 1, 2, 0 => exact ⟨6, fin3_eq_of_corners L (fin3Square 6) h0' h1' h2'⟩
  | 1, 2, 2 => exact ⟨7, fin3_eq_of_corners L (fin3Square 7) h0' h1' h2'⟩
  | 2, 0, 0 => exact ⟨8, fin3_eq_of_corners L (fin3Square 8) h0' h1' h2'⟩
  | 2, 0, 1 => exact ⟨9, fin3_eq_of_corners L (fin3Square 9) h0' h1' h2'⟩
  | 2, 1, 0 => exact ⟨10, fin3_eq_of_corners L (fin3Square 10) h0' h1' h2'⟩
  | 2, 1, 1 => exact ⟨11, fin3_eq_of_corners L (fin3Square 11) h0' h1' h2'⟩
  | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

/-! ### Class `c_{3.10}` (Table 10, line 1383) and Algorithm 1 `k = 0` discrepancy -/

/-- The paratopism `((0 1 2); ((1 2), 1, 1))` on `Fin 3`; under left composition, this does not
fix `latinSquare3`. -/
def theta310Printed : Paratopism (Fin 3) :=
  Paratopism.ofPair cycle012 ![Equiv.swap 1 2, 1, 1]

lemma theta310Printed_def :
    theta310Printed = Paratopism.ofPair cycle012 ![Equiv.swap 1 2, 1, 1] := by
  rfl

/-- `theta310Printed` does not belong to `autoparatopismGroup latinSquare3`. -/
theorem theta3_10_printed_not_mem : theta310Printed ∉ autoparatopismGroup latinSquare3 := by
  rw [theta310Printed_def, mem_autoparatopismGroup_iff_step]
  intro h
  have h01 := h 0 1
  rw [cycle012_def] at h01
  revert h01; decide

/-- Left-action autoparatopism `((0 2 1); ((1 2), 1, 1))` for class `c_{3.10}` of `latinSquare3`. -/
def theta310 : Paratopism (Fin 3) :=
  Paratopism.ofPair cycle012⁻¹ ![Equiv.swap 1 2, 1, 1]

lemma theta310_def :
    theta310 = Paratopism.ofPair cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] := by
  rfl

/-- `latinSquare3` is the unique Latin square in `fixedLatinSquares theta310`. -/
theorem fixedLatinSquares_theta3_10 : fixedLatinSquares theta310 = {latinSquare3} := by
  ext L'
  rw [Set.mem_singleton_iff, theta310_def, mem_fixedLatinSquares_iff_forall_step]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
    have hall : ∀ j : Fin 12,
        (∀ r c : Fin 3, fin3Square j
          (stepTriple3 cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] ![r, c, fin3Square j r c] 0)
          (stepTriple3 cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] ![r, c, fin3Square j r c] 1) =
          stepTriple3 cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] ![r, c, fin3Square j r c] 2) →
        j = 0 := by
      rw [cycle012_def]; decide
    have h0 := hall i h
    subst h0; rfl
  · rintro rfl
    rw [cycle012_def]; decide

/-- The empty partial array is `theta310`-critical for `latinSquare3`. -/
theorem isThetaCriticalSet_none_theta3_10 :
    IsThetaCriticalSet theta310 (fun _ _ ↦ none) latinSquare3 := by
  rw [isThetaCriticalSet_iff_eraseCell, isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun L' hL' _ ↦ ?_⟩, fun r c hrc ↦ by simp at hrc⟩
  · rw [isPartialLatinSquare_iff]; simp
  · rw [fixedLatinSquares_theta3_10]; rfl
  · intro r c s h; simp at h
  · rw [fixedLatinSquares_theta3_10, Set.mem_singleton_iff] at hL'
    exact hL'

/-- The empty partial array is the sole element of `thetaCriticalSets theta310 latinSquare3`. -/
theorem thetaCriticalSets_theta3_10 :
    thetaCriticalSets theta310 latinSquare3 = {fun _ _ ↦ none} := by
  ext P
  rw [mem_thetaCriticalSets_iff, Set.mem_singleton_iff]
  refine ⟨fun hP ↦ ?_, fun hEq ↦ hEq ▸ isThetaCriticalSet_none_theta3_10⟩
  by_contra hne
  have hRef : PartialRefines (fun _ _ ↦ none) P := fun r c s hs ↦ by simp at hs
  exact (isThetaCriticalSet_iff.mp hP).2 _ hRef (Ne.symm hne)
    (isUniquelyThetaCompletable_iff.mpr
      ⟨latinSquare3, (isThetaCriticalSet_iff.mp isThetaCriticalSet_none_theta3_10).1⟩)

/-- Class `c_{3.10}` has `scsTheta theta310 latinSquare3 = 0`. -/
theorem scsTheta_theta3_10 : scsTheta theta310 latinSquare3 = 0 := by
  rw [scsTheta_def, thetaCriticalSets_theta3_10, Set.image_singleton,
    LatinSquare.filledCellCount_none, csInf_singleton]

/-- Class `c_{3.10}` has `lcsTheta theta310 latinSquare3 = 0`. -/
theorem lcsTheta_theta3_10 : lcsTheta theta310 latinSquare3 = 0 := by
  rw [lcsTheta_def, thetaCriticalSets_theta3_10, Set.image_singleton,
    LatinSquare.filledCellCount_none, csSup_singleton]

/-- On `(theta310, latinSquare3)`, `0 ∈ alg1Sizes` while `0 ∉ alg1PosSizes`, so the positive-size
scan `alg1PosSizes` strictly misses size `0` relative to `alg1Sizes`. -/
theorem alg1PosSizes_ne_alg1Sizes_theta3_10 {E : Finset (Fin 3 → Fin 3)}
    (hE : IsOrbitTransversal theta310 latinSquare3 E) :
    alg1PosSizes theta310 latinSquare3 E ≠ alg1Sizes theta310 latinSquare3 E := by
  intro hEq
  have hspec : (0 : ℕ) ∈ criticalSetSizeSpectrum theta310 latinSquare3 :=
    mem_criticalSetSizeSpectrum_iff.mpr
      ⟨fun _ _ ↦ none, mem_thetaCriticalSets_iff.mpr isThetaCriticalSet_none_theta3_10,
        LatinSquare.filledCellCount_none⟩
  have hmem : (0 : ℕ) ∈ alg1Sizes theta310 latinSquare3 E := by
    rw [← Finset.mem_coe, coe_alg1Sizes_eq_criticalSetSizeSpectrum
      (by rw [fixedLatinSquares_theta3_10]; rfl) hE]
    exact hspec
  rw [← hEq, mem_alg1PosSizes_iff] at hmem
  omega

/-! ### Class `c_{4.2.12}` (Table 7, line 1162) discrepancy and repair -/

/-- The `4`-cycle `(0 2 1 3) ∈ S_4` (`1`-indexed `(1324)`). -/
def cycle0213 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3

lemma cycle0213_def :
    cycle0213 = Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 := by
  rfl

/-- The paratopism `((1 2); ((0 2)(1 3), (2 3), (0 3)(1 2)))` on `Fin 4`, which fails to fix
`latinSquare4_2`. -/
def theta4212Printed : Paratopism (Fin 4) :=
  Paratopism.ofPair (Equiv.swap 1 2)
    ![Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2]

lemma theta4212Printed_def :
    theta4212Printed =
      Paratopism.ofPair (Equiv.swap 1 2)
        ![Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] := by
  rfl

/-- `theta4212Printed` does not belong to `autoparatopismGroup latinSquare4_2`. -/
theorem theta4_2_12_printed_not_mem : theta4212Printed ∉ autoparatopismGroup latinSquare4_2 := by
  rw [theta4212Printed_def, mem_autoparatopismGroup_iff_step]
  intro h
  have h20 := h 2 0
  revert h20; decide

/-- Repaired autoparatopism `((1 2); ((0 2 1 3), (2 3), (0 3)(1 2)))` for class `c_{4.2.12}` of
`latinSquare4_2` (1-indexed `((23); ((1324), (34), (14)(23)))`). -/
def theta4212Repair : Paratopism (Fin 4) :=
  Paratopism.ofPair (Equiv.swap 1 2)
    ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2]

lemma theta4212Repair_def :
    theta4212Repair =
      Paratopism.ofPair (Equiv.swap 1 2)
        ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] := by
  rfl

/-- `latinSquare4_2` is fixed by `theta4212Repair`. -/
theorem theta4_2_12_repair_mem_fixedLatinSquares :
    latinSquare4_2 ∈ fixedLatinSquares theta4212Repair := by
  rw [theta4212Repair_def, mem_fixedLatinSquares_iff_forall_step, cycle0213_def]
  decide

private def altSquare4_2_12 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

private lemma altSquare4_2_12_mem : altSquare4_2_12 ∈ fixedLatinSquares theta4212Repair := by
  rw [theta4212Repair_def, mem_fixedLatinSquares_iff_forall_step, cycle0213_def]
  decide

private lemma altSquare4_2_12_ne : altSquare4_2_12 ≠ latinSquare4_2 := by
  intro hEq
  have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 0) 0
  revert this; decide

/-- Under `theta4212Repair`, the singleton `{![0, 0, 0]}` is a $\Theta$-critical set of
`latinSquare4_2`. -/
theorem criticalSet_theta4_2_12_repair :
    partialOfTripleSet {![0, 0, 0]} ∈ thetaCriticalSets theta4212Repair latinSquare4_2 := by
  have hOA : IsPartialOrthogonalArray3 ({![0, 0, 0]} : Set (Fin 3 → Fin 4)) := by
    rw [isPartialOrthogonalArray3_iff]
    rintro i j hij e₁ rfl e₂ rfl _ _; rfl
  have hPTS : partialTripleSet (partialOfTripleSet ({![0, 0, 0]} : Set (Fin 3 → Fin 4))) =
      {![0, 0, 0]} := hOA.partialTripleSet_partialOfTripleSet
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  refine ⟨isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨hOA.isPartialLatinSquare_partialOfTripleSet, theta4_2_12_repair_mem_fixedLatinSquares,
        partialExtends_iff_partialTripleSet_subset.mpr (by
          rw [hPTS]; rintro x rfl; rw [LatinSquare.mem_tripleSet_iff]; decide)⟩,
      fun L' hL' hExt' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · have hstep : ∀ a b : Fin 4,
        L' (stepTriple3 (Equiv.swap 1 2)
          ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] ![a, b, L' a b] 0)
          (stepTriple3 (Equiv.swap 1 2)
            ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] ![a, b, L' a b] 1) =
          stepTriple3 (Equiv.swap 1 2)
            ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] ![a, b, L' a b] 2 :=
      (mem_fixedLatinSquares_iff_forall_step _ _ L').mp (theta4212Repair_def ▸ hL')
    have adv : ∀ (r c s r' c' s' : Fin 4),
        cycle0213 r = r' →
        ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) s = c') →
        (Equiv.swap 2 3) c = s' → L' r c = s → L' r' c' = s' := by
      intro r c s r' c' s' hr hc hs hrc
      have hs' := hstep r c
      simp only [stepTriple3] at hs'
      change L' (cycle0213 r)
        ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) (L' r c)) =
        Equiv.swap 2 3 c at hs'
      rw [← hr, ← hc, ← hs, ← hrc, hs']
    have e00 : L' 0 0 = 0 :=
      hExt' 0 0 0 (mem_partialTripleSet_iff.mp (hPTS ▸ Set.mem_singleton _))
    have e23 : L' 2 3 = 0 := by
      refine adv 0 0 0 2 3 0 ?_ (by decide) (by decide) e00
      rw [cycle0213_def]; decide
    have e13 : L' 1 3 = 2 := by
      refine adv 2 3 0 1 3 2 ?_ (by decide) (by decide) e23
      rw [cycle0213_def]; decide
    have e31 : L' 3 1 = 2 := by
      refine adv 1 3 2 3 1 2 ?_ (by decide) (by decide) e13
      rw [cycle0213_def]; decide
    have e01 : L' 0 1 = 1 := by
      refine adv 3 1 2 0 1 1 ?_ (by decide) (by decide) e31
      rw [cycle0213_def]; decide
    have e22 : L' 2 2 = 1 := by
      refine adv 0 1 1 2 2 1 ?_ (by decide) (by decide) e01
      rw [cycle0213_def]; decide
    have e12 : L' 1 2 = 3 := by
      refine adv 2 2 1 1 2 3 ?_ (by decide) (by decide) e22
      rw [cycle0213_def]; decide
    have e30 : L' 3 0 = 3 := by
      refine adv 1 2 3 3 0 3 ?_ (by decide) (by decide) e12
      rw [cycle0213_def]; decide
    have e02_ne0 : L' 0 2 ≠ 0 := fun h ↦ absurd (L'.row_injective 0 (h.trans e00.symm)) (by decide)
    have e02_ne1 : L' 0 2 ≠ 1 := fun h ↦ absurd (L'.row_injective 0 (h.trans e01.symm)) (by decide)
    have e02_ne3 : L' 0 2 ≠ 3 := fun h ↦ by
      have e20 : L' 2 0 = 3 := by
        refine adv 0 2 3 2 0 3 ?_ (by decide) (by decide) h
        rw [cycle0213_def]; decide
      exact absurd (L'.col_injective 0 (e20.trans e30.symm)) (by decide)
    have e02 : L' 0 2 = 2 := by
      rcases h02 : L' 0 2 with ⟨v, hv⟩
      match v with
      | 0 => exact absurd h02 e02_ne0
      | 1 => exact absurd h02 e02_ne1
      | 2 => rfl
      | 3 => exact absurd h02 e02_ne3
      | _ + 4 => omega
    have e21 : L' 2 1 = 3 := by
      refine adv 0 2 2 2 1 3 ?_ (by decide) (by decide) e02
      rw [cycle0213_def]; decide
    have e10 : L' 1 0 = 1 := by
      refine adv 2 1 3 1 0 1 ?_ (by decide) (by decide) e21
      rw [cycle0213_def]; decide
    have e32 : L' 3 2 = 0 := by
      refine adv 1 0 1 3 2 0 ?_ (by decide) (by decide) e10
      rw [cycle0213_def]; decide
    have e03 : L' 0 3 = 3 := by
      refine adv 3 2 0 0 3 3 ?_ (by decide) (by decide) e32
      rw [cycle0213_def]; decide
    have e20 : L' 2 0 = 2 := by
      refine adv 0 3 3 2 0 2 ?_ (by decide) (by decide) e03
      rw [cycle0213_def]; decide
    have e11 : L' 1 1 = 0 := by
      refine adv 2 0 2 1 1 0 ?_ (by decide) (by decide) e20
      rw [cycle0213_def]; decide
    have e33 : L' 3 3 = 1 := by
      refine adv 1 1 0 3 3 1 ?_ (by decide) (by decide) e11
      rw [cycle0213_def]; decide
    refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
    match r, c with
    | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02 | 0, 3 => exact e03
    | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
    | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
    | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
    | _ + 4, _ | _, _ + 4 => omega
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hm : ![r, c, s] ∈ ({![0, 0, 0]} : Set (Fin 3 → Fin 4)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact hs
    have h0 : r = 0 := congrFun hm 0
    have h1 : c = 0 := congrFun hm 1
    subst h0 h1
    refine ⟨altSquare4_2_12, altSquare4_2_12_mem, altSquare4_2_12_ne, fun u v w huv ↦ ?_⟩
    rw [LatinSquare.eraseCell_apply] at huv
    split_ifs at huv with huv0
    have huw : ![u, v, w] ∈ ({![0, 0, 0]} : Set (Fin 3 → Fin 4)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact huv
    exact absurd ⟨congrFun huw 0, congrFun huw 1⟩ huv0

/-! ### Class `c_{4.1.6}` (Table 5, line 972) and the Proposition 2.5 infimum gap -/

private lemma actLatinSquare_ofPair_one_apply {α : Type*} (g : Fin 3 → Equiv.Perm α)
    (L : LatinSquare α) (r c : α) :
    actLatinSquare (Paratopism.ofPair 1 g) L (g 0 r) (g 1 c) = g 2 (L r c) := by
  have hmem : ![g 0 r, g 1 c, g 2 (L r c)] ∈
      (actLatinSquare (Paratopism.ofPair 1 g) L).tripleSet := by
    rw [tripleSet_actLatinSquare]
    refine ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, ?_⟩
    ext i
    dsimp only
    rw [Paratopism.ofPair_smul_triple_apply]
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 => rfl
    | _ + 3 => omega
  exact LatinSquare.mem_tripleSet_iff.mp hmem

/-- The `3`-cycle `(1 3 2) ∈ S_4` (`1`-indexed `(243)`). -/
def cycle132 : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3 * Equiv.swap 3 2

lemma cycle132_def : cycle132 = Equiv.swap 1 3 * Equiv.swap 3 2 := by rfl

/-- Autoparatopism `(1; ((1 3 2), (1 3 2), (1 3 2)))` for class `c_{4.1.6}` on `Fin 4`
(`1`-indexed `(\mathrm{Id}_3; ((243), (243), (243)))`). -/
def theta416 : Paratopism (Fin 4) :=
  Paratopism.ofPair 1 ![cycle132, cycle132, cycle132]

lemma theta416_def :
    theta416 = Paratopism.ofPair 1 ![cycle132, cycle132, cycle132] := by rfl

/-- `latinSquare4_1` is fixed by `theta416`. -/
theorem latinSquare4_1_mem_fixedLatinSquares_theta416 :
    latinSquare4_1 ∈ fixedLatinSquares theta416 := by
  rw [theta416_def, mem_fixedLatinSquares_iff_forall_step, cycle132_def]
  decide

private def sigma416 (x : Fin 4) : Equiv.Perm (Fin 4) :=
  if x = 3 then cycle132 else if x = 2 then cycle132⁻¹ else 1

private lemma sigma416_comm (x : Fin 4) : sigma416 x * cycle132 = cycle132 * sigma416 x := by
  fin_cases x <;> simp only [sigma416, cycle132_def] <;> (apply Equiv.ext; decide)

private lemma sigma416_zero (x : Fin 4) : sigma416 x 0 = 0 := by
  fin_cases x <;> simp only [sigma416, cycle132_def] <;> decide

private lemma conj_theta416_eq (g₀ g₁ : Equiv.Perm (Fin 4))
    (hc₀ : g₀ * cycle132 = cycle132 * g₀) (hc₁ : g₁ * cycle132 = cycle132 * g₁) :
    Paratopism.ofPair 1 ![g₀, g₁, 1] * theta416 * (Paratopism.ofPair 1 ![g₀, g₁, 1])⁻¹ =
      theta416 := by
  rw [theta416_def, Paratopism.ofPair_inv]
  have h1 : (1 : Equiv.Perm (Fin 3))⁻¹ = 1 := inv_one
  rw [h1, Paratopism.ofPair_mul, Paratopism.ofPair_mul]
  apply congrArg (Paratopism.ofPair 1)
  ext i a
  fin_cases i
  · simp [hc₀]
  · simp [hc₁]
  · simp

private lemma eq_latinSquare4_1_of_fixed_theta416 {M : LatinSquare (Fin 4)}
    (hM : M ∈ fixedLatinSquares theta416) (h01 : M 0 1 = 1) (h10 : M 1 0 = 1) :
    M = latinSquare4_1 := by
  have hstep : ∀ r c : Fin 4, M (cycle132 r) (cycle132 c) = cycle132 (M r c) := by
    intro r c
    have h := (mem_fixedLatinSquares_iff_forall_step _ _ M).mp (theta416_def ▸ hM) r c
    simpa [stepTriple3] using h
  have hc0 : cycle132 0 = 0 := by rw [cycle132_def]; decide
  have hc1 : cycle132 1 = 3 := by rw [cycle132_def]; decide
  have hc3 : cycle132 3 = 2 := by rw [cycle132_def]; decide
  have hc2 : cycle132 2 = 1 := by rw [cycle132_def]; decide
  have hfix0 : ∀ x : Fin 4, cycle132 x = x → x = 0 := by rw [cycle132_def]; decide
  have e00 : M 0 0 = 0 := hfix0 (M 0 0) (by simpa [hc0] using (hstep 0 0).symm)
  have e03 : M 0 3 = 3 := by simpa [hc0, hc1, h01] using hstep 0 1
  have e02 : M 0 2 = 2 := by simpa [hc0, hc3, hc1, e03] using hstep 0 3
  have e30 : M 3 0 = 3 := by simpa [hc0, hc1, h10] using hstep 1 0
  have e20 : M 2 0 = 2 := by simpa [hc0, hc3, hc1, e30] using hstep 3 0
  have e11 : M 1 1 = 0 := by
    rcases h11 : M 1 1 with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => exact absurd (M.row_injective 1 (h11.trans h10.symm)) (by decide)
    | 2 =>
      have e33 : M 3 3 = 1 := by simpa [hc1, h11, hc2] using hstep 1 1
      have e22 : M 2 2 = 3 := by simpa [hc3, hc1, e33] using hstep 3 3
      rcases h12 : M 1 2 with ⟨w, hw⟩
      match w with
      | 0 =>
        have e31 : M 3 1 = 0 := by simpa [hc1, hc2, h12, hc0] using hstep 1 2
        have e23 : M 2 3 = 0 := by simpa [hc3, hc1, e31, hc0] using hstep 3 1
        have e13 : M 1 3 = 3 := fin4_eq_of_ne (M 1 3) 3 0 1 2 (by decide)
          (fun h ↦ absurd (M.col_injective 3 (h.trans e23.symm)) (by decide))
          (fun h ↦ absurd (M.row_injective 1 (h.trans h10.symm)) (by decide))
          (fun h ↦ absurd (M.row_injective 1 (h.trans h11.symm)) (by decide))
        exact absurd (M.col_injective 3 (e13.trans e03.symm)) (by decide)
      | 1 => exact absurd (M.row_injective 1 (h12.trans h10.symm)) (by decide)
      | 2 => exact absurd (M.col_injective 2 (h12.trans e02.symm)) (by decide)
      | 3 => exact absurd (M.col_injective 2 (e22.trans h12.symm)) (by decide)
      | _ + 4 => omega
    | 3 =>
      have e33 : M 3 3 = 2 := by simpa [hc1, h11, hc3] using hstep 1 1
      have e22 : M 2 2 = 1 := by simpa [hc3, hc2, e33] using hstep 3 3
      rcases h13 : M 1 3 with ⟨w, hw⟩
      match w with
      | 0 =>
        have e32 : M 3 2 = 0 := by simpa [hc1, hc3, h13, hc0] using hstep 1 3
        have e21 : M 2 1 = 0 := by simpa [hc3, hc2, e32, hc0] using hstep 3 2
        have e12 : M 1 2 = 2 := fin4_eq_of_ne (M 1 2) 2 0 1 3 (by decide)
          (fun h ↦ absurd (M.row_injective 1 (h.trans h13.symm)) (by decide))
          (fun h ↦ absurd (M.row_injective 1 (h.trans h10.symm)) (by decide))
          (fun h ↦ absurd (M.row_injective 1 (h.trans h11.symm)) (by decide))
        exact absurd (M.col_injective 2 (e12.trans e02.symm)) (by decide)
      | 1 => exact absurd (M.row_injective 1 (h13.trans h10.symm)) (by decide)
      | 2 =>
        have e32 : M 3 2 = 1 := by simpa [hc1, hc3, h13, hc2] using hstep 1 3
        have e21 : M 2 1 = 3 := by simpa [hc3, hc2, e32, hc1] using hstep 3 2
        exact absurd (M.col_injective 1 (e21.trans h11.symm)) (by decide)
      | 3 => exact absurd (M.col_injective 3 (h13.trans e03.symm)) (by decide)
      | _ + 4 => omega
    | _ + 4 => omega
  have e33 : M 3 3 = 0 := by simpa [hc1, e11, hc0] using hstep 1 1
  have e22 : M 2 2 = 0 := by simpa [hc3, e33, hc0] using hstep 3 3
  have e12 : M 1 2 = 3 := fin4_eq_of_ne (M 1 2) 3 0 1 2 (by decide)
    (fun h ↦ absurd (M.row_injective 1 (h.trans e11.symm)) (by decide))
    (fun h ↦ absurd (M.row_injective 1 (h.trans h10.symm)) (by decide))
    (fun h ↦ absurd (M.col_injective 2 (h.trans e02.symm)) (by decide))
  have e13 : M 1 3 = 2 := fin4_eq_of_ne (M 1 3) 2 0 1 3 (by decide)
    (fun h ↦ absurd (M.row_injective 1 (h.trans e11.symm)) (by decide))
    (fun h ↦ absurd (M.row_injective 1 (h.trans h10.symm)) (by decide))
    (fun h ↦ absurd (M.row_injective 1 (h.trans e12.symm)) (by decide))
  have e31 : M 3 1 = 2 := by simpa [hc1, hc2, e12, hc3] using hstep 1 2
  have e23 : M 2 3 = 1 := by simpa [hc3, hc1, e31, hc2] using hstep 3 1
  have e32 : M 3 2 = 1 := by simpa [hc1, hc3, e13, hc2] using hstep 1 3
  have e21 : M 2 1 = 3 := by simpa [hc3, hc2, e32, hc1] using hstep 3 2
  refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
  match r, c with
  | 0, 0 => exact e00 | 0, 1 => exact h01 | 0, 2 => exact e02 | 0, 3 => exact e03
  | 1, 0 => exact h10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
  | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
  | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
  | _ + 4, _ | _, _ + 4 => omega

/-- Every Latin square fixed by `theta416` (class `c_{4.1.6}`) is paratopic to `latinSquare4_1`
and therefore has `L.scs = 5`. -/
theorem scs_eq_five_of_mem_fixedLatinSquares_theta416 {L : LatinSquare (Fin 4)}
    (hL : L ∈ fixedLatinSquares theta416) : L.scs = 5 := by
  have hstep : ∀ r c : Fin 4, L (cycle132 r) (cycle132 c) = cycle132 (L r c) := by
    intro r c
    have h := (mem_fixedLatinSquares_iff_forall_step _ _ L).mp (theta416_def ▸ hL) r c
    simpa [stepTriple3] using h
  have hc0 : cycle132 0 = 0 := by rw [cycle132_def]; decide
  have hc1 : cycle132 1 = 3 := by rw [cycle132_def]; decide
  have hc3 : cycle132 3 = 2 := by rw [cycle132_def]; decide
  have hc2 : cycle132 2 = 1 := by rw [cycle132_def]; decide
  have hfix0 : ∀ x : Fin 4, cycle132 x = x → x = 0 := by rw [cycle132_def]; decide
  have h00 : L 0 0 = 0 := hfix0 (L 0 0) (by simpa [hc0] using (hstep 0 0).symm)
  let Φ : Paratopism (Fin 4) := Paratopism.ofPair 1 ![sigma416 (L 1 0), sigma416 (L 0 1), 1]
  let M : LatinSquare (Fin 4) := actLatinSquare Φ L
  have hM_fix : M ∈ fixedLatinSquares theta416 := by
    rw [mem_fixedLatinSquares_iff] at hL ⊢
    rw [← conj_theta416_eq (sigma416 (L 1 0)) (sigma416 (L 0 1))
      (sigma416_comm _) (sigma416_comm _)]
    exact (conj_mem_autoparatopismGroup_actLatinSquare_iff L Φ theta416).mpr hL
  have hM01 : M 0 1 = 1 := by
    have h01_ne : L 0 1 ≠ 0 := fun h ↦ absurd (L.row_injective 0 (h.trans h00.symm)) (by decide)
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (L 0 1) with
      h01 | h01 | h01 | h01
    · exact absurd h01 h01_ne
    · have hsig : sigma416 (L 0 1) 1 = 1 := by rw [h01]; simp only [sigma416]; decide
      have hact := actLatinSquare_ofPair_one_apply ![sigma416 (L 1 0), sigma416 (L 0 1), 1] L 0 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.Perm.coe_one, id_eq] at hact
      rw [sigma416_zero, hsig] at hact
      exact hact.trans h01
    · have h03 : L 0 3 = 1 := by simpa [hc0, hc1, h01, hc2] using hstep 0 1
      have hsig : sigma416 (L 0 1) 3 = 1 := by
        rw [h01]; simp only [sigma416, cycle132_def]; decide
      have hact := actLatinSquare_ofPair_one_apply ![sigma416 (L 1 0), sigma416 (L 0 1), 1] L 0 3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.Perm.coe_one, id_eq] at hact
      rw [sigma416_zero, hsig, h03] at hact
      exact hact
    · have h03 : L 0 3 = 2 := by simpa [hc0, hc1, h01, hc3] using hstep 0 1
      have h02 : L 0 2 = 1 := by simpa [hc0, hc3, h03, hc2] using hstep 0 3
      have hsig : sigma416 (L 0 1) 2 = 1 := by
        rw [h01]; simp only [sigma416, cycle132_def]; decide
      have hact := actLatinSquare_ofPair_one_apply ![sigma416 (L 1 0), sigma416 (L 0 1), 1] L 0 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.Perm.coe_one, id_eq] at hact
      rw [sigma416_zero, hsig, h02] at hact
      exact hact
  have hM10 : M 1 0 = 1 := by
    have h10_ne : L 1 0 ≠ 0 := fun h ↦ absurd (L.col_injective 0 (h.trans h00.symm)) (by decide)
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (L 1 0) with
      h10 | h10 | h10 | h10
    · exact absurd h10 h10_ne
    · have hsig : sigma416 (L 1 0) 1 = 1 := by rw [h10]; simp only [sigma416]; decide
      have hact := actLatinSquare_ofPair_one_apply ![sigma416 (L 1 0), sigma416 (L 0 1), 1] L 1 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.Perm.coe_one, id_eq] at hact
      rw [sigma416_zero, hsig] at hact
      exact hact.trans h10
    · have h30 : L 3 0 = 1 := by simpa [hc0, hc1, h10, hc2] using hstep 1 0
      have hsig : sigma416 (L 1 0) 3 = 1 := by
        rw [h10]; simp only [sigma416, cycle132_def]; decide
      have hact := actLatinSquare_ofPair_one_apply ![sigma416 (L 1 0), sigma416 (L 0 1), 1] L 3 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.Perm.coe_one, id_eq] at hact
      rw [sigma416_zero, hsig, h30] at hact
      exact hact
    · have h30 : L 3 0 = 2 := by simpa [hc0, hc1, h10, hc3] using hstep 1 0
      have h20 : L 2 0 = 1 := by simpa [hc0, hc3, h30, hc2] using hstep 3 0
      have hsig : sigma416 (L 1 0) 2 = 1 := by
        rw [h10]; simp only [sigma416, cycle132_def]; decide
      have hact := actLatinSquare_ofPair_one_apply ![sigma416 (L 1 0), sigma416 (L 0 1), 1] L 2 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.Perm.coe_one, id_eq] at hact
      rw [sigma416_zero, hsig, h20] at hact
      exact hact
  have hM_eq : M = latinSquare4_1 := eq_latinSquare4_1_of_fixed_theta416 hM_fix hM01 hM10
  have hscs := scsTheta_conj_actLatinSquare Φ 1 L
  simp only [mul_one, mul_inv_cancel, scsTheta_one_eq_scs] at hscs
  change M.scs = L.scs at hscs
  rw [← hscs, hM_eq, latinSquare4_1_scs_eq_five]

/-- Strict separation witnessing why Lemma 2.4's restricted infimum bound
(`scsThetaOrder_le_sInf_pow_image`) cannot by itself yield Proposition 2.5's order-level
inequality: for `theta416` (class `c_{4.1.6}`), `scsThetaOrder 4 (theta416 ^ 0) ≤ 4 < 5 =
sInf ((scsTheta (theta416 ^ 0)) '' fixedLatinSquares theta416)`. -/
theorem scsThetaOrder_lt_sInf_pow_image_theta416 :
    scsThetaOrder 4 (theta416 ^ 0) <
      sInf ((scsTheta (theta416 ^ 0)) '' fixedLatinSquares theta416) := by
  have himg : (scsTheta (theta416 ^ 0)) '' fixedLatinSquares theta416 = {5} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff, pow_zero, scsTheta_one_eq_scs]
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact scs_eq_five_of_mem_fixedLatinSquares_theta416 hL
    · rintro rfl
      exact ⟨latinSquare4_1, latinSquare4_1_mem_fixedLatinSquares_theta416,
        latinSquare4_1_scs_eq_five⟩
  have hle4 : scsThetaOrder 4 (theta416 ^ 0) ≤ 4 := by
    rw [pow_zero, scsThetaOrder_one_eq_scsOrder]
    simpa using LatinSquare.scsOrder_two_mul_le 2
  rw [himg, csInf_singleton]
  omega

/-! ### Order-`3` Proposition 2.5 power comparison (`n ≤ 3`) -/

private def fin3Perm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2
  | 3 => Equiv.swap 1 2
  | 4 => cycle012
  | 5 => cycle012⁻¹

private lemma exists_fin3Perm (p : Equiv.Perm (Fin 3)) : ∃ i : Fin 6, p = fin3Perm i := by
  have h01 : p 0 ≠ p 1 := fun h ↦ absurd (p.injective h) (by decide)
  have finish : ∀ i : Fin 6, p 0 = fin3Perm i 0 → p 1 = fin3Perm i 1 → p = fin3Perm i := by
    intro i hp0 hp1
    ext ⟨x, hx⟩
    match x with
    | 0 => exact congrArg Fin.val hp0
    | 1 => exact congrArg Fin.val hp1
    | 2 =>
      have h2_ne0 : p 2 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
      have h2_ne1 : p 2 ≠ p 1 := fun h ↦ absurd (p.injective h) (by decide)
      have hf2_ne0 : fin3Perm i 2 ≠ fin3Perm i 0 := fun h ↦
        absurd ((fin3Perm i).injective h) (by decide)
      have hf2_ne1 : fin3Perm i 2 ≠ fin3Perm i 1 := fun h ↦
        absurd ((fin3Perm i).injective h) (by decide)
      exact congrArg Fin.val
        (fin3_third_eq (p 0) (p 1) (p 2) (fin3Perm i 2) h01 h2_ne0 h2_ne1
          (hp0 ▸ hf2_ne0) (hp1 ▸ hf2_ne1))
    | _ + 3 => omega
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (p 0) with hp0 | hp0 | hp0 <;>
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (p 1) with hp1 | hp1 | hp1
  · exact absurd (hp0.trans hp1.symm) h01
  · exact ⟨0, finish 0 hp0 (by rw [hp1]; rfl)⟩
  · exact ⟨3, finish 3 hp0 (by rw [hp1]; decide)⟩
  · exact ⟨1, finish 1 (by rw [hp0]; decide) (by rw [hp1]; decide)⟩
  · exact absurd (hp0.trans hp1.symm) h01
  · exact ⟨4, finish 4 (by rw [hp0, fin3Perm, cycle012_def]; decide)
      (by rw [hp1, fin3Perm, cycle012_def]; decide)⟩
  · exact ⟨5, finish 5 (by rw [hp0, fin3Perm, cycle012_def]; decide)
      (by rw [hp1, fin3Perm, cycle012_def]; decide)⟩
  · exact ⟨2, finish 2 (by rw [hp0]; decide) (by rw [hp1]; decide)⟩
  · exact absurd (hp0.trans hp1.symm) h01

private def fin3PermFun : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2]
  | 1 => ![1, 0, 2]
  | 2 => ![2, 1, 0]
  | 3 => ![0, 2, 1]
  | 4 => ![1, 2, 0]
  | 5 => ![2, 0, 1]

private lemma fin3Perm_apply (i : Fin 6) (x : Fin 3) : fin3Perm i x = fin3PermFun i x := by
  dsimp only [fin3Perm]
  rw [cycle012_def]
  revert i x
  decide

private def stepFun3 (i₀ i₁ i₂ i₃ : Fin 6) (e : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
  fun k ↦
    let idx : Fin 3 := fin3PermFun i₀ k
    fin3PermFun (match idx with | 0 => i₁ | 1 => i₂ | 2 => i₃) (e idx)

private lemma stepTriple3_fin3Perm_eq (i₀ i₁ i₂ i₃ : Fin 6) (e : Fin 3 → Fin 3) :
    stepTriple3 (fin3Perm i₀) ![fin3Perm i₁, fin3Perm i₂, fin3Perm i₃] e =
      stepFun3 i₀ i₁ i₂ i₃ e := by
  ext k
  simp only [stepTriple3, stepFun3]
  rw [fin3Perm_apply i₀ k]
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (fin3PermFun i₀ k) with
    h | h | h <;> simp [h, fin3Perm_apply]

private lemma fin3Square_paratopic_check :
    ∀ i : Fin 12, ∃ a b : Fin 6, ∀ r c : Fin 3,
      fin3Tables i (fin3PermFun a r) c = fin3PermFun b (fin3Tables 0 r c) := by
  decide

private lemma scs_fin_three_eq_two (L : LatinSquare (Fin 3)) : L.scs = 2 := by
  have heq : ∀ M : LatinSquare (Fin 3), M.scs = latinSquare3.scs := fun M ↦ by
    obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem M
    obtain ⟨a, b, hab⟩ := fin3Square_paratopic_check i
    have hact : actLatinSquare (Paratopism.ofPair 1 ![fin3Perm a, 1, fin3Perm b]) latinSquare3 =
        fin3Square i := by
      refine LatinSquare.ext fun r c ↦ ?_
      obtain ⟨r', rfl⟩ := (fin3Perm a).surjective r
      have h1 := actLatinSquare_ofPair_one_apply ![fin3Perm a, 1, fin3Perm b] latinSquare3 r' c
      simp only [Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h1
      have h2 : fin3Square i (fin3Perm a r') c = fin3Perm b (latinSquare3 r' c) := by
        change fin3Tables i (fin3Perm a r') c = fin3Perm b (fin3Tables 0 r' c)
        rw [fin3Perm_apply, fin3Perm_apply]
        exact hab r' c
      rw [h1, h2]
    have hscs := scsTheta_conj_actLatinSquare
      (Paratopism.ofPair 1 ![fin3Perm a, 1, fin3Perm b]) 1 latinSquare3
    simp only [mul_one, mul_inv_cancel, scsTheta_one_eq_scs] at hscs
    rw [← hact, hscs]
  obtain ⟨M, hM⟩ := LatinSquare.exists_latinSquare_scs_eq_scsOrder 3
  have hord : LatinSquare.scsOrder 3 = 2 := by
    simpa using LatinSquare.scsOrder_eq_sq_div_four_of_le_three (n := 3) (by decide)
  rw [heq L, ← heq M, hM, hord]

private lemma fin3_order_six_witness_check :
    ∀ i₀ i₁ i₂ i₃ : Fin 6,
      (∀ r c : Fin 3,
        fin3Tables 0
          (stepFun3 i₀ i₁ i₂ i₃ ![r, c, fin3Tables 0 r c] 0)
          (stepFun3 i₀ i₁ i₂ i₃ ![r, c, fin3Tables 0 r c] 1) =
        stepFun3 i₀ i₁ i₂ i₃ ![r, c, fin3Tables 0 r c] 2) →
      (i₀ = 0 ∧ i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 0) ∨
      ((∀ k : Fin 3, fin3PermFun i₀ (fin3PermFun i₀ k) = k) ∧
        ∀ a k : Fin 3, (stepFun3 i₀ i₁ i₂ i₃)^[2] ![a, a, a] k = a) ∨
      ((∀ k : Fin 3, fin3PermFun i₀ (fin3PermFun i₀ (fin3PermFun i₀ k)) = k) ∧
        ∀ a k : Fin 3, (stepFun3 i₀ i₁ i₂ i₃)^[3] ![a, a, a] k = a) ∨
      (∀ j : Fin 12,
        fin3Tables j 0 0 = fin3Tables 0 0 0 →
        (∀ a b : Fin 3,
          fin3Tables j
            (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 0)
            (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 1) =
          stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 2) → j = 0) ∨
      (∀ j : Fin 12,
        fin3Tables j 1 1 = fin3Tables 0 1 1 →
        (∀ a b : Fin 3,
          fin3Tables j
            (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 0)
            (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 1) =
          stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 2) → j = 0) := by
  decide

private lemma order_le_three_of_scs_ge_two_fin_three {Θ : Paratopism (Fin 3)}
    (hL : latinSquare3 ∈ fixedLatinSquares Θ) (hge : 2 ≤ scsTheta Θ latinSquare3) :
    Θ = 1 ∨ Θ ^ 2 = 1 ∨ Θ ^ 3 = 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_fin3Perm Θ.coordPerm
  obtain ⟨i₁, hi₁⟩ := exists_fin3Perm (Θ.compPerm 0)
  obtain ⟨i₂, hi₂⟩ := exists_fin3Perm (Θ.compPerm 1)
  obtain ⟨i₃, hi₃⟩ := exists_fin3Perm (Θ.compPerm 2)
  let f : Fin 3 → Equiv.Perm (Fin 3) := ![fin3Perm i₁, fin3Perm i₂, fin3Perm i₃]
  have hf : Θ.compPerm = f := by
    ext j a
    fin_cases j <;> simp [f, hi₁, hi₂, hi₃]
  have hΘ : Θ = Paratopism.ofPair (fin3Perm i₀) f := by
    apply Paratopism.ext_pair
    · rw [Paratopism.coordPerm_ofPair, hi₀]
    · rw [Paratopism.compPerm_ofPair, hf]
  have hfix : ∀ r c : Fin 3,
      fin3Tables 0
        (stepFun3 i₀ i₁ i₂ i₃ ![r, c, fin3Tables 0 r c] 0)
        (stepFun3 i₀ i₁ i₂ i₃ ![r, c, fin3Tables 0 r c] 1) =
      stepFun3 i₀ i₁ i₂ i₃ ![r, c, fin3Tables 0 r c] 2 := by
    have h := (mem_fixedLatinSquares_iff_forall_step _ _ latinSquare3).mp (hΘ ▸ hL)
    intro r c
    have h' := h r c
    change fin3Tables 0
        (stepTriple3 (fin3Perm i₀) f ![r, c, fin3Tables 0 r c] 0)
        (stepTriple3 (fin3Perm i₀) f ![r, c, fin3Tables 0 r c] 1) =
      stepTriple3 (fin3Perm i₀) f ![r, c, fin3Tables 0 r c] 2 at h'
    dsimp only [f] at h'
    rwa [stepTriple3_fin3Perm_eq] at h'
  have absurd_cell : ∀ r c : Fin 3,
      (∀ j : Fin 12,
        fin3Tables j r c = fin3Tables 0 r c →
        (∀ a b : Fin 3,
          fin3Tables j
            (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 0)
            (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 1) =
          stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 2) → j = 0) → False := by
    intro r c huniq
    let P : Fin 3 → Fin 3 → Option (Fin 3) :=
      fun u v ↦ if (u, v) = (r, c) then some (latinSquare3 r c) else none
    have hU : IsUniquelyThetaCompletableTo Θ P latinSquare3 := by
      rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff]
      refine ⟨⟨?_, hL, ?_⟩, fun L' hL' hExt' ↦ ?_⟩
      · rw [isPartialLatinSquare_iff]
        refine ⟨fun r₁ c₁ c₂ s h₁ h₂ ↦ ?_, fun c₁ r₁ r₂ s h₁ h₂ ↦ ?_⟩
        · simp only [P] at h₁ h₂
          split_ifs at h₁ h₂ with hp₁ hp₂
          exact (Prod.mk.inj hp₁).2.trans (Prod.mk.inj hp₂).2.symm
        · simp only [P] at h₁ h₂
          split_ifs at h₁ h₂ with hp₁ hp₂
          exact (Prod.mk.inj hp₁).1.trans (Prod.mk.inj hp₂).1.symm
      · intro u v s huv
        simp only [P] at huv
        split_ifs at huv with hp
        rcases hp with ⟨rfl, rfl⟩
        exact Option.some.inj huv
      · obtain ⟨j, rfl⟩ := latinSquare_fin_three_mem L'
        have hfix' : ∀ a b : Fin 3,
            fin3Tables j
              (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 0)
              (stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 1) =
            stepFun3 i₀ i₁ i₂ i₃ ![a, b, fin3Tables j a b] 2 := by
          have h := (mem_fixedLatinSquares_iff_forall_step _ _ (fin3Square j)).mp (hΘ ▸ hL')
          intro a b
          have h' := h a b
          change fin3Tables j
              (stepTriple3 (fin3Perm i₀) f ![a, b, fin3Tables j a b] 0)
              (stepTriple3 (fin3Perm i₀) f ![a, b, fin3Tables j a b] 1) =
            stepTriple3 (fin3Perm i₀) f ![a, b, fin3Tables j a b] 2 at h'
          dsimp only [f] at h'
          rwa [stepTriple3_fin3Perm_eq] at h'
        have hrc' : fin3Tables j r c = fin3Tables 0 r c :=
          hExt' r c (latinSquare3 r c) (by simp [P])
        have hj0 := huniq j hrc' hfix'
        subst hj0
        exact LatinSquare.ext fun u v ↦ rfl
    have hle1 : scsTheta Θ latinSquare3 ≤ 1 := by
      refine (scsTheta_le_of_isUniquelyThetaCompletableTo hU).trans_eq ?_
      rw [LatinSquare.filledCellCount_def]
      have hfc : LatinSquare.filledCells P = {(r, c)} := by
        ext ⟨u, v⟩
        simp [P, LatinSquare.mem_filledCells_iff]
      rw [hfc, Finset.card_singleton]
    omega
  rcases fin3_order_six_witness_check i₀ i₁ i₂ i₃ hfix with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨hπ2, hf2⟩ | ⟨hπ3, hf3⟩ | h00 | h11
  · left
    rw [hΘ]
    apply Paratopism.ext_pair
    · simp [fin3Perm]
    · rw [Paratopism.compPerm_ofPair, Paratopism.compPerm_one]
      ext j a
      fin_cases j <;> rfl
  · right; left
    rw [hΘ]
    refine ofPair_pow_eq_one_of_stepTriple3 (fin3Perm i₀) f 2 (fun k ↦ ?_) (fun a k ↦ ?_)
    · rw [sq, Equiv.Perm.mul_apply, fin3Perm_apply, fin3Perm_apply]
      exact hπ2 k
    · simp only [f, Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, stepTriple3_fin3Perm_eq] at hf2 ⊢
      exact hf2 a k
  · right; right
    rw [hΘ]
    refine ofPair_pow_eq_one_of_stepTriple3 (fin3Perm i₀) f 3 (fun k ↦ ?_) (fun a k ↦ ?_)
    · rw [pow_succ, Equiv.Perm.mul_apply, sq, Equiv.Perm.mul_apply, fin3Perm_apply,
        fin3Perm_apply, fin3Perm_apply]
      exact hπ3 k
    · simp only [f, Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, stepTriple3_fin3Perm_eq] at hf3 ⊢
      exact hf3 a k
  · exact absurd (absurd_cell 0 0 h00) id
  · exact absurd (absurd_cell 1 1 h11) id

/-- For order `n ≤ 3` and any paratopism `Θ` with nonempty fixed locus,
`scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_le_three {n : ℕ} (hn : n ≤ 3)
    {Θ : Paratopism (Fin n)} (hne : (fixedLatinSquares Θ).Nonempty) (k : ℕ) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  by_cases hn2 : n ≤ 2
  · exact scsThetaOrder_le_scsThetaOrder_pow_of_le_two hn2 hne k
  · have hn3 : n = 3 := by omega
    subst hn3
    have hle2 : scsThetaOrder 3 Θ ≤ 2 := by
      obtain ⟨L, hL⟩ := hne
      rw [scsThetaOrder_def]
      calc
        sInf ((scsTheta Θ) '' fixedLatinSquares Θ) ≤ scsTheta Θ L :=
          Nat.sInf_le ⟨L, hL, rfl⟩
        _ ≤ L.scs := scsTheta_le_scs hL
        _ = 2 := scs_fin_three_eq_two L
    by_cases hle1 : scsThetaOrder 3 Θ ≤ 1
    · exact scsThetaOrder_le_scsThetaOrder_pow_of_le_one hne hle1 k
    · have heq2 : scsThetaOrder 3 Θ = 2 := by omega
      obtain ⟨L, hL⟩ := hne
      obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L
      obtain ⟨a, b, hab⟩ := fin3Square_paratopic_check i
      let Φ : Paratopism (Fin 3) := Paratopism.ofPair 1 ![fin3Perm a, 1, fin3Perm b]
      have hact : actLatinSquare Φ latinSquare3 = fin3Square i := by
        refine LatinSquare.ext fun r c ↦ ?_
        obtain ⟨r', rfl⟩ := (fin3Perm a).surjective r
        have h1 := actLatinSquare_ofPair_one_apply ![fin3Perm a, 1, fin3Perm b] latinSquare3 r' c
        simp only [Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h1
        have h2 : fin3Square i (fin3Perm a r') c = fin3Perm b (latinSquare3 r' c) := by
          change fin3Tables i (fin3Perm a r') c = fin3Perm b (fin3Tables 0 r' c)
          rw [fin3Perm_apply, fin3Perm_apply]
          exact hab r' c
        rw [h1, h2]
      let Θ' : Paratopism (Fin 3) := Φ⁻¹ * Θ * Φ
      have hL3_fix : latinSquare3 ∈ fixedLatinSquares Θ' := by
        rw [mem_fixedLatinSquares_iff] at hL ⊢
        have h1 := (conj_mem_autoparatopismGroup_actLatinSquare_iff (fin3Square i) Φ⁻¹ Θ).mpr hL
        rw [← hact, actLatinSquare_inv_self] at h1
        simpa [Θ'] using h1
      have hscs_eq : scsTheta Θ' latinSquare3 = scsTheta Θ (fin3Square i) := by
        have h1 := scsTheta_conj_actLatinSquare Φ⁻¹ Θ (fin3Square i)
        nth_rw 1 [← hact] at h1
        rw [actLatinSquare_inv_self] at h1
        simpa [Θ'] using h1
      have hge2 : 2 ≤ scsTheta Θ' latinSquare3 := by
        rw [hscs_eq]
        have hmem : scsTheta Θ (fin3Square i) ∈ (scsTheta Θ) '' fixedLatinSquares Θ :=
          ⟨fin3Square i, hL, rfl⟩
        have hle := Nat.sInf_le hmem
        rw [← scsThetaOrder_def, heq2] at hle
        exact hle
      have hpow_or : Θ' = 1 ∨ Θ' ^ 2 = 1 ∨ Θ' ^ 3 = 1 :=
        order_le_three_of_scs_ge_two_fin_three hL3_fix hge2
      have hord_eq : orderOf Θ' = orderOf Θ := by
        simpa [Θ', mul_assoc] using (MulAut.conj Φ⁻¹).orderOf_eq Θ
      have h1_eq : scsThetaOrder 3 1 = 2 := by
        rw [scsThetaOrder_one_eq_scsOrder]
        simpa using LatinSquare.scsOrder_eq_sq_div_four_of_le_three (n := 3) (by decide)
      have hle_one : scsThetaOrder 3 Θ ≤ scsThetaOrder 3 1 := by omega
      rcases hpow_or with h1 | h2 | h3
      · have hΘ1 : Θ = 1 := by
          have hord1 : orderOf Θ = 1 := by rw [← hord_eq, h1, orderOf_one]
          exact orderOf_eq_one_iff.mp hord1
        simp [hΘ1]
      · by_cases h1' : Θ' = 1
        · have hord1 : orderOf Θ = 1 := by rw [← hord_eq, h1', orderOf_one]
          simp [orderOf_eq_one_iff.mp hord1]
        · have hord2 : orderOf Θ = 2 := by
            rw [← hord_eq]
            exact orderOf_eq_prime h2 h1'
          exact scsThetaOrder_le_scsThetaOrder_pow_of_prime_order ⟨fin3Square i, hL⟩
            (by rw [hord2]; exact Nat.prime_two) hle_one k
      · by_cases h1' : Θ' = 1
        · have hord1 : orderOf Θ = 1 := by rw [← hord_eq, h1', orderOf_one]
          simp [orderOf_eq_one_iff.mp hord1]
        · have hord3 : orderOf Θ = 3 := by
            rw [← hord_eq]
            exact orderOf_eq_prime h3 h1'
          exact scsThetaOrder_le_scsThetaOrder_pow_of_prime_order ⟨fin3Square i, hL⟩
            (by rw [hord3]; exact Nat.prime_three) hle_one k

/-- Unconditional order-level Proposition 2.5 bound for `n ≤ 3` in `Finset.inf'` form:
$\mathrm{scs}_\Theta(n) \le \min_{0 \le k < o(\Theta)} \mathrm{scs}_{\Theta^k}(n)$. -/
theorem scsThetaOrder_le_inf'_pow_of_le_three {n : ℕ} (hn : n ≤ 3)
    {Θ : Paratopism (Fin n)} (hne : (fixedLatinSquares Θ).Nonempty) :
    scsThetaOrder n Θ ≤
      (Finset.range (orderOf Θ)).inf'
        (Finset.nonempty_range_iff.mpr (orderOf_pos Θ).ne')
        fun k ↦ scsThetaOrder n (Θ ^ k) :=
  Finset.le_inf' _ _ fun k _ ↦ scsThetaOrder_le_scsThetaOrder_pow_of_le_three hn hne k

end Papers.arxiv_2609_21532
