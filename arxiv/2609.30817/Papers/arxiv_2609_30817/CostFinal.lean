module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.ConcreteCycle
public import Papers.arxiv_2609_30817.CostTotalBounds
public import Papers.arxiv_2609_30817.FlowerAutomaton

/-!
# End-to-End Verified Decision-and-Search Algorithm (`arXiv:2609.30817v2`)

Assembles the initial maximum-length and pure-power scans (`CostInitial`), concrete cycle
preprocessing and compression (`ConcreteCycle`), prefix search (`CostPrefix`), and stored-matrix
descent (`CostCycleSolver`) into the single executable `CostFinal.solveW`, proving full
completeness/uncompletability correctness (including zero literal flower transition matrices) and
the polynomial register-work bound `4174 * (L + d + 1) ^ 14` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostFinal.cycleW`,
  `Papers.arxiv_2609_30817.CostFinal.cycleW_def`,
  `Papers.arxiv_2609_30817.CostFinal.cycleW_correct`
* `Papers.arxiv_2609_30817.CostFinal.solveW`,
  `Papers.arxiv_2609_30817.CostFinal.solveW_def`,
  `Papers.arxiv_2609_30817.CostFinal.solveW_correct`,
  `Papers.arxiv_2609_30817.CostFinal.solveW_flower_correct`,
  `Papers.arxiv_2609_30817.CostFinal.solveW_cost`
* `Papers.arxiv_2609_30817.CostFinal.verified_decision_and_search`,
  `Papers.arxiv_2609_30817.CostFinal.solveW_polynomial`,
  `Papers.arxiv_2609_30817.CostFinal.fully_verified_construction`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:formal-cost}`, and ).
* `anc/proof/Proof/CostFinal.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostFinal

open CostModel CodeAutomaton

/-- Dispatch to `ConcreteCycle.solveW` once a positive pure-power codeword `a ^ r` is found. -/
def cycleW {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k : ℕ) :
    (r : ℕ) → 0 < r → List.replicate r a ∈ cs.toFinset → Work (Option (List (Fin d)))
  | 0, hr, _ => False.elim (Nat.not_lt_zero 0 hr)
  | r + 1, _, hpow => ConcreteCycle.solveW cs hcs hcode a k r hpow

/-- Definitional unfolding of `cycleW`. -/
theorem cycleW_def {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k r : ℕ) (hr : 0 < r)
    (hpow : List.replicate r a ∈ cs.toFinset) :
    cycleW cs hcs hcode a k r hr hpow =
      match r, hr, hpow with
      | 0, hr, _ => False.elim (Nat.not_lt_zero 0 hr)
      | r' + 1, _, hpow' => ConcreteCycle.solveW cs hcs hcode a k r' hpow' := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero 0 hr)
  | succ r' => rfl

/-- Functional correctness of `cycleW` against `CostInitial.ResultSpec`. -/
theorem cycleW_correct {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k : ℕ) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k)
    (r : ℕ) (hr : 0 < r) (hpow : List.replicate r a ∈ cs.toFinset) :
    CostInitial.ResultSpec cs k (cycleW cs hcs hcode a k r hr hpow).value := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero 0 hr)
  | succ r =>
    rw [cycleW_def]
    exact ConcreteCycle.solveW_correct cs hcs hcode a k r hpow hk hpos hbound

/-- End-to-end executable decision-and-search algorithm computing `k`, scanning for pure powers,
and deciding completeness or producing a quadratic-length uncompletable witness word. -/
def solveW {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    Work (Option (List (Fin d))) :=
  let maximum := CostInitial.maxLengthW cs
  let a : Fin d := ⟨0, CostInitial.alphabet_positive cs hne hpos⟩
  let result := CostInitial.solveW a cs maximum.value hpos (cycleW cs hcs hcode a maximum.value)
  ⟨result.value, maximum.cost + result.cost + 1⟩

/-- Definitional unfolding of `solveW`. -/
theorem solveW_def {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    solveW cs hcs hne hpos hcode =
      let maximum := CostInitial.maxLengthW cs
      let a : Fin d := ⟨0, CostInitial.alphabet_positive cs hne hpos⟩
      let result := CostInitial.solveW a cs maximum.value hpos
        (cycleW cs hcs hcode a maximum.value)
      ⟨result.value, maximum.cost + result.cost + 1⟩ := rfl

/-- Functional correctness of `solveW` against `CostInitial.ResultSpec` with length bound
`maxLength cs.toFinset`. -/
theorem solveW_correct {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    CostInitial.ResultSpec cs (maxLength cs.toFinset) (solveW cs hcs hne hpos hcode).value := by
  let maximum := CostInitial.maxLengthW cs
  let a : Fin d := ⟨0, CostInitial.alphabet_positive cs hne hpos⟩
  have hk : 1 ≤ maximum.value := CostInitial.maxLengthW_positive cs hne hpos
  have hbound : ∀ c ∈ cs, c.length ≤ maximum.value := by
    intro c hc
    simpa only [maximum, CostInitial.maxLengthW_value, ← maxLength_def] using
      word_length_le_maxLength cs.toFinset c (List.mem_toFinset.mpr hc)
  have hresult := CostInitial.solveW_correct a cs maximum.value hk hpos hbound
    (cycleW cs hcs hcode a maximum.value)
    (fun r hr hpow ↦ cycleW_correct cs hcs hcode a maximum.value hk hpos hbound r hr hpow)
  simpa only [solveW_def, maximum, CostInitial.maxLengthW_value, ← maxLength_def] using hresult

/-- Functional correctness of `solveW` including the zero literal flower transition matrix
certificate `FlowerAutomaton.transition cs.toFinset w = 0` on the incomplete branch. -/
theorem solveW_flower_correct {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    match (solveW cs hcs hne hpos hcode).value with
    | none => ∀ w, Target.Completable cs.toFinset w
    | some w => w.length ≤ 4 * (maxLength cs.toFinset) ^ 2 - 3 * maxLength cs.toFinset ∧
        ¬ Target.Completable cs.toFinset w ∧ FlowerAutomaton.transition cs.toFinset w = 0 := by
  have h := solveW_correct cs hcs hne hpos hcode
  have hpos' : ∀ c ∈ cs.toFinset, c ≠ [] := fun c hc ↦
    List.length_pos_iff.mp (hpos c (List.mem_toFinset.mp hc))
  cases ho : (solveW cs hcs hne hpos hcode).value with
  | none =>
    simpa only [ho, CostInitial.ResultSpec_def] using h
  | some w =>
    rw [ho, CostInitial.ResultSpec_def] at h
    rcases h with ⟨hlen, hw⟩
    refine ⟨hlen, hw, ?_⟩
    exact (FlowerAutomaton.transition_zero_iff cs.toFinset hpos' w).mpr hw

/-- Register-work bound for `solveW` in terms of `CostTotalBounds.totalPolynomial`. -/
theorem solveW_cost {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    (solveW cs hcs hne hpos hcode).cost ≤
      CostTotalBounds.totalPolynomial (totalLength cs.toFinset) d := by
  let L := totalLength cs.toFinset
  let maximum := CostInitial.maxLengthW cs
  let a : Fin d := ⟨0, CostInitial.alphabet_positive cs hne hpos⟩
  have hL : cs.length ≤ L := by
    have hle := code_card_le_totalLength cs.toFinset (by simpa using hpos)
    simpa only [L, List.toFinset_card_of_nodup hcs] using hle
  have hkL : maximum.value ≤ L := by
    dsimp only [maximum, L]
    rw [CostInitial.maxLengthW_value, ← maxLength_def]
    exact maxLength_le_totalLength cs.toFinset
  have hbound : ∀ c ∈ cs, c.length ≤ maximum.value := by
    intro c hc
    simpa only [maximum, CostInitial.maxLengthW_value, ← maxLength_def] using
      word_length_le_maxLength cs.toFinset c (List.mem_toFinset.mpr hc)
  have hmax := CostInitial.maxLengthW_polynomial cs maximum.value L hkL hL hbound
  have hcycle : ∀ r hr hpow, (cycleW cs hcs hcode a maximum.value r hr hpow).cost ≤
      CostTotalBounds.preparationPolynomial L d +
        CostTotalBounds.cycleKernelPolynomial L d := by
    intro r hr hpow
    cases r with
    | zero => exact False.elim (Nat.not_lt_zero 0 hr)
    | succ r =>
      rw [cycleW_def]
      exact ConcreteCycle.solveW_cost cs hcs hne hpos hcode a maximum.value r hpow hbound hkL
  have hinit := CostInitial.solveW_polynomial a cs maximum.value L hkL hL hpos hbound
    (cycleW cs hcs hcode a maximum.value)
    (CostTotalBounds.preparationPolynomial L d + CostTotalBounds.cycleKernelPolynomial L d)
    hcycle
  rw [solveW_def, CostTotalBounds.totalPolynomial_def]
  dsimp only [L, maximum, a] at hmax hinit ⊢
  omega

/-- Combined correctness and `totalPolynomial` register-work theorem for `solveW`. -/
theorem verified_decision_and_search {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    CostInitial.ResultSpec cs (maxLength cs.toFinset) (solveW cs hcs hne hpos hcode).value ∧
      (solveW cs hcs hne hpos hcode).cost ≤
        CostTotalBounds.totalPolynomial (totalLength cs.toFinset) d :=
  ⟨solveW_correct cs hcs hne hpos hcode, solveW_cost cs hcs hne hpos hcode⟩

/-- Explicit degree-14 monomial register-work bound `4174 * (L + d + 1) ^ 14` for `solveW`. -/
theorem solveW_polynomial {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    (solveW cs hcs hne hpos hcode).cost ≤ 4174 * (totalLength cs.toFinset + d + 1) ^ 14 :=
  (solveW_cost cs hcs hne hpos hcode).trans
    (CostTotalBounds.totalPolynomial_le_monomial (totalLength cs.toFinset) d)

/-- Fully verified algorithm: decides completeness or constructs an uncompletable word of
quadratic length, kills the literal flower automaton, and proves a polynomial work bound in one
and the same executable function `solveW`. -/
theorem fully_verified_construction {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset) :
    (match (solveW cs hcs hne hpos hcode).value with
    | none => ∀ w, Target.Completable cs.toFinset w
    | some w => w.length ≤ 4 * (maxLength cs.toFinset) ^ 2 - 3 * maxLength cs.toFinset ∧
        ¬ Target.Completable cs.toFinset w ∧ FlowerAutomaton.transition cs.toFinset w = 0) ∧
      (solveW cs hcs hne hpos hcode).cost ≤ 4174 * (totalLength cs.toFinset + d + 1) ^ 14 :=
  ⟨solveW_flower_correct cs hcs hne hpos hcode, solveW_polynomial cs hcs hne hpos hcode⟩

end CostFinal

end Papers.arxiv_2609_30817
