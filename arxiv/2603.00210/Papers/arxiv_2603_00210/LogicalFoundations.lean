module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Arithmetic.LobIncompleteness
public import Papers.arxiv_2603_00210.UniversalHardness

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Appendix A: Logical Foundations of Clustering Limits

This module formalizes Appendix A (`main.tex:1667–1890`) of Angshul Majumdar, *"Universal
NP-Hardness of Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean
axioms:

- **Arithmetized UCP instances and concrete Gödel-coded metric-conflict realization**
  (`ArithmetizedUCPSystem`, `optPred`, `correctPred`, `uConfArithSystem`): general arithmetical
  interface for polynomial-time / decidable clustering utilities with bounded partition codes
  (`main.tex:1672–1727`), instantiated concretely on `{0, 1, 2}` graph-metric instances under
  `uConf`.
- **Sound results of Appendix A**:
  - `lem_opt_representable` (`lem:opt_rep`, `main.tex:1704`): `OPT(i, p)` is strongly numeralwise
    `Σ₁`-representable in every extension `T ⊇ robinsonQ`.
  - `lem_correct_representable` (`lem:correct_rep`, `main.tex:1729`): `Correct_A(i)` is positively
    `Σ₁`-representable for every partial computable algorithm `A` (and strongly numeralwise
    representable for every total computable algorithm) in every `T ⊇ robinsonQ`.
  - `thm_lob` (`thm:lob`, `main.tex:1744`): Löb's theorem.
  - `thm_lob_no_uniform_self_certification` and `thm_lob_pointwise_self_certification`
    (`thm:lob_cluster`, `main.tex:1753`): no uniform self-certification of clustering correctness.
  - `thm_tarski_undefinability` (`thm:tarski`, `main.tex:1785`): Tarski's undefinability of
    standard-model arithmetic truth.
  - `thm_godel_first_incompleteness` (`thm:godel`, `main.tex:1828`): Gödel's first incompleteness
    theorem.
- **Refutations of the four over-claimed Appendix A theorems under all standing hypotheses**
  (documented in `README.md` `## Refuted Key Results` and `## Formalization Notes`):
  - `refuted_thm_undef_opt` (refuting `thm:undef_opt`, `main.tex:1795`): `OPT(i, p)` *is*
    arithmetically definable in `ℕ` by a `Σ₁` formula.
  - `refuted_thm_incomplete_opt` (refuting `thm:incomplete_opt`, `main.tex:1836`): every true
    numeral optimality instance `OPT(i*, p*)` *is* provable in `T ⊇ robinsonQ` by
    `Σ₁`-completeness.
  - `refuted_thm_incomplete_corr` (refuting `thm:incomplete_corr`, `main.tex:1852`): every true
    numeral correctness instance `Correct_A(i_A)` *is* provable in `T ⊇ robinsonQ` under its `Σ₁`
    representing formula.
  - `refuted_thm_perfect_undec` (refuting `thm:perfect_undec`, `main.tex:1876`): in every sound,
    consistent, computably axiomatized extension `T ⊇ robinsonQ` (such as `reflexiveQ`),
    `PerfectCert_T = {i | ∃ p, T ⊢ OPT(i, p)}` coincides with `{i | ∃ p ≤ partBound i, OPT(i, p)}`
    and *is* decidable (`ComputablePred`).
  - `appendix_standing_hypotheses_nonvacuous`: joint non-vacuity witness verifying all Appendix A
    standing hypotheses simultaneously on `(reflexiveQ, reflexiveQProv)` and `uConfArithSystem`.
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Logic.Arithmetic

/-! ### 1. Arithmetized UCP Systems, `OPT(i, p)`, and `Correct_A(i)` (`main.tex:1672–1736`) -/

/-- Arithmetized clustering framework (`main.tex:1672–1711`): Gödel codes `i : ℕ` of clustering
instances and `p : ℕ` of partitions, equipped with a computable Boolean partition-validity test
`validPartBool i p`, a computable upper bound `partBound i` on valid partition codes for `i`
(`main.tex:1710`), and a computable Boolean utility-comparison test `utilGeBool i p p'`
(`U(i, p) ≥ U(i, p')`). -/
structure ArithmetizedUCPSystem where
  /-- `validPartBool i p` returns `true` iff `p` encodes a valid `k`-partition for instance `i`. -/
  validPartBool : ℕ → ℕ → Bool
  /-- Computable upper bound on all valid partition codes for instance `i` (`main.tex:1710`). -/
  partBound : ℕ → ℕ
  /-- `utilGeBool i p p'` returns `true` iff `U(i, p) ≥ U(i, p')`. -/
  utilGeBool : ℕ → ℕ → ℕ → Bool
  /-- Validity of partition encodings is computable (`Computable₂`). -/
  hValid : Computable₂ validPartBool
  /-- The partition-code bound is computable. -/
  hBound : Computable partBound
  /-- Every valid partition code `p` for `i` satisfies `p ≤ partBound i`. -/
  hValid_le : ∀ i p : ℕ, validPartBool i p = true → p ≤ partBound i
  /-- Utility comparison on codes is computable. -/
  hUtilGe : Computable fun q : ℕ × ℕ × ℕ ↦ utilGeBool q.1 q.2.1 q.2.2

/-- Propositional partition-validity predicate `ValidPart(i, p)` (`main.tex:1695`). -/
@[expose]
def ArithmetizedUCPSystem.ValidPart (S : ArithmetizedUCPSystem) (i p : ℕ) : Prop :=
  S.validPartBool i p = true

/-- Propositional utility-comparison predicate `U(i, p) ≥ U(i, p')` (`main.tex:1695`). -/
@[expose]
def ArithmetizedUCPSystem.UtilGe (S : ArithmetizedUCPSystem) (i p p' : ℕ) : Prop :=
  S.utilGeBool i p p' = true

/-- **Optimality Predicate `OPT(i, p)` (`eq:app:opt`, `main.tex:1695`)**:
`p` encodes a valid `k`-partition for `i` and attains utility at least that of every valid
`k`-partition `p'` for `i`. -/
@[expose]
def ArithmetizedUCPSystem.optPred (S : ArithmetizedUCPSystem) (i p : ℕ) : Prop :=
  S.ValidPart i p ∧ ∀ p' : ℕ, S.ValidPart i p' → S.UtilGe i p p'

/-- Bounded quantifier equivalence for `S.optPred` (`main.tex:1710`). -/
theorem ArithmetizedUCPSystem.optPred_iff_bounded (S : ArithmetizedUCPSystem) (i p : ℕ) :
    S.optPred i p ↔
      S.ValidPart i p ∧ ∀ p' ≤ S.partBound i, S.ValidPart i p' → S.UtilGe i p p' := by
  unfold optPred
  exact and_congr_right fun _ ↦
    ⟨fun h p' _ hp' ↦ h p' hp', fun h p' hp' ↦ h p' (S.hValid_le i p' hp') hp'⟩

private lemma computable_decide_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ decide (f a ≤ g a)) :=
  (Primrec.beq.to_comp.comp (Primrec.nat_sub.to_comp.comp hf hg) (Computable.const 0)).of_eq
    fun a ↦ Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, Nat.sub_eq_zero_iff_le])

private lemma computable_decide_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ decide (f a < g a)) :=
  (computable_decide_le (Primrec.succ.to_comp.comp hf) hg).of_eq fun a ↦ by simp

private def boundedAllRec (step : ℕ × ℕ → Bool) (x : ℕ) : ℕ → Bool
  | 0 => step (x, 0)
  | b + 1 => boundedAllRec step x b && step (x, b + 1)

private lemma boundedAllRec_eq_true_iff (step : ℕ × ℕ → Bool) (x b : ℕ) :
    boundedAllRec step x b = true ↔ ∀ k ≤ b, step (x, k) = true := by
  induction b with
  | zero =>
    simp [boundedAllRec]
  | succ b ih =>
    simp only [boundedAllRec, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.of_le_succ hk with hle | rfl
      · exact h1 k hle
      · exact h2
    · intro h
      exact ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (b + 1) le_rfl⟩

private lemma computable_boundedAllRec {step : ℕ × ℕ → Bool} (hstep : Computable step) :
    Computable (fun q : ℕ × ℕ ↦ boundedAllRec step q.1 q.2) := by
  have hbase : Computable (fun q : ℕ × ℕ ↦ step (q.1, 0)) :=
    hstep.comp (Computable.pair Computable.fst (Computable.const 0))
  have hind : Computable₂ (fun (q : ℕ × ℕ) (p : ℕ × Bool) ↦ p.2 && step (q.1, p.1 + 1)) := by
    have h1 : Computable (fun r : (ℕ × ℕ) × (ℕ × Bool) ↦ r.2.2) :=
      Computable.snd.comp Computable.snd
    have h2 : Computable (fun r : (ℕ × ℕ) × (ℕ × Bool) ↦ step (r.1.1, r.2.1 + 1)) :=
      hstep.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
    exact (Primrec.and.to_comp.comp h1 h2).to₂
  exact (Computable.nat_rec Computable.snd hbase hind).of_eq fun ⟨x, b⟩ ↦ by
    induction b with
    | zero => rfl
    | succ b ih => dsimp [boundedAllRec]; rw [← ih]

/-- `S.optPred` is a decidable (`ComputablePred`) binary relation on `ℕ × ℕ`. -/
theorem computablePred_optPred (S : ArithmetizedUCPSystem) :
    ComputablePred (Function.uncurry S.optPred) := by
  classical
  have hvb : Computable (fun q : ℕ × ℕ ↦ S.validPartBool q.1 q.2) := S.hValid
  have hug : Computable (fun q : ℕ × ℕ × ℕ ↦ S.utilGeBool q.1 q.2.1 q.2.2) := S.hUtilGe
  let step (r : ℕ × ℕ) : Bool :=
    let i := r.1.unpair.1
    let p := r.1.unpair.2
    let p' := r.2
    !S.validPartBool i p' || S.utilGeBool i p p'
  have hstep : Computable step := by
    have hi : Computable (fun r : ℕ × ℕ ↦ r.1.unpair.1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
    have hp : Computable (fun r : ℕ × ℕ ↦ r.1.unpair.2) :=
      (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst
    have hp' : Computable (fun r : ℕ × ℕ ↦ r.2) := Computable.snd
    have hv' := Primrec.not.to_comp.comp (hvb.comp (Computable.pair hi hp'))
    have hu' := hug.comp (Computable.pair hi (Computable.pair hp hp'))
    exact Primrec.or.to_comp.comp hv' hu'
  have hall := computable_boundedAllRec hstep
  let decOpt (q : ℕ × ℕ) : Bool :=
    S.validPartBool q.1 q.2 &&
      boundedAllRec step (Nat.pair q.1 q.2) (S.partBound q.1)
  have hdec_comp : Computable decOpt :=
    Primrec.and.to_comp.comp hvb
      (hall.comp (Computable.pair
        (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)
        (S.hBound.comp Computable.fst)))
  refine computablePred_iff_computable_decide.mpr (hdec_comp.of_eq fun ⟨i, p⟩ ↦ ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [decOpt, Bool.and_eq_true, boundedAllRec_eq_true_iff, step, Nat.unpair_pair,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
    Function.uncurry, S.optPred_iff_bounded, ArithmetizedUCPSystem.ValidPart,
    ArithmetizedUCPSystem.UtilGe]
  exact and_congr_right fun _ ↦ forall_congr' fun p' ↦ forall_congr' fun _ ↦ imp_iff_not_or.symm

/-- **Lemma A.1 (`lem:opt_rep`, `main.tex:1704`) — Arithmetical Representability of `OPT(i, p)`**:
for every `S : ArithmetizedUCPSystem`, there exists a `Σ₁` formula `θ : ArithFormula 2` that
strongly numeralwise represents `S.optPred` in every extension `T ⊇ robinsonQ`. -/
theorem lem_opt_representable (S : ArithmetizedUCPSystem) :
    ∃ θ : ArithFormula 2, IsSigma1 θ ∧
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → RepresentsPred2 T S.optPred θ :=
  computablePred2_representable (computablePred_optPred S)

/-- **Algorithmic Correctness Predicate `Correct_A(i)` (`eq:app:correct`, `main.tex:1724`)**:
partial computable clustering algorithm `A : ℕ →. ℕ` halts on instance code `i` with an optimal
partition code `p`. -/
@[expose]
def ArithmetizedUCPSystem.correctPred (S : ArithmetizedUCPSystem) (A : ℕ →. ℕ) (i : ℕ) : Prop :=
  ∃ p ∈ A i, S.optPred i p

/-- For every partial computable algorithm `A` (`Nat.Partrec A`), `S.correctPred A` is recursively
enumerable (`REPred`). -/
theorem rePred_correctPred (S : ArithmetizedUCPSystem) {A : ℕ →. ℕ} (hA : Nat.Partrec A) :
    REPred (S.correctPred A) := by
  classical
  have hopt_comp : Computable (fun q : ℕ × ℕ ↦ decide (S.optPred q.1 q.2)) :=
    computablePred_iff_computable_decide.mp (computablePred_optPred S)
  let optFn (q : ℕ × ℕ) : Option ℕ :=
    cond (decide (S.optPred q.1 q.2)) (Option.some q.2) Option.none
  have hoptFn : Computable optFn :=
    Computable.cond hopt_comp
      (Computable.option_some.comp Computable.snd)
      (Computable.const Option.none)
  let filterFn : ℕ →. ℕ := fun i' ↦
    (A i').bind fun p ↦ Part.ofOption (optFn (i', p))
  have hpart : Partrec filterFn :=
    Partrec.bind (Partrec.nat_iff.mpr hA) (Computable.ofOption hoptFn).to₂
  refine hpart.dom_re.of_eq fun i ↦ ?_
  simp only [Part.dom_iff_mem, filterFn, optFn, Part.mem_bind_iff,
    ArithmetizedUCPSystem.correctPred]
  constructor
  · rintro ⟨y, ⟨p, hpA, hif⟩⟩
    by_cases hopt : S.optPred i p
    · exact ⟨p, hpA, hopt⟩
    · simp [hopt] at hif
  · rintro ⟨p, hpA, hopt⟩
    exact ⟨p, p, hpA, by simp [hopt]⟩

/-- **Lemma A.2 (`lem:correct_rep`, `main.tex:1729`) — Representability of `Correct_A(i)`**:
1. For every partial computable algorithm `A` (`Nat.Partrec A`), `S.correctPred A` is positively
   `Σ₁`-representable in every `T ⊇ robinsonQ`.
2. For every total computable algorithm `f : ℕ → ℕ` (`Computable f`), `S.correctPred (fun i ↦
   Part.some (f i))` is strongly numeralwise `Σ₁`-representable (`RepresentsPred`) in every
   `T ⊇ robinsonQ`. -/
theorem lem_correct_representable (S : ArithmetizedUCPSystem) :
    (∀ {A : ℕ →. ℕ}, Nat.Partrec A →
      ∃ φ : ArithFormula 1, IsSigma1 φ ∧
        (∀ i : ℕ, (φ.inst1 i).TrueInNat ↔ S.correctPred A i) ∧
        ∀ {T : Set ArithSentence}, robinsonQ ⊆ T →
          ∀ i : ℕ, S.correctPred A i → Provable T (φ.inst1 i)) ∧
    (∀ {f : ℕ → ℕ}, Computable f →
      ∃ φ : ArithFormula 1, IsSigma1 φ ∧
        ∀ {T : Set ArithSentence}, robinsonQ ⊆ T →
          RepresentsPred T (S.correctPred fun i ↦ Part.some (f i)) φ) := by
  refine ⟨fun hA ↦ rePred_sigma1_representable (rePred_correctPred S hA), fun {f} hf ↦ ?_⟩
  have hpred : ComputablePred (S.correctPred fun i ↦ Part.some (f i)) := by
    have hcomp : ComputablePred (fun i : ℕ ↦ S.optPred i (f i)) :=
      (computablePred_optPred S).comp (Computable.pair Computable.id hf)
    exact hcomp.of_eq fun i ↦ by simp [ArithmetizedUCPSystem.correctPred]
  exact computablePred_representable hpred

/-! ### 2. Löb's Theorem, Tarski Undefinability, and Gödel Incompleteness (`main.tex:1739–1835`) -/

/-- **Theorem A.3 (`thm:lob`, `main.tex:1744`) — Löb's Theorem**:
in any `T ⊇ robinsonQ` with provability predicate `prov` satisfying `HBLConditions T prov`,
`T ⊢ prov(⌈φ⌉) → φ` implies `T ⊢ φ`. -/
theorem thm_lob {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {prov : ArithFormula 1} (hHBL : HBLConditions T prov) {φ : ArithSentence}
    (h : Provable T ((prov.inst1 (godelCode φ)).imp φ)) :
    Provable T φ :=
  lob_theorem hQ hHBL h

/-- **Theorem A.4 (`thm:lob_cluster`, `main.tex:1753`) — No Uniform Self-Certification**:
if `T ⊇ robinsonQ` (with `UniformHBLConditions T prov`) proves
`∀ i, Prov_T(⌈Correct_A(i)⌉) → Correct_A(i)`, then `T` already proves `∀ i, Correct_A(i)` (and
likewise pointwise over `i : ℕ` under `HBLConditions T prov`). -/
theorem thm_lob_no_uniform_self_certification {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {prov : ArithFormula 1} (hUHBL : UniformHBLConditions T prov) (φ_corr : ArithFormula 1)
    (h : Provable T (.all ((provInstFormula prov φ_corr).imp φ_corr))) :
    Provable T (.all φ_corr) :=
  lob_uniform hQ hUHBL h

theorem thm_lob_pointwise_self_certification {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {prov : ArithFormula 1} (hHBL : HBLConditions T prov) (φ_corr : ArithFormula 1)
    (h : ∀ i : ℕ, Provable T ((prov.inst1 (godelCode (φ_corr.inst1 i))).imp (φ_corr.inst1 i))) :
    ∀ i : ℕ, Provable T (φ_corr.inst1 i) :=
  lob_pointwise hQ hHBL h

/-- **Theorem A.5 (`thm:tarski`, `main.tex:1785`) — Tarski's Undefinability Theorem**:
no unary arithmetic formula defines `TrueInNat` over Gödel codes of sentences in `ℕ`. -/
theorem thm_tarski_undefinability :
    ¬∃ τ : ArithFormula 1, ∀ φ : ArithSentence,
      (τ.inst1 (godelCode φ)).TrueInNat ↔ φ.TrueInNat :=
  tarski_undefinability

/-- **Theorem A.7 (`thm:godel`, `main.tex:1828`) — Gödel's First Incompleteness Theorem**:
every consistent, recursively enumerable theory `T` admits a sentence `γ` that is true in `ℕ` and
unprovable in `T`. -/
theorem thm_godel_first_incompleteness {T : Set ArithSentence}
    (hCons : Consistent T) (hRE : REPred (· ∈ T)) :
    ∃ γ : ArithSentence, γ.TrueInNat ∧ ¬Provable T γ :=
  godel_first_incompleteness hCons hRE

/-! ### 3. Concrete Gödel-Coded UCP Realization (`uConfArithSystem`) -/

/-- Base-`k` decoding of a natural number `p` into a length-`n` cluster-membership array. -/
def decodeAssignCode (n k p : ℕ) : List ℕ :=
  (List.range n).map fun j ↦ (p / (k + 1) ^ j) % (k + 1)

/-- Graph `{0, 1, 2}` metric decoded from bitmask `adjMask` on `Fin n`. -/
@[expose]
def decodedGraph (n adjMask : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    (Nat.testBit adjMask (u.1 * n + v.1) = true ∨ Nat.testBit adjMask (v.1 * n + u.1) = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelDecodedGraphAdj (n adjMask : ℕ) :
    DecidableRel (decodedGraph n adjMask).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    (Nat.testBit adjMask (u.1 * n + v.1) = true ∨ Nat.testBit adjMask (v.1 * n + u.1) = true)))

/-- Every `decodedGraph n adjMask` induces a genuine rational metric space via `graphDist`. -/
theorem decodedGraph_isMetricInstanceOn (n adjMask : ℕ) :
    IsMetricInstanceOn (graphDist (R := ℚ) (decodedGraph n adjMask)) :=
  graphDist_isMetricInstanceOn (decodedGraph n adjMask)

/-- Conflict count of partition code `p` on instance code `i = ⟨⟨n, adjMask⟩, k⟩`. -/
def decodedConflicts (i p : ℕ) : ℕ :=
  let n := i.unpair.1.unpair.1
  let adjMask := i.unpair.1.unpair.2
  let k := i.unpair.2
  let assign := decodeAssignCode n k p
  ((List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      if decide (u < v) && decide (assign.getD u 0 = assign.getD v 0) &&
          (Nat.testBit adjMask (u * n + v) || Nat.testBit adjMask (v * n + u))
        then 1 else 0).sum

private lemma computable_pow_nat : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hind : Computable₂ (fun (q : ℕ × ℕ) (p : ℕ × ℕ) ↦ q.1 * p.2) :=
    (Primrec.nat_mul.to_comp.comp
      (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂
  have h := Computable.nat_rec Computable.snd (Computable.const 1) hind
  have hpow : Computable (fun q : ℕ × ℕ ↦ q.1 ^ q.2) :=
    h.of_eq fun ⟨a, b⟩ ↦ by
      induction b with
      | zero => simp
      | succ b ih => dsimp only; rw [ih, Nat.pow_succ, Nat.mul_comm]
  exact hpow.to₂

private lemma computable_decodeAssignGetD :
    Computable (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (decodeAssignCode q.1.1 q.1.2 q.2.1).getD q.2.2 0) := by
  let Q := (ℕ × ℕ) × (ℕ × ℕ)
  have hn : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hk1 : Computable (fun q : Q ↦ q.1.2 + 1) :=
    Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst)
  have hp : Computable (fun q : Q ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hj : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hpow := computable_pow_nat.comp hk1 hj
  have hval := Primrec.nat_mod.to_comp.comp (Primrec.nat_div.to_comp.comp hp hpow) hk1
  refine (Computable.cond (computable_decide_lt hj hn) hval (Computable.const 0)).of_eq
    fun ⟨⟨n, k⟩, ⟨p, j⟩⟩ ↦ ?_
  dsimp [decodeAssignCode]
  by_cases hjn : j < n
  · simp [hjn, List.getD_eq_getElem?_getD]
  · simp [hjn, List.getD_eq_getElem?_getD]

private def sumUpTo (term : ℕ × ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumUpTo term x m + term (x, m)

private lemma sumUpTo_eq_list_sum (term : ℕ × ℕ → ℕ) (x n : ℕ) :
    sumUpTo term x n = ((List.range n).map fun j ↦ term (x, j)).sum := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ← ih]
    rfl

private lemma computable_sumUpTo {term : ℕ × ℕ → ℕ} (hterm : Computable term) :
    Computable (fun q : ℕ × ℕ ↦ sumUpTo term q.1 q.2) := by
  have hind : Computable₂ (fun (q : ℕ × ℕ) (p : ℕ × ℕ) ↦ p.2 + term (q.1, p.1)) :=
    (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hterm.comp (Computable.pair
        (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec Computable.snd (Computable.const 0) hind).of_eq fun ⟨x, n⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => dsimp [sumUpTo]; rw [← ih]

private lemma computable_testBit : Computable₂ Nat.testBit := by
  have hdiv : Computable (fun q : ℕ × ℕ ↦ q.1 / 2 ^ q.2) :=
    Primrec.nat_div.to_comp.comp Computable.fst
      (computable_pow_nat.comp (Computable.const 2) Computable.snd)
  have hmod : Computable (fun q : ℕ × ℕ ↦ q.1 / 2 ^ q.2 % 2) :=
    Primrec.nat_mod.to_comp.comp hdiv (Computable.const 2)
  have htb : Computable (fun q : ℕ × ℕ ↦ Nat.testBit q.1 q.2) :=
    (Primrec.beq.to_comp.comp hmod (Computable.const 1)).of_eq fun ⟨a, b⟩ ↦
      Bool.eq_iff_iff.mpr (by rw [Nat.testBit_eq_decide_div_mod_eq]; simp)
  exact htb.to₂

private def instN (i : ℕ) : ℕ := i.unpair.1.unpair.1
private def instAdj (i : ℕ) : ℕ := i.unpair.1.unpair.2
private def instK (i : ℕ) : ℕ := i.unpair.2

private lemma computable_instN : Computable instN :=
  (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp

private lemma computable_instAdj : Computable instAdj :=
  (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp

private lemma computable_instK : Computable instK :=
  (Primrec.snd.comp Primrec.unpair).to_comp

private def conflictInnerTerm (r : ℕ × ℕ) : ℕ :=
  let i := r.1.unpair.1.unpair.1
  let p := r.1.unpair.1.unpair.2
  let u := r.1.unpair.2
  let v := r.2
  let n := instN i
  let adjMask := instAdj i
  let k := instK i
  let assign := decodeAssignCode n k p
  cond (decide (u < v) && decide (assign.getD u 0 = assign.getD v 0) &&
      (Nat.testBit adjMask (u * n + v) || Nat.testBit adjMask (v * n + u))) 1 0

private lemma computable_conflictInnerTerm : Computable conflictInnerTerm := by
  have hi : Computable (fun r : ℕ × ℕ ↦ r.1.unpair.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp.comp
      Computable.fst
  have hp : Computable (fun r : ℕ × ℕ ↦ r.1.unpair.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp.comp
      Computable.fst
  have hu : Computable (fun r : ℕ × ℕ ↦ r.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst
  have hv : Computable (fun r : ℕ × ℕ ↦ r.2) := Computable.snd
  have hn := computable_instN.comp hi
  have hadj := computable_instAdj.comp hi
  have hk := computable_instK.comp hi
  have hau := computable_decodeAssignGetD.comp
    (Computable.pair (Computable.pair hn hk) (Computable.pair hp hu))
  have hav := computable_decodeAssignGetD.comp
    (Computable.pair (Computable.pair hn hk) (Computable.pair hp hv))
  have hlt := computable_decide_lt hu hv
  have hsame : Computable (fun r : ℕ × ℕ ↦
      let i := r.1.unpair.1.unpair.1
      let p := r.1.unpair.1.unpair.2
      let u := r.1.unpair.2
      let n := instN i
      let k := instK i
      decide ((decodeAssignCode n k p).getD u 0 = (decodeAssignCode n k p).getD r.2 0)) :=
    (Primrec.beq.to_comp.comp hau hav).of_eq fun _ ↦ Bool.eq_iff_iff.mpr (by simp)
  have huv_idx := Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hu hn) hv
  have hvu_idx := Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hv hn) hu
  have htb1 := computable_testBit.comp hadj huv_idx
  have htb2 := computable_testBit.comp hadj hvu_idx
  have hcond := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp hlt hsame)
    (Primrec.or.to_comp.comp htb1 htb2)
  exact (Computable.cond hcond (Computable.const 1) (Computable.const 0)).of_eq fun _ ↦ rfl

private def conflictOuterTerm (s : ℕ × ℕ) : ℕ :=
  sumUpTo conflictInnerTerm (Nat.pair s.1 s.2) (instN s.1.unpair.1)

private lemma computable_conflictOuterTerm : Computable conflictOuterTerm := by
  have hi : Computable (fun s : ℕ × ℕ ↦ s.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
  exact ((computable_sumUpTo computable_conflictInnerTerm).comp
    (Computable.pair
      (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)
      (computable_instN.comp hi))).of_eq fun _ ↦ rfl

private lemma computable_decodedConflicts :
    Computable (fun q : ℕ × ℕ ↦ decodedConflicts q.1 q.2) := by
  have htot := (computable_sumUpTo computable_conflictOuterTerm).comp
    (Computable.pair
      (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)
      (computable_instN.comp Computable.fst))
  refine htot.of_eq fun ⟨i, p⟩ ↦ ?_
  dsimp only [decodedConflicts, instN]
  rw [sumUpTo_eq_list_sum]
  have hflat : ∀ (l : List ℕ) (g : ℕ → List ℕ),
      (l.flatMap g).sum = (l.map fun u ↦ (g u).sum).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a as ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [hflat]
  congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  dsimp only [conflictOuterTerm, instN]
  simp only [Nat.unpair_pair]
  rw [sumUpTo_eq_list_sum]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  dsimp only [conflictInnerTerm, instN, instAdj, instK]
  simp only [Nat.unpair_pair]
  cases decide (u < v) &&
      decide ((decodeAssignCode i.unpair.1.unpair.1 i.unpair.2 p).getD u 0 =
        (decodeAssignCode i.unpair.1.unpair.1 i.unpair.2 p).getD v 0) &&
      (Nat.testBit i.unpair.1.unpair.2 (u * i.unpair.1.unpair.1 + v) ||
        Nat.testBit i.unpair.1.unpair.2 (v * i.unpair.1.unpair.1 + u)) <;> rfl

private lemma computable_isValidAssignCode :
    Computable (fun q : ℕ × ℕ ↦
      let i := q.1
      let p := q.2
      let n := i.unpair.1.unpair.1
      let k := i.unpair.2
      decide (p ≤ (k + 1) ^ n) &&
        isValidKAssignBool n k (decodeAssignCode n k p)) := by
  let Q := ℕ × ℕ
  have hn : Computable (fun q : Q ↦ q.1.unpair.1.unpair.1) := computable_instN.comp Computable.fst
  have hk : Computable (fun q : Q ↦ q.1.unpair.2) := computable_instK.comp Computable.fst
  have hp : Computable (fun q : Q ↦ q.2) := Computable.snd
  have hpow := computable_pow_nat.comp (Primrec.succ.to_comp.comp hk) hn
  have hple := computable_decide_le hp hpow
  have hk1 := computable_decide_le (Computable.const 1) hk
  have hkn := computable_decide_le hk hn
  let stepLt (r : ℕ × ℕ) : Bool :=
    let q := r.1.unpair
    let j := r.2
    let n := instN q.1
    let k := instK q.1
    !decide (j < n) || decide ((decodeAssignCode n k q.2).getD j 0 < k)
  have hstepLt : Computable stepLt := by
    let R := ℕ × ℕ
    have hq1 : Computable (fun r : R ↦ r.1.unpair.1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
    have hq2 : Computable (fun r : R ↦ r.1.unpair.2) :=
      (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst
    have hj : Computable (fun r : R ↦ r.2) := Computable.snd
    have hn_r := computable_instN.comp hq1
    have hk_r := computable_instK.comp hq1
    have hget := computable_decodeAssignGetD.comp
      (Computable.pair (Computable.pair hn_r hk_r) (Computable.pair hq2 hj))
    exact (Primrec.or.to_comp.comp
      (Primrec.not.to_comp.comp (computable_decide_lt hj hn_r))
      (computable_decide_lt hget hk_r)).of_eq fun _ ↦ rfl
  let anyEqStep (s : ℕ × ℕ) : Bool :=
    let q := s.1.unpair.1.unpair
    let a := s.1.unpair.2
    let j := s.2
    let n := instN q.1
    let k := instK q.1
    ! (decide (j < n) && decide ((decodeAssignCode n k q.2).getD j 0 = a))
  have hanyEqStep : Computable anyEqStep := by
    let R := ℕ × ℕ
    have hqp : Computable (fun s : R ↦ s.1.unpair.1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
    have ha : Computable (fun s : R ↦ s.1.unpair.2) :=
      (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst
    have hj : Computable (fun s : R ↦ s.2) := Computable.snd
    have hq1 := (Primrec.fst.comp Primrec.unpair).to_comp.comp hqp
    have hq2 := (Primrec.snd.comp Primrec.unpair).to_comp.comp hqp
    have hn_r := computable_instN.comp hq1
    have hk_r := computable_instK.comp hq1
    have hget := computable_decodeAssignGetD.comp
      (Computable.pair (Computable.pair hn_r hk_r) (Computable.pair hq2 hj))
    have heq : Computable (fun s : R ↦
        decide ((decodeAssignCode (instN s.1.unpair.1.unpair.1)
          (instK s.1.unpair.1.unpair.1) s.1.unpair.1.unpair.2).getD s.2 0 = s.1.unpair.2)) :=
      (Primrec.beq.to_comp.comp hget ha).of_eq fun _ ↦ Bool.eq_iff_iff.mpr (by simp)
    exact (Primrec.not.to_comp.comp
      (Primrec.and.to_comp.comp (computable_decide_lt hj hn_r) heq)).of_eq fun _ ↦ rfl
  let stepSurj (r : ℕ × ℕ) : Bool :=
    let q := r.1.unpair
    let a := r.2
    let n := instN q.1
    let k := instK q.1
    decide (k ≤ a) || !boundedAllRec anyEqStep (Nat.pair r.1 a) n
  have hstepSurj : Computable stepSurj := by
    let R := ℕ × ℕ
    have hq1 : Computable (fun r : R ↦ r.1.unpair.1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
    have ha : Computable (fun r : R ↦ r.2) := Computable.snd
    have hn_r := computable_instN.comp hq1
    have hk_r := computable_instK.comp hq1
    have hnone := (computable_boundedAllRec hanyEqStep).comp
      (Computable.pair (Primrec₂.natPair.to_comp.comp Computable.fst ha) hn_r)
    exact (Primrec.or.to_comp.comp
      (computable_decide_le hk_r ha)
      (Primrec.not.to_comp.comp hnone)).of_eq fun _ ↦ rfl
  have hall1 := (computable_boundedAllRec hstepLt).comp
    (Computable.pair (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd) hn)
  have hall2 := (computable_boundedAllRec hstepSurj).comp
    (Computable.pair (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd) hn)
  have hcomb := Primrec.and.to_comp.comp hple
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp hk1 hkn)
      (Primrec.and.to_comp.comp hall1 hall2))
  refine hcomb.of_eq fun ⟨i, p⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  dsimp only [stepLt, stepSurj, anyEqStep, instN, instK]
  simp only [Bool.and_eq_true]
  rw [isValidKAssignBool_eq_true_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', boundedAllRec_eq_true_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, Nat.unpair_pair, isValidKAssign_iff,
    decodeAssignCode, List.length_map, List.length_range]
  constructor
  · rintro ⟨hple', ⟨hk1', hkn'⟩, h1, h2⟩
    refine ⟨hple', hk1', hkn', trivial, fun j hj ↦ ?_, fun a ha ↦ ?_⟩
    · exact (h1 j hj.le).resolve_left (not_not.mpr hj)
    · have hsurj := (h2 a (ha.trans_le hkn').le).resolve_left (by omega)
      have hex : ∃ j ≤ i.unpair.1.unpair.1,
          j < i.unpair.1.unpair.1 ∧
            ((List.range i.unpair.1.unpair.1).map fun r ↦
              p / (i.unpair.2 + 1) ^ r % (i.unpair.2 + 1)).getD j 0 = a := by
        by_contra hno
        push Not at hno
        apply Bool.eq_false_iff.mp hsurj
        rw [boundedAllRec_eq_true_iff]
        intro j hjle
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          Nat.unpair_pair]
        by_cases hjn : j < i.unpair.1.unpair.1
        · exact Or.inr (hno j hjle hjn)
        · exact Or.inl hjn
      obtain ⟨j, _, hjn, heq⟩ := hex
      exact ⟨j, hjn, heq⟩
  · rintro ⟨hple', hk1', hkn', _, hlt_all, hsurj⟩
    refine ⟨hple', ⟨hk1', hkn'⟩, fun j _ ↦ ?_, fun a _ ↦ ?_⟩
    · by_cases hjn : j < i.unpair.1.unpair.1
      · exact Or.inr (hlt_all j hjn)
      · exact Or.inl hjn
    · by_cases ha : a < i.unpair.2
      · right
        obtain ⟨j, hjn, heq⟩ := hsurj a ha
        rw [Bool.eq_false_iff]
        intro hall_f
        rw [boundedAllRec_eq_true_iff] at hall_f
        have hjf := hall_f j hjn.le
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          Nat.unpair_pair] at hjf
        rcases hjf with hnlt | hne
        · exact hnlt hjn
        · exact hne heq
      · exact Or.inl (by omega)

/-- Concrete Gödel-coded `ArithmetizedUCPSystem` realizing the `{0, 1, 2}` graph-metric conflict
utility `uConf` (`main.tex:467, 1672–1700`). -/
def uConfArithSystem : ArithmetizedUCPSystem where
  validPartBool i p :=
    let n := i.unpair.1.unpair.1
    let k := i.unpair.2
    decide (p ≤ (k + 1) ^ n) && isValidKAssignBool n k (decodeAssignCode n k p)
  partBound i := (i.unpair.2 + 1) ^ i.unpair.1.unpair.1
  utilGeBool i p p' := decide (decodedConflicts i p ≤ decodedConflicts i p')
  hValid := computable_isValidAssignCode.to₂
  hBound :=
    computable_pow_nat.comp
      (Primrec.succ.to_comp.comp computable_instK)
      computable_instN
  hValid_le _ _ h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  hUtilGe := by
    have q1 : Computable (fun q : ℕ × ℕ × ℕ ↦ q.1) := Computable.fst
    have q21 : Computable (fun q : ℕ × ℕ × ℕ ↦ q.2.1) := Computable.fst.comp Computable.snd
    have q22 : Computable (fun q : ℕ × ℕ × ℕ ↦ q.2.2) := Computable.snd.comp Computable.snd
    have hc1 := computable_decodedConflicts.comp (Computable.pair q1 q21)
    have hc2 := computable_decodedConflicts.comp (Computable.pair q1 q22)
    exact computable_decide_le hc1 hc2

/-! ### 4. Refutations of Over-Claimed Appendix A Theorems (`main.tex:1795–1888`) -/

/-- **Refutation of Theorem A.6 (`thm:undef_opt`, `main.tex:1795`)**:
contrary to the claim that no arithmetical formula `Good(i, p)` satisfies
`ℕ ⊨ Good(i, p) ↔ ℕ ⊨ OPT(i, p)` for all `i, p`, every `S : ArithmetizedUCPSystem` (including
`uConfArithSystem`) admits an explicit `Σ₁` formula `Good : ArithFormula 2` defining `S.optPred` on
all `(i, p) ∈ ℕ × ℕ`. -/
theorem refuted_thm_undef_opt (S : ArithmetizedUCPSystem) :
    ¬ (¬ ∃ Good : ArithFormula 2, ∀ i p : ℕ,
      (Good.inst2 i p).TrueInNat ↔ S.optPred i p) ∧
    ∃ Good : ArithFormula 2, IsSigma1 Good ∧
      ∀ i p : ℕ, (Good.inst2 i p).TrueInNat ↔ S.optPred i p := by
  obtain ⟨Good, hsig, hrep⟩ := lem_opt_representable S
  have hiff : ∀ i p : ℕ, (Good.inst2 i p).TrueInNat ↔ S.optPred i p :=
    (hrep (Set.Subset.refl robinsonQ)).1
  exact ⟨fun hno ↦ hno ⟨Good, hiff⟩, Good, hsig, hiff⟩

/-- **Refutation of Theorem A.8 (`thm:incomplete_opt`, `main.tex:1836`)**:
contrary to the claim that there exist `i*, p*` with `ℕ ⊨ OPT(i*, p*)` and `T ⊬ OPT(i*, p*)`, in
every extension `T ⊇ robinsonQ` and for every `Σ₁` formula `θ_opt : ArithFormula 2` defining
`S.optPred` in `ℕ` (including the formula from Lemma A.1), every true numeral optimality instance
`S.optPred i p` *is* provable in `T`. -/
theorem refuted_thm_incomplete_opt {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    (S : ArithmetizedUCPSystem) {θ_opt : ArithFormula 2} (hSig : IsSigma1 θ_opt)
    (hdef : ∀ i p : ℕ, (θ_opt.inst2 i p).TrueInNat ↔ S.optPred i p) :
    ¬ ∃ i p : ℕ, S.optPred i p ∧ ¬ Provable T (θ_opt.inst2 i p) := by
  rintro ⟨i, p, hopt, hunprov⟩
  have hholds : θ_opt.Holds (Fin.cases i (fun _ ↦ p)) :=
    (ArithFormula.trueInNat_inst2 θ_opt i p).mp ((hdef i p).mpr hopt)
  have hsub : θ_opt.inst2 i p = θ_opt.substNumeral (Fin.cases i (fun _ ↦ p)) := by
    rw [ArithFormula.inst2_eq_subst, ArithFormula.substNumeral_eq_subst]
    congr 1; funext r; exact Fin.cases rfl (fun _ ↦ rfl) r
  exact hunprov (hsub ▸ sigma1_complete hQ hSig _ hholds)

/-- **Refutation of Theorem A.9 (`thm:incomplete_corr`, `main.tex:1852`)**:
contrary to the claim that for any algorithm `A` there exists `i_A` with `ℕ ⊨ Correct_A(i_A)` and
`T ⊬ Correct_A(i_A)`, in every `T ⊇ robinsonQ`, for every algorithm `A` and every `Σ₁` formula
`φ_corr : ArithFormula 1` defining `S.correctPred A` in `ℕ` (including the formula from Lemma A.2),
every true numeral correctness instance `S.correctPred A i` *is* provable in `T`. -/
theorem refuted_thm_incomplete_corr {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    (S : ArithmetizedUCPSystem) (A : ℕ →. ℕ) {φ_corr : ArithFormula 1} (hSig : IsSigma1 φ_corr)
    (hdef : ∀ i : ℕ, (φ_corr.inst1 i).TrueInNat ↔ S.correctPred A i) :
    ¬ ∃ i : ℕ, S.correctPred A i ∧ ¬ Provable T (φ_corr.inst1 i) := by
  rintro ⟨i, hcorr, hunprov⟩
  have hholds : φ_corr.Holds (fun _ ↦ i) :=
    (ArithFormula.trueInNat_inst1 φ_corr i).mp ((hdef i).mpr hcorr)
  exact hunprov (sigma1_complete hQ hSig _ hholds)

/-- **Perfect Certification Set `PerfectCert_T` (`main.tex:1873`)**:
`{i : ℕ | ∃ p : ℕ, T ⊢ θ_opt(i, p)}`. -/
@[expose]
def perfectCertSet (T : Set ArithSentence) (θ_opt : ArithFormula 2) : Set ℕ :=
  {i | ∃ p : ℕ, Provable T (θ_opt.inst2 i p)}

/-- In every sound extension `T ⊇ robinsonQ`, `perfectCertSet T θ_opt` is decidable
(`ComputablePred`) for every `S : ArithmetizedUCPSystem` and `RepresentsPred2 T S.optPred θ_opt`. -/
theorem computablePred_perfectCert {T : Set ArithSentence}
    (hSound : ∀ {χ : ArithSentence}, χ ∈ T → χ.TrueInNat)
    (S : ArithmetizedUCPSystem) {θ_opt : ArithFormula 2}
    (hrep : RepresentsPred2 T S.optPred θ_opt) :
    ComputablePred (· ∈ perfectCertSet T θ_opt) := by
  classical
  have hext : ∀ i : ℕ, i ∈ perfectCertSet T θ_opt ↔ ∃ p ≤ S.partBound i, S.optPred i p := by
    intro i
    constructor
    · rintro ⟨p, hprov⟩
      have htrue : (θ_opt.inst2 i p).TrueInNat := Provable.sound (fun _ hχ ↦ hSound hχ) hprov
      have hopt : S.optPred i p := (hrep.1 i p).mp htrue
      exact ⟨p, S.hValid_le i p hopt.1, hopt⟩
    · rintro ⟨p, _, hopt⟩
      exact ⟨p, hrep.2.1 i p hopt⟩
  have hopt_b : Computable (fun q : ℕ × ℕ ↦ decide (S.optPred q.1 q.2)) :=
    computablePred_iff_computable_decide.mp (computablePred_optPred S)
  let stepNone (q : ℕ × ℕ) : Bool := !decide (S.optPred q.1 q.2)
  have hstepNone : Computable stepNone := Primrec.not.to_comp.comp hopt_b
  let decExist (i : ℕ) : Bool := !boundedAllRec stepNone i (S.partBound i)
  have hdec : Computable decExist :=
    Primrec.not.to_comp.comp
      ((computable_boundedAllRec hstepNone).comp (Computable.pair Computable.id S.hBound))
  refine computablePred_iff_computable_decide.mpr (hdec.of_eq fun i ↦ ?_)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hext i]
  dsimp [decExist, stepNone]
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hnot
    by_contra hno
    push Not at hno
    apply hnot
    rw [boundedAllRec_eq_true_iff]
    intro p hp
    simp [hno p hp]
  · rintro ⟨p, hp, hopt⟩ hall
    rw [boundedAllRec_eq_true_iff] at hall
    have hpf := hall p hp
    simp [hopt] at hpf

/-- **Refutation of Theorem A.10 (`thm:perfect_undec`, `main.tex:1876`)**:
under all standing hypotheses of Appendix A — instantiated on `(reflexiveQ, reflexiveQProv)`
(`robinsonQ ⊆ reflexiveQ`, `Consistent reflexiveQ`, `ComputablePred (· ∈ reflexiveQ)`,
`UniformHBLConditions reflexiveQ reflexiveQProv`) and any `S : ArithmetizedUCPSystem` (including
`uConfArithSystem`) with representing formula `θ_opt` (`RepresentsPred2 reflexiveQ S.optPred θ_opt`)
— `perfectCertSet reflexiveQ θ_opt` *is* decidable (`ComputablePred`), refuting the claim that
`PerfectCert_T` is undecidable. -/
theorem refuted_thm_perfect_undec (S : ArithmetizedUCPSystem) {θ_opt : ArithFormula 2}
    (hrep : RepresentsPred2 reflexiveQ S.optPred θ_opt) :
    robinsonQ ⊆ reflexiveQ ∧
    Consistent reflexiveQ ∧
    ComputablePred (· ∈ reflexiveQ) ∧
    UniformHBLConditions reflexiveQ reflexiveQProv ∧
    ComputablePred (· ∈ perfectCertSet reflexiveQ θ_opt) ∧
    ¬ (¬ ComputablePred (· ∈ perfectCertSet reflexiveQ θ_opt)) := by
  have hdec := computablePred_perfectCert reflexiveQ_trueInNat S hrep
  exact ⟨robinsonQ_subset_reflexiveQ, consistent_reflexiveQ, computablePred_reflexiveQ,
    uniformHBL_reflexiveQ, hdec, fun hno ↦ hno hdec⟩

/-! ### 5. Non-Degenerate Joint Non-Vacuity Witness for Appendix A Standing Hypotheses -/

/-- Code of a non-degenerate `3`-point, `2`-cluster instance in `uConfArithSystem` with a single
edge `{0, 1}` (`adjMask = 2` since `0 * 3 + 1 = 1`): optimal `2`-partitions separate `0` and `1`
(`0` conflicts), whereas grouping `{0, 1}` together has `1 > 0` conflict. -/
def threePointAppendixInstanceCode : ℕ :=
  Nat.pair (Nat.pair 3 2) 2

/-- Joint non-vacuity of all Appendix A standing hypotheses on `(reflexiveQ, reflexiveQProv)` and
`uConfArithSystem`, witnessing both an optimal `2`-partition (`p_opt = 3`, encoding `[0, 1, 0]`) and
a valid suboptimal `2`-partition (`p_sub = 9`, encoding `[0, 0, 1]`). -/
theorem appendix_standing_hypotheses_nonvacuous :
    ∃ (T : Set ArithSentence) (prov : ArithFormula 1) (θ_opt : ArithFormula 2),
      robinsonQ ⊆ T ∧
      Consistent T ∧
      ComputablePred (· ∈ T) ∧
      UniformHBLConditions T prov ∧
      IsSigma1 θ_opt ∧
      RepresentsPred2 T uConfArithSystem.optPred θ_opt ∧
      uConfArithSystem.optPred threePointAppendixInstanceCode 3 ∧
      uConfArithSystem.ValidPart threePointAppendixInstanceCode 9 ∧
      ¬ uConfArithSystem.optPred threePointAppendixInstanceCode 9 ∧
      ComputablePred (· ∈ perfectCertSet T θ_opt) := by
  obtain ⟨θ_opt, hSig, hrep_all⟩ := lem_opt_representable uConfArithSystem
  have hrep := hrep_all robinsonQ_subset_reflexiveQ
  have hi_n : threePointAppendixInstanceCode.unpair.1.unpair.1 = 3 := by
    simp [threePointAppendixInstanceCode]
  have hi_m : threePointAppendixInstanceCode.unpair.1.unpair.2 = 2 := by
    simp [threePointAppendixInstanceCode]
  have hi_k : threePointAppendixInstanceCode.unpair.2 = 2 := by
    simp [threePointAppendixInstanceCode]
  have hdec3 : decodeAssignCode 3 2 3 = [0, 1, 0] := by decide
  have hdec9 : decodeAssignCode 3 2 9 = [0, 0, 1] := by decide
  have hval3 : uConfArithSystem.ValidPart threePointAppendixInstanceCode 3 := by
    unfold ArithmetizedUCPSystem.ValidPart uConfArithSystem
    dsimp only
    rw [hi_n, hi_k, hdec3, Bool.and_eq_true, decide_eq_true_eq, isValidKAssignBool_eq_true_iff]
    refine ⟨by decide, by decide, by decide, by decide, fun j hj ↦ ?_, fun a ha ↦ ?_⟩
    · interval_cases j <;> decide
    · interval_cases a
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  have hval9 : uConfArithSystem.ValidPart threePointAppendixInstanceCode 9 := by
    unfold ArithmetizedUCPSystem.ValidPart uConfArithSystem
    dsimp only
    rw [hi_n, hi_k, hdec9, Bool.and_eq_true, decide_eq_true_eq, isValidKAssignBool_eq_true_iff]
    refine ⟨by decide, by decide, by decide, by decide, fun j hj ↦ ?_, fun a ha ↦ ?_⟩
    · interval_cases j <;> decide
    · interval_cases a
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
  have hconf3 : decodedConflicts threePointAppendixInstanceCode 3 = 0 := by
    unfold decodedConflicts
    rw [hi_n, hi_m, hi_k]
    dsimp only
    rw [hdec3]
    decide
  have hconf9 : decodedConflicts threePointAppendixInstanceCode 9 = 1 := by
    unfold decodedConflicts
    rw [hi_n, hi_m, hi_k]
    dsimp only
    rw [hdec9]
    decide
  have hopt3 : uConfArithSystem.optPred threePointAppendixInstanceCode 3 := by
    refine ⟨hval3, fun p' _ ↦ ?_⟩
    unfold ArithmetizedUCPSystem.UtilGe uConfArithSystem
    dsimp only
    rw [hconf3, decide_eq_true_eq]
    exact Nat.zero_le _
  have hnopt9 : ¬ uConfArithSystem.optPred threePointAppendixInstanceCode 9 := by
    intro h9
    have hle_b : uConfArithSystem.UtilGe threePointAppendixInstanceCode 9 3 := h9.2 3 hval3
    unfold ArithmetizedUCPSystem.UtilGe uConfArithSystem at hle_b
    dsimp only at hle_b
    rw [decide_eq_true_eq, hconf9, hconf3] at hle_b
    omega
  exact ⟨reflexiveQ, reflexiveQProv, θ_opt, robinsonQ_subset_reflexiveQ, consistent_reflexiveQ,
    computablePred_reflexiveQ, uniformHBL_reflexiveQ, hSig, hrep, hopt3, hval9, hnopt9,
    computablePred_perfectCert reflexiveQ_trueInNat uConfArithSystem hrep⟩

end Papers.arxiv_2603_00210
