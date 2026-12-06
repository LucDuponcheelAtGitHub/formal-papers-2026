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

public import Papers.arxiv_2605_23517.AssignmentTester
public import Papers.arxiv_2605_23517.DinurAmplification
public import CslibFrontier.Computability.PCP.Encoded.Power
public import CslibFrontier.Computability.PCP.Encoded.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Gap Amplification and Inapproximability of `MAX-ETR-C(q)` (Section 4)

This module combines Step 1 (`lem:step1`, degree reduction and expanderization), Step 2
(`lem:step2`, self-loop-safe Radhakrishnan–Dinur graph powering), and Step 3 (`cor:step3`,
continuous assignment-tester alphabet reduction) into an executable polynomial-time gap
amplification round and iterates it logarithmically many times (`main.tex`, Section 4, L428–475),
while simultaneously tracking the bounded-degree algebraic unsatisfiability value `UNSAT_d` for
Section 9 (`main.tex`, L1107–1119):

## Main results

* `gap_amplification` / `gap_amplification_abstract` (**Lemma 9 / `lem:gapamplification`**,
  `main.tex` L430–454): polynomial-time single-round gap-doubling operator on constraint graphs
  with alphabet `[1/2, 2]^4` and constraint set `C(q)_{[1/2, 2]}^8`, giving `|E(G')| = O(|E(G)|)`,
  preserving satisfiability, and doubling `UNSAT(G)` (and `UNSAT_d(G)` when `q ∈ A(d)`) up to a
  universal constant `gapAmpAlpha > 0`.
* `gap_max_etr_cq` / `gap_max_etr_cq_explicit` (**Theorem 10 / `thm:etrq`**, `main.tex` L464–474):
  for all `0 < q ≤ gapAmpQ0`, `ETR-C(q)` polynomial-time reduces to
  `Gap-MAX-ETR-C(q)_{1 - gapAmpAlpha}^1`.
* `etrCqGapReduce_unsatValDeg` & `etrCqGapReduce_vars_le`: polynomial variable-count bound and
  constant `UNSAT_d` amplification for Theorem 3 (`thm:solutioncomplexity`).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.RotationMap Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Finite Edge Descriptors for `C(q)_{[1/2, 2]}^8` Constraint Graphs -/

/-- Equivalence between `CqOp` and `Fin 7`. -/
def cqOpFinEquiv : CqOp ≃ Fin 7 where
  toFun
    | .eqxy => 0
    | .scaleOneAdd => 1
    | .add3 => 2
    | .add4 => 3
    | .mul3 => 4
    | .mul4 => 5
    | .triv => 6
  invFun i :=
    if i.1 = 0 then .eqxy
    else if i.1 = 1 then .scaleOneAdd
    else if i.1 = 2 then .add3
    else if i.1 = 3 then .add4
    else if i.1 = 4 then .mul3
    else if i.1 = 5 then .mul4
    else .triv
  left_inv op := by cases op <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeCqOp : Fintype CqOp := Fintype.ofEquiv (Fin 7) cqOpFinEquiv.symm

instance instFiniteCqOp : Finite CqOp := Finite.of_fintype CqOp

private lemma appendTwo_eta' {n : ℕ} (w : Fin (2 * n) → RealBox) :
    appendTwo (fun i : Fin n ↦ w ⟨i.1, by omega⟩) (fun i : Fin n ↦ w ⟨n + i.1, by omega⟩) = w := by
  funext j; rw [appendTwo_eq_dite]
  split_ifs with h
  · rfl
  · exact congrArg w (Fin.ext (by dsimp; omega))

/-- Finite constraint descriptor for an edge constraint in `C(q)_{[1/2, 2]}^8`: an operation in
`CqOp` together with 4 coordinate selectors into `Fin 8` (left `0..3`, right `4..7`). -/
abbrev CqEdgeDesc : Type := CqOp × (Fin 4 → Fin 8)

/-- Default trivial edge descriptor in `CqEdgeDesc`. -/
def defaultCqEdgeDesc : CqEdgeDesc := (.triv, fun _ ↦ 0)

/-- Fixed binary encoding of the finite descriptor type `CqEdgeDesc`. -/
noncomputable def encCqEdgeDesc : CqEdgeDesc ↪ List Bool := encFinite CqEdgeDesc

/-- Uniform upper bound on `(encCqEdgeDesc c).length` across all `c : CqEdgeDesc`. -/
noncomputable def cqDescBound : ℕ :=
  Finset.univ.sup fun c : CqEdgeDesc ↦ (encCqEdgeDesc c).length

theorem length_encCqEdgeDesc_le (c : CqEdgeDesc) :
    (encCqEdgeDesc c).length ≤ cqDescBound :=
  Finset.le_sup (f := fun c : CqEdgeDesc ↦ (encCqEdgeDesc c).length) (Finset.mem_univ c)

/-- Real semantics of `c : CqEdgeDesc` at parameter `q` on endpoint 4-tuples `x, y ∈ [1/2, 2]^4`. -/
@[expose]
def evalCqDesc (q : ℝ) (c : CqEdgeDesc) (x y : Fin 4 → RealBox) : Prop :=
  c.1.eval4 q (fun j ↦ appendTwo x y (c.2 j))

/-- Classical Boolean evaluator for `evalCqDesc q`, interpreting `Encoded.Graph CqEdgeDesc` as a
mathematical `ConstraintGraph ℕ (Fin g.edges.length) (Fin 4 → RealBox)`. -/
noncomputable def evalCqBool (q : ℝ) (c : CqEdgeDesc) (x y : Fin 4 → RealBox) : Bool :=
  @decide (evalCqDesc q c x y) (Classical.propDecidable _)

@[simp]
theorem evalCqBool_eq_true (q : ℝ) (c : CqEdgeDesc) (x y : Fin 4 → RealBox) :
    evalCqBool q c x y = true ↔ evalCqDesc q c x y := by
  unfold evalCqBool
  exact @decide_eq_true_iff (evalCqDesc q c x y) (Classical.propDecidable _)

theorem toGraph_cq_constraints (q : ℝ) (g : Encoded.Graph CqEdgeDesc) :
    TupleGraphHasConstraintsIn (g.toGraph (evalCqBool q))
      (liftConstraintSet (constraintSetCq q) 8) := by
  intro e
  let c := (g.edges.get e).constraint
  refine ⟨c.1.eval4 q, CqOp.eval4_mem_constraintSetCq q c.1, c.2, fun z ↦ ?_⟩
  change evalCqBool q c _ _ = true ↔ _
  rw [evalCqBool_eq_true, evalCqDesc, appendTwo_eta']

/-- Restricted alphabet `([1/2, 2] ∩ A(d))^4` on 4-tuple vertices. -/
abbrev RealBoxAlg4 (d : ℕ) : Set (Fin 4 → RealBox) :=
  {v : Fin 4 → RealBox | ∀ j : Fin 4, v j ∈ RealBoxAlg d}

theorem RealBoxAlg4_nonempty (d : ℕ) : (RealBoxAlg4 d).Nonempty :=
  ⟨fun _ ↦ oneRealBox, fun _ ↦ oneRealBox_mem_RealBoxAlg d⟩

private lemma unsatValRestricted_comap_map_of_injective {V W E E' A : Type*}
    [Fintype E] [Fintype E'] (G : ConstraintGraph V E A) {f : V → W} (hf : Function.Injective f)
    (e : E' ≃ E) {S : Set A} (hS : S.Nonempty) :
    unsatValRestricted ((G.map f).comap e) S = unsatValRestricted G S := by
  classical
  have : Nonempty {a : A // a ∈ S} := hS.to_subtype
  rw [unsatValRestricted_eq_unsatVal _ hS, unsatValRestricted_eq_unsatVal G hS]
  have heq : restrictAlphabet ((G.map f).comap e) S =
      ((restrictAlphabet G S).map f).comap e := rfl
  rw [heq, ConstraintGraph.unsatVal_comap_map_of_injective _ hf]

private lemma unsatValRestricted_liftEquiv {V E A B : Type*} [Fintype E]
    (G : ConstraintGraph V E A) (e : A ≃ B) {SA : Set A} {SB : Set B}
    (hSA : SA.Nonempty) (hSB : SB.Nonempty) (hiff : ∀ a : A, a ∈ SA ↔ e a ∈ SB) :
    unsatValRestricted (liftGraphAlongRetract G e.symm) SB = unsatValRestricted G SA := by
  apply le_antisymm
  · obtain ⟨σ, hσ, heq⟩ := exists_unsatFrac_eq_unsatValRestricted G hSA
    rw [← heq]
    refine (unsatValRestricted_le _ (σ := fun v ↦ e (σ v))
      (fun v ↦ (hiff _).mp (hσ v))).trans_eq ?_
    classical
    have hset : (liftGraphAlongRetract G e.symm).unsatEdges (fun v ↦ e (σ v)) =
        G.unsatEdges σ := by
      ext i; simp only [ConstraintGraph.mem_unsatEdges]
      change ¬ G.rel i (e.symm (e (σ (G.src i)))) (e.symm (e (σ (G.dst i)))) ↔ _
      simp [ConstraintGraph.Satisfies]
    simp [ConstraintGraph.unsatFrac, hset]
  · obtain ⟨τ, hτ, heq⟩ := exists_unsatFrac_eq_unsatValRestricted
      (liftGraphAlongRetract G e.symm) hSB
    rw [← heq]
    refine (unsatValRestricted_le G (σ := fun v ↦ e.symm (τ v))
      (fun v ↦ (hiff _).mpr (by simpa using hτ v))).trans_eq ?_
    classical
    have hset : G.unsatEdges (fun v ↦ e.symm (τ v)) =
        (liftGraphAlongRetract G e.symm).unsatEdges τ := by
      ext i; simp only [ConstraintGraph.mem_unsatEdges]; rfl
    simp [ConstraintGraph.unsatFrac, hset]

/-! ### Universal Constants for Lemma 9 (`lem:gapamplification`) and Theorem 10 (`thm:etrq`) -/

/-- Fixed walk length `t = max 8 ⌈2 / (η₁ η₂ η₃)⌉` for Lemma 9 (`main.tex` L441). -/
noncomputable def gapAmpT : ℕ :=
  max 8 ⌈2 / (step1Eta * step2Eta step1Degree step1SpectralBound * step3Eta)⌉₊

theorem eight_le_gapAmpT : 8 ≤ gapAmpT := Nat.le_max_left _ _

theorem two_le_gapAmpT_gain :
    2 ≤ step1Eta * step2Eta step1Degree step1SpectralBound * step3Eta * (gapAmpT : ℝ) := by
  have hprod : 0 < step1Eta * step2Eta step1Degree step1SpectralBound * step3Eta :=
    mul_pos (mul_pos step1Eta_pos (step2Eta_pos step1Degree step1SpectralBound_lt_one)) step3Eta_pos
  have hceil : 2 / (step1Eta * step2Eta step1Degree step1SpectralBound * step3Eta) ≤
      (gapAmpT : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_max_right 8 _)
  exact (div_le_iff₀' hprod).mp hceil

/-- Fixed kill parameter `q_kill = gapAmpT / 4 ≥ 2` for Step 2 powering. -/
noncomputable def gapAmpQKill : ℕ := gapAmpT / 4

theorem two_le_gapAmpQKill : 2 ≤ gapAmpQKill := by
  have := eight_le_gapAmpT; unfold gapAmpQKill; omega

local instance instNeZeroGapAmpQKill : NeZero gapAmpQKill :=
  ⟨by have := two_le_gapAmpQKill; omega⟩

/-- Number of walk-prefix opinion slots `|WalkLabels Step1DegreeLabel gapAmpT|` per vertex. -/
noncomputable def gapAmpSlots : ℕ :=
  Fintype.card (WalkLabels Step1DegreeLabel gapAmpT)

theorem gapAmpSlots_pos : 0 < gapAmpSlots := by
  have : Nonempty (WalkLabels Step1DegreeLabel gapAmpT) := ⟨.mk (Nat.zero_le gapAmpT) Fin.elim0⟩
  exact Fintype.card_pos

/-- Equivalence numbering walk-prefix labels by `Fin gapAmpSlots`. -/
noncomputable def powSlotEquiv :
    WalkLabels Step1DegreeLabel gapAmpT ≃ Fin gapAmpSlots :=
  Fintype.equivFin _

/-- Flattened real-coordinate arity `n = 4 · gapAmpSlots` of each powered vertex. -/
@[expose] noncomputable def gapAmpN : ℕ := 4 * gapAmpSlots

/-- Equivalence flattening `PowerAlphabet = WalkLabels → (Fin 4 → RealBox)` into
`Fin gapAmpN → RealBox`. -/
noncomputable def powTupleEquiv :
    (WalkLabels Step1DegreeLabel gapAmpT → (Fin 4 → RealBox)) ≃
      (Fin gapAmpN → RealBox) where
  toFun a idx :=
    a (powSlotEquiv.symm ⟨idx.1 / 4, by
        have h := idx.2; change idx.1 < 4 * gapAmpSlots at h; omega⟩)
      ⟨idx.1 % 4, Nat.mod_lt _ (by decide)⟩
  invFun x w j :=
    x ⟨4 * (powSlotEquiv w).1 + j.1, by
      have := (powSlotEquiv w).2; have := j.2; unfold gapAmpN; omega⟩
  left_inv a := funext fun w ↦ funext fun j ↦ by
    have hdiv : (4 * (powSlotEquiv w).1 + j.1) / 4 = (powSlotEquiv w).1 := by have := j.2; omega
    have hmod : (4 * (powSlotEquiv w).1 + j.1) % 4 = j.1 := by have := j.2; omega
    simp [hdiv, hmod]
  right_inv x := funext fun idx ↦ by
    simp only [Equiv.apply_symm_apply]
    exact congrArg x (Fin.ext (by dsimp; omega))

/-- Universal gap-doubling cap `α = min 1 (η₂ · η₃) ∈ (0, 1]` of Lemma 9 (`main.tex` L431, L443). -/
noncomputable def gapAmpAlpha : ℝ :=
  min 1 (step2Eta step1Degree step1SpectralBound * step3Eta)

theorem gapAmpAlpha_pos : 0 < gapAmpAlpha :=
  lt_min (by norm_num)
    (mul_pos (step2Eta_pos step1Degree step1SpectralBound_lt_one) step3Eta_pos)

theorem gapAmpAlpha_le_one : gapAmpAlpha ≤ 1 := min_le_left _ _

theorem gapAmpAlpha_le_prod :
    gapAmpAlpha ≤ step2Eta step1Degree step1SpectralBound * step3Eta := min_le_right _ _

/-- Positive integer dyadic exponent `gapAmpK0 ≥ 20` such that `gapAmpQ0 = 2^{-gapAmpK0}`. -/
noncomputable def gapAmpK0 : ℕ := assignmentTesterK0 gapAmpN

theorem twenty_le_gapAmpK0 : 20 ≤ gapAmpK0 := twenty_le_assignmentTesterK0 gapAmpN

/-- Universal small-`q` threshold `gapAmpQ0 = 2^{-gapAmpK0} > 0` for Lemma 9 and Theorem 10. -/
noncomputable abbrev gapAmpQ0 : ℝ := assignmentTesterQ0 gapAmpN

theorem gapAmpQ0_eq : gapAmpQ0 = (2 : ℝ) ^ (-(gapAmpK0 : ℤ)) :=
  assignmentTesterQ0_eq gapAmpN

theorem gapAmpQ0_pos : 0 < gapAmpQ0 := assignmentTesterQ0_pos gapAmpN

/-- Soundness parameter bound `step2Eta d μ * t * min (UNSAT R) (1 / t) ≤ UNSAT (loopSafePower R)`
for every `t ≥ 8` and `q = t / 4`. -/
private lemma step2Eta_le_unsatVal_loopSafePower {V D A : Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Nonempty A]
    {d : ℕ} {μ : ℝ} (hd_eq : Fintype.card D = d) (hμ : μ < 1)
    {t : ℕ} (ht8 : 8 ≤ t) {q : ℕ} [NeZero q] (hq_def : q = t / 4)
    (R : RegularConstraintGraph V D A) (hspec : R.graph.spectralExpansion ≤ μ) :
    step2Eta d μ * (t : ℝ) * min R.toConstraintGraph.unsatVal (1 / (t : ℝ)) ≤
      (loopSafePower R t q).toConstraintGraph.unsatVal := by
  have hq2 : 2 ≤ q := by omega
  have hT_bd : 4 * (q - 1) ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hpow := le_unsatVal_loopSafePower R (T := t) (q := q) hq2 hT_bd hspec hμ
    (δ := 1 / (t : ℝ)) (by positivity)
  dsimp only at hpow
  rw [hd_eq] at hpow
  refine le_trans ?_ hpow
  have hmin0 : 0 ≤ min R.toConstraintGraph.unsatVal (1 / (t : ℝ)) :=
    le_min R.toConstraintGraph.unsatVal_nonneg (by positivity)
  gcongr ?_ * _
  set c₀ : ℝ := 1 / (3 * (4 * (d : ℝ) + 1))
  change (c₀ / 48) ^ 2 / (c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ) ≤ _
  have hc₀_pos : 0 < c₀ := by positivity
  have hsub : 0 < 1 - μ := sub_pos.mpr hμ
  have hq_minus_ge : (t : ℝ) / 12 ≤ (q : ℝ) - 1 := by
    have hnat : t ≤ 12 * (q - 1) := by omega
    have hcast : ((12 * (q - 1) : ℕ) : ℝ) = 12 * ((q : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith [show (t : ℝ) ≤ ((12 * (q - 1) : ℕ) : ℝ) by exact_mod_cast hnat]
  have hq_minus_le : (q : ℝ) - 1 ≤ t := by
    have hnat : q - 1 ≤ t := by omega
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith [show ((q - 1 : ℕ) : ℝ) ≤ t by exact_mod_cast hnat]
  set c : ℝ := ((q : ℝ) - 1) * (c₀ / 4)
  have hc_ge : (c₀ / 48) * (t : ℝ) ≤ c := by dsimp only [c]; nlinarith
  have hc_le : c ≤ (c₀ / 4) * (t : ℝ) := by dsimp only [c]; nlinarith
  have ht2 : (t : ℝ) ^ 2 * (1 / (t : ℝ)) = t := by field_simp
  rw [ht2]
  calc (c₀ / 48) ^ 2 / (c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ)
      = ((c₀ / 48) * (t : ℝ)) ^ 2 / ((c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ)) := by field_simp
    _ ≤ c ^ 2 / ((c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ)) := by gcongr
    _ ≤ c ^ 2 / (c + (t : ℝ) + 2 * (t : ℝ) / (1 - μ)) := by
        have hden : c + (t : ℝ) + 2 * (t : ℝ) / (1 - μ) ≤
            (c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ) := by
          have : 2 * (t : ℝ) / (1 - μ) = (2 / (1 - μ)) * (t : ℝ) := by ring
          linarith
        have hc_pos : 0 < c := by linarith [mul_pos (by positivity : 0 < c₀ / 48) ht_pos]
        exact div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) hden

/-! ### Executable Combined Step 1 + Step 2 (`loopSafePowerGraph`) -/

/-- Atomic constraint tag of one preprocessed dart along a walk step. -/
inductive PreStepDesc : Type
  | triv : PreStepDesc
  | cloudEq : PreStepDesc
  | orig : Bool → CqEdgeDesc → PreStepDesc
  deriving DecidableEq

/-- Equivalence of `PreStepDesc` with a finite sum type. -/
def preStepDescEquiv : PreStepDesc ≃ Unit ⊕ Unit ⊕ (Bool × CqEdgeDesc) where
  toFun
    | .triv => .inl ()
    | .cloudEq => .inr (.inl ())
    | .orig b c => .inr (.inr (b, c))
  invFun
    | .inl () => .triv
    | .inr (.inl ()) => .cloudEq
    | .inr (.inr (b, c)) => .orig b c
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | ⟨⟩ | ⟨b, c⟩ <;> rfl

/-- Finite enumeration of `PreStepDesc` via `preStepDescEquiv`. -/
local instance instFintypePreStepDesc : Fintype PreStepDesc :=
  Fintype.ofEquiv _ preStepDescEquiv.symm

/-- One step of a powered edge constraint: preprocessed dart tag plus left/right opinion slot
indices in `Fin (2 * gapAmpSlots)`. -/
noncomputable abbrev PowStepRecord : Type :=
  PreStepDesc × Fin (2 * gapAmpSlots) × Fin (2 * gapAmpSlots)

/-- Finite constraint descriptor of one edge of the powered graph (`gapAmpT` walk steps). -/
noncomputable abbrev PowEdgeDesc : Type := Fin gapAmpT → PowStepRecord

private noncomputable def defaultPowStep : PowStepRecord :=
  (.triv, ⟨0, by have := gapAmpSlots_pos; omega⟩, ⟨0, by have := gapAmpSlots_pos; omega⟩)

private noncomputable def defaultPowEdgeDesc : PowEdgeDesc := fun _ ↦ defaultPowStep

/-- Bit-list encoding of powered edge descriptors `PowEdgeDesc`. -/
noncomputable def encPowEdgeDesc : PowEdgeDesc ↪ List Bool :=
  encPi (encFinite PowStepRecord)

/-- Extract the 4-tuple at opinion slot `s : Fin (2 * gapAmpSlots)` from `w : Fin (2 * gapAmpN) →
RealBox`. -/
private noncomputable def powSlotSlice (w : Fin (2 * gapAmpN) → RealBox)
    (s : Fin (2 * gapAmpSlots)) (j : Fin 4) : RealBox :=
  w ⟨4 * s.1 + j.1, by have := s.2; have := j.2; change _ < 2 * (4 * gapAmpSlots); omega⟩

/-- Real semantics of one `PreStepDesc` on 4-tuples `x, y ∈ [1/2, 2]^4`. -/
private def evalPreStep (q : ℝ) : PreStepDesc → (Fin 4 → RealBox) → (Fin 4 → RealBox) → Prop
  | .triv, _, _ => True
  | .cloudEq, x, y => ∀ j : Fin 4, (x j).1 = (y j).1
  | .orig flip c, x, y => if flip then evalCqDesc q c y x else evalCqDesc q c x y

/-- Real semantics of a powered descriptor `desc : PowEdgeDesc` on `x, y ∈ [1/2, 2]^gapAmpN`. -/
private noncomputable def evalPowDesc (q : ℝ) (desc : PowEdgeDesc)
    (x y : Fin gapAmpN → RealBox) : Prop :=
  ∀ i : Fin gapAmpT,
    evalPreStep q (desc i).1
      (powSlotSlice (appendTwo x y) (desc i).2.1)
      (powSlotSlice (appendTwo x y) (desc i).2.2)

private noncomputable def evalPowBool (q : ℝ) (desc : PowEdgeDesc)
    (x y : Fin gapAmpN → RealBox) : Bool :=
  @decide (evalPowDesc q desc x y) (Classical.propDecidable _)

@[simp]
private lemma evalPowBool_eq_true (q : ℝ) (desc : PowEdgeDesc) (x y : Fin gapAmpN → RealBox) :
    evalPowBool q desc x y = true ↔ evalPowDesc q desc x y := by
  unfold evalPowBool
  exact @decide_eq_true_iff (evalPowDesc q desc x y) (Classical.propDecidable _)

/-- Every powered edge constraint belongs to `𝒫(C(q)_{[1/2, 2]}^{2 · gapAmpN})`
(`main.tex` L447–451). -/
private lemma evalPowDesc_mem_conjClosure (q : ℝ) (desc : PowEdgeDesc) :
    (fun w : Fin (2 * gapAmpN) → RealBox ↦
      evalPowDesc q desc (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨gapAmpN + i.1, by omega⟩)) ∈
    conjClosure (liftConstraintSet (constraintSetCq q) (2 * gapAmpN)) := by
  let slotIdx (s : Fin (2 * gapAmpSlots)) (j : Fin 4) : Fin (2 * gapAmpN) :=
    ⟨4 * s.1 + j.1, by have := s.2; have := j.2; change _ < 2 * (4 * gapAmpSlots); omega⟩
  let map8 (sL sR : Fin (2 * gapAmpSlots)) (k : Fin 8) : Fin (2 * gapAmpN) :=
    if hk : k.1 < 4 then slotIdx sL ⟨k.1, hk⟩ else slotIdx sR ⟨k.1 - 4, by omega⟩
  have hmap8 (w : Fin (2 * gapAmpN) → RealBox) (sL sR : Fin (2 * gapAmpSlots)) (k : Fin 8) :
      w (map8 sL sR k) = appendTwo (powSlotSlice w sL) (powSlotSlice w sR) k := by
    simp only [map8, appendTwo_eq_dite, powSlotSlice, slotIdx]
    split_ifs <;> rfl
  let stepSet (i : Fin gapAmpT) : Set ((Fin (2 * gapAmpN) → RealBox) → Prop) :=
    let sL := (desc i).2.1
    let sR := (desc i).2.2
    match (desc i).1 with
    | .triv => ∅
    | .cloudEq => Set.range fun j : Fin 4 ↦ fun w : Fin (2 * gapAmpN) → RealBox ↦
        CqOp.eqxy.eval4 q (fun t ↦ w (![slotIdx sL j, slotIdx sR j, slotIdx sL j, slotIdx sL j] t))
    | .orig false c => {r | r = fun w : Fin (2 * gapAmpN) → RealBox ↦
        c.1.eval4 q (fun t ↦ w (map8 sL sR (c.2 t)))}
    | .orig true c => {r | r = fun w : Fin (2 * gapAmpN) → RealBox ↦
        c.1.eval4 q (fun t ↦ w (map8 sR sL (c.2 t)))}
  refine ⟨⋃ i : Fin gapAmpT, stepSet i, ?_, fun w ↦ ?_⟩
  · intro r hr
    rcases Set.mem_iUnion.mp hr with ⟨i, hi⟩
    dsimp only [stepSet] at hi
    cases hd : (desc i).1 with
    | triv => rw [hd] at hi; exact absurd hi (Set.notMem_empty _)
    | cloudEq =>
      rw [hd] at hi
      rcases hi with ⟨j, rfl⟩
      exact ⟨CqOp.eqxy.eval4 q, CqOp.eval4_mem_constraintSetCq q .eqxy, _, fun _ ↦ Iff.rfl⟩
    | orig flip c =>
      cases flip
      · rw [hd, Set.mem_ofPred_eq] at hi; rw [hi]
        exact ⟨c.1.eval4 q, CqOp.eval4_mem_constraintSetCq q c.1, _, fun _ ↦ Iff.rfl⟩
      · rw [hd, Set.mem_ofPred_eq] at hi; rw [hi]
        exact ⟨c.1.eval4 q, CqOp.eval4_mem_constraintSetCq q c.1, _, fun _ ↦ Iff.rfl⟩
  · simp only [evalPowDesc, appendTwo_eta', Set.mem_iUnion, forall_exists_index]
    refine ⟨fun h r i hi ↦ ?_, fun h i ↦ ?_⟩
    · have hi' := h i
      dsimp only [stepSet] at hi
      cases hd : (desc i).1 with
      | triv => rw [hd] at hi; exact absurd hi (Set.notMem_empty _)
      | cloudEq =>
        rw [hd] at hi hi'
        rcases hi with ⟨j, rfl⟩
        exact hi' j
      | orig flip c =>
        cases flip
        · rw [hd, Set.mem_ofPred_eq] at hi; rw [hi]
          rw [hd] at hi'
          simpa only [hmap8, evalPreStep, Bool.false_eq_true, ↓reduceIte, evalCqDesc] using hi'
        · rw [hd, Set.mem_ofPred_eq] at hi; rw [hi]
          rw [hd] at hi'
          simpa only [hmap8, evalPreStep, ↓reduceIte, evalCqDesc] using hi'
    · cases hd : (desc i).1 with
      | triv => trivial
      | cloudEq =>
        intro j
        exact h _ i (by dsimp only [stepSet]; rw [hd]; exact ⟨j, rfl⟩)
      | orig flip c =>
        cases flip
        · have hr := h _ i (by dsimp only [stepSet]; rw [hd]; rfl)
          simpa only [hmap8, evalPreStep, Bool.false_eq_true, ↓reduceIte, evalCqDesc] using hr
        · have hr := h _ i (by dsimp only [stepSet]; rw [hd]; rfl)
          simpa only [hmap8, evalPreStep, ↓reduceIte, evalCqDesc] using hr

/-- Killed-walk dart label type for Step 2 powering at parameters `(gapAmpT, gapAmpQKill)`. -/
noncomputable abbrev GapPowerLabel : Type :=
  Encoded.Graph.PowerLabel Step1ExpanderLabel gapAmpT gapAmpQKill

private noncomputable def allPowerWalks : List GapPowerLabel :=
  (Finset.univ : Finset GapPowerLabel).toList

private lemma nodup_allPowerWalks : allPowerWalks.Nodup := Finset.nodup_toList _

private lemma mem_allPowerWalks (w : GapPowerLabel) : w ∈ allPowerWalks :=
  Finset.mem_toList.mpr (Finset.mem_univ w)

private lemma length_allPowerWalks : allPowerWalks.length = Fintype.card GapPowerLabel :=
  Finset.length_toList _

private def cqPreprocessRot
    (p : Encoded.Graph CqEdgeDesc × ((ℕ × Bool) × Step1DegreeLabel)) :
    (ℕ × Bool) × Step1DegreeLabel :=
  p.1.preprocessRotation defaultCqEdgeDesc RotationMap.arithmeticExpanderRotate p.2

/-- Executable step-`i` descriptor for self-loop-safe powering after Step 1 preprocessing. -/
private noncomputable def mkLoopSafeStep (g : Encoded.Graph CqEdgeDesc)
    (dart : (ℕ × Bool) × GapPowerLabel) (i : Fin gapAmpT) : PowStepRecord :=
  if hi : i.1 < killTime dart.2.2 then
    let vi := RotationMap.walkAtWithInput cqPreprocessRot (g, dart.1, dart.2.1) i.1
    let di := dart.2.1 i
    let vnext := (cqPreprocessRot (g, vi, di)).1
    let isLoop : Bool := (vnext.1 == vi.1) && (vnext.2 == vi.2)
    let st : PreStepDesc :=
      match di with
      | .inl (.inl (.inl _)) => .orig vi.2 (g.edgeAt defaultCqEdgeDesc vi.1).constraint
      | .inl (.inl (.inr _)) => .cloudEq
      | .inl (.inr _) => .triv
      | .inr _ => .triv
    let sL := powSlotEquiv (.take i.1 (hi.le.trans (killTime_le _)) dart.2.1)
    let idxL : Fin (2 * gapAmpSlots) := ⟨sL.1, by have := sL.2; omega⟩
    let stopped := RotationMap.killedPowRotWithInput cqPreprocessRot gapAmpT gapAmpQKill (g, dart)
    let sR := powSlotEquiv (.take (killTime dart.2.2 - (i.1 + 1))
      ((Nat.sub_le _ _).trans (killTime_le _)) stopped.2.1)
    let idxR : Fin (2 * gapAmpSlots) :=
      if isLoop then idxL else ⟨gapAmpSlots + sR.1, by have := sR.2; omega⟩
    (st, idxL, idxR)
  else defaultPowStep

/-- Executable powered edge for self-loop-safe Step 1 + Step 2. -/
private noncomputable def mkLoopSafeEdge (g : Encoded.Graph CqEdgeDesc)
    (dart : (ℕ × Bool) × GapPowerLabel) : Encoded.Edge PowEdgeDesc :=
  ⟨Encoded.Graph.halfEdgeNumber dart.1,
   Encoded.Graph.halfEdgeNumber
     (RotationMap.killedPowRotWithInput cqPreprocessRot gapAmpT gapAmpQKill (g, dart)).1,
   mkLoopSafeStep g dart⟩

/-- Executable combined Step 1 + Step 2 transformation producing the powered graph over
`[1/2, 2]^gapAmpN`. -/
noncomputable def loopSafePowerGraph (g : Encoded.Graph CqEdgeDesc) :
    Encoded.Graph PowEdgeDesc :=
  ⟨2 * g.edges.length, (g.halfEdges.product allPowerWalks).map (mkLoopSafeEdge g)⟩

@[simp]
theorem vertices_loopSafePowerGraph (g : Encoded.Graph CqEdgeDesc) :
    (loopSafePowerGraph g).vertices = 2 * g.edges.length := by
  unfold loopSafePowerGraph; rfl

@[simp]
theorem edges_loopSafePowerGraph (g : Encoded.Graph CqEdgeDesc) :
    (loopSafePowerGraph g).edges.length = 2 * g.edges.length * Fintype.card GapPowerLabel := by
  simp only [loopSafePowerGraph, List.length_map]
  change (g.halfEdges ×ˢ allPowerWalks).length = _
  rw [List.length_product, Encoded.Graph.length_halfEdges, length_allPowerWalks]

private lemma isPolyTime_cqPreprocessRot :
    ComputableInPolyTime cqPreprocessRot
      (encPair (Encoded.Graph.encoding encCqEdgeDesc)
        (encPair (encPair encUnary encBool) (encFinite Step1DegreeLabel)))
      (encPair (encPair encUnary encBool) (encFinite Step1DegreeLabel)) := by
  have hrot := RotationMap.polytime_arithmeticExpanderRotate (encFinite Step1ExpanderLabel)
  exact Encoded.Graph.isPolyTime_preprocessRotation (D := Step1ExpanderLabel) (enc := encCqEdgeDesc)
    (labelEncoding := encFinite Step1ExpanderLabel) (dartEncoding := encFinite Step1DegreeLabel)
    (fst _ _) (snd _ _) hrot defaultCqEdgeDesc

private lemma isPolyTime_walkAt_const_aux {P V D : Type}
    {encP : P ↪ List Bool} {encV : V ↪ List Bool} {encD : D ↪ List Bool}
    {rot : P × (V × D) → V × D}
    (hrot : ComputableInPolyTime rot (encPair encP (encPair encV encD)) (encPair encV encD))
    {T : ℕ} (w : Fin T → D) (k : ℕ) :
    ComputableInPolyTime (fun p : P × V ↦ RotationMap.walkAtWithInput rot (p.1, p.2, w) k)
      (encPair encP encV) encV :=
  (ComputableInPolyTime.rotationMap_walkAtWithInput hrot T k).comp
    ((fst encP encV).prod
      ((snd encP encV).prod (const w : ComputableInPolyTime _ (encPair encP encV) (encPi encD))))

theorem isPolyTime_loopSafePowerGraph :
    ComputableInPolyTime loopSafePowerGraph
      (Encoded.Graph.encoding encCqEdgeDesc) (Encoded.Graph.encoding encPowEdgeDesc) := by
  let encG := Encoded.Graph.encoding encCqEdgeDesc
  let encV := encPair encUnary encBool
  let encGV := encPair encG encV
  let encL := encFinite Step1DegreeLabel
  let encQ := encFinite (Fin gapAmpQKill)
  have hedge (s : GapPowerLabel) : ComputableInPolyTime
      (fun p : Encoded.Graph CqEdgeDesc × (ℕ × Bool) ↦ mkLoopSafeEdge p.1 (p.2, s))
      encGV (Edge.encoding encPowEdgeDesc) := by
    have hsC : ComputableInPolyTime (fun _ : Encoded.Graph CqEdgeDesc × (ℕ × Bool) ↦ s)
        encGV (encPair (encPi encL) (encPi encQ)) := const s
    have hstop : ComputableInPolyTime
        (fun p : Encoded.Graph CqEdgeDesc × (ℕ × Bool) ↦
          RotationMap.killedPowRotWithInput cqPreprocessRot gapAmpT gapAmpQKill (p.1, (p.2, s)))
        encGV (encPair encV (encPair (encPi encL) (encPi encQ))) :=
      (ComputableInPolyTime.rotationMap_killedPowRotWithInput isPolyTime_cqPreprocessRot
        gapAmpT gapAmpQKill encQ).comp ((fst encG encV).prod ((snd encG encV).prod hsC))
    have hstep (i : Fin gapAmpT) : ComputableInPolyTime
        (fun p : Encoded.Graph CqEdgeDesc × (ℕ × Bool) ↦ mkLoopSafeStep p.1 (p.2, s) i)
        encGV (encFinite PowStepRecord) := by
      by_cases hi : i.1 < killTime s.2
      · have hvi := isPolyTime_walkAt_const_aux isPolyTime_cqPreprocessRot s.1 i.1
        have hdiC : ComputableInPolyTime (fun _ : Encoded.Graph CqEdgeDesc × (ℕ × Bool) ↦ s.1 i)
            encGV encL := const (s.1 i)
        have hvn := (isPolyTime_cqPreprocessRot.comp
          ((fst encG encV).prod (hvi.prod hdiC))).fst'
        have hAnd : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 && q.2)
            (encPair encBool encBool) encBool := of_finite _
        have hBeq : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 == q.2)
            (encPair encBool encBool) encBool := of_finite _
        have hloop := hAnd.comp
          ((unary_beq hvn.fst' hvi.fst').prod (hBeq.comp (hvn.snd'.prod hvi.snd')))
        have hst : ComputableInPolyTime
            (fun p : Encoded.Graph CqEdgeDesc × (ℕ × Bool) ↦
              let vi := RotationMap.walkAtWithInput cqPreprocessRot (p.1, p.2, s.1) i.1
              match s.1 i with
              | .inl (.inl (.inl _)) =>
                  PreStepDesc.orig vi.2 (p.1.edgeAt defaultCqEdgeDesc vi.1).constraint
              | .inl (.inl (.inr _)) => .cloudEq
              | .inl (.inr _) => .triv
              | .inr _ => .triv)
            encGV (encFinite PreStepDesc) := by
          rcases s.1 i with ((_ | _) | _) | _
          · have hOrig : ComputableInPolyTime
                (fun bc : Bool × CqEdgeDesc ↦ PreStepDesc.orig bc.1 bc.2)
                (encPair encBool encCqEdgeDesc) (encFinite PreStepDesc) := of_finite _
            exact hOrig.comp (hvi.snd'.prod (Edge.isPolyTime_constraint
              (Encoded.Graph.isPolyTime_edgeAt (fst encG encV) hvi.fst' defaultCqEdgeDesc)))
          all_goals exact const _
        let sL := powSlotEquiv (.take i.1 (hi.le.trans (killTime_le _)) s.1)
        let idxL : Fin (2 * gapAmpSlots) := ⟨sL.1, by have := sL.2; omega⟩
        have hfR : ComputableInPolyTime
            (fun k : Fin gapAmpT → Step1DegreeLabel ↦
              let sR := powSlotEquiv (.take (killTime s.2 - (i.1 + 1))
                ((Nat.sub_le _ _).trans (killTime_le _)) k)
              (⟨gapAmpSlots + sR.1, by have := sR.2; omega⟩ : Fin (2 * gapAmpSlots)))
            (encPi encL) (encFinite (Fin (2 * gapAmpSlots))) := of_finite _
        have hidxR := ite hloop (const idxL) (hfR.comp hstop.snd'.fst')
        have hPack : ComputableInPolyTime
            (fun t : PreStepDesc × Fin (2 * gapAmpSlots) ↦ (t.1, idxL, t.2))
            (encPair (encFinite PreStepDesc) (encFinite (Fin (2 * gapAmpSlots))))
            (encFinite PowStepRecord) := of_finite _
        simpa only [mkLoopSafeStep, dite_eq_left hi, Function.comp_def, idxL, sL] using
          hPack.comp (hst.prod hidxR)
      · simpa only [mkLoopSafeStep, dite_eq_right hi] using const defaultPowStep
    exact Edge.isPolyTime_mk (Encoded.Graph.isPolyTime_halfEdgeNumber.comp (snd encG encV))
      (Encoded.Graph.isPolyTime_halfEdgeNumber.comp hstop.fst') (pi hstep)
  have hhe := Encoded.Graph.isPolyTime_halfEdges (id' (encIn := encG))
  have hedges : ComputableInPolyTime
      (fun g : Encoded.Graph CqEdgeDesc ↦
        g.halfEdges.flatMap fun v ↦ allPowerWalks.map fun s ↦ mkLoopSafeEdge g (v, s))
      encG (encList (Edge.encoding encPowEdgeDesc)) :=
    flatMapWithInput hhe (mapConst allPowerWalks fun s _ ↦ hedge s)
  have hverts : ComputableInPolyTime
      (fun g : Encoded.Graph CqEdgeDesc ↦ 2 * g.edges.length) encG encUnary := by fun_prop
  refine (Encoded.Graph.isPolyTime_mk hverts hedges).of_enc_eq fun g ↦ ?_
  simp only [loopSafePowerGraph, List.product, List.map_flatMap, List.map_map, Function.comp_def]

private lemma dst_mkLoopSafeEdge (q : ℝ) (g : Encoded.Graph CqEdgeDesc)
    (dart : (Fin g.edges.length × Bool) × GapPowerLabel) :
    (mkLoopSafeEdge g ((dart.1.1.val, dart.1.2), dart.2)).dst =
      let R := g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander
      let next := (R.graph.killedPow gapAmpT gapAmpQKill).neighbor dart.1 dart.2
      Encoded.Graph.halfEdgeNumber (next.1.val, next.2) := by
  have heq := RotationMap.killedPowRotWithInput_eq cqPreprocessRot g
    (g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander).graph
    (fun v ↦ (v.1.val, v.2))
    (g.preprocessRotation_eq (evalCqBool q) defaultCqEdgeDesc
      RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
      RotationMap.arithmeticExpanderRotate_eq)
    gapAmpT gapAmpQKill dart.1 dart.2.1 dart.2.2
  exact congrArg (fun out ↦ Encoded.Graph.halfEdgeNumber out.1) heq

theorem wellFormed_loopSafePowerGraph (g : Encoded.Graph CqEdgeDesc) :
    (loopSafePowerGraph g).WellFormed := by
  intro e he
  obtain ⟨⟨⟨i, side⟩, walk⟩, hp, rfl⟩ := List.mem_map.mp he
  have hi := (g.mem_halfEdges_iff _).mp (List.mem_product.mp hp).1
  refine ⟨Encoded.Graph.halfEdgeNumber_lt hi, ?_⟩
  simpa only [vertices_loopSafePowerGraph, dst_mkLoopSafeEdge 0 g ((⟨i, hi⟩, side), walk)] using
    Encoded.Graph.halfEdgeNumber_lt (Fin.isLt _)

private lemma rel_mkLoopSafeEdge (q : ℝ) (g : Encoded.Graph CqEdgeDesc)
    (dart : (Fin g.edges.length × Bool) × GapPowerLabel)
    (x y : Fin gapAmpN → RealBox) :
    evalPowBool q (mkLoopSafeEdge g ((dart.1.1.val, dart.1.2), dart.2)).constraint x y = true ↔
      (loopSafePower
        (g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander)
        gapAmpT gapAmpQKill).rel dart (powTupleEquiv.symm x) (powTupleEquiv.symm y) := by
  classical
  set R := g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander
  have hrot_eq := g.preprocessRotation_eq (evalCqBool q) defaultCqEdgeDesc
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq
  have hrel_eq := g.preprocessRelation_eq_true (evalCqBool q) defaultCqEdgeDesc
    RotationMap.arithmeticExpander
  have hslice_left (w : WalkLabels Step1DegreeLabel gapAmpT) :
      powSlotSlice (appendTwo x y) ⟨(powSlotEquiv w).1, by have := (powSlotEquiv w).2; omega⟩ =
        powTupleEquiv.symm x w := funext fun j ↦ by
    have hlt : 4 * (powSlotEquiv w).1 + j.1 < gapAmpN := by
      have := (powSlotEquiv w).2; have := j.2; unfold gapAmpN; omega
    simp [powSlotSlice, appendTwo_eq_dite, hlt, powTupleEquiv]
  have hslice_right (w : WalkLabels Step1DegreeLabel gapAmpT) :
      powSlotSlice (appendTwo x y)
        ⟨gapAmpSlots + (powSlotEquiv w).1, by have := (powSlotEquiv w).2; omega⟩ =
        powTupleEquiv.symm y w := funext fun j ↦ by
    have hnl : ¬ 4 * (gapAmpSlots + (powSlotEquiv w).1) + j.1 < gapAmpN := by
      have := (powSlotEquiv w).2; have := j.2; unfold gapAmpN; omega
    simp only [powSlotSlice, appendTwo_eq_dite, hnl, ↓reduceDIte, powTupleEquiv]
    exact congrArg y (Fin.ext (by dsimp; unfold gapAmpN; omega))
  have hstep_iff (i : ℕ) (hi : i < killTime dart.2.2) :
      let fi : Fin gapAmpT := ⟨i, hi.trans_le (killTime_le _)⟩
      let stp := mkLoopSafeStep g ((dart.1.1.val, dart.1.2), dart.2) fi
      let d := R.graph.walkDart (dart.1, dart.2.1) fi
      let lV := powTupleEquiv.symm x (.take i (hi.le.trans (killTime_le _)) dart.2.1)
      let rV := powTupleEquiv.symm y (.take (killTime dart.2.2 - (i + 1))
        ((Nat.sub_le _ _).trans (killTime_le _))
        (KilledDart.labels ((R.graph.killedPow gapAmpT gapAmpQKill).rot dart)))
      evalPreStep q stp.1 (powSlotSlice (appendTwo x y) stp.2.1)
        (powSlotSlice (appendTwo x y) stp.2.2) ↔
      (if (R.graph.rot d).1 = d.1 then R.rel d lV lV else R.rel d lV rV) := by
    let fi : Fin gapAmpT := ⟨i, hi.trans_le (killTime_le _)⟩
    let d := R.graph.walkDart (dart.1, dart.2.1) fi
    have hvi : RotationMap.walkAtWithInput cqPreprocessRot
        (g, (dart.1.1.val, dart.1.2), dart.2.1) i = (d.1.1.val, d.1.2) :=
      RotationMap.walkAtWithInput_eq cqPreprocessRot g R.graph (fun v ↦ (v.1.val, v.2))
        hrot_eq dart.1 dart.2.1 i
    have hvn : (cqPreprocessRot (g, (d.1.1.val, d.1.2), dart.2.1 fi)).1 =
        ((R.graph.rot d).1.1.val, (R.graph.rot d).1.2) :=
      congrArg Prod.fst (hrot_eq d.1 d.2)
    have hstop := congrArg (fun out ↦ out.2.1)
      (RotationMap.killedPowRotWithInput_eq cqPreprocessRot g R.graph (fun v ↦ (v.1.val, v.2))
        hrot_eq gapAmpT gapAmpQKill dart.1 dart.2.1 dart.2.2)
    have hloop_iff : (((R.graph.rot d).1.1.val == d.1.1.val) &&
        ((R.graph.rot d).1.2 == d.1.2)) = true ↔ (R.graph.rot d).1 = d.1 := by
      simp [Prod.ext_iff, Fin.ext_iff]
    have hpre_iff (u v : Fin 4 → RealBox) :
        evalPreStep q (match d.2 with
          | .inl (.inl (.inl _)) => .orig d.1.2 (g.edgeAt defaultCqEdgeDesc d.1.1.val).constraint
          | .inl (.inl (.inr _)) => .cloudEq
          | .inl (.inr _) => .triv
          | .inr _ => .triv) u v ↔ R.rel d u v := by
      rw [← hrel_eq d.1 d.2 u v]
      rcases hd2 : d.2 with ((_ | _) | _) | _
      · cases hd1 : d.1.2 <;>
          simp [Encoded.Graph.preprocessRelation, evalPreStep]
      · simp only [Encoded.Graph.preprocessRelation, evalPreStep, decide_eq_true_eq, funext_iff,
          Subtype.ext_iff]
      · simp [Encoded.Graph.preprocessRelation, evalPreStep]
      · simp [Encoded.Graph.preprocessRelation, evalPreStep]
    dsimp only [mkLoopSafeStep]
    rw [dite_eq_left hi]
    dsimp only
    change evalPreStep q _ (powSlotSlice _ _) (powSlotSlice _ _) ↔ _
    rw [hvi, hvn]
    by_cases hl : (R.graph.rot d).1 = d.1
    · have hlb : (((R.graph.rot d).1.1.val == d.1.1.val) &&
          ((R.graph.rot d).1.2 == d.1.2)) = true := hloop_iff.mpr hl
      rw [hlb, ite_eq_left rfl, ite_eq_left hl, hslice_left]
      exact hpre_iff _ _
    · have hlb : (((R.graph.rot d).1.1.val == d.1.1.val) &&
          ((R.graph.rot d).1.2 == d.1.2)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hl (hloop_iff.mp h)
      rw [hlb, ite_eq_right Bool.false_ne_true, ite_eq_right hl, hslice_left, hslice_right, hstop]
      exact hpre_iff _ _
  rw [evalPowBool_eq_true]
  change (∀ fi : Fin gapAmpT, _) ↔ ∀ (i : ℕ) (hi : i < killTime dart.2.2), _
  refine ⟨fun h i hi ↦ (hstep_iff i hi).mp (h ⟨i, hi.trans_le (killTime_le _)⟩),
    fun h fi ↦ ?_⟩
  by_cases hi : fi.1 < killTime dart.2.2
  · exact (hstep_iff fi.1 hi).mpr (h fi.1 hi)
  · change evalPreStep q (mkLoopSafeStep g ((dart.1.1.val, dart.1.2), dart.2) fi).1 _ _
    rw [mkLoopSafeStep, dite_eq_right hi]; trivial

private lemma toGraph_loopSafePowerGraph (q : ℝ) (g : Encoded.Graph CqEdgeDesc) :
    let R := g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander
    ∃ e : Fin (loopSafePowerGraph g).edges.length ≃ (Fin g.edges.length × Bool) × GapPowerLabel,
      (loopSafePowerGraph g).toGraph (evalPowBool q) =
        (((liftGraphAlongRetract (loopSafePower R gapAmpT gapAmpQKill).toConstraintGraph
            powTupleEquiv.symm).map
          (fun v ↦ Encoded.Graph.halfEdgeNumber (v.1.val, v.2))).comap e) := by
  classical
  let enum := (g.halfEdgesEnumeration.prod
    (List.Enumeration.ofNodup allPowerWalks nodup_allPowerWalks mem_allPowerWalks)).map
    (mkLoopSafeEdge g)
  exact ⟨enum.equiv, Encoded.Graph.toGraph_eq_comap (loopSafePowerGraph g) (evalPowBool q) enum _ _
    (fun _ ↦ rfl) (dst_mkLoopSafeEdge q g) (rel_mkLoopSafeEdge q g)⟩

private lemma step1Base_gap (n : ℕ) :
    (RotationMap.arithmeticExpander n :
      RotationMap (Fin n) Step1ExpanderLabel).spectralExpansion ≤
      1 - 9 / (400 * (257 : ℝ) ^ 16) :=
  RotationMap.spectralExpansion_arithmeticExpander_le n

private lemma step1Base_card : Fintype.card Step1ExpanderLabel = 2 * 257 ^ 12 :=
  RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm

private lemma unsatVal_loopSafePowerGraph_eq_zero (q : ℝ) (g : Encoded.Graph CqEdgeDesc)
    (h0 : (g.toGraph (evalCqBool q)).unsatVal = 0) :
    ((loopSafePowerGraph g).toGraph (evalPowBool q)).unsatVal = 0 := by
  classical
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  have : Nonempty (Fin gapAmpN → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  have : Nonempty (WalkLabels Step1DegreeLabel gapAmpT → (Fin 4 → RealBox)) :=
    ⟨fun _ _ ↦ oneRealBox⟩
  have : Nonempty Step1ExpanderLabel := ⟨Sum.inl (⟨0, by positivity⟩, ((0, 0), (0, 0)))⟩
  set R := g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander
  have hsatG : (g.toGraph (evalCqBool q)).Satisfiable :=
    (ConstraintGraph.unsatVal_eq_zero_iff _).mp h0
  have hsatR : R.toConstraintGraph.Satisfiable :=
    ((g.toGraph (evalCqBool q)).satisfiable_preprocessWith_iff
      (g.preprocessExpanders (evalCqBool q) defaultCqEdgeDesc
        RotationMap.arithmeticExpander _ step1Base_gap) (by norm_num)).mpr hsatG
  have hsatP : (loopSafePower R gapAmpT gapAmpQKill).toConstraintGraph.Satisfiable :=
    satisfiable_loopSafePower R gapAmpT gapAmpQKill hsatR
  obtain ⟨eP, heP⟩ := toGraph_loopSafePowerGraph q g
  rw [heP, ConstraintGraph.unsatVal_comap_map_of_injective _
      (Encoded.Graph.halfEdgeNumber_fin_injective _),
    unsatVal_liftGraphAlongRetract _ powTupleEquiv.symm powTupleEquiv
      powTupleEquiv.symm_apply_apply]
  exact (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsatP

private lemma le_unsatVal_loopSafePowerGraph (q : ℝ) (g : Encoded.Graph CqEdgeDesc) :
    step2Eta step1Degree step1SpectralBound * (gapAmpT : ℝ) *
        min (step1Eta * (g.toGraph (evalCqBool q)).unsatVal) (1 / (gapAmpT : ℝ)) ≤
      ((loopSafePowerGraph g).toGraph (evalPowBool q)).unsatVal := by
  classical
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  have : Nonempty (WalkLabels Step1DegreeLabel gapAmpT → (Fin 4 → RealBox)) :=
    ⟨fun _ _ ↦ oneRealBox⟩
  set R := g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander
  have hspec : R.graph.spectralExpansion ≤ step1SpectralBound := by
    have hs := g.spectralExpansion_regularPreprocess_le (evalCqBool q) defaultCqEdgeDesc
      RotationMap.arithmeticExpander _ step1Base_gap
    rwa [step1Base_card] at hs
  have hpre : step1Eta * (g.toGraph (evalCqBool q)).unsatVal ≤ R.toConstraintGraph.unsatVal := by
    have hp := (g.toGraph (evalCqBool q)).le_unsatVal_preprocessWith
      (g.preprocessExpanders (evalCqBool q) defaultCqEdgeDesc
        RotationMap.arithmeticExpander _ step1Base_gap)
    rwa [step1Base_card] at hp
  have hpow := step2Eta_le_unsatVal_loopSafePower card_step1DegreeLabel
    step1SpectralBound_lt_one eight_le_gapAmpT (q := gapAmpQKill) rfl R hspec
  obtain ⟨eP, heP⟩ := toGraph_loopSafePowerGraph q g
  rw [heP, ConstraintGraph.unsatVal_comap_map_of_injective _
      (Encoded.Graph.halfEdgeNumber_fin_injective _),
    unsatVal_liftGraphAlongRetract _ powTupleEquiv.symm powTupleEquiv
      powTupleEquiv.symm_apply_apply]
  refine le_trans ?_ hpow
  have hcoef : 0 ≤ step2Eta step1Degree step1SpectralBound * (gapAmpT : ℝ) :=
    mul_nonneg (step2Eta_pos step1Degree step1SpectralBound_lt_one).le (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ hpre) hcoef

private abbrev RealBoxAlgN (d : ℕ) : Set (Fin gapAmpN → RealBox) :=
  {x : Fin gapAmpN → RealBox | ∀ i : Fin gapAmpN, x i ∈ RealBoxAlg d}

private lemma RealBoxAlgN_nonempty (d : ℕ) : (RealBoxAlgN d).Nonempty :=
  ⟨fun _ ↦ oneRealBox, fun _ ↦ oneRealBox_mem_RealBoxAlg d⟩

private lemma le_unsatValDeg_loopSafePowerGraph (d : ℕ) (q : ℝ) (g : Encoded.Graph CqEdgeDesc) :
    step2Eta step1Degree step1SpectralBound * (gapAmpT : ℝ) *
        min (step1Eta * unsatValRestricted (g.toGraph (evalCqBool q)) (RealBoxAlg4 d))
          (1 / (gapAmpT : ℝ)) ≤
      unsatValRestricted ((loopSafePowerGraph g).toGraph (evalPowBool q)) (RealBoxAlgN d) := by
  classical
  let Sub4 := {v : Fin 4 → RealBox // v ∈ RealBoxAlg4 d}
  have : Nonempty Sub4 := (RealBoxAlg4_nonempty d).to_subtype
  let evalSub : CqEdgeDesc → Sub4 → Sub4 → Bool := fun c x y ↦ evalCqBool q c x.1 y.1
  let R := g.regularPreprocess (evalCqBool q) defaultCqEdgeDesc RotationMap.arithmeticExpander
  let Rd := g.regularPreprocess evalSub defaultCqEdgeDesc RotationMap.arithmeticExpander
  have hspec : Rd.graph.spectralExpansion ≤ step1SpectralBound := by
    have hs := g.spectralExpansion_regularPreprocess_le evalSub defaultCqEdgeDesc
      RotationMap.arithmeticExpander _ step1Base_gap
    rwa [step1Base_card] at hs
  have hGd : unsatValRestricted (g.toGraph (evalCqBool q)) (RealBoxAlg4 d) =
      (g.toGraph evalSub).unsatVal :=
    unsatValRestricted_eq_unsatVal _ (RealBoxAlg4_nonempty d)
  have hpre : step1Eta * unsatValRestricted (g.toGraph (evalCqBool q)) (RealBoxAlg4 d) ≤
      Rd.toConstraintGraph.unsatVal := by
    rw [hGd]
    have hp := (g.toGraph evalSub).le_unsatVal_preprocessWith
      (g.preprocessExpanders evalSub defaultCqEdgeDesc
        RotationMap.arithmeticExpander _ step1Base_gap)
    rwa [step1Base_card] at hp
  have hpow := step2Eta_le_unsatVal_loopSafePower card_step1DegreeLabel
    step1SpectralBound_lt_one eight_le_gapAmpT (q := gapAmpQKill) rfl Rd hspec
  let SW : Set (WalkLabels Step1DegreeLabel gapAmpT → (Fin 4 → RealBox)) :=
    {a | ∀ w, a w ∈ RealBoxAlg4 d}
  have hSW : SW.Nonempty := ⟨fun _ _ ↦ oneRealBox, fun _ _ ↦ oneRealBox_mem_RealBoxAlg d⟩
  have hiff (a : WalkLabels Step1DegreeLabel gapAmpT → (Fin 4 → RealBox)) :
      a ∈ SW ↔ powTupleEquiv a ∈ RealBoxAlgN d := by
    refine ⟨fun ha idx ↦ ha _ _, fun hx w j ↦ ?_⟩
    have hlt : 4 * (powSlotEquiv w).1 + j.1 < gapAmpN := by
      have := (powSlotEquiv w).2; have := j.2; unfold gapAmpN; omega
    have h1 := hx ⟨4 * (powSlotEquiv w).1 + j.1, hlt⟩
    have heq : powTupleEquiv a ⟨4 * (powSlotEquiv w).1 + j.1, hlt⟩ = a w j := by
      change powTupleEquiv.symm (powTupleEquiv a) w j = a w j
      rw [powTupleEquiv.symm_apply_apply]
    rwa [heq] at h1
  have hPd : unsatValRestricted (loopSafePower R gapAmpT gapAmpQKill).toConstraintGraph SW =
      (loopSafePower Rd gapAmpT gapAmpQKill).toConstraintGraph.unsatVal := by
    rw [unsatValRestricted_eq_unsatVal _ hSW]
    let eSub : {a // a ∈ SW} ≃ (WalkLabels Step1DegreeLabel gapAmpT → Sub4) :=
      { toFun := fun a w ↦ ⟨a.1 w, a.2 w⟩
        invFun := fun b ↦ ⟨fun w ↦ (b w).1, fun w ↦ (b w).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrel_Rd (p : (Fin g.edges.length × Bool) × Step1DegreeLabel) (u v : Sub4) :
        R.rel p u.1 v.1 ↔ Rd.rel p u v := by
      rw [← g.preprocessRelation_eq_true (evalCqBool q) defaultCqEdgeDesc
            RotationMap.arithmeticExpander p.1 p.2 u.1 v.1,
          ← g.preprocessRelation_eq_true evalSub defaultCqEdgeDesc
            RotationMap.arithmeticExpander p.1 p.2 u v]
      rcases p.2 with ((_ | _) | _) | _
      · rcases p.1 with ⟨_, _ | _⟩ <;> rfl
      · simp only [Encoded.Graph.preprocessRelation, decide_eq_true_eq]
        exact Subtype.ext_iff.symm
      · rfl
      · rfl
    have hG_eq : restrictAlphabet (loopSafePower R gapAmpT gapAmpQKill).toConstraintGraph SW =
        liftGraphAlongRetract (loopSafePower Rd gapAmpT gapAmpQKill).toConstraintGraph eSub := by
      refine ConstraintGraph.ext rfl rfl (funext fun p ↦ funext fun a ↦ funext fun b ↦ propext ?_)
      change (∀ i hi, _) ↔ (∀ i hi, _)
      refine forall₂_congr fun i hi ↦ ?_
      let fi : Fin gapAmpT := ⟨i, hi.trans_le (killTime_le _)⟩
      let d := R.graph.walkDart (p.1, p.2.1) fi
      let sL : WalkLabels Step1DegreeLabel gapAmpT :=
        .take i (hi.le.trans (killTime_le _)) p.2.1
      let sR : WalkLabels Step1DegreeLabel gapAmpT :=
        .take (killTime p.2.2 - (i + 1)) ((Nat.sub_le _ _).trans (killTime_le _))
          (KilledDart.labels ((R.graph.killedPow gapAmpT gapAmpQKill).rot p))
      by_cases hl : (R.graph.rot d).1 = d.1
      · change (if (R.graph.rot d).1 = d.1 then R.rel d (a.1 sL) (a.1 sL)
            else R.rel d (a.1 sL) (b.1 sR)) ↔
          (if (R.graph.rot d).1 = d.1 then Rd.rel d (eSub a sL) (eSub a sL)
            else Rd.rel d (eSub a sL) (eSub b sR))
        rw [ite_eq_left hl, ite_eq_left hl]
        exact hrel_Rd d (eSub a sL) (eSub a sL)
      · change (if (R.graph.rot d).1 = d.1 then R.rel d (a.1 sL) (a.1 sL)
            else R.rel d (a.1 sL) (b.1 sR)) ↔
          (if (R.graph.rot d).1 = d.1 then Rd.rel d (eSub a sL) (eSub a sL)
            else Rd.rel d (eSub a sL) (eSub b sR))
        rw [ite_eq_right hl, ite_eq_right hl]
        exact hrel_Rd d (eSub a sL) (eSub b sR)
    rw [hG_eq]
    have : Nonempty (WalkLabels Step1DegreeLabel gapAmpT → Sub4) :=
      ⟨fun _ ↦ Classical.arbitrary Sub4⟩
    exact unsatVal_liftGraphAlongRetract _ eSub eSub.symm eSub.apply_symm_apply
  obtain ⟨eP, heP⟩ := toGraph_loopSafePowerGraph q g
  rw [heP,
    unsatValRestricted_comap_map_of_injective _
      (Encoded.Graph.halfEdgeNumber_fin_injective _) _ (RealBoxAlgN_nonempty d),
    unsatValRestricted_liftEquiv _ powTupleEquiv hSW (RealBoxAlgN_nonempty d) hiff, hPd]
  refine le_trans ?_ hpow
  have hcoef : 0 ≤ step2Eta step1Degree step1SpectralBound * (gapAmpT : ℝ) :=
    mul_nonneg (step2Eta_pos step1Degree step1SpectralBound_lt_one).le (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ hpre) hcoef

/-! ### Executable Step 3 Alphabet Reduction (`cqComposeGraph`) -/

private noncomputable abbrev GapComposeSlot : Type :=
  Fin (2 ^ gapAmpN) ⊕ Fin (atAux gapAmpN) ⊕ Fin (atRand gapAmpN)

/-- Number of composed vertex slots per block (`2^n + atAux n + atRand n`). -/
noncomputable def gapAmpSlotWidth : ℕ :=
  2 ^ gapAmpN + atAux gapAmpN + atRand gapAmpN

theorem gapAmpSlotWidth_pos : 0 < gapAmpSlotWidth :=
  Nat.add_pos_right _ (atRand_pos gapAmpN)

private noncomputable def gapSlotNum : GapComposeSlot → Fin gapAmpSlotWidth
  | .inl i => ⟨i.1, by have := i.2; unfold gapAmpSlotWidth; omega⟩
  | .inr (.inl a) => ⟨2 ^ gapAmpN + a.1, by have := a.2; unfold gapAmpSlotWidth; omega⟩
  | .inr (.inr r) =>
      ⟨2 ^ gapAmpN + atAux gapAmpN + r.1, by have := r.2; unfold gapAmpSlotWidth; omega⟩

private lemma gapSlotNum_injective : Function.Injective gapSlotNum := by
  rintro (i₁ | a₁ | r₁) (i₂ | a₂ | r₂) h
  · exact congrArg Sum.inl (Fin.ext (by simpa [gapSlotNum] using congrArg Fin.val h))
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv; have := i₁.2; omega
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv; have := i₁.2; omega
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv; have := i₂.2; omega
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv
    exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by omega)))
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv; have := a₁.2; omega
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv; have := i₂.2; omega
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv; have := a₂.2; omega
  · have hv := congrArg Fin.val h; dsimp [gapSlotNum] at hv
    exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (by omega)))

private noncomputable def gapComposeVMap {m : ℕ} (vOff : ℕ) :
    ComposedVertex ℕ (Fin m) (2 ^ gapAmpN) (atAux gapAmpN) (atRand gapAmpN) → ℕ
  | .inl (u, i) => u * gapAmpSlotWidth + (gapSlotNum (.inl i)).1
  | .inr (.inl (e, a)) => (vOff + e.1) * gapAmpSlotWidth + (gapSlotNum (.inr (.inl a))).1
  | .inr (.inr (e, r)) => (vOff + e.1) * gapAmpSlotWidth + (gapSlotNum (.inr (.inr r))).1

private lemma gapComposeVMap_injective (vOff m : ℕ) :
    Function.Injective (gapComposeVMap (m := m) vOff) := by
  have hw := gapAmpSlotWidth_pos
  have hsplit (k : ℕ) (s : GapComposeSlot) :
      (k * gapAmpSlotWidth + (gapSlotNum s).1) % gapAmpSlotWidth = (gapSlotNum s).1 ∧
      (k * gapAmpSlotWidth + (gapSlotNum s).1) / gapAmpSlotWidth = k := by
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (gapSlotNum s).2]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (gapSlotNum s).2,
        Nat.zero_add]
  intro v₁ v₂ h
  have howner : ∀ (k₁ k₂ : ℕ) (s₁ s₂ : GapComposeSlot),
      k₁ * gapAmpSlotWidth + (gapSlotNum s₁).1 = k₂ * gapAmpSlotWidth + (gapSlotNum s₂).1 →
      s₁ = s₂ ∧ k₁ = k₂ := fun k₁ k₂ s₁ s₂ heq ↦ by
    have hm : (gapSlotNum s₁).1 = (gapSlotNum s₂).1 := by
      rw [← (hsplit k₁ s₁).1, heq, (hsplit k₂ s₂).1]
    have hd : k₁ = k₂ := by
      rw [← (hsplit k₁ s₁).2, heq, (hsplit k₂ s₂).2]
    exact ⟨gapSlotNum_injective (Fin.ext hm), hd⟩
  rcases v₁ with ⟨u₁, i₁⟩ | ⟨e₁, a₁⟩ | ⟨e₁, r₁⟩ <;>
    rcases v₂ with ⟨u₂, i₂⟩ | ⟨e₂, a₂⟩ | ⟨e₂, r₂⟩
  all_goals
    rcases howner _ _ _ _ h with ⟨hs, hk⟩
    cases hs
  · exact congrArg Sum.inl (Prod.ext hk rfl)
  · exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Fin.ext (Nat.add_left_cancel hk)) rfl))
  · exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Fin.ext (Nat.add_left_cancel hk)) rfl))

private noncomputable def allGapCoins : List (Fin (atRand gapAmpN)) :=
  List.finRange (atRand gapAmpN)

private def allGapQueries : List (Option (Fin 4)) :=
  none :: (List.finRange 4).map some

private lemma nodup_allGapQueries : allGapQueries.Nodup := by
  simp only [allGapQueries, List.nodup_cons, List.mem_map, reduceCtorEq, and_false,
    exists_false, not_false_eq_true, true_and]
  exact (List.nodup_finRange 4).map fun _ _ h ↦ Option.some.inj h

private lemma mem_allGapQueries (o : Option (Fin 4)) : o ∈ allGapQueries := by
  cases o with
  | none => exact List.mem_cons_self
  | some j => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

@[simp]
private lemma length_allGapQueries : allGapQueries.length = 5 := by simp [allGapQueries]

private noncomputable def mkCqComposeEdge {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (vOff eIdx : ℕ) (edge : Encoded.Edge PowEdgeDesc)
    (r : Fin (atRand gapAmpN)) (o : Option (Fin 4)) : Encoded.Edge CqEdgeDesc :=
  let t := cqEdgeTests hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q) edge.constraint r
  let src := (vOff + eIdx) * gapAmpSlotWidth + (gapSlotNum (.inr (.inr r))).1
  match o with
  | none => ⟨src, src, (t.op, fun j ↦ ⟨j.1, by omega⟩)⟩
  | some j =>
      let qIdx := t.idx j
      let dst :=
        if h1 : qIdx.1 < 2 ^ gapAmpN then
          edge.src * gapAmpSlotWidth + (gapSlotNum (.inl ⟨qIdx.1, h1⟩)).1
        else if h2 : qIdx.1 < 2 * 2 ^ gapAmpN then
          edge.dst * gapAmpSlotWidth + (gapSlotNum (.inl ⟨qIdx.1 - 2 ^ gapAmpN, by omega⟩)).1
        else
          (vOff + eIdx) * gapAmpSlotWidth +
            (gapSlotNum (.inr (.inl ⟨qIdx.1 - 2 * 2 ^ gapAmpN,
              by have hq_lt : qIdx.1 < 2 * 2 ^ gapAmpN + atAux gapAmpN := qIdx.2; omega⟩))).1
      ⟨src, dst, (.eqxy, ![⟨j.1, by omega⟩, 4, 0, 0])⟩

/-- Executable Step 3 composition mapping an encoded graph over `[1/2, 2]^gapAmpN` back to an
encoded graph over `[1/2, 2]^4` with constraints in `C(q)_{[1/2, 2]}^8`. -/
noncomputable def cqComposeGraph {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (gp : Encoded.Graph PowEdgeDesc) : Encoded.Graph CqEdgeDesc :=
  let darts := ((List.range gp.edges.length).product allGapCoins).product allGapQueries
  ⟨(gp.vertices + gp.edges.length) * gapAmpSlotWidth,
   darts.map fun p ↦ mkCqComposeEdge hq0 hq gp.vertices p.1.1
     (gp.edgeAt defaultPowEdgeDesc p.1.1) p.1.2 p.2⟩

@[simp]
theorem vertices_cqComposeGraph {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (gp : Encoded.Graph PowEdgeDesc) :
    (cqComposeGraph hq0 hq gp).vertices =
      (gp.vertices + gp.edges.length) * gapAmpSlotWidth := by
  unfold cqComposeGraph; rfl

@[simp]
theorem edges_cqComposeGraph {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (gp : Encoded.Graph PowEdgeDesc) :
    (cqComposeGraph hq0 hq gp).edges.length = gp.edges.length * atRand gapAmpN * 5 := by
  simp only [cqComposeGraph, List.length_map]
  change (((List.range gp.edges.length) ×ˢ allGapCoins) ×ˢ allGapQueries).length = _
  simp [allGapCoins, List.length_product]

theorem isPolyTime_cqComposeGraph {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) :
    ComputableInPolyTime (cqComposeGraph hq0 hq)
      (Encoded.Graph.encoding encPowEdgeDesc) (Encoded.Graph.encoding encCqEdgeDesc) := by
  let encR := encFinite (Fin (atRand gapAmpN))
  let encO := encFinite (Option (Fin 4))
  let encP := encPair (encPair encUnary encR) encO
  let encG := Encoded.Graph.encoding encPowEdgeDesc
  let encIn := encPair encG encP
  have hdarts : ComputableInPolyTime
      (fun gp : Encoded.Graph PowEdgeDesc ↦
        ((List.range gp.edges.length).product allGapCoins).product allGapQueries)
      encG (encList encP) := by
    unfold List.product
    fun_prop
  have heAt : ComputableInPolyTime
      (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
        x.1.edgeAt defaultPowEdgeDesc x.2.1.1)
      encIn (Edge.encoding encPowEdgeDesc) :=
    Encoded.Graph.isPolyTime_edgeAt (fst _ _) (snd _ _).fst'.fst' defaultPowEdgeDesc
  have hfinKey : ComputableInPolyTime
      (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
        ((x.1.edgeAt defaultPowEdgeDesc x.2.1.1).constraint, x.2.1.2, x.2.2))
      encIn (encPair encPowEdgeDesc (encPair encR encO)) :=
    (Edge.isPolyTime_constraint heAt).prod ((snd _ _).fst'.snd'.prod (snd _ _).snd')
  have hedge : ComputableInPolyTime
      (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
        mkCqComposeEdge hq0 hq x.1.vertices x.2.1.1
          (x.1.edgeAt defaultPowEdgeDesc x.2.1.1) x.2.1.2 x.2.2)
      encIn (Edge.encoding encCqEdgeDesc) := by
    refine hfinKey.finite_cases
      (branch := fun k x ↦
        let t := cqEdgeTests hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q) k.1 k.2.1
        let src := (x.1.vertices + x.2.1.1) * gapAmpSlotWidth +
          (gapSlotNum (.inr (.inr k.2.1))).1
        let edge := x.1.edgeAt defaultPowEdgeDesc x.2.1.1
        match k.2.2 with
        | none => Edge.mk src src ((t.op, fun j ↦ ⟨j.1, by omega⟩) : CqEdgeDesc)
        | some j =>
            let qIdx := t.idx j
            let dst :=
              if h1 : qIdx.1 < 2 ^ gapAmpN then
                edge.src * gapAmpSlotWidth + (gapSlotNum (.inl ⟨qIdx.1, h1⟩)).1
              else if h2 : qIdx.1 < 2 * 2 ^ gapAmpN then
                edge.dst * gapAmpSlotWidth +
                  (gapSlotNum (.inl ⟨qIdx.1 - 2 ^ gapAmpN, by omega⟩)).1
              else
                (x.1.vertices + x.2.1.1) * gapAmpSlotWidth +
                  (gapSlotNum (.inr (.inl ⟨qIdx.1 - 2 * 2 ^ gapAmpN,
                    by have hq_lt : qIdx.1 < 2 * 2 ^ gapAmpN + atAux gapAmpN := qIdx.2;
                       omega⟩))).1
            Edge.mk src dst ((.eqxy, ![⟨j.1, by omega⟩, 4, 0, 0]) : CqEdgeDesc)) ?_
    rintro ⟨desc, r, none | j⟩
    · dsimp only
      have hv : ComputableInPolyTime
          (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
            x.1.vertices) encIn encUnary := Encoded.Graph.isPolyTime_vertices (fst _ _)
      have hi : ComputableInPolyTime
          (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
            x.2.1.1) encIn encUnary := (snd _ _).fst'.fst'
      have hsrc : ComputableInPolyTime
          (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
            (x.1.vertices + x.2.1.1) * gapAmpSlotWidth + (gapSlotNum (.inr (.inr r))).1)
          encIn encUnary :=
        unary_add.comp ((unary_mul.comp ((unary_add.comp (hv.prod hi)).prod
          (const gapAmpSlotWidth))).prod (const _))
      exact Edge.isPolyTime_mk hsrc hsrc (const _)
    · dsimp only
      have hv : ComputableInPolyTime
          (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
            x.1.vertices) encIn encUnary := Encoded.Graph.isPolyTime_vertices (fst _ _)
      have hi : ComputableInPolyTime
          (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
            x.2.1.1) encIn encUnary := (snd _ _).fst'.fst'
      have hsrc : ComputableInPolyTime
          (fun x : Encoded.Graph PowEdgeDesc × ((ℕ × Fin (atRand gapAmpN)) × Option (Fin 4)) ↦
            (x.1.vertices + x.2.1.1) * gapAmpSlotWidth + (gapSlotNum (.inr (.inr r))).1)
          encIn encUnary :=
        unary_add.comp ((unary_mul.comp ((unary_add.comp (hv.prod hi)).prod
          (const gapAmpSlotWidth))).prod (const _))
      split_ifs
      · exact Edge.isPolyTime_mk hsrc (unary_add.comp ((unary_mul.comp
          ((Edge.isPolyTime_src heAt).prod (const gapAmpSlotWidth))).prod (const _))) (const _)
      · exact Edge.isPolyTime_mk hsrc (unary_add.comp ((unary_mul.comp
          ((Edge.isPolyTime_dst heAt).prod (const gapAmpSlotWidth))).prod (const _))) (const _)
      · exact Edge.isPolyTime_mk hsrc (unary_add.comp ((unary_mul.comp
          ((unary_add.comp (hv.prod hi)).prod (const gapAmpSlotWidth))).prod (const _))) (const _)
  have hvOut : ComputableInPolyTime
      (fun gp : Encoded.Graph PowEdgeDesc ↦
        (gp.vertices + gp.edges.length) * gapAmpSlotWidth) encG encUnary := by fun_prop
  exact Encoded.Graph.isPolyTime_mk hvOut (mapWithInput hdarts hedge)

theorem wellFormed_cqComposeGraph {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    {gp : Encoded.Graph PowEdgeDesc} (hgp : gp.WellFormed) :
    (cqComposeGraph hq0 hq gp).WellFormed := by
  have hslot_lt (k B : ℕ) (hk : k < B) (s : GapComposeSlot) :
      k * gapAmpSlotWidth + (gapSlotNum s).1 < B * gapAmpSlotWidth := by
    calc k * gapAmpSlotWidth + (gapSlotNum s).1
        < k * gapAmpSlotWidth + gapAmpSlotWidth := Nat.add_lt_add_left (gapSlotNum s).2 _
      _ = (k + 1) * gapAmpSlotWidth := by ring
      _ ≤ B * gapAmpSlotWidth := Nat.mul_le_mul_right _ hk
  intro e he
  obtain ⟨⟨⟨eIdx, r⟩, o⟩, hp, rfl⟩ := List.mem_map.mp he
  have heIdx : eIdx < gp.edges.length :=
    List.mem_range.mp (List.mem_product.mp (List.mem_product.mp hp).1).1
  have hedge_mem : gp.edgeAt defaultPowEdgeDesc eIdx ∈ gp.edges := by
    simp [Encoded.Graph.edgeAt, heIdx]
  rcases hgp _ hedge_mem with ⟨hsrc_lt, hdst_lt⟩
  have hsrc_ok := hslot_lt (gp.vertices + eIdx) (gp.vertices + gp.edges.length) (by omega)
    (.inr (.inr r))
  cases o with
  | none => exact ⟨hsrc_ok, hsrc_ok⟩
  | some j =>
    refine ⟨hsrc_ok, ?_⟩
    dsimp only [mkCqComposeEdge, vertices_cqComposeGraph]
    split_ifs
    · exact hslot_lt _ _ (by omega) _
    · exact hslot_lt _ _ (by omega) _
    · exact hslot_lt _ _ (by omega) _

private lemma toGraph_cqComposeGraph {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (gp : Encoded.Graph PowEdgeDesc) :
    let G₂ := gp.toGraph (evalPowBool q)
    let T := cqAssignmentTester gapAmpN hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q)
    let cEdge : Fin gp.edges.length → PowEdgeDesc := fun e ↦ (gp.edges.get e).constraint
    ∃ e : Fin (cqComposeGraph hq0 hq gp).edges.length ≃ ComposedEdge (Fin gp.edges.length) T.R 4,
      (cqComposeGraph hq0 hq gp).toGraph (evalCqBool q) =
        (((composeGraph G₂ cEdge T).map (gapComposeVMap gp.vertices)).comap e) := by
  classical
  let eCoins := List.Enumeration.ofNodup allGapCoins (List.nodup_finRange _) List.mem_finRange
  let eQueries := List.Enumeration.ofNodup allGapQueries nodup_allGapQueries mem_allGapQueries
  let rawEnum := (((List.Enumeration.range gp.edges.length).prod eCoins).prod eQueries).map
    (fun p ↦ mkCqComposeEdge hq0 hq gp.vertices p.1.1
      (gp.edgeAt defaultPowEdgeDesc p.1.1) p.1.2 p.2)
  let assocEq : (Fin gp.edges.length × Fin (atRand gapAmpN)) × Option (Fin 4) ≃
      ComposedEdge (Fin gp.edges.length) (atRand gapAmpN) 4 := Equiv.prodAssoc _ _ _
  refine ⟨(rawEnum.reindex assocEq).equiv,
    Encoded.Graph.toGraph_eq_comap (cqComposeGraph hq0 hq gp) (evalCqBool q) _ _ _
      (fun ⟨_, _, o⟩ ↦ by cases o <;> rfl) (fun er ↦ ?_) (fun er x y ↦ ?_)⟩
  · rcases er with ⟨e, r, none | j⟩
    · rfl
    · have hget : gp.edgeAt defaultPowEdgeDesc e.1 = gp.edges.get e := by
        simp [Encoded.Graph.edgeAt, e.2]
      change (mkCqComposeEdge hq0 hq gp.vertices e.1 (gp.edgeAt defaultPowEdgeDesc e.1) r
        (some j)).dst = gapComposeVMap gp.vertices
          (composedTarget (k := 2 ^ gapAmpN) (m := atAux gapAmpN) (R := atRand gapAmpN)
            (gp.edges.get e).src (gp.edges.get e).dst e
            ((cqEdgeTests hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q)
              (gp.edges.get e).constraint r).idx j))
      rw [hget]
      simp only [mkCqComposeEdge, composedTarget_eq_dite]
      split_ifs <;> rfl
  · rcases er with ⟨e, r, none | j⟩
    · have hget : gp.edgeAt defaultPowEdgeDesc e.1 = gp.edges.get e := by
        simp [Encoded.Graph.edgeAt, e.2]
      change evalCqBool q (mkCqComposeEdge hq0 hq gp.vertices e.1
        (gp.edgeAt defaultPowEdgeDesc e.1) r none).constraint x y = true ↔
        x ∈ {v : Fin 4 → RealBox |
          (cqEdgeTests hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q)
            (gp.edges.get e).constraint r).op.eval4 q v}
      rw [hget, evalCqBool_eq_true]
      simp only [mkCqComposeEdge, evalCqDesc, appendTwo_left, Set.mem_ofPred_eq]
    · change evalCqBool q (mkCqComposeEdge hq0 hq gp.vertices e.1
        (gp.edgeAt defaultPowEdgeDesc e.1) r (some j)).constraint x y = true ↔ x j = y 0
      rw [evalCqBool_eq_true]
      have h4 : appendTwo x y 4 = y 0 := appendTwo_right x y 0
      simp only [mkCqComposeEdge, evalCqDesc, CqOp.eval4_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, appendTwo_left, h4, Subtype.ext_iff]

/-! ### Lemma 9 (`lem:gapamplification`): Single-Round Gap Amplification -/

/-- Executable single-round gap-amplification transformation on encoded `C(q)_{[1/2, 2]}^8`
constraint graphs (`main.tex`, **Lemma 9 / `lem:gapamplification`**, L430–454). -/
noncomputable def gapAmpStep {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) : Encoded.Graph CqEdgeDesc :=
  cqComposeGraph hq0 hq (loopSafePowerGraph g)

/-- Exact constant vertex blow-up factor per amplification round. -/
noncomputable def gapAmpVertFactor : ℕ :=
  2 * (1 + Fintype.card GapPowerLabel) * gapAmpSlotWidth

/-- Exact constant edge blow-up factor per amplification round (`O(1)`). -/
noncomputable def gapAmpEdgeFactor : ℕ :=
  2 * Fintype.card GapPowerLabel * atRand gapAmpN * 5

theorem gapAmpEdgeFactor_pos : 0 < gapAmpEdgeFactor := by
  have : Nonempty Step1DegreeLabel := ⟨.inr ()⟩
  have : Nonempty GapPowerLabel := ⟨(fun _ ↦ .inr (), fun _ ↦ 0)⟩
  have h1 : 0 < Fintype.card GapPowerLabel := Fintype.card_pos
  have h2 := atRand_pos gapAmpN
  unfold gapAmpEdgeFactor; positivity

theorem vertices_gapAmpStep {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) :
    (gapAmpStep hq0 hq g).vertices = gapAmpVertFactor * g.edges.length := by
  simp only [gapAmpStep, vertices_cqComposeGraph, vertices_loopSafePowerGraph,
    edges_loopSafePowerGraph, gapAmpVertFactor]
  ring

theorem edges_gapAmpStep {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) :
    (gapAmpStep hq0 hq g).edges.length = gapAmpEdgeFactor * g.edges.length := by
  simp only [gapAmpStep, edges_cqComposeGraph, edges_loopSafePowerGraph, gapAmpEdgeFactor]
  ring

theorem wellFormed_gapAmpStep {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) : (gapAmpStep hq0 hq g).WellFormed :=
  wellFormed_cqComposeGraph hq0 hq (wellFormed_loopSafePowerGraph g)

theorem isPolyTime_gapAmpStep {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0) :
    ComputableInPolyTime (gapAmpStep hq0 hq)
      (Encoded.Graph.encoding encCqEdgeDesc) (Encoded.Graph.encoding encCqEdgeDesc) :=
  (isPolyTime_cqComposeGraph hq0 hq).comp isPolyTime_loopSafePowerGraph

private lemma min_alpha_two_mul_le_chain {u : ℝ} (hu : 0 ≤ u) :
    min gapAmpAlpha (2 * u) ≤
      step3Eta * (step2Eta step1Degree step1SpectralBound * (gapAmpT : ℝ) *
        min (step1Eta * u) (1 / (gapAmpT : ℝ))) := by
  have hη2 : 0 < step2Eta step1Degree step1SpectralBound :=
    step2Eta_pos step1Degree step1SpectralBound_lt_one
  have hη3 : 0 < step3Eta := step3Eta_pos
  have hT : (0 : ℝ) < gapAmpT := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8) eight_le_gapAmpT
  have hrhs : step3Eta * (step2Eta step1Degree step1SpectralBound * (gapAmpT : ℝ) *
      min (step1Eta * u) (1 / (gapAmpT : ℝ))) =
      min (step1Eta * step2Eta step1Degree step1SpectralBound * step3Eta * (gapAmpT : ℝ) * u)
        (step2Eta step1Degree step1SpectralBound * step3Eta) := by
    rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    · ring
    · field_simp [hT.ne']
  rw [hrhs, min_comm gapAmpAlpha]
  exact min_le_min (mul_le_mul_of_nonneg_right two_le_gapAmpT_gain hu) gapAmpAlpha_le_prod

theorem unsatVal_gapAmpStep_eq_zero {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) (h0 : (g.toGraph (evalCqBool q)).unsatVal = 0) :
    ((gapAmpStep hq0 hq g).toGraph (evalCqBool q)).unsatVal = 0 := by
  classical
  have hP0 := unsatVal_loopSafePowerGraph_eq_zero q g h0
  set gp := loopSafePowerGraph g
  have hc : ∀ e : Fin gp.edges.length, ∀ x y,
      (gp.toGraph (evalPowBool q)).rel e x y ↔ evalPowDesc q (gp.edges.get e).constraint x y :=
    fun e x y ↦ evalPowBool_eq_true q _ x y
  have hcomp := assignment_tester_composition (gp.toGraph (evalPowBool q))
    (fun e ↦ (gp.edges.get e).constraint) hc
    (cqAssignmentTester gapAmpN hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q))
  change ((cqComposeGraph hq0 hq gp).toGraph (evalCqBool q)).unsatVal = 0
  obtain ⟨eC, heC⟩ := toGraph_cqComposeGraph hq0 hq gp
  rw [heC]
  exact (ConstraintGraph.unsatVal_comap_map_of_injective (e := eC) _
    (gapComposeVMap_injective gp.vertices gp.edges.length)).trans (hcomp.2.1 hP0)

theorem min_le_unsatVal_gapAmpStep {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (g : Encoded.Graph CqEdgeDesc) :
    min gapAmpAlpha (2 * (g.toGraph (evalCqBool q)).unsatVal) ≤
      ((gapAmpStep hq0 hq g).toGraph (evalCqBool q)).unsatVal := by
  classical
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  set gp := loopSafePowerGraph g
  have hc : ∀ e : Fin gp.edges.length, ∀ x y,
      (gp.toGraph (evalPowBool q)).rel e x y ↔ evalPowDesc q (gp.edges.get e).constraint x y :=
    fun e x y ↦ evalPowBool_eq_true q _ x y
  have hcomp := assignment_tester_composition (gp.toGraph (evalPowBool q))
    (fun e ↦ (gp.edges.get e).constraint) hc
    (cqAssignmentTester gapAmpN hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q))
  have hη3 : ((1 / 1000 : ℝ) / ((4 : ℝ) + 1)) = step3Eta := by rw [step3Eta_eq]; norm_num
  have h3 : step3Eta * (gp.toGraph (evalPowBool q)).unsatVal ≤
      ((gapAmpStep hq0 hq g).toGraph (evalCqBool q)).unsatVal := by
    change _ ≤ ((cqComposeGraph hq0 hq gp).toGraph (evalCqBool q)).unsatVal
    obtain ⟨eC, heC⟩ := toGraph_cqComposeGraph hq0 hq gp
    rw [heC]
    exact (hη3 ▸ hcomp.2.2.1).trans_eq
      (ConstraintGraph.unsatVal_comap_map_of_injective (e := eC) _
        (gapComposeVMap_injective gp.vertices gp.edges.length)).symm
  exact (min_alpha_two_mul_le_chain (g.toGraph (evalCqBool q)).unsatVal_nonneg).trans
    ((mul_le_mul_of_nonneg_left (le_unsatVal_loopSafePowerGraph q g) step3Eta_pos.le).trans h3)

theorem min_le_unsatValDeg_gapAmpStep (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ gapAmpQ0)
    (hq_alg : q ∈ algebraicSubfield d) (g : Encoded.Graph CqEdgeDesc) :
    min gapAmpAlpha (2 * unsatValRestricted (g.toGraph (evalCqBool q)) (RealBoxAlg4 d)) ≤
      unsatValRestricted ((gapAmpStep hq0 hq g).toGraph (evalCqBool q)) (RealBoxAlg4 d) := by
  set gp := loopSafePowerGraph g
  have hc : ∀ e : Fin gp.edges.length, ∀ x y,
      (gp.toGraph (evalPowBool q)).rel e x y ↔ evalPowDesc q (gp.edges.get e).constraint x y :=
    fun e x y ↦ evalPowBool_eq_true q _ x y
  have hcomp := assignment_tester_composition_restricted (gp.toGraph (evalPowBool q))
    (fun e ↦ (gp.edges.get e).constraint) hc
    (cqAssignmentTester gapAmpN hq0 hq (evalPowDesc q) (evalPowDesc_mem_conjClosure q))
    (RealBoxAlgN_nonempty d) (RealBoxAlg_nonempty d)
    (cqAssignmentTester_subsetDecoding gapAmpN d hq0 hq hq_alg
      (evalPowDesc q) (evalPowDesc_mem_conjClosure q))
  have hη3 : ((1 / 1000 : ℝ) / ((4 : ℝ) + 1)) = step3Eta := by rw [step3Eta_eq]; norm_num
  have h3 : step3Eta * unsatValRestricted (gp.toGraph (evalPowBool q)) (RealBoxAlgN d) ≤
      unsatValRestricted ((gapAmpStep hq0 hq g).toGraph (evalCqBool q)) (RealBoxAlg4 d) := by
    change _ ≤
      unsatValRestricted ((cqComposeGraph hq0 hq gp).toGraph (evalCqBool q)) (RealBoxAlg4 d)
    obtain ⟨eC, heC⟩ := toGraph_cqComposeGraph hq0 hq gp
    rw [heC]
    exact (hη3 ▸ hcomp).trans_eq
      (unsatValRestricted_comap_map_of_injective _
        (gapComposeVMap_injective gp.vertices gp.edges.length) eC (RealBoxAlg4_nonempty d)).symm
  exact (min_alpha_two_mul_le_chain
      (unsatValRestricted_nonneg _ (RealBoxAlg4_nonempty d))).trans
    ((mul_le_mul_of_nonneg_left (le_unsatValDeg_loopSafePowerGraph d q g) step3Eta_pos.le).trans h3)

/-- **Lemma 9 (`lem:gapamplification`, `main.tex` L430–454)**: there exist `α > 0`, `q₀ > 0`, and
an edge-growth constant `C_E` such that for all `0 < q ≤ q₀`, there is a polynomial-time
transformation mapping any encoded constraint graph `G` with alphabet `[1/2, 2]^4` and constraint
set `C(q)_{[1/2, 2]}^8` to a well-formed constraint graph `G'` with the same alphabet and constraint
set satisfying `|E(G')| ≤ C_E · |E(G)|`, `UNSAT(G) = 0 → UNSAT(G') = 0`, and
`min α (2 · UNSAT(G)) ≤ UNSAT(G')`. -/
theorem gap_amplification :
    ∃ (α q₀ : ℝ) (C_E : ℕ), 0 < α ∧ 0 < q₀ ∧
      ∀ {q : ℝ}, 0 < q → q ≤ q₀ →
        ∃ step : Encoded.Graph CqEdgeDesc → Encoded.Graph CqEdgeDesc,
          ComputableInPolyTime step
            (Encoded.Graph.encoding encCqEdgeDesc) (Encoded.Graph.encoding encCqEdgeDesc) ∧
          ∀ g : Encoded.Graph CqEdgeDesc,
            (step g).WellFormed ∧
            TupleGraphHasConstraintsIn ((step g).toGraph (evalCqBool q))
              (liftConstraintSet (constraintSetCq q) 8) ∧
            (step g).edges.length ≤ C_E * g.edges.length ∧
            ((g.toGraph (evalCqBool q)).unsatVal = 0 →
              ((step g).toGraph (evalCqBool q)).unsatVal = 0) ∧
            min α (2 * (g.toGraph (evalCqBool q)).unsatVal) ≤
              ((step g).toGraph (evalCqBool q)).unsatVal :=
  ⟨gapAmpAlpha, gapAmpQ0, gapAmpEdgeFactor, gapAmpAlpha_pos, gapAmpQ0_pos,
    fun {q} hq0 hq ↦ ⟨gapAmpStep hq0 hq, isPolyTime_gapAmpStep hq0 hq, fun g ↦
      ⟨wellFormed_gapAmpStep hq0 hq g, toGraph_cq_constraints q _,
       (edges_gapAmpStep hq0 hq g).le, unsatVal_gapAmpStep_eq_zero hq0 hq g,
       min_le_unsatVal_gapAmpStep hq0 hq g⟩⟩⟩

/-- Abstract `ConstraintGraph` statement of **Lemma 9 (`lem:gapamplification`)**: works directly on
any finite-vertex, finite-edge `ConstraintGraph V E (Fin 4 → RealBox)` with constraints in
`C(q)_{[1/2, 2]}^8`. -/
theorem gap_amplification_abstract :
    ∃ (α q₀ : ℝ) (C_E : ℕ), 0 < α ∧ 0 < q₀ ∧
      ∀ {q : ℝ}, 0 < q → q ≤ q₀ →
        ∀ {V E : Type*} [Fintype V] [Fintype E] (G : ConstraintGraph V E (Fin 4 → RealBox)),
          TupleGraphHasConstraintsIn G (liftConstraintSet (constraintSetCq q) 8) →
          ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E')
            (G' : ConstraintGraph V' E' (Fin 4 → RealBox)),
            TupleGraphHasConstraintsIn G' (liftConstraintSet (constraintSetCq q) 8) ∧
            Fintype.card E' ≤ C_E * Fintype.card E ∧
            (G.unsatVal = 0 → G'.unsatVal = 0) ∧
            min α (2 * G.unsatVal) ≤ G'.unsatVal := by
  refine ⟨gapAmpAlpha, gapAmpQ0, gapAmpEdgeFactor, gapAmpAlpha_pos, gapAmpQ0_pos,
    fun {q} hq0 hq {V E} _ _ G hG ↦ ?_⟩
  classical
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  have hdesc : ∀ e : E, ∃ c : CqEdgeDesc, ∀ x y : Fin 4 → RealBox,
      G.rel e x y ↔ evalCqDesc q c x y := fun e ↦ by
    obtain ⟨r, ⟨op, hop⟩, idx, hr⟩ := hG e
    refine ⟨(op, idx), fun x y ↦ ?_⟩
    have hz := hr (appendTwo x y)
    simp only [appendTwo_left, appendTwo_right] at hz
    refine hz.trans ((hop _).trans ?_)
    cases op <;> simp [CqAtom.satisfiedBy_iff, evalCqDesc, CqOp.eval4_iff]
  let mkE (i : Fin (Fintype.card E)) : Encoded.Edge CqEdgeDesc :=
    let e := eE.symm i
    ⟨(eV (G.src e)).1, (eV (G.dst e)).1, (hdesc e).choose⟩
  let g : Encoded.Graph CqEdgeDesc :=
    ⟨Fintype.card V, (List.finRange (Fintype.card E)).map mkE⟩
  have hlen : g.edges.length = Fintype.card E := by simp [g]
  let eFR := List.Enumeration.ofNodup (List.finRange (Fintype.card E))
    (List.nodup_finRange _) List.mem_finRange
  have heqG : g.toGraph (evalCqBool q) =
      ((G.map fun v ↦ (eV v).1).comap ((eFR.map mkE).reindex eE.symm).equiv) :=
    Encoded.Graph.toGraph_eq_comap g (evalCqBool q) _ _ _
      (fun _ ↦ by simp [mkE]) (fun _ ↦ by simp [mkE])
      (fun e x y ↦ by
        simp only [Function.comp_apply, id_eq, Equiv.symm_symm, mkE, Equiv.symm_apply_apply]
        exact (evalCqBool_eq_true q _ x y).trans ((hdesc e).choose_spec x y).symm)
  have : Nonempty (Fin 4 → RealBox) := ⟨fun _ ↦ oneRealBox⟩
  have hval : (g.toGraph (evalCqBool q)).unsatVal = G.unsatVal := by
    rw [heqG]
    exact ConstraintGraph.unsatVal_comap_map_of_injective
      (e := ((eFR.map mkE).reindex eE.symm).equiv) G
      (fun _ _ h ↦ eV.injective (Fin.ext h))
  let g' := gapAmpStep hq0 hq g
  have hwf' := wellFormed_gapAmpStep hq0 hq g
  let G' := g'.toFiniteGraph (evalCqBool q) hwf'
  have hval' : G'.unsatVal = (g'.toGraph (evalCqBool q)).unsatVal :=
    g'.unsatVal_toFiniteGraph (evalCqBool q) hwf'
  refine ⟨Fin g'.vertices, Fin g'.edges.length, inferInstance, inferInstance, G',
    fun e ↦ toGraph_cq_constraints q g' e, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, edges_gapAmpStep, hlen]
  · intro h0; rw [hval']; exact unsatVal_gapAmpStep_eq_zero hq0 hq g (hval.trans h0)
  · rw [hval', ← hval]; exact min_le_unsatVal_gapAmpStep hq0 hq g


theorem evalCqDesc_iff (q : ℝ) (c : CqEdgeDesc) (x y : Fin 4 → RealBox) :
    evalCqDesc q c x y ↔ c.1.eval4 q (fun j ↦ appendTwo x y (c.2 j)) := Iff.rfl

end Papers.arxiv_2605_23517
