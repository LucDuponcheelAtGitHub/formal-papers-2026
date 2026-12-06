module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.UniqueSatTransfer
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Algebra.Order.Floor.Ring

import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed Seed Lists, Regional Testers, Soundness, Averaging, and Domination (`§3.1`, `§3.3`)

This module formalizes Lemma 3.1 (`§3.1`) and Section 3.3 (`Lemmas 3.5–3.7`) of Sebastian Ben
Daniel, *"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Lemma 3.1 (`lem:poollists`)**: One deterministic seed list of length
   `J = ⌈(L + 1) / γ²⌉₊ + 1 = O((L + 1) / γ²)` prunes every input and achieves empirical
   isolation fraction `≥ q_H - γ` simultaneously across all length-`L` circuits (and hence across
   any union of promised classes), compiled into a deterministic polynomial-size circuit family
   `B_L` for any inverse-polynomial `γ(L) > 0`.
2. **Regional testers, Lemma 3.5 (`lem:poolsound`), Lemma 3.6 (`lem:regionalaverage`), and
   Lemma 3.7 (`lem:pooldom`)**: Soundness on `No_ℓ`, the exact regional averaging identity
   `(1/m) ∑_j acc_{Q \ {E_j}}(E_j) = (1/J) ∑_r f_ℱ(τ(D_r))`, and multiway Ko–Ogihara domination
   accepting at least `|S| / (2 m)` members of any `S ⊆ Yes_ℓ` with `|S| ≥ 2 m`.
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM PaperLib
open scoped BigOperators

/-! ### 1. Fixed Seed Lists for All Promised Classes (`Lemma 3.1`, `lem:poollists`) -/

/-- Number of fixed seeds `J = ⌈(L + 1) / γ²⌉₊ + 1 = O((L + 1) / γ²)` sufficient for Hoeffding +
union bound over all `≤ 2 ^ L` descriptions of length `L`. -/
noncomputable def poolListLength (L : ℕ) (γ : ℝ) : ℕ :=
  Nat.ceil (((L : ℝ) + 1) / (γ ^ 2)) + 1

/-- Explicit formula for `poolListLength L γ`. -/
theorem poolListLength_eq_ceil_add_one (L : ℕ) (γ : ℝ) :
    poolListLength L γ = Nat.ceil (((L : ℝ) + 1) / (γ ^ 2)) + 1 := by
  unfold poolListLength
  rfl

/-- `poolListLength L γ ≥ 1`. -/
theorem one_le_poolListLength (L : ℕ) (γ : ℝ) : 1 ≤ poolListLength L γ := by
  unfold poolListLength
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- Core fixed-seed-list existence (`Lemma 3.1` core): for any `I : PruningTransformation`, any
length `L : ℕ`, and any `γ > 0`, there exist `J = poolListLength L γ` seeds in
`BitString (I.seedLen L)` whose empirical isolation fraction is at least `I.isolationProb H - γ`
simultaneously for **every** length-`L` circuit `H` (hence on any class `C_L` or union of
classes). -/
theorem exists_fixed_seed_list (I : PruningTransformation) (L : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ seeds : Fin (poolListLength L γ) → BitString (I.seedLen L),
      ∀ (H : CircuitDesc) (hHL : H.descLength = L),
        I.isolationProb H - γ ≤
          (((Finset.univ : Finset (Fin (poolListLength L γ))).filter fun r =>
            (I.solSetOn H (seeds r ∘ Fin.cast (congrArg I.seedLen hHL))).card = 1).card : ℝ) /
            (poolListLength L γ : ℝ) := by
  classical
  set J := poolListLength L γ
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (one_le_poolListLength L γ)
  let Ω := BitString (I.seedLen L)
  have hΩ_ne : Nonempty Ω := ⟨fun _ => false⟩
  let badFor (H : CircuitDesc) (ω : Fin J → Ω) : Prop :=
    ∃ hHL : H.descLength = L,
    (((Finset.univ : Finset (Fin J)).filter fun r =>
      (I.solSetOn H (ω r ∘ Fin.cast (congrArg I.seedLen hHL))).card = 1).card : ℝ) <
      (J : ℝ) * (I.isolationProb H - γ)
  have hbad_card : ∀ H ∈ circuitDescsOfLength L,
      (((Finset.univ : Finset (Fin J → Ω)).filter (badFor H)).card : ℝ) ≤
        (Fintype.card Ω : ℝ) ^ J * Real.exp (-2 * (J : ℝ) * γ ^ 2) := by
    intro H hH
    have hHL : H.descLength = L := mem_circuitDescsOfLength.mp hH
    let scoreH (ρ : Ω) : ℝ :=
      if (I.solSetOn H (ρ ∘ Fin.cast (congrArg I.seedLen hHL))).card = 1 then 1 else 0
    have hmean_single :
        (∑ ρ : Ω, (Cslib.Probability.PMF.uniformOfFintype Ω ρ).toReal * scoreH ρ) =
        I.isolationProb H := by
      subst hHL
      rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, Finset.expect_eq_sum_div_card,
        I.isolationProb_eq_card_div]
      simp only [scoreH, Ω, Fin.cast_refl, Function.comp_id, Finset.card_univ, BitString.card,
        Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ρ _ => by split_ifs <;> simp
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
      (ι := Fin J) (α := fun _ => Ω)
      (fun _ => Cslib.Probability.PMF.uniformOfFintype Ω) (fun _ => scoreH)
      (fun _ ρ _ => by dsimp only [scoreH]; split_ifs <;> norm_num) hγ.le
    simp only [hmean_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hhoeff
    have hcount := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le
      (ι := Fin J) (β := Ω)
      (fun ω => ∑ r : Fin J, scoreH (ω r) ≤ (J : ℝ) * I.isolationProb H - (J : ℝ) * γ) hhoeff
    simp only [Fintype.card_fin] at hcount
    refine (Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)).trans hcount
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, badFor] at hω ⊢
    obtain ⟨_, hlt_ω⟩ := hω
    subst hHL
    have hsum_eq : (∑ r : Fin J, scoreH (ω r)) =
        (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H (ω r ∘ Fin.cast (congrArg I.seedLen rfl))).card = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ => by
        dsimp only [scoreH]
        split_ifs <;> simp
    rw [hsum_eq]
    linarith [hlt_ω]
  let anyBad := (circuitDescsOfLength L).biUnion fun H =>
    (Finset.univ : Finset (Fin J → Ω)).filter (badFor H)
  have hanyBad_lt : (anyBad.card : ℝ) < (Fintype.card (Fin J → Ω) : ℝ) := by
    have hbi : (anyBad.card : ℝ) ≤
        ∑ H ∈ circuitDescsOfLength L,
          (((Finset.univ : Finset (Fin J → Ω)).filter (badFor H)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ H ∈ circuitDescsOfLength L,
        (((Finset.univ : Finset (Fin J → Ω)).filter (badFor H)).card : ℝ) ≤
        ((circuitDescsOfLength L).card : ℝ) *
          ((Fintype.card Ω : ℝ) ^ J * Real.exp (-2 * (J : ℝ) * γ ^ 2)) := by
      calc ∑ H ∈ circuitDescsOfLength L, _
          ≤ ∑ _H ∈ circuitDescsOfLength L,
              ((Fintype.card Ω : ℝ) ^ J * Real.exp (-2 * (J : ℝ) * γ ^ 2)) :=
            Finset.sum_le_sum hbad_card
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_L : ((circuitDescsOfLength L).card : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast card_circuitDescsOfLength_le L
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2L_le_expL : (2 : ℝ) ^ L ≤ Real.exp (L : ℝ) := by
      calc (2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h2_le_exp1 L
        _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hJ_ge : ((L : ℝ) + 1) / (γ ^ 2) + 1 ≤ (J : ℝ) := by
      dsimp only [J, poolListLength]
      push_cast
      linarith [Nat.le_ceil (((L : ℝ) + 1) / (γ ^ 2))]
    have hJγ2 : (L : ℝ) + 1 < 2 * (J : ℝ) * γ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hJ_ge (by positivity : (0 : ℝ) ≤ γ ^ 2)
      rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hmul
      have hpos_γ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
      linarith
    have hexp_lt : (2 : ℝ) ^ L * Real.exp (-2 * (J : ℝ) * γ ^ 2) < 1 := by
      calc (2 : ℝ) ^ L * Real.exp (-2 * (J : ℝ) * γ ^ 2)
          ≤ Real.exp (L : ℝ) * Real.exp (-((L : ℝ) + 1)) := by
            refine mul_le_mul h2L_le_expL (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
        _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hΩJ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ J := by positivity
    calc (anyBad.card : ℝ)
        ≤ ((circuitDescsOfLength L).card : ℝ) *
            ((Fintype.card Ω : ℝ) ^ J * Real.exp (-2 * (J : ℝ) * γ ^ 2)) :=
          hbi.trans hsum_le
      _ ≤ (2 : ℝ) ^ L * ((Fintype.card Ω : ℝ) ^ J * Real.exp (-2 * (J : ℝ) * γ ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_L (by positivity)
      _ = ((2 : ℝ) ^ L * Real.exp (-2 * (J : ℝ) * γ ^ 2)) * (Fintype.card Ω : ℝ) ^ J := by ring
      _ < 1 * (Fintype.card Ω : ℝ) ^ J :=
          mul_lt_mul_of_pos_right hexp_lt hΩJ_pos
      _ = (Fintype.card (Fin J → Ω) : ℝ) := by simp
  have hlt_nat : anyBad.card < (Finset.univ : Finset (Fin J → Ω)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hanyBad_lt
  obtain ⟨seeds, _, hnot_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨seeds, fun H hHL => ?_⟩
  subst hHL
  have hmemL : H ∈ circuitDescsOfLength H.descLength := mem_circuitDescsOfLength.mpr rfl
  have hnb : ¬ badFor H seeds := fun hb =>
    hnot_bad (Finset.mem_biUnion.mpr ⟨H, hmemL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
  have hge : (J : ℝ) * (I.isolationProb H - γ) ≤
      (((Finset.univ : Finset (Fin J)).filter fun r =>
        (I.solSetOn H (seeds r ∘ Fin.cast (congrArg I.seedLen rfl))).card = 1).card : ℝ) := by
    by_contra! hlt
    exact hnb ⟨rfl, hlt⟩
  rwa [le_div_iff₀ hJ_pos, mul_comm]

/-- **Lemma 3.1 (`lem:poollists`, deterministic polynomial-size circuit-list family)**: Let `I` be a
`PruningTransformation` and let `γ : ℕ → ℝ` be positive and eventually inverse-polynomially bounded
below. Then there exists a deterministic polynomial-size circuit family `B_L` outputting
`J(L) = O((L + 1)/γ(L)²)` pruned circuit descriptions simultaneously achieving empirical isolation
fraction `≥ q_H - γ(L)` for every `H` in any class `C_L` of length-`L` inputs. -/
theorem lem_poollists (I : PruningTransformation) (C_class : ℕ → Set CircuitDesc)
    {γ : ℕ → ℝ} (hγ_pos : ∀ L, 0 < γ L) (hγ_inv : IsEventuallyInvPolyBoundedBelow γ) :
    ∃ (J : ℕ → ℕ)
      (B : ∀ L : ℕ, Circuit Boolean.signature L (J L * I.outLen L))
      (entry : ∀ (L : ℕ) (H : CircuitDesc), H.descLength = L → Fin (J L) → CircuitDesc),
      (∀ L, 1 ≤ J L ∧ J L ≤ Nat.ceil (((L : ℝ) + 1) / (γ L) ^ 2) + 1) ∧
      PolynomiallyBounded J ∧
      PolynomiallyBounded (fun L => (B L).size) ∧
      (∀ (L : ℕ) (H : CircuitDesc) (hHL : H.descLength = L) (r : Fin (J L)),
        encCircuitDesc (entry L H hHL r) =
          BitString.listRow (I.outLen L) r.val
            (List.ofFn ((B L).eval Boolean.interpretation
              (fun i : Fin L => (encCircuitDesc H)[i.val]'(i.isLt.trans_eq hHL.symm)))) ∧
        ∃ har : (entry L H hHL r).arity = H.arity,
          ∀ x : BitString (entry L H hHL r).arity,
            (entry L H hHL r).eval x = true → H.eval (x ∘ Fin.cast har.symm) = true) ∧
      (∀ (L : ℕ) (H : CircuitDesc) (hHL : H.descLength = L), H ∈ C_class L →
        I.isolationProb H - γ L ≤
          (((Finset.univ : Finset (Fin (J L))).filter fun r =>
            (entry L H hHL r).solSet.card = 1).card : ℝ) / (J L : ℝ)) := by
  classical
  choose seeds hseeds using fun L => exists_fixed_seed_list I L (hγ_pos L)
  set J : ℕ → ℕ := fun L => poolListLength L (γ L)
  obtain ⟨k, L₀, hγ_ge⟩ := hγ_inv
  have hJ_poly : PolynomiallyBounded J := by
    set maxInit : ℕ := (Finset.range L₀).sup J
    refine PolynomiallyBounded.mono_of_le
      (g := fun L => maxInit + (L + 1) ^ (2 * k + 1) + 2)
      (by fun_prop) fun L => ?_
    by_cases hL : L < L₀
    · have hle : J L ≤ maxInit := Finset.le_sup (Finset.mem_range.mpr hL)
      dsimp only
      rw [Nat.add_assoc]
      exact hle.trans (Nat.le_add_right _ _)
    · have hge_L₀ : L₀ ≤ L := Nat.le_of_not_lt hL
      have hγ_L := hγ_ge L hge_L₀
      have hγ2_ge : (1 : ℝ) / (((L : ℝ) + 1) ^ (2 * k)) ≤ (γ L) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hγ_L 2
        simpa [div_pow, ← pow_mul, mul_comm 2 k] using hsq
      have hdiv_le : ((L : ℝ) + 1) / (γ L) ^ 2 ≤ ((L + 1) ^ (2 * k + 1) : ℕ) := by
        rw [div_le_iff₀ (sq_pos_of_pos (hγ_pos L))]
        have hmul := mul_le_mul_of_nonneg_left hγ2_ge
          (Nat.cast_nonneg ((L + 1) ^ (2 * k + 1)))
        have h1 : ((L : ℝ) + 1) = (((L + 1) ^ (2 * k + 1) : ℕ) : ℝ) *
            ((1 : ℝ) / (((L : ℝ) + 1) ^ (2 * k))) := by
          push_cast
          rw [pow_succ, mul_one_div, mul_div_cancel_left₀ _ (by positivity)]
        linarith
      have hceil_le : Nat.ceil (((L : ℝ) + 1) / (γ L) ^ 2) ≤ (L + 1) ^ (2 * k + 1) :=
        Nat.ceil_le.mpr hdiv_le
      dsimp only [J, poolListLength]
      omega
  let singleOut (L : ℕ) (idx : Fin (J L * I.outLen L)) : Circuit Boolean.signature L 1 :=
    if hout : 0 < I.outLen L then
      let r : Fin (J L) := ⟨idx.val / I.outLen L, (Nat.div_lt_iff_lt_mul hout).mpr idx.isLt⟩
      let q : Fin (I.outLen L) := ⟨idx.val % I.outLen L, Nat.mod_lt _ hout⟩
      let subC := (I.circuit L).comp (Boolean.substituteCircuit (Boolean.appendInputs (seeds L r)))
      subC.comapOutputs fun _ => q
    else constCircuit1 L false
  let B (L : ℕ) : Circuit Boolean.signature L (J L * I.outLen L) :=
    Circuit.pi (singleOut L)
  have hB_size : PolynomiallyBounded fun L => (B L).size := by
    refine PolynomiallyBounded.mono_of_le
      (g := fun L => (J L * I.outLen L) * ((I.circuit L).size + 2 + 1))
      (have := I.poly_outLen; have := I.poly_size; by fun_prop) fun L => ?_
    rw [size_circuit_pi]
    calc ∑ idx : Fin (J L * I.outLen L), (singleOut L idx).size
        ≤ ∑ _idx : Fin (J L * I.outLen L), ((I.circuit L).size + 2 + 1) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          dsimp only [singleOut]
          split_ifs with hout
          · simp [Circuit.comapOutputs, Circuit.size_comp, Boolean.size_substituteCircuit]
            omega
          · simp
      _ = (J L * I.outLen L) * ((I.circuit L).size + 2 + 1) := by simp
  let entry (L : ℕ) (H : CircuitDesc) (hHL : H.descLength = L) (r : Fin (J L)) : CircuitDesc :=
    I.apply H (seeds L r ∘ Fin.cast (congrArg I.seedLen hHL))
  refine ⟨J, B, entry, fun L => ⟨one_le_poolListLength L (γ L), le_rfl⟩,
    hJ_poly, hB_size, ?_, ?_⟩
  · intro L H hHL r
    subst hHL
    refine ⟨?_, ?_⟩
    · dsimp only [entry, Fin.cast_refl, Function.comp_id]
      rw [I.encCircuitDesc_apply, I.rawOut_eq_ofFn]
      by_cases hout : 0 < I.outLen H.descLength
      · refine List.ext_getElem (by simp) fun q hq₁ hq₂ => ?_
        simp only [List.length_ofFn] at hq₁
        rw [List.getElem_ofFn, BitString.getElem_listRow hq₁]
        have hlt_prod :
            r.val * I.outLen H.descLength + q < J H.descLength * I.outLen H.descLength := by
          have hr : (r.val + 1) * I.outLen H.descLength ≤ J H.descLength * I.outLen H.descLength :=
            Nat.mul_le_mul_right _ r.isLt
          nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_prod),
          Option.getD_some, List.getElem_ofFn]
        dsimp only [B]
        rw [congrFun (Circuit.eval_pi (singleOut H.descLength) _)
          ⟨r.val * I.outLen H.descLength + q, hlt_prod⟩]
        dsimp only [singleOut]
        rw [dite_eq_left_of_eq_true (eq_true hout)]
        have hdiv : (r.val * I.outLen H.descLength + q) / I.outLen H.descLength = r.val := by
          rw [mul_comm, Nat.mul_add_div hout, Nat.div_eq_of_lt hq₁, add_zero]
        have hmod : (r.val * I.outLen H.descLength + q) % I.outLen H.descLength = q := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _),
            Nat.mod_eq_of_lt hq₁]
        simp only [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_comp,
          Boolean.eval_substituteCircuit, Boolean.substitute_appendInputs]
        congr 2
        · congr 2
          exact Fin.ext hdiv.symm
        · exact hmod.symm
      · have hout0 : I.outLen H.descLength = 0 := by omega
        have hnil₁ : List.ofFn ((I.circuit H.descLength).eval Boolean.interpretation
            (Fin.append (fun i : Fin H.descLength => (encCircuitDesc H)[i.val]'(i.isLt))
              (seeds H.descLength r))) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hout0])
        have hnil₂ : BitString.listRow (I.outLen H.descLength) r.val
            (List.ofFn ((B H.descLength).eval Boolean.interpretation
              (fun i : Fin H.descLength => (encCircuitDesc H)[i.val]'(i.isLt)))) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [BitString.length_listRow, hout0])
        exact hnil₁.trans hnil₂.symm
    · dsimp only [entry, Fin.cast_refl, Function.comp_id]
      refine ⟨I.arity_apply H (seeds H.descLength r), fun x hx => ?_⟩
      have hmem : x ∘ Fin.cast (I.arity_apply H (seeds H.descLength r)).symm ∈
          I.solSetOn H (seeds H.descLength r) := by
        rw [PruningTransformation.mem_solSetOn, I.evalOn_eq_eval]
        have hcast : (x ∘ Fin.cast (I.arity_apply H (seeds H.descLength r)).symm) ∘
            Fin.cast (I.arity_apply H (seeds H.descLength r)) = x := by
          funext i; simp
        rwa [hcast]
      exact CircuitDesc.mem_solSet.mp (I.solSetOn_subset H _ hmem)
  · intro L H hHL _
    subst hHL
    refine (hseeds H.descLength H rfl).trans_eq ?_
    congr 3
    refine Finset.filter_congr fun r _ => ?_
    dsimp only [entry, Fin.cast_refl, Function.comp_id]
    rw [I.card_solSetOn_eq]

/-! ### 2. Regional Testers, Soundness (`Lemma 3.5`), Averaging (`Lemma 3.6`), and Domination
(`Lemma 3.7`) -/

/-- Regional statistic `acc_X(y) = (1/J) |{r : |Sol(C'_r) ∩ R_j(Q)| = 1}|` (`§3.3`, Step 2) for an
advice subset `X ⊆ YesAt ℓ` of size `F.m - 1` and a candidate `y ∉ X` at padding length `L`. -/
noncomputable def accStat (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (X : Finset CircuitDesc) (hX_yes : X ⊆ YesAt ℓ) (hX_card : X.card = F.m - 1)
    (y : CircuitDesc) (hy_not : y ∉ X) : ℝ :=
  have hQ_card : (insert y X).card = F.m := by
    rw [Finset.card_insert_of_notMem hy_not, hX_card]
    have := F.one_le_m
    omega
  let Q := insert y X
  let Q_list := Q.sort (· ≤ ·)
  have hy_mem_list : y ∈ Q_list := (Finset.mem_sort _).mpr (Finset.mem_insert_self y X)
  let j : Fin F.m := ⟨Q_list.idxOf y,
    (List.idxOf_lt_length_iff.mpr hy_mem_list).trans_eq ((Finset.length_sort _).trans hQ_card)⟩
  have hij_yes : ∀ (i : Fin F.m), i ≠ j →
      Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm) ∈ YesAt ℓ := by
    intro i hij
    have hmem_Q : Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm) ∈ Q :=
      (Finset.mem_sort _).mp (List.getElem_mem _)
    rcases Finset.mem_insert.mp hmem_Q with heq | hmemX
    · exfalso
      apply hij
      apply Fin.ext
      change i.val = Q_list.idxOf y
      rw [← heq]
      exact (List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) i.val _).symm
    · exact hX_yes hmemX
  let w : Fin F.m → BitString ℓ := fun i =>
    if h : i = j then 0
    else normWitness (Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm))
      (hij_yes i h)
  let H_pad := (taggedGadget F ℓ Q hQ_card).padTo L
  (((Finset.univ : Finset (Fin J)).filter fun r =>
    if hlen : H_pad.descLength = L then
      ((I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen)) ∩
        designatedRegion F j w).card = 1)
    else False).card : ℝ) / (J : ℝ)

/-- Explicit evaluation of `accStat` when `((taggedGadget F ℓ (insert y X) _).padTo L).descLength =
L`. -/
theorem accStat_eq_of_descLength (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (X : Finset CircuitDesc) (hX_yes : X ⊆ YesAt ℓ) (hX_card : X.card = F.m - 1)
    (y : CircuitDesc) (hy_not : y ∉ X)
    (hQ_card : (insert y X).card = F.m)
    (hlen : ((taggedGadget F ℓ (insert y X) hQ_card).padTo L).descLength = L) :
    let Q_list := (insert y X).sort (· ≤ ·)
    have hy_mem_list : y ∈ Q_list := (Finset.mem_sort _).mpr (Finset.mem_insert_self y X)
    let j : Fin F.m := ⟨Q_list.idxOf y,
      (List.idxOf_lt_length_iff.mpr hy_mem_list).trans_eq ((Finset.length_sort _).trans hQ_card)⟩
    have hij_yes : ∀ (i : Fin F.m), i ≠ j →
        Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm) ∈ YesAt ℓ := by
      intro i hij
      have hmem_Q : Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm) ∈
          insert y X :=
        (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp (List.getElem_mem _)
      rcases Finset.mem_insert.mp hmem_Q with heq | hmemX
      · exfalso
        apply hij
        apply Fin.ext
        change i.val = Q_list.idxOf y
        rw [← heq]
        exact (List.Nodup.idxOf_getElem (Finset.sort_nodup (insert y X) (· ≤ ·)) i.val _).symm
      · exact hX_yes hmemX
    let w : Fin F.m → BitString ℓ := fun i =>
      if h : i = j then 0
      else normWitness
        (Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm))
        (hij_yes i h)
    let H_pad := (taggedGadget F ℓ (insert y X) hQ_card).padTo L
    accStat F ℓ L I seeds X hX_yes hX_card y hy_not =
      (((Finset.univ : Finset (Fin J)).filter fun r =>
        (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen)) ∩
          designatedRegion F j w).card = 1).card : ℝ) / (J : ℝ) := by
  intro Q_list hy_mem_list j hij_yes w H_pad
  dsimp only [accStat]
  congr 3
  refine Finset.filter_congr fun r _ => ?_
  rw [dite_eq_left_of_eq_true (eq_true hlen)]

/-- Deterministic regional tester `T_X(y)` (`§3.3`): accepts if `y ∈ X`, and otherwise accepts iff
`acc_X(y) < p'`. -/
noncomputable def testerAccepts (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (X : Finset CircuitDesc) (hX_yes : X ⊆ YesAt ℓ) (hX_card : X.card = F.m - 1)
    (p' : ℝ) (y : CircuitDesc) : Bool :=
  if hy : y ∈ X then true
  else decide (accStat F ℓ L I seeds X hX_yes hX_card y hy < p')

/-- `testerAccepts` returns `true` whenever `y ∈ X`. -/
theorem testerAccepts_of_mem (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (X : Finset CircuitDesc) (hX_yes : X ⊆ YesAt ℓ) (hX_card : X.card = F.m - 1)
    (p' : ℝ) {y : CircuitDesc} (hy : y ∈ X) :
    testerAccepts F ℓ L I seeds X hX_yes hX_card p' y = true := by
  rw [testerAccepts, dite_eq_left_of_eq_true (eq_true hy)]

/-- When `y ∉ X`, `testerAccepts` evaluates `decide (accStat ... < p')`. -/
theorem testerAccepts_of_notMem (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (X : Finset CircuitDesc) (hX_yes : X ⊆ YesAt ℓ) (hX_card : X.card = F.m - 1)
    (p' : ℝ) {y : CircuitDesc} (hy : y ∉ X) :
    testerAccepts F ℓ L I seeds X hX_yes hX_card p' y =
      decide (accStat F ℓ L I seeds X hX_yes hX_card y hy < p') := by
  rw [testerAccepts, dite_eq_right_of_eq_false (eq_false hy)]

/-- Predicate characterizing one-NO `Q` of `(F, ℓ)`: `Q.card = F.m` and `Q` consists of `F.m - 1`
elements of `YesAt ℓ` and `1` element of `NoAt ℓ`. -/
@[expose]
def IsOneNoPool (F : RegionFamily) (ℓ : ℕ) (Q : Finset CircuitDesc) : Prop :=
  ∃ (X : Finset CircuitDesc) (y : CircuitDesc),
    X ⊆ YesAt ℓ ∧ X.card = F.m - 1 ∧ y ∈ NoAt ℓ ∧ Q = insert y X

/-- Every `IsOneNoPool F ℓ Q` consists of length-`ℓ` circuit descriptions, and for any target
padding length `L` with `(taggedGadget F ℓ Q hQ).descLength ≤ L`, `(taggedGadget F ℓ Q hQ).padTo L`
has description length `L` and is an affine circuit of dimension `F.dim j` for some region `j`. -/
theorem IsOneNoPool.exists_region_isAffineCircuitOfDim_padTo {F : RegionFamily} {ℓ L : ℕ}
    {Q : Finset CircuitDesc} (hQ : Q.card = F.m) (hone : IsOneNoPool F ℓ Q)
    (hpad : Q ⊆ circuitDescsOfLength ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ L) :
    Q ⊆ circuitDescsOfLength ℓ ∧
    ((taggedGadget F ℓ Q hQ).padTo L).descLength = L ∧
    ∃ j : Fin F.m, IsAffineCircuitOfDim ((taggedGadget F ℓ Q hQ).padTo L) (F.dim j) := by
  obtain ⟨X, y, hXy, _, hyn, rfl⟩ := hone
  have hsub_ℓ : insert y X ⊆ circuitDescsOfLength ℓ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · exact mem_circuitDescsOfLength.mpr (mem_NoAt.mp hyn).1
    · exact mem_circuitDescsOfLength.mpr (mem_YesAt.mp (hXy hzX)).1
  have hlen_pad : ((taggedGadget F ℓ (insert y X) hQ).padTo L).descLength = L :=
    CircuitDesc.descLength_padTo (hpad hsub_ℓ)
  set Q_list := (insert y X).sort (· ≤ ·)
  have hy_mem : y ∈ Q_list := (Finset.mem_sort _).mpr (Finset.mem_insert_self y X)
  let members : Fin F.m → CircuitDesc := fun i =>
    Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ).symm)
  let j : Fin F.m := ⟨Q_list.idxOf y,
    (List.idxOf_lt_length_iff.mpr hy_mem).trans_eq ((Finset.length_sort _).trans hQ)⟩
  have hj_eq : members j = y := List.getElem_idxOf _
  have hij_yes : ∀ i : Fin F.m, i ≠ j → members i ∈ YesAt ℓ := by
    intro i hij
    have hmem_Q : members i ∈ insert y X :=
      (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp (List.getElem_mem _)
    rcases Finset.mem_insert.mp hmem_Q with heq | hmX
    · exfalso
      apply hij
      apply Fin.ext
      change i.val = Q_list.idxOf y
      dsimp only [members] at heq
      rw [← heq]
      exact (List.Nodup.idxOf_getElem (Finset.sort_nodup (insert y X) (· ≤ ·)) i.val _).symm
    · exact hXy hmX
  let w : Fin F.m → BitString ℓ := fun i =>
    if h : i = j then 0 else normWitness (members i) (hij_yes i h)
  have hdim_j : IsAffineCircuitOfDim ((taggedGadget F ℓ (insert y X) hQ).padTo L) (F.dim j) := by
    rw [isAffineCircuitOfDim_padTo]
    exact (lem_tagsets_one_no_tuple F members j (hj_eq ▸ hyn) hij_yes w
      (fun i hi => dite_eq_right_of_eq_false (eq_false hi))).2
  exact ⟨hsub_ℓ, hlen_pad, j, hdim_j⟩

/-- **Lemma 3.5 (`lem:poolsound` — Soundness)**: If at least a `p'` fraction of `seeds` isolates
every padded one-NO gadget `(taggedGadget F ℓ Q hQ).padTo L` (and `L` accommodates every length-`ℓ`
gadget), then every regional tester `T_X` rejects every `y ∈ NoAt ℓ`. -/
theorem lem_poolsound (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (hpad : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
      IsOneNoPool F ℓ Q → (taggedGadget F ℓ Q hQ).descLength ≤ L)
    (p' : ℝ)
    (hlist_no : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m), IsOneNoPool F ℓ Q →
      let H_pad := (taggedGadget F ℓ Q hQ).padTo L
      ∀ hlen : H_pad.descLength = L,
        p' ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
            1).card : ℝ) /
            (J : ℝ))
    (X : Finset CircuitDesc) (hX_yes : X ⊆ YesAt ℓ) (hX_card : X.card = F.m - 1)
    {y : CircuitDesc} (hy : y ∈ NoAt ℓ) :
    testerAccepts F ℓ L I seeds X hX_yes hX_card p' y = false := by
  have hy_not : y ∉ X := by
    intro hyX
    have h1 := (mem_YesAt.mp (hX_yes hyX)).2
    have h0 := (mem_NoAt.mp hy).2
    omega
  rw [testerAccepts, dite_eq_right_of_eq_false (eq_false hy_not), decide_eq_false_iff_not, not_lt]
  dsimp only [accStat]
  have hQ_card : (insert y X).card = F.m := by
    rw [Finset.card_insert_of_notMem hy_not, hX_card]
    have := F.one_le_m
    omega
  have hone_no : IsOneNoPool F ℓ (insert y X) := ⟨X, y, hX_yes, hX_card, hy, rfl⟩
  have hlen : ((taggedGadget F ℓ (insert y X) hQ_card).padTo L).descLength = L :=
    CircuitDesc.descLength_padTo (hpad (insert y X) hQ_card hone_no)
  set Q := insert y X
  set Q_list := Q.sort (· ≤ ·)
  have hy_mem_list : y ∈ Q_list := (Finset.mem_sort _).mpr (Finset.mem_insert_self y X)
  let members : Fin F.m → CircuitDesc := fun i =>
    Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm)
  let j : Fin F.m := ⟨Q_list.idxOf y,
    (List.idxOf_lt_length_iff.mpr hy_mem_list).trans_eq ((Finset.length_sort _).trans hQ_card)⟩
  have hj_eq : members j = y := List.getElem_idxOf _
  have hij_yes : ∀ i : Fin F.m, i ≠ j → members i ∈ YesAt ℓ := by
    intro i hij
    have hmem_Q : members i ∈ Q := (Finset.mem_sort _).mp (List.getElem_mem _)
    rcases Finset.mem_insert.mp hmem_Q with heq | hmemX
    · exfalso
      apply hij
      apply Fin.ext
      change i.val = Q_list.idxOf y
      dsimp only [members] at heq
      rw [← heq]
      exact (List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) i.val _).symm
    · exact hX_yes hmemX
  let w : Fin F.m → BitString ℓ := fun i =>
    if h : i = j then 0 else normWitness (members i) (hij_yes i h)
  have htagsets := lem_tagsets_one_no_tuple F members j (hj_eq ▸ hy) hij_yes w
    (fun i hi => dite_eq_right_of_eq_false (eq_false hi))
  have hsol_pad : ((taggedGadget F ℓ Q hQ_card).padTo L).solSet = designatedRegion F j w := by
    rw [CircuitDesc.solSet_padTo]
    exact htagsets.1
  refine (hlist_no Q hQ_card hone_no hlen).trans_eq ?_
  congr 3
  refine Finset.filter_congr fun r _ => ?_
  rw [dite_eq_left_of_eq_true (eq_true hlen)]
  have hsub : I.solSetOn ((taggedGadget F ℓ Q hQ_card).padTo L)
      (seeds r ∘ Fin.cast (congrArg I.seedLen hlen)) ⊆ designatedRegion F j w :=
    hsol_pad ▸ I.solSetOn_subset _ _
  rw [Finset.inter_eq_left.mpr hsub]

/-- **Lemma 3.6 (`lem:regionalaverage` — Exact Regional Averaging)**: For any all-YES pool
`Q ⊆ YesAt ℓ` of size `F.m` whose unpadded gadget has description length `≤ L`, let
`Q_list = Q.sort (· ≤ ·)`, `E j = Q_list[j]`, `H_pad = (taggedGadget F ℓ Q hQ).padTo L`, and
`D_r = I.solSetOn H_pad (seeds r)`. Then the average of `acc_{Q \ {E_j}}(E_j)` over `j : Fin F.m`
equals the list average `(1 / J) ∑_{r : Fin J} f_ℱ(τ(D_r))`. -/
theorem lem_regionalaverage (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (seeds : Fin J → BitString (I.seedLen L))
    (Q : Finset CircuitDesc) (hQ_yes : Q ⊆ YesAt ℓ) (hQ_card : Q.card = F.m)
    (hpad : (taggedGadget F ℓ Q hQ_card).descLength ≤ L) :
    let Q_list := Q.sort (· ≤ ·)
    let E (j : Fin F.m) : CircuitDesc :=
      Q_list[j.val]'(j.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm)
    have hX_yes (j : Fin F.m) : Q.erase (E j) ⊆ YesAt ℓ :=
      (Finset.erase_subset _ _).trans hQ_yes
    have hX_card (j : Fin F.m) : (Q.erase (E j)).card = F.m - 1 := by
      have hmem : E j ∈ Q := (Finset.mem_sort _).mp (List.getElem_mem _)
      rw [Finset.card_erase_of_mem hmem, hQ_card]
    have hnot (j : Fin F.m) : E j ∉ Q.erase (E j) := Finset.notMem_erase _ _
    let H_pad := (taggedGadget F ℓ Q hQ_card).padTo L
    have hlen : H_pad.descLength = L := CircuitDesc.descLength_padTo hpad
    (1 / (F.m : ℝ)) * (∑ j : Fin F.m,
      accStat F ℓ L I seeds (Q.erase (E j)) (hX_yes j) (hX_card j) (E j) (hnot j)) =
    (1 / (J : ℝ)) * ∑ r : Fin J,
      F.singletonFreq ((I.solSetOn H_pad
        (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).image
          fun z => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)) := by
  classical
  intro Q_list E hX_yes hX_card hnot H_pad hlen
  have hyes_E : ∀ i : Fin F.m, E i ∈ YesAt ℓ := fun i =>
    hQ_yes ((Finset.mem_sort _).mp (List.getElem_mem _))
  let w_all : Fin F.m → BitString ℓ := fun i => normWitness (E i) (hyes_E i)
  obtain ⟨hsol_all, -, hdesig_filter⟩ := lem_tagsets_all_yes_tuple F E hyes_E
  have hacc_j : ∀ j : Fin F.m,
      accStat F ℓ L I seeds (Q.erase (E j)) (hX_yes j) (hX_card j) (E j) (hnot j) =
        (((Finset.univ : Finset (Fin J)).filter fun r =>
          ((I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen)) ∩
            designatedRegion F j w_all).card = 1)).card : ℝ) / (J : ℝ) := by
    intro j
    have hmem_Ej : E j ∈ Q := (Finset.mem_sort _).mp (List.getElem_mem _)
    have hins : insert (E j) (Q.erase (E j)) = Q := Finset.insert_erase hmem_Ej
    dsimp only [accStat]
    have hidx_eq : Q_list.idxOf (E j) = j.val :=
      List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) j.val _
    congr 3
    refine Finset.filter_congr fun r _ => ?_
    generalize_proofs pf_card pf2 pf3 pf_idx pf5 pf6 pf7
    revert pf_card pf2 pf3 pf_idx pf5 pf6
    rw [hins]
    intro pf_card pf2 pf3 pf_idx pf5 pf6
    cases Subsingleton.elim pf_card hQ_card
    dsimp only [H_pad] at hlen ⊢
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    have hj0 : (⟨(Q.sort (· ≤ ·)).idxOf (E j), pf_idx⟩ : Fin F.m) = j := Fin.ext hidx_eq
    revert pf6
    rw [hj0]
    intro pf6
    rw [designatedRegion_congr F j (w₂ := w_all)]
    intro i hij
    rw [dite_eq_right_of_eq_false (eq_false hij)]
  simp_rw [hacc_j]
  have hinter_card : ∀ (r : Fin J) (j : Fin F.m),
      let D_r := I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))
      let T_r := D_r.image fun z => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)
      (D_r ∩ designatedRegion F j w_all).card = (T_r ∩ F.regionFinset j).card := by
    intro r j D_r T_r
    have hDr_sub : D_r ⊆ allYesSolSet F w_all := by
      refine (I.solSetOn_subset H_pad _).trans ?_
      dsimp only [H_pad]
      rw [CircuitDesc.solSet_padTo]
      exact hsol_all.le
    have hinter_eq : D_r ∩ designatedRegion F j w_all =
        D_r.filter fun z => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z) ∈ F.regionFinset j := by
      ext z
      rw [Finset.mem_inter, hdesig_filter j, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun ⟨hz, _, hzK⟩ => ⟨hz, hzK⟩, fun ⟨hz, hzK⟩ => ⟨hz, hDr_sub hz, hzK⟩⟩
    rw [hinter_eq]
    refine Finset.card_bij (fun z _ => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzD, hzK⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hzD, hzK⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hDr_sub (Finset.mem_filter.mp hz₁).1
      have h2 := hDr_sub (Finset.mem_filter.mp hz₂).1
      obtain ⟨t₁, rfl⟩ := (mem_allYesSolSet_iff F w_all z₁).mp h1
      obtain ⟨t₂, rfl⟩ := (mem_allYesSolSet_iff F w_all z₂).mp h2
      simp only [tagProj_assembleGadgetPoint] at heq ⊢
      have ht := (BinaryAffine.bitVecAddEquivF2 F.d).injective heq
      subst ht
      rfl
    · intro tF2 ht
      obtain ⟨htT, htK⟩ := Finset.mem_inter.mp ht
      obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp htT
      exact ⟨z, Finset.mem_filter.mpr ⟨hzD, htK⟩, rfl⟩
  simp_rw [RegionFamily.singletonFreq_eq_card_div]
  have hsum_eq : (∑ j : Fin F.m,
      (((Finset.univ : Finset (Fin J)).filter fun r =>
        (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen)) ∩
          designatedRegion F j w_all).card = 1).card : ℝ)) =
      ∑ r : Fin J,
        (((Finset.univ : Finset (Fin F.m)).filter fun j =>
          ((I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).image
            (fun z => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)) ∩
              F.regionFinset j).card = 1).card : ℝ) := by
    simp_rw [hinter_card, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  rw [← Finset.sum_div, ← Finset.sum_div, hsum_eq]
  ring

/-- **Lemma 3.7 (`lem:pooldom` — Regional Domination)**: Suppose `0 ≤ σ ≤ 1`, at least a `σ`
fraction of `seeds` isolates every all-YES padded gadget of `(F, ℓ, L)`, and
`max F.g (σ * F.g + (1 - σ) * F.c') < p'`. Then every `S ⊆ YesAt ℓ` with `S.card ≥ 2 * F.m` has an
advice subset `X ⊆ S` of size `F.m - 1` whose tester `T_X` accepts at least
`(S.card : ℝ) / (2 * F.m)` members of `S`. -/
theorem lem_pooldom (F : RegionFamily) (ℓ L : ℕ) (I : PruningTransformation)
    {J : ℕ} (hJ : 1 ≤ J) (seeds : Fin J → BitString (I.seedLen L))
    (hpad_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
      Q ⊆ YesAt ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ L)
    {σ p' : ℝ} (_hσ0 : 0 ≤ σ) (_hσ1 : σ ≤ 1)
    (hlist_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m), Q ⊆ YesAt ℓ →
      let H_pad := (taggedGadget F ℓ Q hQ).padTo L
      ∀ hlen : H_pad.descLength = L,
        σ ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
            1).card : ℝ) /
            (J : ℝ))
    (hcond : max F.g (σ * F.g + (1 - σ) * F.c') < p')
    (S : Finset CircuitDesc) (hS_yes : S ⊆ YesAt ℓ) (hS_card : 2 * F.m ≤ S.card) :
    ∃ (X : Finset CircuitDesc) (hX_sub : X ⊆ S) (hX_card : X.card = F.m - 1),
      (S.card : ℝ) / (2 * (F.m : ℝ)) ≤
        ((S.filter fun y =>
          testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card : ℝ) := by
  classical
  have hex_desig : ∀ (Q : Finset CircuitDesc) (hQ_mem : Q ∈ S.powersetCard F.m),
      ∃ (y : CircuitDesc) (hy : y ∈ Q),
        let hQ_yes : Q ⊆ YesAt ℓ := (Finset.mem_powersetCard.mp hQ_mem).1.trans hS_yes
        let hQ_card : Q.card = F.m := (Finset.mem_powersetCard.mp hQ_mem).2
        have hX_card : (Q.erase y).card = F.m - 1 := by
          rw [Finset.card_erase_of_mem hy, hQ_card]
        testerAccepts F ℓ L I seeds (Q.erase y) ((Finset.erase_subset y Q).trans hQ_yes)
          hX_card p' y = true := by
    intro Q hQ_mem
    obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ_mem
    have hQ_yes : Q ⊆ YesAt ℓ := hQ_sub.trans hS_yes
    have hpad := hpad_yes Q hQ_card hQ_yes
    have havg := lem_regionalaverage F ℓ L I seeds Q hQ_yes hQ_card hpad
    set Q_list := Q.sort (· ≤ ·)
    let E (j : Fin F.m) : CircuitDesc :=
      Q_list[j.val]'(j.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm)
    let H_pad := (taggedGadget F ℓ Q hQ_card).padTo L
    have hlen : H_pad.descLength = L := CircuitDesc.descLength_padTo hpad
    let D (r : Fin J) := I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))
    let T (r : Fin J) := (D r).image fun z => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)
    have hyes_E : ∀ i : Fin F.m, E i ∈ YesAt ℓ := fun i =>
      hQ_yes ((Finset.mem_sort _).mp (List.getElem_mem _))
    obtain ⟨hsol_all, -, -⟩ := lem_tagsets_all_yes_tuple F E hyes_E
    have hT_card : ∀ r : Fin J, (T r).card = (D r).card := by
      intro r
      refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq => ?_
      have hDr_sub : D r ⊆ allYesSolSet F (fun i => normWitness (E i) (hyes_E i)) := by
        refine (I.solSetOn_subset H_pad _).trans ?_
        dsimp only [H_pad]
        rw [CircuitDesc.solSet_padTo]
        exact hsol_all.le
      obtain ⟨t₁, rfl⟩ := (mem_allYesSolSet_iff F _ z₁).mp (hDr_sub hz₁)
      obtain ⟨t₂, rfl⟩ := (mem_allYesSolSet_iff F _ z₂).mp (hDr_sub hz₂)
      simp only [tagProj_assembleGadgetPoint] at heq ⊢
      have ht := (BinaryAffine.bitVecAddEquivF2 F.d).injective heq
      subst ht
      rfl
    let J1 := (Finset.univ : Finset (Fin J)).filter fun r => (D r).card = 1
    let σQ : ℝ := (J1.card : ℝ) / (J : ℝ)
    have hσQ_ge : σ ≤ σQ := hlist_yes Q hQ_card hQ_yes hlen
    have hσQ_le : σQ ≤ 1 := by
      dsimp only [σQ]
      rw [div_le_one (Nat.cast_pos.mpr hJ)]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin J)
    have hrhs_le : (1 / (J : ℝ)) * (∑ r : Fin J, F.singletonFreq (T r)) ≤
        σQ * F.g + (1 - σQ) * F.c' := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin J))
        (fun r => (D r).card = 1) (fun r => F.singletonFreq (T r))).symm
      rw [hsplit]
      have h1_sum : ∑ r ∈ J1, F.singletonFreq (T r) ≤ (J1.card : ℝ) * F.g := by
        calc ∑ r ∈ J1, F.singletonFreq (T r)
            ≤ ∑ _r ∈ J1, F.g := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hcard1 : (T r).card = 1 := by
                rw [hT_card r]
                exact (Finset.mem_filter.mp hr).2
              obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hcard1
              rw [ht₀]
              exact F.singletonFreq_singleton_le_g t₀
          _ = (J1.card : ℝ) * F.g := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2_sum : ∑ r ∈ (Finset.univ : Finset (Fin J)).filter (fun r => ¬ (D r).card = 1),
          F.singletonFreq (T r) ≤ ((J - J1.card : ℕ) : ℝ) * F.c' := by
        have hcomp_card : ((Finset.univ : Finset (Fin J)).filter
            fun r => ¬ (D r).card = 1).card = J - J1.card := by
          have := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin J))) (fun r => (D r).card = 1)
          rw [Finset.card_univ, Fintype.card_fin] at this
          change J1.card + ((Finset.univ : Finset (Fin J)).filter
            fun r => ¬ (D r).card = 1).card = J at this
          omega
        calc ∑ r ∈ (Finset.univ : Finset (Fin J)).filter (fun r => ¬ (D r).card = 1),
              F.singletonFreq (T r)
            ≤ ∑ _r ∈ (Finset.univ : Finset (Fin J)).filter (fun r => ¬ (D r).card = 1), F.c' := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hne1 : (T r).card ≠ 1 := by
                rw [hT_card r]
                exact (Finset.mem_filter.mp hr).2
              exact F.singletonFreq_le_c'_of_card_ne_one hne1
          _ = ((J - J1.card : ℕ) : ℝ) * F.c' := by
              rw [Finset.sum_const, hcomp_card, nsmul_eq_mul]
      have hJ1_le : J1.card ≤ J :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin J)
      have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
      calc (1 / (J : ℝ)) * ((∑ r ∈ J1, F.singletonFreq (T r)) +
              ∑ r ∈ Finset.univ.filter (fun r => ¬ (D r).card = 1), F.singletonFreq (T r))
          ≤ (1 / (J : ℝ)) * ((J1.card : ℝ) * F.g + ((J - J1.card : ℕ) : ℝ) * F.c') :=
            mul_le_mul_of_nonneg_left (add_le_add h1_sum h2_sum) (by positivity)
        _ = σQ * F.g + (1 - σQ) * F.c' := by
            rw [Nat.cast_sub hJ1_le]
            dsimp only [σQ]
            field_simp
    have hconv : σQ * F.g + (1 - σQ) * F.c' ≤ max F.g (σ * F.g + (1 - σ) * F.c') := by
      rcases le_or_gt F.g F.c' with hgc | hcg
      · have : σQ * F.g + (1 - σQ) * F.c' ≤ σ * F.g + (1 - σ) * F.c' := by nlinarith
        exact this.trans (le_max_right _ _)
      · have : σQ * F.g + (1 - σQ) * F.c' ≤ F.g := by nlinarith
        exact this.trans (le_max_left _ _)
    have havg_lt : (1 / (F.m : ℝ)) * (∑ j : Fin F.m,
        accStat F ℓ L I seeds (Q.erase (E j))
          ((Finset.erase_subset _ _).trans hQ_yes)
          (by rw [Finset.card_erase_of_mem ((Finset.mem_sort _).mp (List.getElem_mem _)), hQ_card])
          (E j) (Finset.notMem_erase _ _)) < p' := by
      rw [havg]
      exact (hrhs_le.trans hconv).trans_lt hcond
    have hex_j : ∃ j : Fin F.m,
        accStat F ℓ L I seeds (Q.erase (E j))
          ((Finset.erase_subset _ _).trans hQ_yes)
          (by rw [Finset.card_erase_of_mem ((Finset.mem_sort _).mp (List.getElem_mem _)), hQ_card])
          (E j) (Finset.notMem_erase _ _) < p' := by
      by_contra! hall_ge
      have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin F.m)))
        fun j _ => hall_ge j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
      have hm_pos : (0 : ℝ) < F.m := Nat.cast_pos.mpr F.one_le_m
      have hp_le := (le_inv_mul_iff₀ hm_pos).mpr hsum_ge
      rw [← one_div] at hp_le
      linarith
    obtain ⟨j, hj_lt⟩ := hex_j
    have hEj_mem : E j ∈ Q := (Finset.mem_sort _).mp (List.getElem_mem _)
    refine ⟨E j, hEj_mem, ?_⟩
    dsimp only
    rw [testerAccepts_of_notMem _ _ _ _ _ _ _ _ _ (Finset.notMem_erase _ _), decide_eq_true_iff]
    exact hj_lt
  let PairQ := (S.powersetCard F.m).sigma fun Q => Q
  let PairX := (S.powersetCard (F.m - 1)).sigma fun X => S \ X
  have hbij_QX : PairQ.card = PairX.card := by
    refine Finset.card_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_
    · rintro ⟨Q, y⟩ hp
      obtain ⟨hQ_pow, hyQ⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ_pow
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset y Q).trans hQ_sub, by rw [Finset.card_erase_of_mem hyQ, hQ_card]⟩,
        Finset.mem_sdiff.mpr ⟨hQ_sub hyQ, Finset.notMem_erase y Q⟩⟩
    · rintro ⟨Q₁, y₁⟩ hp₁ ⟨Q₂, y₂⟩ hp₂ heq
      obtain ⟨hX_eq, hy_eq⟩ := Sigma.mk.inj_iff.mp heq
      have hy_val : y₁ = y₂ := eq_of_heq hy_eq
      subst hy_val
      dsimp only at hX_eq
      have hy₁ : y₁ ∈ Q₁ := (Finset.mem_sigma.mp hp₁).2
      have hy₂ : y₁ ∈ Q₂ := (Finset.mem_sigma.mp hp₂).2
      have hQ_eq : Q₁ = Q₂ := by
        rw [← Finset.insert_erase hy₁, ← Finset.insert_erase hy₂, hX_eq]
      subst hQ_eq
      rfl
    · rintro ⟨X, y⟩ hp
      obtain ⟨hX_pow, hy_sdiff⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hX_sub, hX_card⟩ := Finset.mem_powersetCard.mp hX_pow
      obtain ⟨hyS, hy_notX⟩ := Finset.mem_sdiff.mp hy_sdiff
      refine ⟨⟨insert y X, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hyS, hX_sub⟩,
          by rw [Finset.card_insert_of_notMem hy_notX, hX_card]; have := F.one_le_m; omega⟩,
        Finset.mem_insert_self y X⟩, ?_⟩
      simp [Finset.erase_insert hy_notX]
  have hPairQ_card : PairQ.card = (S.powersetCard F.m).card * F.m := by
    rw [Finset.card_sigma]
    have hcongr : ∀ Q ∈ S.powersetCard F.m, Q.card = F.m :=
      fun Q hQ => (Finset.mem_powersetCard.mp hQ).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hPairX_card : PairX.card = (S.powersetCard (F.m - 1)).card * (S.card - (F.m - 1)) := by
    rw [Finset.card_sigma]
    have hcongr : ∀ X ∈ S.powersetCard (F.m - 1), (S \ X).card = S.card - (F.m - 1) := by
      intro X hX
      obtain ⟨hX_sub, hX_card⟩ := Finset.mem_powersetCard.mp hX
      rw [Finset.card_sdiff_of_subset hX_sub, hX_card]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  let AccPairX := PairX.filter fun p =>
    if hX : p.1 ∈ S.powersetCard (F.m - 1) then
      testerAccepts F ℓ L I seeds p.1
        ((Finset.mem_powersetCard.mp hX).1.trans hS_yes)
        (Finset.mem_powersetCard.mp hX).2 p' p.2 = true
    else False
  have hAcc_ge_pow : (S.powersetCard F.m).card ≤ AccPairX.card := by
    choose y_Q hy_Q hacc_Q using hex_desig
    let injMap (Q : Finset CircuitDesc) : Σ _X : Finset CircuitDesc, CircuitDesc :=
      if hQ : Q ∈ S.powersetCard F.m then ⟨Q.erase (y_Q Q hQ), y_Q Q hQ⟩
      else ⟨∅, ⟨0, constCircuit1 0 false, []⟩⟩
    have hmaps : ∀ Q ∈ S.powersetCard F.m, injMap Q ∈ AccPairX := by
      intro Q hQ
      dsimp only [injMap, AccPairX]
      rw [dite_eq_left_of_eq_true (eq_true hQ)]
      obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ
      have hy := hy_Q Q hQ
      have hX_pow : Q.erase (y_Q Q hQ) ∈ S.powersetCard (F.m - 1) :=
        Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hQ_sub,
          by rw [Finset.card_erase_of_mem hy, hQ_card]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hX_pow,
        Finset.mem_sdiff.mpr ⟨hQ_sub hy, Finset.notMem_erase _ _⟩⟩, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true hX_pow)]
      exact hacc_Q Q hQ
    have hinj : Set.InjOn injMap (S.powersetCard F.m) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      have hQ₁' : Q₁ ∈ S.powersetCard F.m := Finset.mem_coe.mp hQ₁
      have hQ₂' : Q₂ ∈ S.powersetCard F.m := Finset.mem_coe.mp hQ₂
      dsimp only [injMap] at heq
      rw [dite_eq_left_of_eq_true (eq_true hQ₁'), dite_eq_left_of_eq_true (eq_true hQ₂')] at heq
      obtain ⟨hX_eq, hy_eq⟩ := Sigma.mk.inj_iff.mp heq
      have hy_val : y_Q Q₁ hQ₁' = y_Q Q₂ hQ₂' := eq_of_heq hy_eq
      rw [← Finset.insert_erase (hy_Q Q₁ hQ₁'), ← Finset.insert_erase (hy_Q Q₂ hQ₂'),
        hX_eq, hy_val]
    calc (S.powersetCard F.m).card
        = ((S.powersetCard F.m).image injMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ AccPairX.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  let accCountOn (X : Finset CircuitDesc) : ℕ :=
    if hX : X ∈ S.powersetCard (F.m - 1) then
      ((S \ X).filter fun y =>
        testerAccepts F ℓ L I seeds X
          ((Finset.mem_powersetCard.mp hX).1.trans hS_yes)
          (Finset.mem_powersetCard.mp hX).2 p' y = true).card
    else 0
  have hAcc_eq_sum : AccPairX.card = ∑ X ∈ S.powersetCard (F.m - 1), accCountOn X := by
    dsimp only [AccPairX, PairX]
    rw [Finset.filter_sigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun X hX => ?_
    dsimp only [accCountOn]
    rw [dite_eq_left_of_eq_true (eq_true hX)]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    simp [hX]
  have hpowX_ne : (S.powersetCard (F.m - 1)).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    have := F.one_le_m
    omega
  have hmul_sum : (S.powersetCard (F.m - 1)).card * (S.card - (F.m - 1)) ≤
      ∑ X ∈ S.powersetCard (F.m - 1), F.m * accCountOn X := by
    rw [← Finset.mul_sum, ← hAcc_eq_sum, ← hPairX_card, ← hbij_QX, hPairQ_card, mul_comm F.m]
    exact Nat.mul_le_mul_right F.m hAcc_ge_pow
  have hsum_ineq : (∑ _X ∈ S.powersetCard (F.m - 1), (S.card - (F.m - 1))) ≤
      ∑ X ∈ S.powersetCard (F.m - 1), F.m * accCountOn X := by
    rw [Finset.sum_const, smul_eq_mul]
    exact hmul_sum
  obtain ⟨X, hX_pow, hX_ge⟩ := Finset.exists_le_of_sum_le hpowX_ne hsum_ineq
  obtain ⟨hX_sub, hX_card⟩ := Finset.mem_powersetCard.mp hX_pow
  refine ⟨X, hX_sub, hX_card, ?_⟩
  have hsub_filt : (S \ X).filter (fun y =>
      testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true) ⊆
      S.filter (fun y =>
        testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true) :=
    Finset.filter_subset_filter _ Finset.sdiff_subset
  have hacc_val : accCountOn X = ((S \ X).filter fun y =>
      testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card := by
    dsimp only [accCountOn]
    rw [dite_eq_left_of_eq_true (eq_true hX_pow)]
  rw [hacc_val] at hX_ge
  have hnat_ineq : S.card ≤ 2 * (F.m * ((S \ X).filter fun y =>
      testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card) := by
    have hm1 : 1 ≤ F.m := F.one_le_m
    omega
  have hreal_ineq : (S.card : ℝ) ≤ 2 * (F.m : ℝ) *
      (((S.filter fun y =>
        testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card : ℝ)) := by
    have h1 : (S.card : ℝ) ≤ 2 * ((F.m : ℝ) * (((S \ X).filter fun y =>
        testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card : ℝ)) := by
      exact_mod_cast hnat_ineq
    have h2 : (((S \ X).filter fun y =>
        testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card : ℝ) ≤
        ((S.filter fun y =>
          testerAccepts F ℓ L I seeds X (hX_sub.trans hS_yes) hX_card p' y = true).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_filt)
    have hm0 : (0 : ℝ) ≤ F.m := Nat.cast_nonneg _
    nlinarith
  have hm_pos : (0 : ℝ) < 2 * (F.m : ℝ) := by
    have : (0 : ℝ) < F.m := Nat.cast_pos.mpr F.one_le_m
    linarith
  rwa [div_le_iff₀ hm_pos, mul_comm]

end Papers.arxiv_2609_29302
