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

public import Papers.arxiv_2609_29302.RegionalDomination

import Papers.arxiv_2609_29302.AdviceSerializer
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Regional Collapse Theorem and Disjoint-Region Benchmark (`§3.4`, `arXiv:2609.29302`)

This module formalizes Section 3.4 of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Theorem 3.8 (`thm:regional` — Regional Collapse)**: Greedy deletion in `≤ 2 m (ℓ + 1)` rounds,
   polynomial-length advice synthesis (`PAdvice ⊆ PPoly`), and unique-satisfiability transfer yield
   `NP ⊆ P/poly` whenever `pNo - max(g, pYes * g + (1 - pYes) * c') ≥ η ≥ 1 / poly(ℓ)`, together
   with the one-NO specialization `thm_regional_one_no` (`pYes = 0`, `pNo ≥ c + η`).
2. **Remark 3.9 (`rem:disjoint` — Disjoint Regions Recover the Old Pool Threshold)**: For `m ≥ 2`
   pairwise disjoint nonempty regions, `g = 1 / m`, `c' = 1`, and `ρ = m / (2 * m - 1)`.
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM PaperLib
open scoped BigOperators

private abbrev TesterRec (F : RegionFamily) (ℓ : ℕ) : Type :=
  { X : Finset CircuitDesc // X ⊆ YesAt ℓ ∧ X.card = F.m - 1 }

private noncomputable def chooseGreedyPool (F : RegionFamily) (ℓ L : ℕ)
    (I : PruningTransformation) {J : ℕ} (hJ1 : 1 ≤ J)
    (seeds : Fin J → BitString (I.seedLen L))
    (hpad_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
      Q ⊆ YesAt ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ L)
    {p' σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlist_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m), Q ⊆ YesAt ℓ →
      let H_pad := (taggedGadget F ℓ Q hQ).padTo L
      ∀ hlen : H_pad.descLength = L,
        σ ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
            1).card : ℝ) / (J : ℝ))
    (hcond_dom : max F.g (σ * F.g + (1 - σ) * F.c') < p')
    (S : Finset CircuitDesc) (hS_yes : S ⊆ YesAt ℓ) (hS_big : 2 * F.m ≤ S.card) :
    TesterRec F ℓ :=
  let dom := lem_pooldom F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom S hS_yes hS_big
  let X := Classical.choose dom
  let hX_spec := Classical.choose_spec dom
  let hX_sub := Classical.choose hX_spec
  let hX_card := Classical.choose (Classical.choose_spec hX_spec)
  ⟨X, hX_sub.trans hS_yes, hX_card⟩

private theorem chooseGreedyPool_dom (F : RegionFamily) (ℓ L : ℕ)
    (I : PruningTransformation) {J : ℕ} (hJ1 : 1 ≤ J)
    (seeds : Fin J → BitString (I.seedLen L))
    (hpad_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
      Q ⊆ YesAt ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ L)
    {p' σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlist_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m), Q ⊆ YesAt ℓ →
      let H_pad := (taggedGadget F ℓ Q hQ).padTo L
      ∀ hlen : H_pad.descLength = L,
        σ ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
            1).card : ℝ) / (J : ℝ))
    (hcond_dom : max F.g (σ * F.g + (1 - σ) * F.c') < p')
    (S : Finset CircuitDesc) (hS_yes : S ⊆ YesAt ℓ) (hS_big : 2 * F.m ≤ S.card) :
    let tr :=
      chooseGreedyPool F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom S hS_yes hS_big
    (S.card : ℝ) / (2 * (F.m : ℝ)) ≤
      ((S.filter fun y =>
        testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true).card : ℝ) := by
  dsimp only [chooseGreedyPool]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (lem_pooldom F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom S hS_yes hS_big)))

private noncomputable def greedyTesterStep (F : RegionFamily) (ℓ L : ℕ)
    (I : PruningTransformation) {J : ℕ} (hJ1 : 1 ≤ J)
    (seeds : Fin J → BitString (I.seedLen L))
    (hpad_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
      Q ⊆ YesAt ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ L)
    {p' σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlist_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m), Q ⊆ YesAt ℓ →
      let H_pad := (taggedGadget F ℓ Q hQ).padTo L
      ∀ hlen : H_pad.descLength = L,
        σ ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
            1).card : ℝ) / (J : ℝ))
    (hcond_dom : max F.g (σ * F.g + (1 - σ) * F.c') < p')
    (state : Finset CircuitDesc × List (TesterRec F ℓ)) :
    Finset CircuitDesc × List (TesterRec F ℓ) :=
  @dite _ (state.1 ⊆ YesAt ℓ ∧ 2 * F.m ≤ state.1.card) (Classical.propDecidable _)
    (fun hbig =>
      let tr := chooseGreedyPool F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom
        state.1 hbig.1 hbig.2
      (state.1.filter fun y => !(testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y),
        tr :: state.2))
    (fun _ => state)

private theorem exists_greedy_testers (F : RegionFamily) (ℓ L : ℕ)
    (I : PruningTransformation) {J : ℕ} (hJ1 : 1 ≤ J)
    (seeds : Fin J → BitString (I.seedLen L))
    (hpad_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m),
      Q ⊆ YesAt ℓ → (taggedGadget F ℓ Q hQ).descLength ≤ L)
    {p' σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlist_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = F.m), Q ⊆ YesAt ℓ →
      let H_pad := (taggedGadget F ℓ Q hQ).padTo L
      ∀ hlen : H_pad.descLength = L,
        σ ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
          (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
            1).card : ℝ) / (J : ℝ))
    (hcond_dom : max F.g (σ * F.g + (1 - σ) * F.c') < p') :
    ∃ (residual : Finset CircuitDesc) (testers : List (TesterRec F ℓ)),
      residual ⊆ YesAt ℓ ∧
      residual.card < 2 * F.m ∧
      testers.length ≤ 2 * F.m * (ℓ + 1) ∧
      (∀ y ∈ YesAt ℓ, y ∈ residual ∨ ∃ tr ∈ testers,
        testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true) := by
  classical
  have hgreedy_inv : ∀ t : ℕ,
      (((greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
          (YesAt ℓ, [])).1 ⊆ YesAt ℓ) ∧
      (((greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
          (YesAt ℓ, [])).2.length ≤ t) ∧
      (∀ y ∈ YesAt ℓ,
        y ∈ ((greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
            (YesAt ℓ, [])).1 ∨
        ∃ tr ∈ ((greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
            (YesAt ℓ, [])).2,
          testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true) ∧
      (2 * F.m ≤ ((greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
          (YesAt ℓ, [])).1.card →
        (((greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
            (YesAt ℓ, [])).1.card : ℝ) ≤
          Real.exp (-(t : ℝ) / (2 * (F.m : ℝ))) * ((YesAt ℓ).card : ℝ)) := by
    intro t
    induction t with
    | zero =>
      rw [Function.iterate_zero, id_eq]
      refine ⟨subset_rfl, Nat.zero_le _, fun _ h => .inl h, fun _ => ?_⟩
      simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      generalize
        (greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[t]
          (YesAt ℓ, []) = st at ih ⊢
      obtain ⟨hsub_t, hlen_t, hcov_t, hshr_t⟩ := ih
      rw [greedyTesterStep]
      by_cases hbig : st.1 ⊆ YesAt ℓ ∧ 2 * F.m ≤ st.1.card
      · rw [dite_eq_left_of_eq_true (eq_true hbig)]
        dsimp only
        have hX_dom := chooseGreedyPool_dom F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes
          hcond_dom st.1 hbig.1 hbig.2
        dsimp only at hX_dom
        set tr := chooseGreedyPool F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom
          st.1 hbig.1 hbig.2
        refine ⟨(Finset.filter_subset _ _).trans hsub_t, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro y hy
          rcases hcov_t y hy with hy_in | ⟨tr', htr_mem, htr_acc⟩
          · by_cases hacc : testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true
            · exact .inr ⟨tr, List.mem_cons_self, hacc⟩
            · left
              exact Finset.mem_filter.mpr ⟨hy_in, by simpa using hacc⟩
          · exact .inr ⟨tr', List.mem_cons_of_mem _ htr_mem, htr_acc⟩
        · intro _
          have hpart := Finset.card_filter_add_card_filter_not (s := st.1) (fun y =>
            testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true)
          have hrem_le : ((st.1.filter fun y =>
              !testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y).card : ℝ) ≤
              (1 - 1 / (2 * (F.m : ℝ))) * (st.1.card : ℝ) := by
            have hpartR : ((st.1.filter fun y =>
                testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true).card : ℝ) +
                ((st.1.filter fun y =>
                  !testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y).card : ℝ) =
                (st.1.card : ℝ) := by
              have hcongr : (st.1.filter fun y =>
                  (!(testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y)) = true) =
                  st.1.filter fun y =>
                    ¬ (testerAccepts F ℓ L I seeds tr.1 tr.2.1 tr.2.2 p' y = true) :=
                Finset.filter_congr fun y _ => by simp
              rw [hcongr]
              exact_mod_cast hpart
            have hring : (1 - 1 / (2 * (F.m : ℝ))) * (st.1.card : ℝ) =
                (st.1.card : ℝ) - (st.1.card : ℝ) / (2 * (F.m : ℝ)) := by ring
            linarith
          have hexp1 : 1 - 1 / (2 * (F.m : ℝ)) ≤ Real.exp (-(1 / (2 * (F.m : ℝ)))) := by
            linarith [Real.add_one_le_exp (-(1 / (2 * (F.m : ℝ))))]
          calc _ ≤ (1 - 1 / (2 * (F.m : ℝ))) * (st.1.card : ℝ) := hrem_le
            _ ≤ Real.exp (-(1 / (2 * (F.m : ℝ)))) *
                  (Real.exp (-(t : ℝ) / (2 * (F.m : ℝ))) * ((YesAt ℓ).card : ℝ)) :=
                mul_le_mul hexp1 (hshr_t hbig.2) (Nat.cast_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * (F.m : ℝ))) * ((YesAt ℓ).card : ℝ) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
      · rw [dite_eq_right_of_eq_false (eq_false hbig)]
        refine ⟨hsub_t, hlen_t.trans (Nat.le_succ t), hcov_t, fun hcard => ?_⟩
        exact absurd ⟨hsub_t, hcard⟩ hbig
  let T_rounds := 2 * F.m * (ℓ + 1)
  have hfin := hgreedy_inv T_rounds
  generalize
    (greedyTesterStep F ℓ L I hJ1 seeds hpad_yes hσ0 hσ1 hlist_yes hcond_dom)^[T_rounds]
      (YesAt ℓ, []) = finalState at hfin
  obtain ⟨hsub_fin, hlen_fin, hcov_fin, hshr_fin⟩ := hfin
  refine ⟨finalState.1, finalState.2, hsub_fin, ?_, hlen_fin, hcov_fin⟩
  by_contra! hge_2m
  have hle_exp := hshr_fin hge_2m
  have hm_ne : (F.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt F.one_le_m)
  have hexp_arg : -(T_rounds : ℝ) / (2 * (F.m : ℝ)) = -((ℓ : ℝ) + 1) := by
    dsimp only [T_rounds]
    push_cast
    field_simp [hm_ne]
  rw [hexp_arg] at hle_exp
  have hyes_card : ((YesAt ℓ).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have : (YesAt ℓ).card ≤ 2 ^ ℓ :=
      (Finset.card_le_card fun E hE =>
        mem_circuitDescsOfLength.mpr (mem_YesAt.mp hE).1).trans (card_circuitDescsOfLength_le ℓ)
    exact_mod_cast this
  have h2_exp : (2 : ℝ) ^ ℓ ≤ Real.exp (ℓ : ℝ) := by
    calc (2 : ℝ) ^ ℓ ≤ (Real.exp 1) ^ ℓ :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) ℓ
      _ = Real.exp (ℓ : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hlt_one : (finalState.1.card : ℝ) < 1 := by
    calc (finalState.1.card : ℝ)
        ≤ Real.exp (-((ℓ : ℝ) + 1)) * (2 : ℝ) ^ ℓ :=
          hle_exp.trans (mul_le_mul_of_nonneg_left hyes_card (Real.exp_pos _).le)
      _ ≤ Real.exp (-((ℓ : ℝ) + 1)) * Real.exp (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_left h2_exp (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos_card : (2 : ℝ) ≤ (finalState.1.card : ℝ) := by
    have := F.one_le_m
    have : 2 ≤ finalState.1.card := by omega
    exact_mod_cast this
  linarith

/-- **Theorem 3.8 (`thm:regional` — Regional Collapse)**: Let `F : ℕ → RegionFamily` have tag
dimension, number of regions, and `2 ^ s_max` polynomially bounded in `ℓ`, and let `L : ℕ → ℕ` be a
polynomially bounded padding length eventually accommodating all length-`ℓ` gadgets of `F ℓ`.
Suppose `I : PruningTransformation` achieves isolation probability at least `pNo ℓ ∈ [0, 1]` on
every one-NO padded gadget and `pYes ℓ ∈ [0, 1]` on every all-YES padded gadget at length `L ℓ`. If
eventually `pNo ℓ - max (F ℓ).g (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c') ≥ η ℓ` for an
inverse-polynomially bounded-below margin `η`, then `NP encBits ⊆ PPolyOn encBits`. -/
theorem thm_regional (F : ℕ → RegionFamily)
    (hd_poly : PolynomiallyBounded fun ℓ => (F ℓ).d)
    (hm_poly : PolynomiallyBounded fun ℓ => (F ℓ).m)
    (hsMax_poly : PolynomiallyBounded fun ℓ => 2 ^ (F ℓ).sMax)
    (L : ℕ → ℕ) (hL_poly : PolynomiallyBounded L)
    (I : PruningTransformation)
    (pNo pYes η : ℕ → ℝ)
    (hη_inv : IsEventuallyInvPolyBoundedBelow η)
    (heventual : ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      ℓ ≤ L ℓ ∧
      (∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m),
        Q ⊆ circuitDescsOfLength ℓ → (taggedGadget (F ℓ) ℓ Q hQ).descLength ≤ L ℓ) ∧
      0 ≤ pNo ℓ ∧ pNo ℓ ≤ 1 ∧
      0 ≤ pYes ℓ ∧ pYes ℓ ≤ 1 ∧
      (∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m), IsOneNoPool (F ℓ) ℓ Q →
        pNo ℓ ≤ I.isolationProb ((taggedGadget (F ℓ) ℓ Q hQ).padTo (L ℓ))) ∧
      (∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m), Q ⊆ YesAt ℓ →
        pYes ℓ ≤ I.isolationProb ((taggedGadget (F ℓ) ℓ Q hQ).padTo (L ℓ))) ∧
      η ℓ ≤ pNo ℓ - max (F ℓ).g (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c')) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  classical
  obtain ⟨k_η, ℓ₁, hη_ge⟩ := hη_inv
  obtain ⟨ℓ₀, hev⟩ := heventual
  set ℓ_start := max ℓ₀ ℓ₁
  have hex_adv : ∀ ℓ : ℕ,
      ∃ data : AdviceData,
        (ℓ ≥ ℓ_start →
          data.1.length ≤ 2 * (F ℓ).m ∧
          (∀ w ∈ data.1, w.length = ℓ) ∧
          data.2.2.1.1 = L ℓ ∧
          data.2.2.1.2.1 = (F ℓ).d ∧
          data.2.2.1.2.2 ≤ Nat.ceil (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) + 1 ∧
          data.2.2.2.1 = (I.circuit (L ℓ)).code ∧
          data.2.2.2.2.1.length ≤
            Nat.ceil (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) + 1 ∧
          (∀ s ∈ data.2.2.2.2.1, s.length = I.seedLen (L ℓ)) ∧
          data.2.2.2.2.2.1.1.length = (F ℓ).m ∧
          (∀ row ∈ data.2.2.2.2.2.1.1, row.length ≤ (F ℓ).d ∧
            ∀ eqP ∈ row, eqP.1.length = (F ℓ).d) ∧
          data.2.2.2.2.2.1.2.length = (F ℓ).m ∧
          (∀ rlist ∈ data.2.2.2.2.2.1.2, rlist.length ≤ 2 ^ (F ℓ).sMax ∧
            ∀ tBits ∈ rlist, tBits.length = (F ℓ).d) ∧
          data.2.2.2.2.2.2.length ≤ 2 * (F ℓ).m * (ℓ + 1) ∧
          (∀ X_p ∈ data.2.2.2.2.2.2, X_p.length = (F ℓ).m - 1 ∧
            ∀ p ∈ X_p, p.1.length = ℓ ∧ p.2.length = ℓ)) ∧
        (∀ y ∈ YesAt ℓ, verifyRegionalAdvice (encAdviceData data) (encCircuitDesc y) = true) ∧
        (∀ y ∈ NoAt ℓ, verifyRegionalAdvice (encAdviceData data) (encCircuitDesc y) = false) := by
    intro ℓ
    by_cases hlarge : ℓ ≥ ℓ_start
    · have hℓ₀ : ℓ ≥ ℓ₀ := (le_max_left ℓ₀ ℓ₁).trans hlarge
      have hℓ₁ : ℓ ≥ ℓ₁ := (le_max_right ℓ₀ ℓ₁).trans hlarge
      obtain ⟨_, hpad_all, hpNo0, hpNo1, hpYes0, hpYes1, hNo_prob, hYes_prob, hmargin⟩ :=
        hev ℓ hℓ₀
      have hη_pos : (1 : ℝ) / (((ℓ : ℝ) + 1) ^ k_η) ≤ η ℓ := hη_ge ℓ hℓ₁
      set γ := η ℓ / 3
      have hγ_pos : 0 < γ := by
        dsimp only [γ]
        have : (0 : ℝ) < (1 : ℝ) / (((ℓ : ℝ) + 1) ^ k_η) := by positivity
        linarith
      let J := poolListLength (L ℓ) γ
      obtain ⟨seeds, hseeds⟩ : ∃ seeds : Fin J → BitString (I.seedLen (L ℓ)),
          ∀ (H : CircuitDesc) (hHL : H.descLength = L ℓ),
            I.isolationProb H - γ ≤
              (((Finset.univ : Finset (Fin J)).filter fun r =>
                (I.solSetOn H (seeds r ∘ Fin.cast (congrArg I.seedLen hHL))).card = 1).card : ℝ) /
                (J : ℝ) :=
        exists_fixed_seed_list I (L ℓ) hγ_pos
      have hJ1 : 1 ≤ J := one_le_poolListLength (L ℓ) γ
      have hJ_bound : J ≤ Nat.ceil (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) + 1 := by
        dsimp only [J]
        rw [poolListLength_eq_ceil_add_one]
        refine Nat.add_le_add_right (Nat.ceil_le.mpr ?_) 1
        have hγ2_ge : (1 : ℝ) / (9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) ≤ γ ^ 2 := by
          have h1 : (1 : ℝ) / (3 * (((ℓ : ℝ) + 1) ^ k_η)) ≤ γ := by
            dsimp only [γ]
            rw [div_mul_eq_div_div_swap]
            linarith
          calc (1 : ℝ) / (9 * (((ℓ : ℝ) + 1) ^ (2 * k_η)))
              = ((1 : ℝ) / (3 * (((ℓ : ℝ) + 1) ^ k_η))) ^ 2 := by
                rw [mul_comm 2 k_η, pow_mul]
                ring
            _ ≤ γ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_le_iff₀ (sq_pos_of_pos hγ_pos)]
        calc ((L ℓ : ℝ) + 1)
            = (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) *
                ((1 : ℝ) / (9 * (((ℓ : ℝ) + 1) ^ (2 * k_η)))) := by
              field_simp
          _ ≤ (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) * γ ^ 2 :=
              mul_le_mul_of_nonneg_left hγ2_ge (by positivity)
          _ ≤ (Nat.ceil (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) : ℝ) * γ ^ 2 :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg γ)
      set p' := pNo ℓ - γ
      set σ := max (pYes ℓ - γ) 0
      have hcond_dom : max (F ℓ).g (σ * (F ℓ).g + (1 - σ) * (F ℓ).c') < p' := by
        have hg_b := (F ℓ).g_bounds
        have hc_b := (F ℓ).c'_bounds
        have hdiff_σ : 0 ≤ pYes ℓ - σ ∧ pYes ℓ - σ ≤ γ := by
          dsimp only [σ]
          by_cases hpy : γ ≤ pYes ℓ
          · rw [max_eq_left (by linarith)]
            exact ⟨by linarith, by linarith⟩
          · rw [max_eq_right (by linarith)]
            exact ⟨by linarith, by linarith⟩
        have haff_diff : σ * (F ℓ).g + (1 - σ) * (F ℓ).c' ≤
            (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c') + γ := by
          have heq : (σ * (F ℓ).g + (1 - σ) * (F ℓ).c') -
              (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c') =
              (pYes ℓ - σ) * ((F ℓ).c' - (F ℓ).g) := by ring
          have hle1 : (F ℓ).c' - (F ℓ).g ≤ 1 := by linarith
          nlinarith
        have hmax_le : max (F ℓ).g (σ * (F ℓ).g + (1 - σ) * (F ℓ).c') ≤
            max (F ℓ).g (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c') + γ :=
          max_le (by linarith [le_max_left (F ℓ).g (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c')])
            (by linarith [le_max_right (F ℓ).g (pYes ℓ * (F ℓ).g + (1 - pYes ℓ) * (F ℓ).c')])
        dsimp only [p', γ] at hmax_le hγ_pos ⊢
        linarith
      have hpad_no : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m),
          IsOneNoPool (F ℓ) ℓ Q → (taggedGadget (F ℓ) ℓ Q hQ).descLength ≤ L ℓ := by
        rintro Q hQ ⟨X, y, hXy, _, hyn, rfl⟩
        refine hpad_all (insert y X) hQ fun z hz => ?_
        rcases Finset.mem_insert.mp hz with rfl | hzX
        · exact mem_circuitDescsOfLength.mpr (mem_NoAt.mp hyn).1
        · exact mem_circuitDescsOfLength.mpr (mem_YesAt.mp (hXy hzX)).1
      have hpad_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m),
          Q ⊆ YesAt ℓ → (taggedGadget (F ℓ) ℓ Q hQ).descLength ≤ L ℓ := by
        intro Q hQ hQy
        exact hpad_all Q hQ fun z hz => mem_circuitDescsOfLength.mpr (mem_YesAt.mp (hQy hz)).1
      have hlist_no : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m), IsOneNoPool (F ℓ) ℓ Q →
          let H_pad := (taggedGadget (F ℓ) ℓ Q hQ).padTo (L ℓ)
          ∀ hlen : H_pad.descLength = L ℓ,
            p' ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
              (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
                1).card : ℝ) / (J : ℝ) := by
        intro Q hQ hno H_pad hlen
        exact (sub_le_sub_right (hNo_prob Q hQ hno) γ).trans (hseeds H_pad hlen)
      have hlist_yes : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m), Q ⊆ YesAt ℓ →
          let H_pad := (taggedGadget (F ℓ) ℓ Q hQ).padTo (L ℓ)
          ∀ hlen : H_pad.descLength = L ℓ,
            σ ≤ (((Finset.univ : Finset (Fin J)).filter fun r =>
              (I.solSetOn H_pad (seeds r ∘ Fin.cast (congrArg I.seedLen hlen))).card =
                1).card : ℝ) / (J : ℝ) := by
        intro Q hQ hyes H_pad hlen
        exact max_le ((sub_le_sub_right (hYes_prob Q hQ hyes) γ).trans (hseeds H_pad hlen))
          (by positivity)
      obtain ⟨residual, testers, hsub_fin, hcard_fin_lt, hlen_fin, hcov_fin⟩ :=
        exists_greedy_testers (F ℓ) ℓ (L ℓ) I hJ1 seeds hpad_yes
          (le_max_right (pYes ℓ - γ) 0) (max_le (by linarith) zero_le_one) hlist_yes hcond_dom
      let residualWords : List (List Bool) := residual.toList.map encCircuitDesc
      let thresh : ℕ := Nat.ceil (p' * (J : ℝ))
      have hthresh_le : thresh ≤ J := by
        dsimp only [thresh]
        refine Nat.ceil_le.mpr ?_
        have hp'_le1 : p' ≤ 1 := by dsimp only [p']; linarith
        nlinarith [show (0 : ℝ) ≤ J from Nat.cast_nonneg J]
      let seedWords : List (List Bool) := (List.finRange J).map fun r => List.ofFn (seeds r)
      let familyPres : List (List (List Bool × Bool)) :=
        (List.finRange (F ℓ).m).map fun i =>
          (List.finRange ((F ℓ).codim i)).map fun a =>
            (List.ofFn (fun u => decide ((F ℓ).lam i a (Pi.single u 1) = 1)),
              decide ((F ℓ).beta i a = 1))
      let regionTagLists : List (List (List Bool)) :=
        (List.finRange (F ℓ).m).map fun j =>
          ((F ℓ).regionFinset j).toList.map fun tF2 =>
            List.ofFn ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2)
      let testersListClean : List (List (List Bool × List Bool)) :=
        testers.map fun tr =>
          (tr.1.sort (· ≤ ·)).attach.map fun E_sub =>
            (encCircuitDesc E_sub.1,
              List.ofFn (normWitness E_sub.1
                (tr.2.1 ((Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp E_sub.2))))
      let data : AdviceData :=
        (residualWords, false, (L ℓ, (F ℓ).d, thresh), (I.circuit (L ℓ)).code,
          seedWords, (familyPres, regionTagLists), testersListClean)
      have hrun_eq : ∀ (tr : TesterRec (F ℓ) ℓ) (y : CircuitDesc), y.descLength = ℓ →
          let X_pairs := (tr.1.sort (· ≤ ·)).attach.map fun E_sub =>
            (encCircuitDesc E_sub.1,
              List.ofFn (normWitness E_sub.1
                (tr.2.1 ((Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp E_sub.2))))
          runRawTester (L ℓ) (F ℓ).d thresh (I.circuit (L ℓ)).code seedWords
            familyPres regionTagLists X_pairs (encCircuitDesc y) =
          testerAccepts (F ℓ) ℓ (L ℓ) I seeds tr.1 tr.2.1 tr.2.2 p' y := by
        intro tr y hy_len X_pairs
        have hfst_X : X_pairs.map Prod.fst = (tr.1.sort (· ≤ ·)).map encCircuitDesc :=
          List.ext_getElem (by simp [X_pairs]) fun _ _ _ => by simp [X_pairs]
        by_cases hyX : y ∈ tr.1
        · have hany_true : (X_pairs.map Prod.fst).any (· == encCircuitDesc y) = true := by
            rw [hfst_X, List.any_eq_true]
            exact ⟨encCircuitDesc y,
              List.mem_map_of_mem ((Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mpr hyX),
              beq_self_eq_true _⟩
          rw [runRawTester_of_any_eq_true _ _ _ _ _ _ _ _ hany_true,
            testerAccepts_of_mem _ _ _ _ _ _ _ _ _ hyX]
        · have hany_false : (X_pairs.map Prod.fst).any (· == encCircuitDesc y) = false := by
            rw [hfst_X, List.any_eq_false]
            intro w hw
            obtain ⟨E, hE_mem, rfl⟩ := List.mem_map.mp hw
            rw [beq_iff_eq]
            intro heq
            exact hyX (encCircuitDesc.injective heq ▸
              (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp hE_mem)
          rw [runRawTester_of_any_eq_false _ _ _ _ _ _ _ _ hany_false,
            testerAccepts_of_notMem _ _ _ _ _ _ _ _ _ hyX]
          dsimp only
          set Q := insert y tr.1
          have hQ_card : Q.card = (F ℓ).m := by
            rw [Finset.card_insert_of_notMem hyX, tr.2.2]
            have := (F ℓ).one_le_m
            omega
          set Q_list := Q.sort (· ≤ ·)
          have hy_mem_Qlist : y ∈ Q_list :=
            (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mpr (Finset.mem_insert_self y tr.1)
          let j_fin : Fin (F ℓ).m := ⟨Q_list.idxOf y,
            (List.idxOf_lt_length_iff.mpr hy_mem_Qlist).trans_eq
              ((Finset.length_sort _).trans hQ_card)⟩
          set y_rank := ofBits (encCircuitDesc y ++ [true])
          have hy_rank_eq : y_rank = y.rank := (CircuitDesc.rank_eq_ofBits y).symm
          set before := X_pairs.filter fun p => decide (ofBits (p.1 ++ [true]) < y_rank)
          set after := X_pairs.filter fun p => decide (y_rank < ofBits (p.1 ++ [true]))
          let members (i : Fin (F ℓ).m) : CircuitDesc :=
            Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm)
          have hij_yes : ∀ i : Fin (F ℓ).m, i ≠ j_fin → members i ∈ YesAt ℓ := by
            intro i hij
            have hmem_Q : members i ∈ Q :=
              (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp (List.getElem_mem _)
            rcases Finset.mem_insert.mp hmem_Q with heq | hmemX
            · exfalso; apply hij; apply Fin.ext
              dsimp only [j_fin, members] at heq ⊢
              rw [← heq]
              exact (List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) i.val _).symm
            · exact tr.2.1 hmemX
          let w_vec : Fin (F ℓ).m → BitString ℓ := fun i =>
            if h : i = j_fin then 0 else normWitness (members i) (hij_yes i h)
          have hQ_pairs_eq :
              before ++ [(encCircuitDesc y, List.replicate (encCircuitDesc y).length false)] ++
                after =
              (List.finRange (F ℓ).m).map fun i =>
                (encCircuitDesc (members i), List.ofFn (w_vec i)) := by
            let keyFn (p : List Bool × List Bool) : ℕ := ofBits (p.1 ++ [true])
            have : Std.Irrefl (fun p₁ p₂ : List Bool × List Bool => keyFn p₁ < keyFn p₂) :=
              ⟨fun _ => lt_irrefl _⟩
            have hX_pw : X_pairs.Pairwise (fun p₁ p₂ => keyFn p₁ < keyFn p₂) := by
              dsimp only [X_pairs]
              refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
              simp only [List.length_map, List.length_attach] at hi hj
              simp only [List.getElem_map, List.getElem_attach, keyFn,
                ← CircuitDesc.rank_eq_ofBits]
              exact lt_of_le_of_ne
                ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort tr.1 (· ≤ ·))) i j hi hj hij)
                (CircuitDesc.rank_injective.ne
                  ((List.pairwise_iff_getElem.mp (Finset.sort_nodup tr.1 (· ≤ ·))) i j hi hj hij))
            have hlhs_pw : (before ++
                [(encCircuitDesc y, List.replicate (encCircuitDesc y).length false)] ++
                after).Pairwise (fun p₁ p₂ => keyFn p₁ < keyFn p₂) := by
              rw [List.append_assoc, List.pairwise_append]
              refine ⟨hX_pw.filter _, List.pairwise_cons.mpr ⟨fun b hb => ?_, hX_pw.filter _⟩,
                fun a ha b hb => ?_⟩
              · exact of_decide_eq_true (List.mem_filter.mp hb).2
              · have ha_lt : keyFn a < y_rank := of_decide_eq_true (List.mem_filter.mp ha).2
                rcases List.mem_cons.mp hb with rfl | hb_after
                · exact ha_lt
                · exact ha_lt.trans (of_decide_eq_true (List.mem_filter.mp hb_after).2)
            have hrhs_pw : ((List.finRange (F ℓ).m).map fun i =>
                (encCircuitDesc (members i), List.ofFn (w_vec i))).Pairwise
                (fun p₁ p₂ => keyFn p₁ < keyFn p₂) := by
              refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
              simp only [List.length_map, List.length_finRange] at hi hj
              have hi' : i < Q_list.length :=
                hi.trans_eq ((Finset.length_sort _).trans hQ_card).symm
              have hj' : j < Q_list.length :=
                hj.trans_eq ((Finset.length_sort _).trans hQ_card).symm
              simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, keyFn, members,
                ← CircuitDesc.rank_eq_ofBits]
              exact lt_of_le_of_ne
                ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort Q (· ≤ ·))) i j hi' hj' hij)
                (CircuitDesc.rank_injective.ne
                  ((List.pairwise_iff_getElem.mp (Finset.sort_nodup Q (· ≤ ·))) i j hi' hj' hij))
            refine List.Pairwise.eq_of_mem_iff hlhs_pw hrhs_pw fun p => ?_
            simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange,
              true_and]
            constructor
            · rintro ((hp_bef | rfl) | hp_aft)
              · have hpX := (List.mem_filter.mp hp_bef).1
                obtain ⟨⟨E, hE_sort⟩, _, rfl⟩ := List.mem_map.mp hpX
                have hE_Q : E ∈ Q_list :=
                  (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mpr
                    (Finset.mem_insert_of_mem
                      ((Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp hE_sort))
                obtain ⟨idx, hidx, hE_get⟩ := List.getElem_of_mem hE_Q
                let i : Fin (F ℓ).m := ⟨idx,
                  hidx.trans_eq ((Finset.length_sort _).trans hQ_card)⟩
                have hij : i ≠ j_fin := by
                  intro heq
                  have hidx_eq : idx = j_fin.val := congrArg Fin.val heq
                  have : E = y := hE_get.symm.trans (by
                    simp only [j_fin] at hidx_eq
                    subst hidx_eq
                    exact List.getElem_idxOf _)
                  exact hyX (this ▸ (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp hE_sort)
                refine ⟨i, Prod.ext (congrArg encCircuitDesc hE_get) ?_⟩
                dsimp only [w_vec, members, i]
                rw [dite_eq_right_of_eq_false (eq_false hij)]
                congr 1
                generalize_proofs pf1 pf2
                revert pf1 pf2
                rw [hE_get]
                intro _ _; rfl
              · have hmj : members j_fin = y := List.getElem_idxOf _
                refine ⟨j_fin, Prod.ext (congrArg encCircuitDesc hmj) ?_⟩
                dsimp only [w_vec]
                rw [dite_eq_left_of_eq_true (eq_true rfl), y.length_encCircuitDesc, hy_len]
                exact List.ext_getElem (by simp) fun _ _ _ => by simp; rfl
              · have hpX := (List.mem_filter.mp hp_aft).1
                obtain ⟨⟨E, hE_sort⟩, _, rfl⟩ := List.mem_map.mp hpX
                have hE_Q : E ∈ Q_list :=
                  (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mpr
                    (Finset.mem_insert_of_mem
                      ((Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp hE_sort))
                obtain ⟨idx, hidx, hE_get⟩ := List.getElem_of_mem hE_Q
                let i : Fin (F ℓ).m := ⟨idx,
                  hidx.trans_eq ((Finset.length_sort _).trans hQ_card)⟩
                have hij : i ≠ j_fin := by
                  intro heq
                  have hidx_eq : idx = j_fin.val := congrArg Fin.val heq
                  have : E = y := hE_get.symm.trans (by
                    simp only [j_fin] at hidx_eq
                    subst hidx_eq
                    exact List.getElem_idxOf _)
                  exact hyX (this ▸ (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp hE_sort)
                refine ⟨i, Prod.ext (congrArg encCircuitDesc hE_get) ?_⟩
                dsimp only [w_vec, members, i]
                rw [dite_eq_right_of_eq_false (eq_false hij)]
                congr 1
                generalize_proofs pf1 pf2
                revert pf1 pf2
                rw [hE_get]
                intro _ _; rfl
            · rintro ⟨i, rfl⟩
              by_cases hij : i = j_fin
              · subst hij
                left; right
                have hmj : members j_fin = y := List.getElem_idxOf _
                refine Prod.ext (congrArg encCircuitDesc hmj) ?_
                dsimp only [w_vec]
                rw [dite_eq_left_of_eq_true (eq_true rfl), y.length_encCircuitDesc, hy_len]
                exact List.ext_getElem (by simp) fun _ _ _ => by simp; rfl
              · have hmem_Q : members i ∈ Q :=
                  (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp (List.getElem_mem _)
                have hmem_X : members i ∈ tr.1 := by
                  rcases Finset.mem_insert.mp hmem_Q with heq | hmemX
                  · exfalso; apply hij; apply Fin.ext
                    dsimp only [j_fin, members] at heq ⊢
                    rw [← heq]
                    exact (List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) i.val _).symm
                  · exact hmemX
                have hmem_Xsort : members i ∈ tr.1.sort (· ≤ ·) :=
                  (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mpr hmem_X
                have hp_in_X : (encCircuitDesc (members i), List.ofFn (w_vec i)) ∈ X_pairs := by
                  dsimp only [X_pairs, w_vec]
                  rw [dite_eq_right_of_eq_false (eq_false hij)]
                  exact List.mem_map.mpr ⟨⟨members i, hmem_Xsort⟩, List.mem_attach _ _, rfl⟩
                have hne_rank : keyFn (encCircuitDesc (members i), List.ofFn (w_vec i)) ≠
                    y_rank := by
                  dsimp only [keyFn]
                  rw [← CircuitDesc.rank_eq_ofBits, hy_rank_eq]
                  intro hr
                  have heq := CircuitDesc.rank_injective hr
                  exact hyX (heq ▸ hmem_X)
                rcases lt_or_gt_of_ne hne_rank with hlt | hgt
                · left; left
                  exact List.mem_filter.mpr ⟨hp_in_X, decide_eq_true hlt⟩
                · right
                  exact List.mem_filter.mpr ⟨hp_in_X, decide_eq_true hgt⟩
          have hj_len : before.length = j_fin.val := by
            have hget_lhs : (before ++
                [(encCircuitDesc y, List.replicate (encCircuitDesc y).length false)] ++
                after)[before.length]? =
                some (encCircuitDesc y, List.replicate (encCircuitDesc y).length false) := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
              simp
            have hlt_m : before.length < (F ℓ).m := by
              have hlen_eq := congrArg List.length hQ_pairs_eq
              simp only [List.length_append, List.length_singleton, List.length_map,
                List.length_finRange] at hlen_eq
              omega
            have hget_rhs := congrArg (fun l => l[before.length]?) hQ_pairs_eq
            rw [hget_lhs, List.getElem?_eq_getElem (by simp [hlt_m])] at hget_rhs
            simp only [Option.some.injEq, List.getElem_map, List.getElem_finRange,
              Prod.mk.injEq] at hget_rhs
            have hmem_eq := encCircuitDesc.injective hget_rhs.1
            simp only [j_fin, members, Fin.val_cast] at hmem_eq ⊢
            rw [hmem_eq]
            exact (List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) before.length _).symm
          have hℓ_eq : (encCircuitDesc y).length = ℓ := hy_len
          rw [hQ_pairs_eq, hj_len, hℓ_eq]
          have hmap_fst : ((List.finRange (F ℓ).m).map fun i =>
              (encCircuitDesc (members i), List.ofFn (w_vec i))).map Prod.fst =
              (List.finRange (F ℓ).m).map fun i => encCircuitDesc (members i) := by
            rw [List.map_map]; rfl
          rw [hmap_fst, rawPaddedGadgetWord_eq (F ℓ) ℓ (L ℓ) members]
          have hrlist_j : regionTagLists.getD j_fin.val [] =
              ((F ℓ).regionFinset j_fin).toList.map fun tF2 =>
                List.ofFn ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2) := by
            dsimp only [regionTagLists]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j_fin.isLt]),
              Option.getD_some]
            simp
          rw [hrlist_j, rawDesignatedRegionWords_eq (F ℓ) ℓ j_fin members w_vec]
          set H_pad := (taggedGadget (F ℓ) ℓ Q hQ_card).padTo (L ℓ)
          have hHpad_def : (taggedGadgetOfTuple (F ℓ) ℓ members).padTo (L ℓ) = H_pad := rfl
          rw [hHpad_def]
          have hHpad_len : H_pad.descLength = L ℓ := by
            refine CircuitDesc.descLength_padTo (hpad_all Q hQ_card fun z hz => ?_)
            rcases Finset.mem_insert.mp hz with rfl | hzX
            · exact mem_circuitDescsOfLength.mpr hy_len
            · exact mem_circuitDescsOfLength.mpr (mem_YesAt.mp (tr.2.1 hzX)).1
          have hiso_eq : (seedWords.countP fun seed =>
              let outWord := Complexity.evalCircuitOutputs (I.circuit (L ℓ)).code
                (encCircuitDesc H_pad ++ seed)
              decide (((((F ℓ).regionFinset j_fin).toList.map fun tF2 =>
                let t := (BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2
                List.ofFn (assembleGadgetPoint t (chiDesignated (F ℓ) j_fin w_vec t))).countP
                  fun zBits => evalRawDescAt outWord zBits) = 1)) =
              ((Finset.univ : Finset (Fin J)).filter fun r =>
                (I.solSetOn H_pad
                  (seeds r ∘ Fin.cast (congrArg I.seedLen hHpad_len)) ∩
                  designatedRegion (F ℓ) j_fin w_vec).card = 1).card := by
            dsimp only [seedWords]
            rw [List.countP_map]
            have hfin_cnt : ∀ P : Fin J → Bool,
                (List.finRange J).countP P =
                  ((Finset.univ : Finset (Fin J)).filter fun r => P r = true).card := by
              intro P
              rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
                ((List.nodup_finRange J).filter P)]
              congr 1
              ext r
              simp
            rw [hfin_cnt]
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              decide_eq_true_eq]
            set seed_cast := seeds r ∘ Fin.cast (congrArg I.seedLen hHpad_len)
            have hout_gen : ∀ (L' : ℕ) (hL' : H_pad.descLength = L')
                (sr : BitString (I.seedLen L')),
                Complexity.evalCircuitOutputs (I.circuit L').code
                  (encCircuitDesc H_pad ++ List.ofFn sr) =
                encCircuitDesc (I.apply H_pad (sr ∘ Fin.cast (congrArg I.seedLen hL'))) := by
              rintro _ rfl sr
              rw [I.encCircuitDesc_apply, I.rawOut_eq_ofFn]
              simp only [Fin.cast_refl, Function.comp_id]
              have happ_eq : encCircuitDesc H_pad ++ List.ofFn sr =
                  List.ofFn (Fin.append
                    (fun i : Fin H_pad.descLength =>
                      (encCircuitDesc H_pad)[i.val]'(i.isLt)) sr) := by
                rw [List.ofFn_fin_append]
                congr 1
                exact H_pad.ofFn_getElem_encCircuitDesc.symm
              rw [happ_eq, Complexity.evalCircuitOutputs_code]
            have hout_eq : Complexity.evalCircuitOutputs (I.circuit (L ℓ)).code
                (encCircuitDesc H_pad ++ List.ofFn (seeds r)) =
                encCircuitDesc (I.apply H_pad seed_cast) :=
              hout_gen (L ℓ) hHpad_len (seeds r)
            rw [hout_eq, List.countP_map]
            have hlist_cnt : (((F ℓ).regionFinset j_fin).toList.countP fun tF2 =>
                let t := (BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2
                evalRawDescAt (encCircuitDesc (I.apply H_pad seed_cast))
                  (List.ofFn (assembleGadgetPoint t (chiDesignated (F ℓ) j_fin w_vec t)))) =
                (I.solSetOn H_pad seed_cast ∩ designatedRegion (F ℓ) j_fin w_vec).card := by
              rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
                ((Finset.nodup_toList _).filter _)]
              refine Finset.card_bij
                (fun tF2 _ =>
                  let t := (BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2
                  assembleGadgetPoint t (chiDesignated (F ℓ) j_fin w_vec t)) ?_ ?_ ?_
              · intro tF2 ht
                simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList] at ht
                refine Finset.mem_inter.mpr ⟨?_,
                  (mem_designatedRegion_iff (F ℓ) j_fin w_vec _).mpr ⟨tF2, ht.1, rfl⟩⟩
                rw [PruningTransformation.mem_solSetOn, I.evalOn_eq_eval]
                have har := I.arity_apply H_pad seed_cast
                have hofn_cast : List.ofFn (assembleGadgetPoint
                    ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2)
                    (chiDesignated (F ℓ) j_fin w_vec
                      ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2)) ∘ Fin.cast har) =
                    List.ofFn (assembleGadgetPoint
                      ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2)
                      (chiDesignated (F ℓ) j_fin w_vec
                        ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2))) := by
                  refine List.ext_getElem (by simp [har]; rfl) fun _ _ _ => by simp
                rw [← evalRawDescAt_encCircuitDesc_ofFn, hofn_cast]
                exact ht.2
              · intro t₁ _ t₂ _ heq
                have htag := congrArg tagProj heq
                rw [tagProj_assembleGadgetPoint, tagProj_assembleGadgetPoint] at htag
                exact (BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm.injective htag
              · intro z hz
                obtain ⟨hz_sol, hz_reg⟩ := Finset.mem_inter.mp hz
                obtain ⟨tF2, htF2, rfl⟩ := (mem_designatedRegion_iff (F ℓ) j_fin w_vec z).mp hz_reg
                refine ⟨tF2, ?_, rfl⟩
                simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList]
                refine ⟨htF2, ?_⟩
                rw [PruningTransformation.mem_solSetOn, I.evalOn_eq_eval] at hz_sol
                have har := I.arity_apply H_pad seed_cast
                have hofn_cast : List.ofFn ((fun t => assembleGadgetPoint t
                    (chiDesignated (F ℓ) j_fin w_vec t))
                    ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2) ∘ Fin.cast har) =
                    List.ofFn ((fun t => assembleGadgetPoint t
                      (chiDesignated (F ℓ) j_fin w_vec t))
                      ((BinaryAffine.bitVecAddEquivF2 (F ℓ).d).symm tF2)) := by
                  refine List.ext_getElem (by simp [har]; rfl) fun _ _ _ => by simp
                rw [← hofn_cast, evalRawDescAt_encCircuitDesc_ofFn]
                exact hz_sol
            dsimp only [Function.comp_def]
            rw [hlist_cnt]
          rw [hiso_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
            accStat_eq_of_descLength (F ℓ) ℓ (L ℓ) I seeds tr.1 tr.2.1 tr.2.2 y hyX
              hQ_card hHpad_len]
          dsimp only [thresh]
          have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
          rw [Nat.lt_ceil, div_lt_iff₀ hJ_pos]
      refine ⟨data, fun _ => ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, rfl, rfl, hthresh_le.trans hJ_bound, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [data, residualWords]
          rw [List.length_map, Finset.length_toList]
          omega
        · intro w hw
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hw
          exact (mem_YesAt.mp (hsub_fin (Finset.mem_toList.mp hE))).1
        · dsimp only [data, seedWords]
          simpa using hJ_bound
        · intro s hs
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
          simp
        · simp [data, familyPres]
        · intro row hrow
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
          refine ⟨by rw [List.length_map, List.length_finRange, (F ℓ).codim_eq_sub]; omega,
            fun eqP heqP => ?_⟩
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp heqP
          simp
        · simp [data, regionTagLists]
        · intro rlist hrlist
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrlist
          refine ⟨?_, fun tBits htBits => ?_⟩
          · rw [List.length_map, Finset.length_toList, (F ℓ).card_regionFinset j]
            exact Nat.pow_le_pow_right (by decide) ((F ℓ).dim_le_sMax j)
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htBits
            simp
        · dsimp only [data, testersListClean]
          rw [List.length_map]
          exact hlen_fin
        · intro X_p hXp
          obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hXp
          refine ⟨by simp [tr.2.2], fun p hp => ?_⟩
          obtain ⟨⟨E, hE_s⟩, _, rfl⟩ := List.mem_map.mp hp
          exact ⟨(mem_YesAt.mp (tr.2.1 ((Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp hE_s))).1,
            by simp⟩
      · intro y hy
        rw [verifyRegionalAdvice_encAdviceData]
        dsimp only [data]
        rcases hcov_fin y hy with hy_res | ⟨tr, htr_mem, htr_acc⟩
        · have hmem_res : (residualWords.any (· == encCircuitDesc y)) = true := by
            rw [List.any_eq_true]
            exact ⟨encCircuitDesc y,
              List.mem_map_of_mem (Finset.mem_toList.mpr hy_res), beq_self_eq_true _⟩
          simp only [hmem_res, ↓reduceIte]
        · by_cases hres : residualWords.any (· == encCircuitDesc y) = true
          · simp only [hres, ↓reduceIte]
          · have hres_f : residualWords.any (· == encCircuitDesc y) = false :=
              Bool.eq_false_iff.mpr hres
            simp only [hres_f, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, testersListClean,
              List.mem_map]
            refine ⟨_, ⟨tr, htr_mem, rfl⟩, ?_⟩
            rw [hrun_eq tr y (mem_YesAt.mp hy).1]
            exact htr_acc
      · intro y hy
        rw [verifyRegionalAdvice_encAdviceData]
        dsimp only [data]
        have hres_false : residualWords.any (· == encCircuitDesc y) = false := by
          rw [List.any_eq_false]
          intro w hw
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hw
          rw [beq_iff_eq]
          intro heq
          have hy_yes := hsub_fin (Finset.mem_toList.mp (encCircuitDesc.injective heq ▸ hE))
          have h1 := (mem_YesAt.mp hy_yes).2
          have h0 := (mem_NoAt.mp hy).2
          omega
        rw [hres_false]
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_false, testersListClean,
          List.mem_map]
        rintro _ ⟨tr, _, rfl⟩
        rw [hrun_eq tr y (mem_NoAt.mp hy).1]
        exact Bool.eq_false_iff.mp
          (lem_poolsound (F ℓ) ℓ (L ℓ) I seeds hpad_no p' hlist_no tr.1 tr.2.1 tr.2.2 hy)
    · let residualWords := (YesAt ℓ).toList.map encCircuitDesc
      let data : AdviceData := (residualWords, true, (0, 0, 0), ([], []), [], ([], []), [])
      refine ⟨data, fun h => absurd h hlarge, ?_, ?_⟩
      · intro y hy
        rw [verifyRegionalAdvice_encAdviceData]
        have hmem : residualWords.any (· == encCircuitDesc y) = true := by
          rw [List.any_eq_true]
          exact ⟨encCircuitDesc y, List.mem_map_of_mem (Finset.mem_toList.mpr hy),
            beq_self_eq_true _⟩
        simp [data, hmem]
      · intro y hy
        rw [verifyRegionalAdvice_encAdviceData]
        have hnot : residualWords.any (· == encCircuitDesc y) = false := by
          rw [List.any_eq_false]
          intro w hw
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hw
          rw [beq_iff_eq]
          intro heq
          have h1 := (mem_YesAt.mp (Finset.mem_toList.mp (encCircuitDesc.injective heq ▸ hE))).2
          have h0 := (mem_NoAt.mp hy).2
          omega
        simp [data, hnot]
  choose advData hadv_bounds hadv_yes hadv_no using hex_adv
  let α_adv (ℓ : ℕ) : List Bool := encAdviceData (advData ℓ)
  have hα_poly : PolynomiallyBounded fun ℓ => (α_adv ℓ).length := by
    let initMax : ℕ := (Finset.range ℓ_start).sup fun ℓ => (α_adv ℓ).length
    let J_ub (ℓ : ℕ) : ℕ :=
      ((L ℓ + 1) * 9 * (ℓ + 1) ^ (2 * k_η)) + 2
    have hJub_poly : PolynomiallyBounded J_ub := by dsimp only [J_ub]; fun_prop
    have hseed_L_poly : PolynomiallyBounded fun ℓ => I.seedLen (L ℓ) :=
      I.poly_seedLen.comp hL_poly
    have hout_L_poly : PolynomiallyBounded fun ℓ => I.outLen (L ℓ) :=
      I.poly_outLen.comp hL_poly
    have hsize_L_poly : PolynomiallyBounded fun ℓ => (I.circuit (L ℓ)).size :=
      I.poly_size.comp hL_poly
    have hpcode_poly : PolynomiallyBounded fun ℓ =>
        (Boolean.encCode (I.circuit (L ℓ)).code).length :=
      PolynomiallyBounded.mono_of_le
        (g := fun ℓ =>
          2 * (I.circuit (L ℓ)).size *
              (23 + 8 * ((L ℓ + I.seedLen (L ℓ)) + (I.circuit (L ℓ)).size)) + 1 +
            I.outLen (L ℓ) *
              (2 * ((L ℓ + I.seedLen (L ℓ)) + (I.circuit (L ℓ)).size) + 1))
        (by fun_prop) fun ℓ => Boolean.length_encCode_le (I.circuit (L ℓ))
    refine PolynomiallyBounded.mono_of_le
      (g := fun ℓ => initMax +
        64 * (
          (2 * (F ℓ).m * (2 * ℓ + 1)) +
          (4 * L ℓ + 2 * (F ℓ).d + J_ub ℓ + 10) +
          (Boolean.encCode (I.circuit (L ℓ)).code).length +
          (J_ub ℓ * (2 * I.seedLen (L ℓ) + 1)) +
          ((F ℓ).m * (2 * ((F ℓ).d * (2 * (2 * (F ℓ).d + 4) + 1)) + 1)) +
          ((F ℓ).m * (2 * ((2 ^ (F ℓ).sMax) * (2 * (F ℓ).d + 1)) + 1)) +
          ((2 * (F ℓ).m * (ℓ + 1)) * (2 * ((F ℓ).m * (2 * (4 * ℓ + 4) + 1)) + 1)) +
          64))
      (by fun_prop) fun ℓ => ?_
    by_cases hlt : ℓ < ℓ_start
    · exact (Finset.le_sup (f := fun ℓ => (α_adv ℓ).length) (Finset.mem_range.mpr hlt)).trans
        (Nat.le_add_right initMax _)
    · obtain ⟨hres_l, hres_w, hL_eq, hd_eq, hth_le, hpcode_eq, hsw_l, hsw_w,
        hpr_l, hpr_w, hrl_l, hrl_w, htl_l, htl_w⟩ := hadv_bounds ℓ (Nat.le_of_not_lt hlt)
      have hceil_ub : Nat.ceil (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) + 1 ≤
          J_ub ℓ := by
        dsimp only [J_ub]
        have hceil : Nat.ceil (((L ℓ : ℝ) + 1) * 9 * (((ℓ : ℝ) + 1) ^ (2 * k_η))) ≤
            (L ℓ + 1) * 9 * (ℓ + 1) ^ (2 * k_η) :=
          Nat.ceil_le.mpr (by push_cast; exact le_rfl)
        omega
      set d := advData ℓ
      have hb1 : (encList encBits d.1).length ≤ 2 * (F ℓ).m * (2 * ℓ + 1) :=
        (length_encList_le encBits d.1 (b := ℓ) fun w hw => by simp [hres_w w hw]).trans
          (Nat.mul_le_mul_right _ hres_l)
      have hb_nums : (encPair encUnary (encPair encUnary encUnary) d.2.2.1).length ≤
          4 * L ℓ + 2 * (F ℓ).d + J_ub ℓ + 10 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate, hL_eq, hd_eq]
        have := hth_le.trans hceil_ub
        omega
      have hb_pcode : (Boolean.encCode d.2.2.2.1).length ≤
          (Boolean.encCode (I.circuit (L ℓ)).code).length := by rw [hpcode_eq]
      have hb_sw : (encList encBits d.2.2.2.2.1).length ≤
          J_ub ℓ * (2 * I.seedLen (L ℓ) + 1) :=
        (length_encList_le encBits d.2.2.2.2.1 (b := I.seedLen (L ℓ))
          fun s hs => by simp [hsw_w s hs]).trans
          (Nat.mul_le_mul_right _ (hsw_l.trans hceil_ub))
      have hb_pres : (encList (encList (encPair encBits encBool)) d.2.2.2.2.2.1.1).length ≤
          (F ℓ).m * (2 * ((F ℓ).d * (2 * (2 * (F ℓ).d + 4) + 1)) + 1) := by
        have hrow_b : ∀ row ∈ d.2.2.2.2.2.1.1,
            (encList (encPair encBits encBool) row).length ≤
              (F ℓ).d * (2 * (2 * (F ℓ).d + 4) + 1) := by
          intro row hrow
          obtain ⟨hrl, hrw⟩ := hpr_w row hrow
          exact (length_encList_le (encPair encBits encBool) row (b := 2 * (F ℓ).d + 4)
            fun eqP heqP => by
              simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton,
                hrw eqP heqP]; omega).trans (Nat.mul_le_mul_right _ hrl)
        exact (length_encList_le _ d.2.2.2.2.2.1.1 hrow_b).trans (by rw [hpr_l])
      have hb_rlists : (encList (encList encBits) d.2.2.2.2.2.1.2).length ≤
          (F ℓ).m * (2 * ((2 ^ (F ℓ).sMax) * (2 * (F ℓ).d + 1)) + 1) := by
        have hrl_b : ∀ rlist ∈ d.2.2.2.2.2.1.2,
            (encList encBits rlist).length ≤ (2 ^ (F ℓ).sMax) * (2 * (F ℓ).d + 1) := by
          intro rlist hrl
          obtain ⟨hll, hlw⟩ := hrl_w rlist hrl
          exact (length_encList_le encBits rlist (b := (F ℓ).d)
            fun tB htB => by simp [hlw tB htB]).trans (Nat.mul_le_mul_right _ hll)
        exact (length_encList_le _ d.2.2.2.2.2.1.2 hrl_b).trans (by rw [hrl_l])
      have hb_tlist : (encList (encList (encPair encBits encBits)) d.2.2.2.2.2.2).length ≤
          (2 * (F ℓ).m * (ℓ + 1)) * (2 * ((F ℓ).m * (2 * (4 * ℓ + 4) + 1)) + 1) := by
        have hxp_b : ∀ Xp ∈ d.2.2.2.2.2.2,
            (encList (encPair encBits encBits) Xp).length ≤
              (F ℓ).m * (2 * (4 * ℓ + 4) + 1) := by
          intro Xp hXp
          obtain ⟨hxpl, hxpw⟩ := htl_w Xp hXp
          exact (length_encList_le (encPair encBits encBits) Xp (b := 4 * ℓ + 4)
            fun p hp => by
              obtain ⟨hp1, hp2⟩ := hxpw p hp
              simp only [length_encPair, encBits_apply, hp1, hp2]; omega).trans
            (Nat.mul_le_mul_right _ (by omega))
        exact (length_encList_le _ d.2.2.2.2.2.2 hxp_b).trans (Nat.mul_le_mul_right _ htl_l)
      dsimp only [α_adv]
      have hsum := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add hb1 hb_nums) hb_pcode) hb_sw) hb_pres) hb_rlists)
          hb_tlist) (by decide : 16 ≤ 64)
      exact (length_encAdviceData_le d).trans
        ((Nat.mul_le_mul (by decide : 32 ≤ 64) hsum).trans (Nat.le_add_left _ initMax))
  let M_sep : Language Bool := {w : List Bool | verifyRegionalAdvice (α_adv w.length) w = true}
  have hM_adv : M_sep ∈ Boolean.PAdvice :=
    ⟨α_adv, hα_poly, {p | verifyRegionalAdvice p.1 p.2 = true},
      ⟨_, computableInPolyTime_verifyRegionalAdvice, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  have hM_ppoly : M_sep ∈ Boolean.PPoly := Boolean.PAdvice_subset_PPoly hM_adv
  refine lem_usatransfer ⟨M_sep, hM_ppoly, ?_, ?_⟩
  · rintro w ⟨y, hy, rfl⟩
    have hy_at : y ∈ YesAt (encCircuitDesc y).length := mem_YesAt.mpr ⟨rfl, hy⟩
    exact hadv_yes (encCircuitDesc y).length y hy_at
  · rw [Set.disjoint_right]
    rintro w ⟨y, hy, rfl⟩ hM
    have hy_at : y ∈ NoAt (encCircuitDesc y).length := mem_NoAt.mpr ⟨rfl, hy⟩
    have hfalse := hadv_no (encCircuitDesc y).length y hy_at
    change verifyRegionalAdvice (α_adv (encCircuitDesc y).length) (encCircuitDesc y) = true at hM
    exact Bool.noConfusion (hfalse.symm.trans hM)

/-- Specialization of `Theorem 3.8` (`pYes = 0`, `thm:regional` "In particular"): success
`c(ℱ_ℓ) + η(ℓ)` on the one-NO gadget class alone suffices to imply `NP ⊆ P/poly`. -/
theorem thm_regional_one_no (F : ℕ → RegionFamily)
    (hd_poly : PolynomiallyBounded fun ℓ => (F ℓ).d)
    (hm_poly : PolynomiallyBounded fun ℓ => (F ℓ).m)
    (hsMax_poly : PolynomiallyBounded fun ℓ => 2 ^ (F ℓ).sMax)
    (L : ℕ → ℕ) (hL_poly : PolynomiallyBounded L)
    (I : PruningTransformation)
    (pNo η : ℕ → ℝ)
    (hη_inv : IsEventuallyInvPolyBoundedBelow η)
    (heventual : ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      ℓ ≤ L ℓ ∧
      (∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m),
        Q ⊆ circuitDescsOfLength ℓ → (taggedGadget (F ℓ) ℓ Q hQ).descLength ≤ L ℓ) ∧
      0 ≤ pNo ℓ ∧ pNo ℓ ≤ 1 ∧
      (∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m), IsOneNoPool (F ℓ) ℓ Q →
        pNo ℓ ≤ I.isolationProb ((taggedGadget (F ℓ) ℓ Q hQ).padTo (L ℓ))) ∧
      (F ℓ).c + η ℓ ≤ pNo ℓ) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  obtain ⟨ℓ₀, hev⟩ := heventual
  refine thm_regional F hd_poly hm_poly hsMax_poly L hL_poly I pNo (fun _ => 0) η hη_inv ⟨ℓ₀, ?_⟩
  intro ℓ hℓ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hev ℓ hℓ
  refine ⟨h1, h2, h3, h4, le_rfl, zero_le_one, h5, fun _ _ _ => I.isolationProb_nonneg _, ?_⟩
  simp only [zero_mul, sub_zero, one_mul, zero_add]
  rw [(F ℓ).c_eq_max] at h6
  linarith

/-- **Remark 3.9 (`rem:disjoint` — Disjoint Regions Recover the Old Pool Threshold)**: For any
region family `F` of `m ≥ 2` pairwise disjoint nonempty regions, `F.g = 1 / m`, `F.c' = 1`, and the
symmetric scalar threshold equals `F.symmetricThreshold = m / (2 * m - 1)`. -/
theorem rem_disjoint (F : RegionFamily) (hm2 : 2 ≤ F.m)
    (hdisj : Pairwise fun i j : Fin F.m => Disjoint (F.regionFinset i) (F.regionFinset j)) :
    F.g = 1 / (F.m : ℝ) ∧
    F.c' = 1 ∧
    F.symmetricThreshold = (F.m : ℝ) / (2 * (F.m : ℝ) - 1) := by
  classical
  have hm_pos : (0 : ℝ) < F.m := Nat.cast_pos.mpr (by omega)
  have hg_eq : F.g = 1 / (F.m : ℝ) := by
    apply le_antisymm
    · refine F.g_le_iff.mpr fun t => ?_
      rw [F.singletonFreq_eq_card_div, div_le_div_iff_of_pos_right hm_pos]
      suffices hle1 : ((Finset.univ : Finset (Fin F.m)).filter
          fun i => ({t} ∩ F.regionFinset i).card = 1).card ≤ 1 by
        exact_mod_cast hle1
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      by_contra hij
      have hti : t ∈ F.regionFinset i := by
        have hc := (Finset.mem_filter.mp hi).2
        by_contra hnot
        simp [hnot] at hc
      have htj : t ∈ F.regionFinset j := by
        have hc := (Finset.mem_filter.mp hj).2
        by_contra hnot
        simp [hnot] at hc
      exact Finset.disjoint_left.mp (hdisj hij) hti htj
    · let i₀ : Fin F.m := ⟨0, by omega⟩
      obtain ⟨t₀, ht₀⟩ := F.nonempty_subspace i₀
      refine le_trans ?_ (F.singletonFreq_singleton_le_g t₀)
      rw [F.singletonFreq_eq_card_div, div_le_div_iff_of_pos_right hm_pos]
      have hmem0 : i₀ ∈ (Finset.univ : Finset (Fin F.m)).filter
          fun i => ({t₀} ∩ F.regionFinset i).card = 1 := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have ht₀_fin : t₀ ∈ F.regionFinset i₀ := F.mem_regionFinset.mpr ht₀
        simp [ht₀_fin]
      exact_mod_cast Finset.card_pos.mpr ⟨i₀, hmem0⟩
  have hc'_eq : F.c' = 1 := by
    apply le_antisymm F.c'_bounds.2
    choose z hz using F.nonempty_subspace
    have hz_inj : Function.Injective z := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne)
        (F.mem_regionFinset.mpr (hz i)) (F.mem_regionFinset.mpr (hij ▸ hz j))
    let T : Finset (Fin F.d → ZMod 2) := Finset.univ.image z
    have hT_card : T.card = F.m := by
      rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
    have hT_ne1 : T.card ≠ 1 := by omega
    refine le_trans ?_ (F.singletonFreq_le_c'_of_card_ne_one hT_ne1)
    rw [F.singletonFreq_eq_card_div]
    have hall : ∀ i : Fin F.m, (T ∩ F.regionFinset i).card = 1 := by
      intro i
      refine Finset.card_eq_one.mpr ⟨z i, ?_⟩
      ext x
      simp only [T, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hzj⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne)
            (F.mem_regionFinset.mpr (hz j)) hzj
        rw [hji]
      · rintro rfl
        exact ⟨⟨i, rfl⟩, F.mem_regionFinset.mpr (hz i)⟩
    have hfilt : ((Finset.univ : Finset (Fin F.m)).filter
        fun i => (T ∩ F.regionFinset i).card = 1) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => hall i
    rw [hfilt, Finset.card_univ, Fintype.card_fin, div_self (ne_of_gt hm_pos)]
  refine ⟨hg_eq, hc'_eq, ?_⟩
  rw [F.symmetricThreshold_eq_max, hg_eq, hc'_eq]
  have hm_ge2 : (2 : ℝ) ≤ F.m := by exact_mod_cast hm2
  have hsimp : (1 : ℝ) / (1 + 1 - 1 / (F.m : ℝ)) = (F.m : ℝ) / (2 * (F.m : ℝ) - 1) := by
    have hm_ne : (F.m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have h2m_ne : 2 * (F.m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hsimp, max_eq_right]
  rw [div_le_div_iff₀ hm_pos (by linarith)]
  nlinarith

end Papers.arxiv_2609_29302
