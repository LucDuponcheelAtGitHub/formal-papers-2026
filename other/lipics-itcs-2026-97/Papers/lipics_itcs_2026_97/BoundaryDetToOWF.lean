module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.Defs
import Papers.lipics_itcs_2026_97.BoundaryToOWF
import Papers.lipics_itcs_2026_97.Derandomization
import Papers.lipics_itcs_2026_97.LanguageCompression
import Papers.lipics_itcs_2026_97.WorstToAvg
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 4.6: Weak OWFs from Boundary Hardness of `K^poly` under `E ⊄ ioSIZE[2^{ε n}]`

This module proves Theorem 4.6: assuming the standard derandomization hypothesis
`E_not_subset_ioSIZE` ($\exists \varepsilon > 0,\ \mathrm{E} \nsubseteq
\mathrm{ioSIZE}[2^{\varepsilon n}]$), `boundaryMINKPolyNotIn ioPromiseBPP` implies the existence of
a weak one-way function (`WeakOneWay`).
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability Cslib.Kolmogorov
open Cslib.Crypto
open scoped BigOperators ENNReal NNReal

private def detCore (t₁ : ℕ → ℕ) (n : ℕ) (inp : List Bool) : List Bool :=
  encPair encUnary (encOption encBits)
    (bdyDecodeIdx n inp, DescriptionMethod.universalTMRunFor (bdyDecodeProg n inp) (t₁ n))

private def detTargetImage (i : ℕ) (x : List Bool) : List Bool :=
  encPair encUnary (encOption encBits) (i, some x)

private theorem detCore_eq_detTargetImage_iff {t₁ : ℕ → ℕ} {n i : ℕ} {inp x : List Bool} :
    detCore t₁ n inp = detTargetImage i x ↔
      bdyDecodeIdx n inp = i ∧
      DescriptionMethod.universalTMRunFor (bdyDecodeProg n inp) (t₁ n) = some x := by
  rw [detCore, detTargetImage, (encPair encUnary (encOption encBits)).injective.eq_iff,
    Prod.mk.injEq]

private theorem computableInPolyTime_detCore {t₁ : ℕ → ℕ}
    (ht₁ : ComputableInPolyTime t₁ encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => detCore t₁ p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let E := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) E encUnary := .fst _ _
  have hinp : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) E encBits := .snd _ _
  have hidx := computableInPolyTime_bdyDecodeIdx hn hinp
  have hprog := computableInPolyTime_bdyDecodeProg hn hinp
  have ht1n : ComputableInPolyTime (fun p : ℕ × List Bool => t₁ p.1) E encUnary := ht₁.comp hn
  have hrun := DescriptionMethod.computableInPolyTime_universalTMRunFor.comp (hprog.prod ht1n)
  exact (hidx.prod hrun).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_detTargetImage {α : Type} {encIn : α ↪ List Bool}
    {i : α → ℕ} {x : α → List Bool}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => detTargetImage (i a) (x a)) encIn encBits :=
  (hi.prod ((ComputableInPolyTime.optionSome encBits).comp hx)).of_enc_eq fun _ => rfl

/-- **Theorem 4.6**: Under `E_not_subset_ioSIZE`, worst-case hardness
`boundary-MINK^{poly} ∉ ioBPP` implies the existence of a weak one-way function (`WeakOneWay`). -/
theorem theorem_4_6 (hE : E_not_subset_ioSIZE)
    (hHard : boundaryMINKPolyNotIn ioPromiseBPP) :
    ∃ f : List Bool → List Bool, WeakOneWay f := by
  let t₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have ht₁_poly : ComputableInPolyTime t₁.eval encUnary encUnary :=
    ComputableInPolyTime.unary_eval t₁
  have ht₁_ge : ∀ n, 2 * n ≤ t₁.eval n := fun n => by simp [t₁]
  let f : List Bool → List Bool := OneWayReindex.reindex bdyPairLen (detCore t₁.eval)
  refine ⟨f, ?_⟩
  by_contra hNotWeak
  let q : Polynomial ℕ := Polynomial.C 24 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ^ 6
  have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
  have hnot_weak : ¬ ∀ A : Inverter, IsPPT encBits A →
      ∀ᶠ n in atTop,
        (Game.succProbability
          (ProbComp.eval (OneWayReindex.familyInversionGame
            bdyPairLen (detCore t₁.eval) A n)) : ℝ) ≤
          1 - 1 / ((q.eval n : ℕ) : ℝ) := by
    intro h
    exact hNotWeak (OneWayReindex.weakOneWay computableInPolyTime_bdyPairLen
      le_bdyPairLen (computableInPolyTime_detCore ht₁_poly) hq_pos h)
  push Not at hnot_weak
  obtain ⟨A, hA_ppt, hA_freq⟩ := hnot_weak
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hA_ppt.on.exists_total_seeded_evaluator
  let coinBudget (n : ℕ) : ℕ := cA * (6 * n + 20) ^ dA
  have hnOfY_poly : ComputableInPolyTime
      (fun y : List Bool => GeneratorReindex.parameter bdyPairLen y.length) encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter computableInPolyTime_bdyPairLen .length_bits
  let failExp (y : List Bool) : ProbComp Bool :=
    let n := GeneratorReindex.parameter bdyPairLen y.length
    if y.length == bdyPairLen n then
      let out := detCore t₁.eval n y
      (fun cand => detCore t₁.eval n (cand.take (bdyPairLen n)) != out) <$> A n out
    else
      return false
  have hfailExp_ppt : IsPPTOn encBits encBool failExp := by
    let cond : List Bool → Bool := fun y =>
      y.length == bdyPairLen (GeneratorReindex.parameter bdyPairLen y.length)
    have hcond : ComputableInPolyTime cond encBits encBool :=
      ComputableInPolyTime.unary_beq' .length_bits
        (computableInPolyTime_bdyPairLen.comp' hnOfY_poly)
    have hdetCore_fn := computableInPolyTime_detCore ht₁_poly
    have hout_y : ComputableInPolyTime
        (fun y : List Bool =>
          detCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length) y) encBits encBits :=
      (hdetCore_fn.comp (hnOfY_poly.prod .id')).of_enc_eq fun _ => rfl
    have hAy : IsPPTOn encBits encBits
        (fun y : List Bool =>
          A (GeneratorReindex.parameter bdyPairLen y.length)
            (detCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length) y)) :=
      hA_ppt.on.preprocess (hnOfY_poly.prod hout_y)
    let postFn : List Bool → List Bool → Bool := fun y cand =>
      let n := GeneratorReindex.parameter bdyPairLen y.length
      detCore t₁.eval n (cand.take (bdyPairLen n)) != detCore t₁.eval n y
    have hpost : ComputableInPolyTime (fun p : List Bool × List Bool => postFn p.1 p.2)
        (encPair encBits encBits) encBool := by
      let E2 := encPair encBits encBits
      have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E2 encBits := .fst _ _
      have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E2 encBits := .snd _ _
      have hn : ComputableInPolyTime
          (fun p : List Bool × List Bool => GeneratorReindex.parameter bdyPairLen p.1.length)
          E2 encUnary := hnOfY_poly.comp hy
      have htake := ComputableInPolyTime.bitsTakeWithInput hc
        (computableInPolyTime_bdyPairLen.comp hn)
      have hcr := hdetCore_fn.comp (hn.prod htake)
      have hne := ComputableInPolyTime.bool_not.comp (hcr.beq (hout_y.comp hy))
      exact hne.of_enc_eq fun _ => rfl
    have hyes : IsPPTOn encBits encBool
        (fun y => postFn y <$>
          A (GeneratorReindex.parameter bdyPairLen y.length)
            (detCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length) y)) :=
      hAy.map_with hpost
    have hcond_ppt := IsPPTOn.cond hcond hyes (ComputableInPolyTime.const false).isPPTOn
    have heq : failExp = (fun y => if cond y = true then
        postFn y <$> A (GeneratorReindex.parameter bdyPairLen y.length)
          (detCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length) y)
      else pure false) := by
      funext y
      rfl
    rw [heq]
    exact hcond_ppt
  let Fail : PromiseProblem (List Bool) :=
    { yes := {y | (1 : ℝ) / 6 ≤ Pr[failExp y]}
      no := {y | Pr[failExp y] ≤ (1 : ℝ) / 12}
      disjoint := Set.disjoint_left.mpr fun _ hy hn => by
        simp only [Set.mem_ofPred_eq] at hy hn; linarith }
  have hFail_BPP : Fail ∈ PromiseBPP encBits :=
    mem_PromiseBPP_of_probGap hfailExp_ppt (by norm_num)
  obtain ⟨Dec, hDec_ppt, hDec_ev⟩ := theorem_2_5 hFail_BPP 6
  obtain ⟨Dec', hDec'_poly, hDec'_spec⟩ :=
    exists_derandomized_decoder_of_E_not_subset_ioSIZE hE hDec_ppt
  let ReconDet (z : List Bool) : List Bool :=
    let y := Dec' z
    let n := GeneratorReindex.parameter bdyPairLen y.length
    let prog := bdyDecodeProg n y
    (DescriptionMethod.universalTMRunFor prog (t₁.eval n)).getD []
  have hReconDet_poly : ComputableInPolyTime ReconDet encBits encBits := by
    have hn_z : ComputableInPolyTime
        (fun z : List Bool => GeneratorReindex.parameter bdyPairLen (Dec' z).length)
        encBits encUnary := hnOfY_poly.comp hDec'_poly
    have hprog_z := computableInPolyTime_bdyDecodeProg hn_z hDec'_poly
    have ht_z := ht₁_poly.comp hn_z
    have hrun := DescriptionMethod.computableInPolyTime_universalTMRunFor.comp (hprog_z.prod ht_z)
    exact (ComputableInPolyTime.optionGetDWithInput hrun (.const [])).of_enc_eq fun _ => rfl
  obtain ⟨pRecon, cRecon, _, hpRecon_mono, hRecon_K⟩ :=
    exists_timeBounded_of_computableInPolyTime hReconDet_poly
  let t₂ : Polynomial ℕ := t₁ + pRecon
  have h₁₂ : ∀ n, t₁.eval n ≤ t₂.eval n := fun n => by simp [t₂]
  let tryInv (x coins : List Bool) (i : ℕ) : Bool :=
    let n := x.length
    let out := detTargetImage i x
    detCore t₁.eval n ((evalA (n, out) coins).take (bdyPairLen n)) == out
  let M' (x : List Bool) : ProbComp Bool :=
    (fun coins => (List.range (x.length - 1)).any fun i => tryInv x coins i) <$>
      BitString.sampleList (coinBudget x.length)
  have hM'_ppt : IsPPTOn encBits encBool M' := by
    have hxlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hcb : ComputableInPolyTime (fun x : List Bool => coinBudget x.length)
        encBits encUnary := by
      have hcb0 : ComputableInPolyTime coinBudget encUnary encUnary := by
        unfold coinBudget
        fun_prop
      exact hcb0.comp hxlen
    have hcoins := ComputableInPolyTime.sampleList hcb
    let E2 := encPair encBits encBits
    have htest : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => tryInv q.1.1 q.1.2 q.2)
        (encPair E2 encUnary) encBool := by
      let E3 := encPair E2 encUnary
      have hx : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1)
          E3 encBits := (ComputableInPolyTime.fst encBits encBits).comp (.fst _ _)
      have hc : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2)
          E3 encBits := (ComputableInPolyTime.snd encBits encBits).comp (.fst _ _)
      have hi : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2)
          E3 encUnary := .snd _ _
      have hn : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1.length)
          E3 encUnary := hxlen.comp hx
      have hout := computableInPolyTime_detTargetImage hi hx
      have hev := hevalA.comp ((hn.prod hout).prod hc)
      have htake := ComputableInPolyTime.bitsTakeWithInput hev
        (computableInPolyTime_bdyPairLen.comp hn)
      have hcr := (computableInPolyTime_detCore ht₁_poly).comp (hn.prod htake)
      exact hcr.beq hout
    let anyFn : List Bool → List Bool → Bool := fun x coins =>
      (List.range (x.length - 1)).any fun i => tryInv x coins i
    have hany : ComputableInPolyTime (fun q : List Bool × List Bool => anyFn q.1 q.2)
        E2 encBool := by
      have hx : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) E2 encBits := .fst _ _
      have hrange : ComputableInPolyTime
          (fun q : List Bool × List Bool => List.range (q.1.length - 1))
          E2 (encList encUnary) :=
        ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub' (hxlen.comp hx) (.const 1))
      exact (ComputableInPolyTime.anyWithInput hrange htest).of_enc_eq fun _ => rfl
    exact hcoins.map_with hany
  refine hHard t₁ t₂ ht₁_ge h₁₂ ⟨M', hM'_ppt, ?_⟩
  have hev_all : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧
      (IsSparseAt Fail (1 / ((bdyPairLen n : ℕ) : ℝ) ^ 6) (bdyPairLen n) →
        ∀ y : List Bool, y.length = bdyPairLen n → y ∈ Fail.yes →
          ∃ z : List Bool, z.length = bdyPairLen n - (6 - 3) * Nat.log 2 (bdyPairLen n) ∧
            (2 : ℝ) / 3 ≤ ((ProbComp.eval (Dec z)) y).toReal) ∧
      (cRecon + 1 ≤ Nat.log 2 n ∧ 2 * Nat.log 2 n ≤ n) ∧
      (∀ i ≤ n - 2, ∀ x : List Bool, x.length = n →
        cA * ((encPair encUnary encBits (n, detTargetImage i x)).length + 1) ^ dA ≤
          coinBudget n) := by
    have hDec_ev' := (bdyPairLen_strictMono.tendsto_atTop).eventually hDec_ev
    filter_upwards [eventually_ge_atTop 16, hDec_ev',
      Nat.eventually_le_log (cRecon + 1) Nat.one_lt_two,
      Nat.eventually_add_mul_log_le 0 2 Nat.one_lt_two] with n hn16 hDec_n hlog1 hlog2
    refine ⟨hn16, hDec_n, ⟨hlog1, by omega⟩, fun i hi x hx => ?_⟩
    dsimp only [coinBudget]
    refine Nat.mul_le_mul_left cA (Nat.pow_le_pow_left ?_ dA)
    rw [detTargetImage, length_encPair, encBits_apply, length_encPair]
    simp only [encUnary_apply, List.length_replicate, encOption_some, List.length_cons,
      encBits_apply, hx]
    omega
  refine (hA_freq.and_eventually hev_all).mono fun n ⟨hA_n, hn16, hDec_n, ⟨hlog1, hlog2⟩, hbd⟩ => ?_
  refine ⟨fun x hx hx_yes => ?_, fun x hx hx_no => ?_⟩
  · -- YES case: `K^{t₁}(x) ≤ n - 2` and `n < K^{t₂}(x) + Nat.log 2 n`.
    subst hx
    let n := x.length
    have hK_le : timeBounded t₁.eval x ≤ ((n - 2 : ℕ) : ℕ∞) := by
      have h1 : timeBounded t₁.eval x + 2 ≤ (n : ℕ∞) := hx_yes.1
      cases hval : timeBounded t₁.eval x with
      | top => rw [hval] at h1; exact absurd h1 (not_le_of_gt (by simp))
      | coe m =>
        rw [hval] at h1
        have hm : m + 2 ≤ n := by exact_mod_cast h1
        exact_mod_cast (show m ≤ n - 2 by omega)
    rw [timeBounded_le_natCast_iff] at hK_le
    obtain ⟨prog, hprog_len, hprog_run⟩ := hK_le
    have hprog_eq : DescriptionMethod.universalTMRunFor prog (t₁.eval n) = some x := hprog_run
    let w := prog.length
    have hw_lt : w < n - 1 := by omega
    have hw_le : w ≤ n := by omega
    let padLen := n - w
    by_contra hM_lt
    push Not at hM_lt
    have hA_on_w_lt :
        (((ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
          detCore t₁.eval n (cand.take (bdyPairLen n)) == detTargetImage w x) true).toReal <
          2 / 3 := by
      have hM_ge :
          (((ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
            detCore t₁.eval n (cand.take (bdyPairLen n)) == detTargetImage w x) true).toReal ≤
            ((ProbComp.eval (M' x)) true).toReal := by
        rw [hlawA (n, detTargetImage w x) (coinBudget n) (hbd w (by omega) x rfl), PMF.map_comp]
        have hRHS : ProbComp.eval (M' x) = (BitString.uniformList (coinBudget n)).map fun coins =>
            (List.range (n - 1)).any fun i => tryInv x coins i := by
          simp only [M', n, ProbComp.eval_map, BitString.eval_sampleList]
        rw [hRHS]
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (Cslib.Probability.PMF.map_true_mono _ fun coins _ htry =>
            List.any_eq_true.mpr ⟨w, List.mem_range.mpr hw_lt, htry⟩)
      linarith
    have hfail_w_gt : 1 / 3 <
        (((ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
          detCore t₁.eval n (cand.take (bdyPairLen n)) != detTargetImage w x) true).toReal := by
      have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false
        ((ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
          detCore t₁.eval n (cand.take (bdyPairLen n)) == detTargetImage w x)
      have hfalse_eq :
          ((ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
            detCore t₁.eval n (cand.take (bdyPairLen n)) == detTargetImage w x) false =
          ((ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
            detCore t₁.eval n (cand.take (bdyPairLen n)) != detTargetImage w x) true := by
        simp only [PMF.map_apply]
        refine tsum_congr fun cand => ?_
        by_cases heq : detCore t₁.eval n (cand.take (bdyPairLen n)) = detTargetImage w x
        · simp [heq]
        · simp [heq]
      rw [← hfalse_eq]
      linarith
    let y₀ : List Bool :=
      BitString.binaryWord (bdyLenWidth n) w ++ prog ++ List.replicate padLen false
    have hy₀_len : y₀.length = bdyPairLen n := by
      have hbw : (BitString.binaryWord (bdyLenWidth n) w).length = bdyLenWidth n :=
        BitString.length_binaryWord
          (lt_of_le_of_lt hw_le (Nat.lt_pow_succ_log_self Nat.one_lt_two n))
      simp only [y₀, List.length_append, List.length_replicate, hbw, bdyPairLen_eq, padLen, w]
      omega
    have hy₀_core : detCore t₁.eval n y₀ = detTargetImage w x := by
      rw [detCore_eq_detTargetImage_iff]
      refine ⟨?_, ?_⟩
      · simpa only [y₀, List.append_nil] using
          bdyDecodeIdx_plant hw_le prog (List.replicate padLen false) []
      · have hp : bdyDecodeProg n y₀ = prog := by
          simpa only [y₀, List.append_nil] using
            bdyDecodeProg_plant prog (List.replicate padLen false) [] hw_le
        rw [hp, hprog_eq]
    have hy₀_yes : y₀ ∈ Fail.yes := by
      change (1 : ℝ) / 6 ≤ ((ProbComp.eval (failExp y₀)) true).toReal
      have hn_rec : GeneratorReindex.parameter bdyPairLen y₀.length = n := by
        rw [hy₀_len]; exact GeneratorReindex.parameter_apply_of_strictMono bdyPairLen_strictMono n
      have hpmf : ProbComp.eval (failExp y₀) =
          (ProbComp.eval (A n (detTargetImage w x))).map fun cand =>
            detCore t₁.eval n (cand.take (bdyPairLen n)) != detTargetImage w x := by
        dsimp only [failExp]
        rw [hn_rec, hy₀_len, ite_eq_left (by simp), hy₀_core, ProbComp.eval_map]
      rw [hpmf]
      linarith
    have hsparse : IsSparseAt Fail (1 / ((bdyPairLen n : ℕ) : ℝ) ^ 6) (bdyPairLen n) := by
      classical
      rw [isSparseAt_iff]
      let n' := bdyPairLen n
      let F : Finset (BitString n') :=
        Finset.univ.filter fun y : BitString n' => List.ofFn y ∉ Fail.no
      have hF_point : ∀ y ∈ F,
          (1 : ℝ) / 12 ≤ ((ProbComp.eval (failExp (List.ofFn y))) true).toReal := by
        intro y hy
        have hnot : List.ofFn y ∉ Fail.no := (Finset.mem_filter.mp hy).2
        simp only [Fail, Set.mem_ofPred_eq, not_le] at hnot
        exact hnot.le
      have havg_fail :
          ((F.card : ℝ) / (2 : ℝ) ^ n') * (1 / 12 : ℝ) ≤
            ((ProbComp.eval
              (OneWayReindex.familyInversionGame bdyPairLen (detCore t₁.eval) A n))
                false).toReal := by
        have hsum_ge : ((F.card : ℝ) / (2 : ℝ) ^ n') * (1 / 12 : ℝ) ≤
            (((BitString.uniformList n').bind fun y => ProbComp.eval (failExp y)) true).toReal := by
          have hbind : ((BitString.uniformList n').bind fun y => ProbComp.eval (failExp y)) true =
              (∑ y : BitString n', (ProbComp.eval (failExp (List.ofFn y))) true) /
                (2 : ℝ≥0∞) ^ n' := by
            simp only [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype,
              PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat, Function.comp_def, ← Finset.mul_sum, div_eq_mul_inv,
              mul_comm]
          rw [hbind, ENNReal.toReal_div, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
            ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_mul_eq_mul_div,
            div_le_div_iff_of_pos_right (by positivity)]
          calc (F.card : ℝ) * (1 / 12 : ℝ)
              = ∑ _y ∈ F, (1 / 12 : ℝ) := by simp [mul_comm]
            _ ≤ ∑ y ∈ F, ((ProbComp.eval (failExp (List.ofFn y))) true).toReal :=
                Finset.sum_le_sum fun y hy => hF_point y hy
            _ ≤ ∑ y : BitString n', ((ProbComp.eval (failExp (List.ofFn y))) true).toReal :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        refine hsum_ge.trans_eq (congrArg ENNReal.toReal ?_)
        have h1 : (BitString.uniformList n').bind (fun y => ProbComp.eval (failExp y)) =
            (BitString.uniformList n').bind fun y =>
              (ProbComp.eval (A n (detCore t₁.eval n y))).map fun cand =>
                detCore t₁.eval n (cand.take (bdyPairLen n)) != detCore t₁.eval n y := by
          apply PMF.bind_congr_on_support
          intro y hy
          have hy_bdy : y.length = bdyPairLen n := BitString.length_of_mem_support_uniformList hy
          have hn_rec : GeneratorReindex.parameter bdyPairLen y.length = n := by
            rw [hy_bdy]
            exact GeneratorReindex.parameter_apply_of_strictMono bdyPairLen_strictMono n
          dsimp only [failExp]
          rw [hn_rec, hy_bdy, ite_eq_left (by simp), ProbComp.eval_map]
        have h2 :
            (ProbComp.eval
              (OneWayReindex.familyInversionGame bdyPairLen (detCore t₁.eval) A n)).map Bool.not =
            (BitString.uniformList n').bind fun y =>
              (ProbComp.eval (A n (detCore t₁.eval n y))).map fun cand =>
                detCore t₁.eval n (cand.take (bdyPairLen n)) != detCore t₁.eval n y := by
          simp only [OneWayReindex.familyInversionGame, ProbComp.eval_bind,
            BitString.eval_sampleList, ProbComp.eval_pure, PMF.map_bind, n']
          apply PMF.bind_congr_on_support
          intro y _
          simp only [PMF.map, PMF.pure_bind, Function.comp_def]
          rfl
        have hnot_eq :
            ((ProbComp.eval (OneWayReindex.familyInversionGame
              bdyPairLen (detCore t₁.eval) A n)).map Bool.not) true =
            (ProbComp.eval (OneWayReindex.familyInversionGame
              bdyPairLen (detCore t₁.eval) A n)) false := by
          rw [PMF.map_apply, tsum_bool]
          simp
        rw [h1, ← h2, hnot_eq]
      have hfail_lt :
          ((ProbComp.eval
            (OneWayReindex.familyInversionGame bdyPairLen (detCore t₁.eval) A n))
              false).toReal < 1 / ((q.eval n : ℕ) : ℝ) := by
        have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false (ProbComp.eval
          (OneWayReindex.familyInversionGame bdyPairLen (detCore t₁.eval) A n))
        have hsucc : 1 - 1 / ((q.eval n : ℕ) : ℝ) <
            ((ProbComp.eval (OneWayReindex.familyInversionGame
              bdyPairLen (detCore t₁.eval) A n)) true).toReal := hA_n
        linarith
      have hn'_le : bdyPairLen n ≤ 2 * n + 2 := bdyPairLen_le_two_mul_add_two n
      have hbd_sp := bdyPairLen_sparse_from_fail (F := F) hn'_le (by simp [q])
        (havg_fail.trans_lt hfail_lt)
      convert hbd_sp using 3
    obtain ⟨z, hz_len, hz_prob⟩ := hDec_n hsparse y₀ hy₀_len hy₀_yes
    have hDec'_eq : Dec' z = y₀ := hDec'_spec z y₀ hz_prob
    have hRecon_eq : ReconDet z = x := by
      have hn_rec : GeneratorReindex.parameter bdyPairLen y₀.length = n := by
        rw [hy₀_len]; exact GeneratorReindex.parameter_apply_of_strictMono bdyPairLen_strictMono n
      have hprog_rec : bdyDecodeProg n y₀ = prog := by
        simpa only [y₀, List.append_nil] using
          bdyDecodeProg_plant prog (List.replicate padLen false) [] hw_le
      dsimp only [ReconDet]
      rw [hDec'_eq, hn_rec, hprog_rec, hprog_eq, Option.getD_some]
    have hlog1' : cRecon + 1 ≤ Nat.log 2 n := hlog1
    have hlog2' : 2 * Nat.log 2 n ≤ n := hlog2
    have hlog_n_le : Nat.log 2 n ≤ Nat.log 2 (bdyPairLen n) :=
      Nat.log_mono_right (Nat.le_of_succ_le (le_bdyPairLen n))
    have hz_len_ub : z.length + 3 * Nat.log 2 n ≤ Nat.log 2 n + 1 + n := by
      have hz0 : z.length = bdyPairLen x.length - 3 * Nat.log 2 (bdyPairLen x.length) := by
        simpa using hz_len
      have h3le : 3 * Nat.log 2 n ≤ 3 * Nat.log 2 (bdyPairLen n) := Nat.mul_le_mul_left 3 hlog_n_le
      have hb_eq : bdyPairLen n = Nat.log 2 n + 1 + n := rfl
      have hz1 : z.length = bdyPairLen n - 3 * Nat.log 2 (bdyPairLen n) := hz0
      have hz2 : z.length ≤ bdyPairLen n - 3 * Nat.log 2 n := by
        rw [hz1]; exact Nat.sub_le_sub_left h3le _
      omega
    have hz_le_n : z.length ≤ n := by omega
    have hstep_t₂ : pRecon.eval (encBits z).length ≤ t₂.eval (ReconDet z).length := by
      rw [encBits_apply, hRecon_eq]
      exact (hpRecon_mono hz_le_n).trans (by simp only [t₂, n, Polynomial.eval_add]; omega)
    have hK_t₂ := hRecon_K (t := t₂.eval) z hstep_t₂
    rw [hRecon_eq, encBits_apply] at hK_t₂
    have hno_yes : (n : ℕ∞) < timeBounded t₂.eval x + (Nat.log 2 n : ℕ∞) := hx_yes.2
    have hcomb : (n : ℕ∞) < ((z.length + cRecon + Nat.log 2 n : ℕ) : ℕ∞) := by
      calc (n : ℕ∞)
          < timeBounded t₂.eval x + (Nat.log 2 n : ℕ∞) := hno_yes
        _ ≤ (z.length + cRecon : ℕ) + (Nat.log 2 n : ℕ∞) := by gcongr
        _ = ((z.length + cRecon + Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
    have hlt_nat : n < z.length + cRecon + Nat.log 2 n := by exact_mod_cast hcomb
    omega
  · -- NO case: `K^{t₂}(x) ≥ n - 1`, so no program of length ≤ `n - 2` produces `x` in `t₁(n)`
    -- steps.
    subst hx
    let n := x.length
    have hK_ge : ((n - 1 : ℕ) : ℕ∞) ≤ timeBounded t₂.eval x := by
      have h1 : (n : ℕ∞) ≤ timeBounded t₂.eval x + 1 := hx_no
      cases hval : timeBounded t₂.eval x with
      | top => simp
      | coe m =>
        rw [hval] at h1
        have hm : n ≤ m + 1 := by exact_mod_cast h1
        exact_mod_cast (show n - 1 ≤ m by omega)
    have hnever : ∀ coins : List Bool,
        ((List.range (n - 1)).any fun i => tryInv x coins i) = false := by
      intro coins
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨i, hi_mem, hi_try⟩ := List.any_eq_true.mp htrue
      have hi_le : i ≤ n - 2 := by rw [List.mem_range] at hi_mem; omega
      have hcore := beq_iff_eq.mp hi_try
      obtain ⟨hidx, hrun⟩ := detCore_eq_detTargetImage_iff.mp hcore
      let prog := bdyDecodeProg n ((evalA (n, detTargetImage i x) coins).take (bdyPairLen n))
      have hprog_len : prog.length ≤ n - 2 :=
        (length_bdyDecodeProg_le n _).trans (hidx.le.trans hi_le)
      have hK_t₁ : timeBounded t₁.eval x ≤ ((n - 2 : ℕ) : ℕ∞) :=
        timeBounded_le_natCast_iff.mpr ⟨prog, hprog_len, hrun⟩
      have hcomb : ((n - 1 : ℕ) : ℕ∞) ≤ ((n - 2 : ℕ) : ℕ∞) :=
        hK_ge.trans ((timeBounded_anti h₁₂ x).trans hK_t₁)
      have hnat : n - 1 ≤ n - 2 := by exact_mod_cast hcomb
      omega
    have hM'_eq : ProbComp.eval (Bool.not <$> M' x) = PMF.pure true := by
      simp only [M', ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp]
      have hfn : (Bool.not ∘ fun coins => (List.range (n - 1)).any fun i => tryInv x coins i) =
          Function.const _ true := funext fun coins => by simp [hnever coins]
      rw [hfn, PMF.map_const]
    change (2 : ℝ) / 3 ≤ ((ProbComp.eval (Bool.not <$> M' x)) true).toReal
    rw [hM'_eq]
    simp
    norm_num

end Papers.lipics_itcs_2026_97
