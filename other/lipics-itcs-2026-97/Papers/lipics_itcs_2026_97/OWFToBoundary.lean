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

public import Papers.lipics_itcs_2026_97.BoundaryDetToOWF
public import Papers.lipics_itcs_2026_97.BoundaryToOWF
public import Papers.lipics_itcs_2026_97.Defs
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.lipics_itcs_2026_97.Pow2PrefixPadTM
import Papers.lipics_itcs_2026_97.Rate1CondEPPRG

/-!
# One-Way Functions Imply Boundary Hardness of `(r)K^poly` (Theorems 4.7, 4.1, and 4.2)

This module completes the characterization of one-way functions via boundary hardness of
time-bounded and randomized time-bounded Kolmogorov complexity:

* `theorem_4_7`: existence of a one-way function implies `boundary-MINrK^{poly} ∉ ioPromiseBPP`.
* `boundaryMINKPolyNotIn_ioPromiseBPP_of_oneWay`: existence of a one-way function implies
  `boundary-MINK^{poly} ∉ ioPromiseBPP`.
* `theorem_4_1`: `(∃ f, OneWay f) ↔ boundaryMINrKPolyNotIn ioPromiseBPP`.
* `theorem_4_2`: under `E_not_subset_ioSIZE`,
  `(∃ f, OneWay f) ↔ boundaryMINKPolyNotIn ioPromiseBPP`.

The proof combines:
1. The scheduled conditionally-entropy-preserving PRG `exists_schedule_condEPPRG` (from
   `Rate1CondEPPRG`) along the power-of-two seed schedule `pow2Seed C_pad N = 2^(⌊log₂ N⌋ / C_pad)`.
2. The simultaneous `K^t` and `rK_{2/3}^t` upper bound `exists_pow2PrefixPad_bounds` (from
   `Pow2PrefixPadTM`) for padded PRG outputs `G(z_core) ++ pad'` with linear-time tail copying.
3. A Shannon-entropy tail bound (`sum_mem_finset_le_of_entropy_ge`) showing that the padded PRG
   distribution `Y_N = G(U_s | E_s) || U_{N - |G|}` puts mass at least `9 / 10` on strings with
   high `(r)K^{t₂}` complexity, hence inside `boundary-MIN(r)K.yes`, whereas uniform strings lie in
   `boundary-MIN(r)K.no` with probability at least `1 / 2`.
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability Cslib.Kolmogorov
open Cslib.Crypto
open scoped BigOperators ENNReal NNReal

/-! ### Helper for reindexing `BitString` along length equalities -/

private def castBitString {a b : ℕ} (h : a = b) (x : BitString a) : BitString b :=
  fun i => x (i.cast h.symm)

private theorem castBitString_injective {a b : ℕ} (h : a = b) :
    Function.Injective (castBitString h) := by
  intro x y hxy
  ext i
  have := congrFun hxy (i.cast h)
  simpa [castBitString] using this

private theorem ofFn_castBitString {a b : ℕ} (h : a = b) (x : BitString a) :
    List.ofFn (castBitString h x) = List.ofFn x := by
  subst h; rfl

/-! ### Power-of-two seed schedule -/

/-- Power-of-two seed schedule `s(N) = 2 ^ (⌊log₂ N⌋ / C_pad)` for `N ≥ 1` (and `0` at `N = 0`). -/
private def pow2Seed (C_pad N : ℕ) : ℕ :=
  if N = 0 then 0 else 2 ^ (Nat.log 2 N / C_pad)

private theorem pow2Seed_le (C_pad N : ℕ) :
    pow2Seed C_pad N ≤ N := by
  unfold pow2Seed
  split_ifs with hN
  · omega
  · have hdiv : Nat.log 2 N / C_pad ≤ Nat.log 2 N := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by omega) hdiv).trans (Nat.pow_log_le_self 2 hN)

private theorem le_pow2Seed_poly {C_pad : ℕ} (hC : 1 ≤ C_pad) (N : ℕ) :
    N ≤ (2 * pow2Seed C_pad N + 2) ^ C_pad := by
  unfold pow2Seed
  split_ifs with hN
  · subst hN; exact Nat.zero_le _
  · set m := Nat.log 2 N / C_pad
    have hlt_log : Nat.log 2 N < C_pad * (m + 1) := by
      have hdiv : C_pad * m + Nat.log 2 N % C_pad = Nat.log 2 N :=
        Nat.div_add_mod (Nat.log 2 N) C_pad
      have hmod : Nat.log 2 N % C_pad < C_pad := Nat.mod_lt _ (by omega)
      nlinarith
    have hlt : N < 2 ^ (C_pad * (m + 1)) :=
      (Nat.lt_pow_succ_log_self (by omega : 1 < 2) N).trans_le
        (Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hlt_log))
    have hpow : 2 ^ (C_pad * (m + 1)) = (2 * 2 ^ m) ^ C_pad := by
      rw [mul_comm C_pad (m + 1), pow_mul, pow_succ']
    have hbase : 2 * 2 ^ m ≤ 2 * 2 ^ m + 2 := by omega
    exact le_of_lt (hlt.trans_le (by rw [hpow]; exact Nat.pow_le_pow_left hbase C_pad))

private theorem tendsto_pow2Seed {C_pad : ℕ} (hC : 1 ≤ C_pad) :
    Tendsto (pow2Seed C_pad) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ (C_pad * B), fun N hN => ?_⟩
  have hN0 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hN)
  simp only [pow2Seed, hN0, ↓reduceIte]
  have hlog : C_pad * B ≤ Nat.log 2 N := by
    have h1 := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have hdiv : B ≤ Nat.log 2 N / C_pad := by
    calc B = (C_pad * B) / C_pad := (Nat.mul_div_right B (by omega)).symm
      _ ≤ Nat.log 2 N / C_pad := Nat.div_le_div_right hlog
  exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := B))).trans
    (Nat.pow_le_pow_right (by omega) hdiv)

private theorem computableInPolyTime_pow2Seed (C_pad : ℕ) :
    ComputableInPolyTime (pow2Seed C_pad) encUnary encUnary := by
  have hdiv : ComputableInPolyTime (fun N => Nat.log 2 N / C_pad) encUnary encUnary :=
    (ComputableInPolyTime.unary_div_const C_pad).comp ComputableInPolyTime.unary_log_two
  have hrep : ComputableInPolyTime (fun k : ℕ => List.replicate k true) encUnary encBits :=
    ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits) fun _ => rfl
  have hword : ComputableInPolyTime (fun N => List.replicate (Nat.log 2 N / C_pad) true)
      encUnary encBits := hrep.comp hdiv
  have hval : ComputableInPolyTime
      (fun N => BitString.boundedBinaryValue N (List.replicate (Nat.log 2 N / C_pad) true))
      encUnary encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput ComputableInPolyTime.id' hword
  have hmin : ComputableInPolyTime
      (fun N => min N
        (BitString.boundedBinaryValue N (List.replicate (Nat.log 2 N / C_pad) true) + 1))
      encUnary encUnary := by
    have hplus : ComputableInPolyTime
        (fun N => BitString.boundedBinaryValue N (List.replicate (Nat.log 2 N / C_pad) true) + 1)
        encUnary encUnary :=
      ComputableInPolyTime.unary_add' hval (.const 1)
    exact ComputableInPolyTime.unary_min.comp (ComputableInPolyTime.id'.prod hplus)
  refine hmin.of_enc_eq fun N => ?_
  congr 1
  unfold pow2Seed
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [hN, ↓reduceIte]
    have hbv := BitString.binaryValue_replicate_true (Nat.log 2 N / C_pad)
    have hle : 2 ^ (Nat.log 2 N / C_pad) ≤ N :=
      (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 hN)
    rw [BitString.boundedBinaryValue_eq]
    have hlt : BitString.binaryValue (List.replicate (Nat.log 2 N / C_pad) true) ≤ N := by omega
    rw [Nat.min_eq_right hlt, hbv, Nat.min_eq_right hle]

/-! ### Shannon-entropy tail bound on small sets -/

private theorem mul_neg_logb_two_le_two_aux {q : ℝ} (hq0 : 0 < q) :
    q * (-Real.logb 2 q) ≤ 2 := by
  have hlog_half := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at hlog_half
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith
  have hlog_inv : Real.log (1 / q) ≤ 1 / q - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hq0)
  have hq_log : q * (-Real.log q) ≤ 1 - q := by
    rw [← Real.log_inv, ← one_div]
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hq0.le
    rwa [mul_sub, mul_one_div_cancel hq0.ne', mul_one] at hmul
  rw [Real.logb, ← neg_div, ← mul_div_assoc]
  have hnum : q * -Real.log q ≤ 1 := by linarith
  calc
    (q * -Real.log q) / Real.log 2 ≤ 1 / Real.log 2 :=
      div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hlog2
    _ = 2 := by norm_num

private theorem sum_surprisal_finset_le {N : ℕ} (p : PMF (BitString N))
    (T : Finset (BitString N)) {M : ℝ} (hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ M) :
    ∑ y ∈ T, (p y).toReal * PMF.surprisal p y ≤ (∑ y ∈ T, (p y).toReal) * M + 2 := by
  classical
  set q : ℝ := ∑ y ∈ T, (p y).toReal
  rcases (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg : 0 ≤ q).eq_or_lt with hq0 | hq_pos
  · have hall0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp hq0.symm
    rw [Finset.sum_eq_zero fun y hy => by simp [hall0 y hy], show q = 0 from hq0.symm, zero_mul]
    norm_num
  obtain ⟨y₀, hy₀, hpy₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_pos.ne'
  let pT : PMF (BitString N) :=
    p.filter (T : Set (BitString N))
      ⟨y₀, hy₀, (p.mem_support_iff y₀).2 fun h => hpy₀ (by simp [h])⟩
  have hmeas : (p.toOuterMeasure (T : Set (BitString N))).toReal = q := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp [q]
  have hterm (y : BitString N) : q * ((pT y).toReal * PMF.surprisal pT y) =
      if y ∈ T then (p y).toReal * PMF.surprisal p y + (p y).toReal * Real.logb 2 q else 0 := by
    rw [PMF.surprisal, PMF.surprisal, Cslib.Probability.PMF.filter_apply_toReal, hmeas]
    simp only [Finset.mem_coe]
    split_ifs
    · rcases eq_or_ne (p y).toReal 0 with h0 | h0
      · simp [h0]
      · rw [Real.logb_div h0 hq_pos.ne', ← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
        ring
    · simp
  have hident : q * PMF.entropy pT =
      ∑ y ∈ T, (p y).toReal * PMF.surprisal p y + q * Real.logb 2 q := by
    rw [PMF.entropy_eq_sum_surprisal, Finset.mul_sum, Finset.sum_congr rfl fun y _ => hterm y,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hpT_zero : ∀ y ∉ T, pT y = 0 := fun y hy => by
    have hnot : y ∉ (T : Set (BitString N)) := by simpa using hy
    exact PMF.filter_apply_eq_zero_of_notMem _ hnot
  have hsum_sub : ∑ y : {x : BitString N // x ∈ T}, pT y.1 = 1 := by
    rw [Finset.sum_coe_sort T (fun y => pT y)]
    have hfull : ∑ y ∈ T, pT y = ∑ y : BitString N, pT y :=
      Finset.sum_subset (Finset.subset_univ T) fun y _ hy => hpT_zero y hy
    have hts : ∑ y : BitString N, pT y = ∑' y : BitString N, pT y := (tsum_fintype _).symm
    rw [hfull, hts, pT.tsum_coe]
  let pSub : PMF {x : BitString N // x ∈ T} :=
    ⟨fun y => pT y.1, hsum_sub ▸ hasSum_fintype (fun y : {x : BitString N // x ∈ T} => pT y.1)⟩
  have hmap_sub : pSub.map Subtype.val = pT := by
    ext y
    rw [PMF.map_apply]
    by_cases hy : y ∈ T
    · rw [tsum_eq_single (⟨y, hy⟩ : {x : BitString N // x ∈ T})]
      · simp only [↓reduceIte]; rfl
      · rintro ⟨z, hz⟩ hne
        have hzy : y ≠ z := fun h => hne (Subtype.ext h.symm)
        simp [hzy]
    · rw [hpT_zero y hy, tsum_eq_zero_iff]
      rintro ⟨z, hz⟩
      have hzy : y ≠ z := fun h => hy (h ▸ hz)
      simp [hzy]
  have hent_pT : PMF.entropy pT ≤ M := by
    rw [← hmap_sub, PMF.entropy_map_of_injective pSub Subtype.val_injective]
    have hle_log := PMF.entropy_le_log_card pSub
    have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨y₀, hy₀⟩
    have hcard_eq : (Fintype.card {x : BitString N // x ∈ T} : ℝ) = (T.card : ℝ) := by
      simp [Fintype.card_coe]
    rw [hcard_eq] at hle_log
    exact hle_log.trans <|
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hcard_pos).mpr hcard
  have hq_log := mul_neg_logb_two_le_two_aux hq_pos
  rw [mul_neg] at hq_log
  linarith [mul_le_mul_of_nonneg_left hent_pT hq_pos.le]

/-- **Shannon-entropy tail bound**: if `S ⊆ {0, 1}^N` has size at most `2 ^ (N - L)`, then any
distribution `p` on `{0, 1}^N` satisfies `Pr[p ∈ S] * L ≤ N - H(p) + 4`. -/
private theorem sum_mem_finset_le_of_entropy_ge {N L : ℕ} (hLN : L ≤ N)
    (p : PMF (BitString N)) (S : Finset (BitString N)) (hS : S.card ≤ 2 ^ (N - L)) :
    (∑ y ∈ S, (p y).toReal) * (L : ℝ) ≤ (N : ℝ) - PMF.entropy p + 4 := by
  set q : ℝ := ∑ y ∈ S, (p y).toReal
  have hSc_sum : ∑ y ∈ Sᶜ, (p y).toReal = 1 - q := by
    linarith [Finset.sum_add_sum_compl S fun y => (p y).toReal, PMF.sum_toReal p]
  have hS_real : (S.card : ℝ) ≤ (2 : ℝ) ^ ((N - L : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hS
  have hSc_real : (Sᶜ.card : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    have hle : Sᶜ.card ≤ (Finset.univ : Finset (BitString N)).card := Finset.card_le_univ _
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using (by exact_mod_cast hle :
      (Sᶜ.card : ℝ) ≤ ((Finset.univ : Finset (BitString N)).card : ℝ))
  have hin := sum_surprisal_finset_le p S hS_real
  have hout := sum_surprisal_finset_le p Sᶜ hSc_real
  rw [hSc_sum] at hout
  have hsplit := Finset.sum_add_sum_compl S fun y => (p y).toReal * PMF.surprisal p y
  rw [← PMF.entropy_eq_sum_surprisal p] at hsplit
  have hsub : ((N - L : ℕ) : ℝ) = (N : ℝ) - (L : ℝ) := Nat.cast_sub hLN
  rw [hsub] at hin
  linarith

/-! ### Counting bounds on `BitString N` -/

private theorem card_filter_timeBounded_le_lt (N : ℕ) (t : ℕ → ℕ) (r : ℕ) :
    (Finset.univ.filter fun x : BitString N =>
      timeBounded t (List.ofFn x) ≤ (r : ℕ∞)).card < 2 ^ (r + 1) := by
  classical
  let S : Finset (BitString N) :=
    Finset.univ.filter fun x : BitString N => timeBounded t (List.ofFn x) ≤ (r : ℕ∞)
  have hsub : (S.image List.ofFn : Set (List Bool)) ⊆
      {x : List Bool | x.length = N ∧ timeBounded t x < ((r + 1 : ℕ) : ℕ∞)} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨List.length_ofFn, lt_of_le_of_lt hw ?_⟩
    exact_mod_cast Nat.lt_succ_self r
  have hinj : Function.Injective (List.ofFn : BitString N → List Bool) :=
    fun _ _ h => List.ofFn_inj.mp h
  have hcard_eq : (S.image List.ofFn).card = S.card :=
    Finset.card_image_of_injective S hinj
  have henc := (Set.encard_le_encard hsub).trans_lt (encard_setOf_timeBounded_lt t N (r + 1))
  rw [Set.encard_coe_eq_coe_finsetCard, hcard_eq] at henc
  exact_mod_cast henc

private theorem card_filter_randTimeBounded_oneThird_le_lt (N : ℕ) (t : ℕ → ℕ) (r : ℕ) :
    (Finset.univ.filter fun x : BitString N =>
      randTimeBounded (1 / 3) t (List.ofFn x) ≤ (r : ℕ∞)).card < 3 * 2 ^ (r + 1) := by
  classical
  have heq : (Finset.univ.filter fun x : BitString N =>
      randTimeBounded (1 / 3) t (List.ofFn x) ≤ (r : ℕ∞)) =
      (Finset.univ.filter fun x : BitString N =>
        randTimeBoundedAt (1 / 3) (t N) (List.ofFn x) ≤ (r : ℕ∞)) := by
    ext x
    simp [randTimeBounded_eq_at, List.length_ofFn]
  rw [heq]
  exact card_filter_randTimeBoundedAt_oneThird_le_lt N (t N) r

/-! ### Unified OWF-to-boundary-hardness contradiction -/

/-- Unified core of Theorem 4.7 (for both `boundary-MINrK` and `boundary-MINK`): if a one-way
function exists, then no promise problem `P` whose YES instances contain all strings of length `N`
satisfying `K^{t₁}(x) + 2 ≤ N`, `rK_{2/3}^{t₁}(x) + 4 ≤ N`, and avoiding a small bad set `B N` of
size `≤ 2 ^ (N - (⌊log₂ N⌋ - 3))`, and whose NO instances cover at least half of `{0, 1}^N`, can
belong to `ioPromiseBPP`. -/
private theorem not_ioPromiseBPP_of_oneWay_and_bounds {f : List Bool → List Bool} (hf : OneWay f)
    (t₁ : Polynomial ℕ) (ht₁ : ∀ n, 2 * n ≤ t₁.eval n)
    (P : PromiseProblem (List Bool)) [DecidablePred (· ∈ P.no)]
    (B : ∀ N, Finset (BitString N))
    (hB_card : ∀ᶠ N : ℕ in atTop, (B N).card ≤ 2 ^ (N - (Nat.log 2 N - 3)))
    (hP_yes : ∀ᶠ N : ℕ in atTop, ∀ x : BitString N, x ∉ B N →
      timeBounded t₁.eval (List.ofFn x) + 2 ≤ (N : ℕ∞) →
      randTimeBounded ((2 : ℝ) / 3) t₁.eval (List.ofFn x) + 4 ≤ (N : ℕ∞) →
      List.ofFn x ∈ P.yes)
    (hP_no : ∀ᶠ N : ℕ in atTop,
      2 ^ (N - 1) ≤ (Finset.univ.filter fun x : BitString N => List.ofFn x ∈ P.no).card) :
    P ∉ ioPromiseBPP := by
  classical
  intro hP
  -- Obtain a rate-1 conditionally-entropy-preserving PRG with stretch `γ = 4`, error `1 / s`
  obtain ⟨G, α, E, hE, hG_poly, hG_len, hent, hsec⟩ := exists_schedule_condEPPRG hf 1 4
  -- Obtain simultaneous `K^t` and `rK_{2/3}^t` upper bounds for `G(z_core) ++ pad'`
  obtain ⟨c_hdr, d_G, c_G, hpad_bd⟩ := exists_pow2PrefixPad_bounds hG_poly
  -- Choose the schedule exponent `C_pad`
  let C_pad : ℕ := max (d_G + 3) (20 * (α + 5))
  have hC_pos : 1 ≤ C_pad := by omega
  have hC_d : d_G + 3 ≤ C_pad := le_max_left _ _
  have hC_a : 20 * (α + 5) ≤ C_pad := le_max_right _ _
  -- Amplify the `ioPromiseBPP` solver to error `≤ 2^(-7) = 1 / 128`
  obtain ⟨p, V, hV, hfreq_V⟩ := ioPromiseBPP_amplification hP (Polynomial.C 7)
  -- Build the PPT distinguisher `D(N, y)` that pads `y` with `N - |y|` random bits and runs `V`
  let D : Distinguisher := fun N y => do
    let pad' ← BitString.sampleList (N - y.length)
    let x := y ++ pad'
    let coins ← BitString.sampleList (p.eval x.length)
    return V (x, coins)
  have hD_ppt : IsPPT encBool D := by
    have hsub : ComputableInPolyTime (fun z : ℕ × List Bool => z.1 - z.2.length)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_sub' (.fst _ _)
        (ComputableInPolyTime.length_bits.comp (.snd _ _))
    have hpad_ppt : IsPPTOn (encPair encUnary encBits) encBits
        (fun z : ℕ × List Bool => BitString.sampleList (z.1 - z.2.length)) :=
      isPPTOn_sampleList.preprocess hsub
    have hx_ppt : IsPPTOn (encPair encUnary encBits) encBits
        (fun z : ℕ × List Bool => (fun pad' => z.2 ++ pad') <$> BitString.sampleList (z.1 -
          z.2.length)) :=
      hpad_ppt.map_with (ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.snd encUnary encBits).comp (.fst _ _)) (.snd _ _))
    have hp_len : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary :=
      (ComputableInPolyTime.unary_eval p).comp ComputableInPolyTime.length_bits
    have hver_ppt : IsPPTOn encBits encBool
        (fun x : List Bool => (fun coins => V (x,
          coins)) <$> BitString.sampleList (p.eval x.length)) :=
      (isPPTOn_sampleList.preprocess hp_len).map_with hV
    have hbind : IsPPTOn (encPair encUnary encBits) encBool
        (fun z : ℕ × List Bool => do
          let x ← (fun pad' => z.2 ++ pad') <$> BitString.sampleList (z.1 - z.2.length)
          (fun coins => V (x, coins)) <$> BitString.sampleList (p.eval x.length)) :=
      hx_ppt.bind hver_ppt
    refine hbind.congr fun z => ?_
    simp [D, map_eq_bind_pure_comp, bind_assoc]
  -- Instantiate PRG security along `pow2Seed C_pad`
  have hsec_D := hsec C_pad (pow2Seed C_pad)
    (computableInPolyTime_pow2Seed C_pad) (tendsto_pow2Seed hC_pos)
    (pow2Seed_le C_pad) (le_pow2Seed_poly hC_pos) D hD_ppt
  have hent_N : ∀ᶠ N : ℕ in atTop,
      ((pow2Seed C_pad N : ℕ) : ℝ) - (α : ℝ) * (Nat.log 2 (pow2Seed C_pad N) : ℝ) ≤
        PMF.entropy ((PMF.uniformOfFinset (E (pow2Seed C_pad N)) (hE (pow2Seed C_pad N))).map
          fun x => BitString.ofList
            (pow2Seed C_pad N + 4 * Nat.log 2 (pow2Seed C_pad N)) (G (List.ofFn x))) :=
    (tendsto_pow2Seed hC_pos).eventually hent
  -- Thresholds for `N` large enough
  let M₀ : ℕ := max 100 (max (c_hdr + 5) (c_G * 2 ^ (d_G + 2) + 10))
  have hev_all : ∀ᶠ N : ℕ in atTop,
      2 ^ (C_pad * M₀) ≤ N ∧
      (B N).card ≤ 2 ^ (N - (Nat.log 2 N - 3)) ∧
      (∀ x : BitString N, x ∉ B N →
        timeBounded t₁.eval (List.ofFn x) + 2 ≤ (N : ℕ∞) →
        randTimeBounded ((2 : ℝ) / 3) t₁.eval (List.ofFn x) + 4 ≤ (N : ℕ∞) →
        List.ofFn x ∈ P.yes) ∧
      2 ^ (N - 1) ≤ (Finset.univ.filter fun x : BitString N => List.ofFn x ∈ P.no).card ∧
      ((pow2Seed C_pad N : ℕ) : ℝ) - (α : ℝ) * (Nat.log 2 (pow2Seed C_pad N) : ℝ) ≤
        PMF.entropy ((PMF.uniformOfFinset (E (pow2Seed C_pad N)) (hE (pow2Seed C_pad N))).map
          fun x => BitString.ofList
            (pow2Seed C_pad N + 4 * Nat.log 2 (pow2Seed C_pad N)) (G (List.ofFn x))) ∧
      (Game.advantage
        ((((PMF.uniformOfFinset (E (pow2Seed C_pad N))
          (hE (pow2Seed C_pad N))).map List.ofFn).map G).bind
          fun y => ProbComp.eval (D N y))
        ((BitString.uniformList (pow2Seed C_pad N + 4 * Nat.log 2 (pow2Seed C_pad N))).bind
          fun y => ProbComp.eval (D N y)) : ℝ) ≤ 1 / (pow2Seed C_pad N : ℝ) ^ 1 := by
    filter_upwards [eventually_ge_atTop (2 ^ (C_pad * M₀)), hB_card, hP_yes, hP_no, hent_N, hsec_D]
      with N hN hBc hPy hPn hEn hSec
    exact ⟨hN, hBc, hPy, hPn, hEn, hSec⟩
  -- Intersect with the infinitely many lengths where `V` succeeds
  obtain ⟨N, ⟨hN_big, hBc, hPy, hPn, hEn, hSec⟩, hV_yes, hV_no⟩ :=
    (hev_all.and_frequently hfreq_V).exists
  have hN0 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hN_big)
  set m : ℕ := Nat.log 2 N / C_pad
  have hm_ge_M0 : M₀ ≤ m := by
    have hlog : C_pad * M₀ ≤ Nat.log 2 N := by
      have h1 := Nat.log_mono_right (b := 2) hN_big
      rwa [Nat.log_pow (by omega : 1 < 2)] at h1
    calc M₀ = (C_pad * M₀) / C_pad := (Nat.mul_div_right M₀ (by omega)).symm
      _ ≤ Nat.log 2 N / C_pad := Nat.div_le_div_right hlog
  have hs_eq : pow2Seed C_pad N = 2 ^ m := by simp [pow2Seed, hN0, m]
  set s : ℕ := pow2Seed C_pad N
  have hlog_s : Nat.log 2 s = m := by rw [hs_eq, Nat.log_pow (by omega : 1 < 2)]
  set outLen : ℕ := s + 4 * m
  have houtLen_eq : s + 4 * Nat.log 2 s = outLen := by rw [hlog_s]
  have hm_ge_100 : 100 ≤ m := (le_max_left _ _).trans hm_ge_M0
  have hm_ge_hdr : c_hdr + 5 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge_M0
  have hm_ge_cG : c_G * 2 ^ (d_G + 2) + 10 ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge_M0
  have h2m_ge_m : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have hs_ge_100 : 100 ≤ s := by rw [hs_eq]; omega
  -- Compare `outLen` and `N`, and check time budget for `Pow2PrefixPadTM`
  have hpow_C : (2 ^ m) ^ C_pad ≤ N := by
    rw [← pow_mul]
    have hmul : m * C_pad ≤ Nat.log 2 N := Nat.div_mul_le_self (Nat.log 2 N) C_pad
    exact (Nat.pow_le_pow_right (by omega) hmul).trans (Nat.pow_log_le_self 2 hN0)
  have h2m_d3 : (2 ^ m) ^ (d_G + 3) ≤ N :=
    (Nat.pow_le_pow_right (Nat.two_pow_pos m) hC_d).trans hpow_C
  have houtLen_le_N : outLen ≤ N := by
    have h1 : outLen ≤ 5 * 2 ^ m := by dsimp only [outLen]; rw [hs_eq]; omega
    have h2 : 5 * 2 ^ m ≤ (2 ^ m) ^ 2 := by
      have : 5 ≤ 2 ^ m := by omega
      nlinarith
    have h3 : (2 ^ m) ^ 2 ≤ (2 ^ m) ^ (d_G + 3) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos m) (by omega)
    exact h1.trans (h2.trans (h3.trans h2m_d3))
  set padLen : ℕ := N - outLen
  have hsum_len : outLen + padLen = N := Nat.add_sub_of_le houtLen_le_N
  -- Step 1: Time and complexity bounds for every `G(z_core) ++ pad'`
  have htime_ok : c_G * (2 ^ m + 1) ^ (d_G + 2) + padLen + 1 ≤ t₁.eval N := by
    have hbase : 2 ^ m + 1 ≤ 2 * 2 ^ m := by have := Nat.two_pow_pos m; omega
    have hpow1 : (2 ^ m + 1) ^ (d_G + 2) ≤ 2 ^ (d_G + 2) * (2 ^ m) ^ (d_G + 2) := by
      calc (2 ^ m + 1) ^ (d_G + 2) ≤ (2 * 2 ^ m) ^ (d_G + 2) := Nat.pow_le_pow_left hbase _
        _ = 2 ^ (d_G + 2) * (2 ^ m) ^ (d_G + 2) := mul_pow _ _ _
    have hstep1 : c_G * (2 ^ m + 1) ^ (d_G + 2) + 1 ≤ (2 ^ m) ^ (d_G + 3) := by
      have h1 : c_G * 2 ^ (d_G + 2) + 1 ≤ 2 ^ m := by omega
      have hpos : 1 ≤ (2 ^ m) ^ (d_G + 2) := Nat.one_le_pow _ _ (Nat.two_pow_pos m)
      have hmul : c_G * (2 ^ m + 1) ^ (d_G + 2) + 1 ≤
          (c_G * 2 ^ (d_G + 2) + 1) * (2 ^ m) ^ (d_G + 2) := by
        calc c_G * (2 ^ m + 1) ^ (d_G + 2) + 1
            ≤ c_G * (2 ^ (d_G + 2) * (2 ^ m) ^ (d_G + 2)) + (2 ^ m) ^ (d_G + 2) :=
              Nat.add_le_add (Nat.mul_le_mul_left c_G hpow1) hpos
          _ = (c_G * 2 ^ (d_G + 2) + 1) * (2 ^ m) ^ (d_G + 2) := by ring
      calc c_G * (2 ^ m + 1) ^ (d_G + 2) + 1
          ≤ 2 ^ m * (2 ^ m) ^ (d_G + 2) := hmul.trans (Nat.mul_le_mul_right _ h1)
        _ = (2 ^ m) ^ (d_G + 3) := by rw [← pow_succ']
    have htN := ht₁ N
    omega
  have hcomp_ok : ∀ (z : BitString s) (pad' : BitString padLen),
      let x := G (List.ofFn z) ++ List.ofFn pad'
      x.length = N ∧
      timeBounded t₁.eval x + 2 ≤ (N : ℕ∞) ∧
      randTimeBounded ((2 : ℝ) / 3) t₁.eval x + 4 ≤ (N : ℕ∞) := by
    intro z pad'
    dsimp only
    have hz_len : (List.ofFn z).length = 2 ^ m := by rw [List.length_ofFn, hs_eq]
    have hGz_len : (G (List.ofFn z)).length = outLen := by
      rw [hG_len, List.length_ofFn, houtLen_eq]
    have hx_len : (G (List.ofFn z) ++ List.ofFn pad').length = N := by
      rw [List.length_append, hGz_len, List.length_ofFn, hsum_len]
    have hstep : c_G * (2 ^ m + 1) ^ (d_G + 2) + (List.ofFn pad').length + 1 ≤
        t₁.eval (G (List.ofFn z) ++ List.ofFn pad').length := by
      rw [hx_len, List.length_ofFn]; exact htime_ok
    obtain ⟨hK, hrK⟩ := hpad_bd (t := t₁.eval) m (List.ofFn z) (List.ofFn pad') hz_len hstep
    rw [List.length_ofFn] at hK hrK
    have hlen_bd : c_hdr + m + 1 + 2 ^ m + padLen + 4 ≤ N := by
      have : outLen = 2 ^ m + 4 * m := by dsimp only [outLen]; rw [hs_eq]
      omega
    refine ⟨hx_len, ?_, ?_⟩
    · calc timeBounded t₁.eval (G (List.ofFn z) ++ List.ofFn pad') + 2
          ≤ ((c_hdr + m + 1 + 2 ^ m + padLen : ℕ) : ℕ∞) + 2 := add_le_add hK le_rfl
        _ = ((c_hdr + m + 1 + 2 ^ m + padLen + 2 : ℕ) : ℕ∞) := by norm_cast
        _ ≤ (N : ℕ∞) := by exact_mod_cast (show c_hdr + m + 1 + 2 ^ m + padLen + 2 ≤ N by omega)
    · calc randTimeBounded ((2 : ℝ) / 3) t₁.eval (G (List.ofFn z) ++ List.ofFn pad') + 4
          ≤ ((c_hdr + m + 1 + 2 ^ m + padLen : ℕ) : ℕ∞) + 4 := add_le_add hrK le_rfl
        _ = ((c_hdr + m + 1 + 2 ^ m + padLen + 4 : ℕ) : ℕ∞) := by norm_cast
        _ ≤ (N : ℕ∞) := by exact_mod_cast hlen_bd
  -- Step 2: Padded PRG distribution `Y_N` on `BitString N` has high Shannon entropy
  let pG : PMF (BitString outLen) :=
    (PMF.uniformOfFinset (E s) (hE s)).map fun z => BitString.ofList outLen (G (List.ofFn z))
  let pY : PMF (BitString N) :=
    (pG.bind fun y => (PMF.uniformOfFintype (BitString padLen)).map fun pad' =>
      BitString.ofList (outLen + padLen) (List.ofFn y ++ List.ofFn pad')).map
        (castBitString hsum_len)
  have hent_pG : (s : ℝ) - (α : ℝ) * (m : ℝ) ≤ PMF.entropy pG := by
    have hEq : pG = ((PMF.uniformOfFinset (E s) (hE s)).map fun x =>
        BitString.ofList (s + 4 * Nat.log 2 s) (G (List.ofFn x))).map
          (castBitString houtLen_eq) := by
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun z => ?_)
      ext i; simp [castBitString, BitString.ofList]
    rw [hEq, PMF.entropy_map_of_injective _ (castBitString_injective houtLen_eq)]
    simpa only [s, hlog_s] using hEn
  have hent_pY : (N : ℝ) - ((α + 4 : ℕ) : ℝ) * (m : ℝ) ≤ PMF.entropy pY := by
    have h1 := PMF.entropy_append_uniform (k := padLen) pG
    have h2 : PMF.entropy pY = PMF.entropy pG + (padLen : ℝ) := by
      dsimp only [pY]
      rw [PMF.entropy_map_of_injective _ (castBitString_injective hsum_len), h1]
    have hN_cast : (N : ℝ) = (s : ℝ) + 4 * (m : ℝ) + (padLen : ℝ) := by
      have : N = s + 4 * m + padLen := by omega
      exact_mod_cast this
    rw [h2, hN_cast]
    push_cast
    linarith
  -- Step 3: Mass of `pY` on `B N` is at most `1 / 10`
  have hlogN_ge : 100 ≤ Nat.log 2 N := by
    have : C_pad * M₀ ≤ Nat.log 2 N := by
      have h1 := Nat.log_mono_right (b := 2) hN_big
      rwa [Nat.log_pow (by omega : 1 < 2)] at h1
    have hM100 : 100 ≤ M₀ := le_max_left _ _
    nlinarith
  have hlogN_le_N : Nat.log 2 N ≤ N := Nat.le_of_lt (Nat.log_lt_self 2 hN0)
  have hpY_B : ∑ x ∈ B N, (pY x).toReal ≤ (1 : ℝ) / 10 := by
    set L : ℕ := Nat.log 2 N - 3
    have hLN : L ≤ N := by omega
    have htail := sum_mem_finset_le_of_entropy_ge hLN pY (B N) hBc
    have hm_le_log : (m : ℝ) * (C_pad : ℝ) ≤ (Nat.log 2 N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (Nat.log 2 N) C_pad
    have hC_real : (20 : ℝ) * ((α + 4 : ℕ) : ℝ) ≤ (C_pad : ℝ) := by
      have : 20 * (α + 4) ≤ C_pad := by omega
      exact_mod_cast this
    have hgap : ((α + 4 : ℕ) : ℝ) * (m : ℝ) ≤ (Nat.log 2 N : ℝ) / 20 := by
      nlinarith
    have hL_real : (L : ℝ) = (Nat.log 2 N : ℝ) - 3 := Nat.cast_sub (by omega)
    have hlogN_real : (100 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlogN_ge
    have hposL : (0 : ℝ) < (L : ℝ) := by linarith
    have hmul_le : (∑ x ∈ B N, (pY x).toReal) * (L : ℝ) ≤ (1 : ℝ) / 10 * (L : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul_le hposL
  -- Step 4: Every `x ∈ pY.support` with `x ∉ B N` lies in `P.yes`
  have hsupp_yes : ∀ x : BitString N, x ∈ pY.support → x ∉ B N → List.ofFn x ∈ P.yes := by
    intro x hx hxB
    rw [PMF.mem_support_iff] at hx
    simp only [pY, PMF.map_apply, PMF.bind_apply, pG] at hx
    have hex : ∃ y : BitString outLen, ∃ pad' : BitString padLen, ∃ z : BitString s,
        z ∈ E s ∧
        x = castBitString hsum_len
          (BitString.ofList (outLen + padLen) (List.ofFn y ++ List.ofFn pad')) ∧
        y = BitString.ofList outLen (G (List.ofFn z)) := by
      by_contra hno
      push Not at hno
      apply hx
      rw [tsum_eq_zero_iff]
      intro w
      by_cases hwx : x = castBitString hsum_len w
      · simp only [hwx, ↓reduceIte]
        rw [tsum_eq_zero_iff]
        intro y
        by_cases hy : (∃ z ∈ E s, y = BitString.ofList outLen (G (List.ofFn z)))
        · obtain ⟨z, hzE, hyz⟩ := hy
          refine mul_eq_zero_of_right _ ?_
          rw [tsum_eq_zero_iff]
          intro pad'
          have hne : w ≠ BitString.ofList (outLen + padLen) (List.ofFn y ++ List.ofFn pad') := by
            intro hweq
            exact hno y pad' z hzE (by rw [hwx, hweq]) hyz
          simp [hne]
        · refine mul_eq_zero_of_left ?_ _
          rw [tsum_eq_zero_iff]
          intro z
          by_cases hzE : z ∈ E s
          · have hne : y ≠ BitString.ofList outLen (G (List.ofFn z)) := fun h => hy ⟨z, hzE, h⟩
            simp [hne]
          · simp [PMF.uniformOfFinset_apply, hzE]
      · simp [hwx]
    obtain ⟨y, pad', z, _, hx_eq, hy_eq⟩ := hex
    have hGz_len : (G (List.ofFn z)).length = outLen := by
      rw [hG_len, List.length_ofFn, houtLen_eq]
    have hlist : List.ofFn x = G (List.ofFn z) ++ List.ofFn pad' := by
      rw [hx_eq, ofFn_castBitString, BitString.ofFn_ofList (by simp), hy_eq,
        BitString.ofFn_ofList hGz_len]
    obtain ⟨_, hK, hrK⟩ := hcomp_ok z pad'
    exact hPy x hxB (hlist ▸ hK) (hlist ▸ hrK)
  -- Step 5: Compute acceptance probabilities of `V` and relate `D` on real vs uniform
  let acceptProb (x : List Bool) : ℝ :=
    ((ProbComp.eval ((fun coins => V (x, coins)) <$> BitString.sampleList (p.eval x.length)))
      true).toReal
  have hacc_yes : ∀ x : List Bool, x.length = N → x ∈ P.yes →
      (127 : ℝ) / 128 ≤ acceptProb x := by
    intro x hlen hmem
    have h1 := errorExponentAt_true_iff.mp (hV_yes x hlen hmem)
    have hpow : (Polynomial.C 7 : Polynomial ℕ).eval (encBits x).length = 7 := by simp
    rw [hpow] at h1
    have hacc : acceptProb x =
        (acceptCount V x (p.eval x.length) : ℝ) / (2 : ℝ) ^ (p.eval x.length) := by
      simpa [acceptProb] using probability_sampleList_verifier V x (p.eval x.length)
    rw [hacc, le_div_iff₀ (by positivity)]
    have hle_cnt : acceptCount V x (p.eval x.length) ≤ 2 ^ (p.eval x.length) := by
      simpa [acceptCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin (p.eval x.length) → Bool)) _
    have hcast : ((2 ^ 7 * (2 ^ p.eval x.length - acceptCount V x (p.eval x.length)) : ℕ) : ℝ) ≤
        ((2 ^ p.eval x.length : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub hle_cnt] at hcast
    norm_num at hcast
    linarith
  have hacc_no : ∀ x : List Bool, x.length = N → x ∈ P.no →
      acceptProb x ≤ (1 : ℝ) / 128 := by
    intro x hlen hmem
    have h1 := errorExponentAt_false_iff.mp (hV_no x hlen hmem)
    have hpow : (Polynomial.C 7 : Polynomial ℕ).eval (encBits x).length = 7 := by simp
    rw [hpow] at h1
    have hacc : acceptProb x =
        (acceptCount V x (p.eval x.length) : ℝ) / (2 : ℝ) ^ (p.eval x.length) := by
      simpa [acceptProb] using probability_sampleList_verifier V x (p.eval x.length)
    rw [hacc, div_le_iff₀ (by positivity)]
    have hcast : ((2 ^ 7 * acceptCount V x (p.eval x.length) : ℕ) : ℝ) ≤
        ((2 ^ p.eval x.length : ℕ) : ℝ) := by exact_mod_cast h1
    norm_num at hcast
    linarith
  have hacc_le_one : ∀ x : List Bool, acceptProb x ≤ 1 := fun _ =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  have hacc_nonneg : ∀ x : List Bool, 0 ≤ acceptProb x := fun _ => ENNReal.toReal_nonneg
  -- Express real game and ideal game probabilities as expectations over `pY` and `U_N`
  let verComp (x : List Bool) : ProbComp Bool :=
    (fun coins => V (x, coins)) <$> BitString.sampleList (p.eval x.length)
  have hD_eval (y : List Bool) (hy : y.length = outLen) :
      ProbComp.eval (D N y) =
        ((PMF.uniformOfFintype (BitString padLen)).map fun pad' => y ++ List.ofFn pad').bind
          fun x => ProbComp.eval (verComp x) := by
    have hsub : N - y.length = padLen := by rw [hy]
    simp only [D, verComp, ProbComp.eval_bind, BitString.eval_sampleList, hsub,
      BitString.uniformList, PMF.bind_map, map_eq_bind_pure_comp,
      Function.comp_def, ProbComp.eval_pure]
  have hreal_eq :
      ((((PMF.uniformOfFinset (E s) (hE s)).map List.ofFn).map G).bind
        fun y => ProbComp.eval (D N y)) =
      pY.bind fun x => ProbComp.eval (verComp (List.ofFn x)) := by
    simp only [pY, pG, PMF.bind_map, PMF.bind_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFinset (E s) (hE s))) (funext fun z => ?_)
    dsimp only [Function.comp_apply]
    have hGz_len : (G (List.ofFn z)).length = outLen := by
      rw [hG_len, List.length_ofFn, houtLen_eq]
    rw [hD_eval (G (List.ofFn z)) hGz_len, PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString padLen))) (funext fun pad' => ?_)
    dsimp only [Function.comp_apply]
    rw [ofFn_castBitString, BitString.ofFn_ofList (by simp), BitString.ofFn_ofList hGz_len]
  have hideal_eq :
      ((BitString.uniformList (s + 4 * Nat.log 2 s)).bind fun y => ProbComp.eval (D N y)) =
      (PMF.uniformOfFintype (BitString N)).bind fun x => ProbComp.eval (verComp (List.ofFn x)) := by
    rw [houtLen_eq]
    -- Reinterpret `uniformList outLen` + `uniformList padLen` as `uniformOfFintype (BitString N)`
    have hsplit_unif :
        ((PMF.uniformOfFintype (BitString outLen)).bind fun y =>
          (PMF.uniformOfFintype (BitString padLen)).map fun pad' =>
            castBitString hsum_len
              (BitString.ofList (outLen + padLen) (List.ofFn y ++ List.ofFn pad'))) =
        PMF.uniformOfFintype (BitString N) := by
      let join : BitString outLen × BitString padLen → BitString N := fun p =>
        castBitString hsum_len
          (BitString.ofList (outLen + padLen) (List.ofFn p.1 ++ List.ofFn p.2))
      have hinj : Function.Injective join := by
        rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ heq
        have h := congrArg List.ofFn heq
        dsimp only [join] at h
        rw [ofFn_castBitString, ofFn_castBitString, BitString.ofFn_ofList (by simp),
          BitString.ofFn_ofList (by simp)] at h
        obtain ⟨hy, hr⟩ := List.append_inj h (by simp)
        exact Prod.ext (List.ofFn_inj.mp hy) (List.ofFn_inj.mp hr)
      have hbij : Function.Bijective join := by
        refine (Fintype.bijective_iff_injective_and_card join).2 ⟨hinj, ?_⟩
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ← pow_add, hsum_len]
      ext x
      rw [PMF.bind_apply, PMF.uniformOfFintype_apply]
      obtain ⟨⟨y₀, r₀⟩, hjoin⟩ := hbij.2 x
      rw [tsum_eq_single y₀]
      · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single r₀]
        · simp only [PMF.uniformOfFintype_apply, ← hjoin, join, ↓reduceIte,
            Fintype.card_bool, Fintype.card_fin, Fintype.card_fun]
          have hpow : ((2 : ℝ≥0∞) ^ outLen) * ((2 : ℝ≥0∞) ^ padLen) = (2 : ℝ≥0∞) ^ N := by
            rw [← pow_add, hsum_len]
          push_cast
          rw [← hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
            (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
        · intro r' hr'
          have hne : x ≠ join (y₀, r') := fun heq =>
            hr' (congrArg Prod.snd (hinj (heq.symm.trans hjoin.symm)))
          simp [join] at hne
          simp [hne]
      · intro y' hy'
        have h0 : ((PMF.uniformOfFintype (BitString padLen)).map fun pad' =>
            castBitString hsum_len
              (BitString.ofList (outLen + padLen) (List.ofFn y' ++ List.ofFn pad'))) x = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro r'
          have hne : x ≠ join (y', r') := fun heq =>
            hy' (congrArg Prod.fst (hinj (heq.symm.trans hjoin.symm)))
          simp [join] at hne
          simp [hne]
        simp [h0]
    rw [← hsplit_unif, BitString.uniformList, PMF.bind_map, PMF.bind_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString outLen))) (funext fun y => ?_)
    dsimp only [Function.comp_apply]
    rw [hD_eval (List.ofFn y) List.length_ofFn, PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString padLen))) (funext fun pad' => ?_)
    dsimp only [Function.comp_apply]
    rw [ofFn_castBitString, BitString.ofFn_ofList (by simp)]
  -- Step 6: Lower bound real probability and upper bound ideal probability
  have hreal_ge : (9 : ℝ) / 10 * ((127 : ℝ) / 128) ≤
      ((pY.bind fun x => ProbComp.eval (verComp (List.ofFn x))) true).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    have hterm : ∀ x : BitString N, (pY x * ProbComp.eval (verComp (List.ofFn x)) true).toReal =
        (pY x).toReal * acceptProb (List.ofFn x) := fun x => ENNReal.toReal_mul
    simp_rw [hterm]
    have hsub : ∑ x ∈ (B N)ᶜ, (pY x).toReal * acceptProb (List.ofFn x) ≤
        ∑ x : BitString N, (pY x).toReal * acceptProb (List.ofFn x) :=
      Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hacc_nonneg _)
    have hgood : ∑ x ∈ (B N)ᶜ, (pY x).toReal * ((127 : ℝ) / 128) ≤
        ∑ x ∈ (B N)ᶜ, (pY x).toReal * acceptProb (List.ofFn x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases hx0 : pY x = 0
      · simp [hx0]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact hacc_yes (List.ofFn x) List.length_ofFn
          (hsupp_yes x ((pY.mem_support_iff x).2 hx0) (Finset.mem_compl.mp hx))
    have hmass_good : (9 : ℝ) / 10 ≤ ∑ x ∈ (B N)ᶜ, (pY x).toReal := by
      linarith [Finset.sum_add_sum_compl (B N) fun x => (pY x).toReal, PMF.sum_toReal pY]
    rw [← Finset.sum_mul] at hgood
    exact (mul_le_mul_of_nonneg_right hmass_good (by norm_num)).trans (hgood.trans hsub)
  have hideal_le :
      (((PMF.uniformOfFintype (BitString N)).bind fun x =>
          ProbComp.eval (verComp (List.ofFn x))) true).toReal ≤
        (1 : ℝ) / 2 + (1 : ℝ) / 2 * ((1 : ℝ) / 128) := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    have hterm : ∀ x : BitString N,
        ((PMF.uniformOfFintype (BitString N)) x *
          ProbComp.eval (verComp (List.ofFn x)) true).toReal =
        ((PMF.uniformOfFintype (BitString N)) x).toReal * acceptProb (List.ofFn x) :=
      fun x => ENNReal.toReal_mul
    simp_rw [hterm]
    let S_no : Finset (BitString N) :=
      Finset.univ.filter fun x : BitString N => List.ofFn x ∈ P.no
    rw [← Finset.sum_add_sum_compl S_no]
    have h1 : ∑ x ∈ S_no, ((PMF.uniformOfFintype (BitString N)) x).toReal *
        acceptProb (List.ofFn x) ≤
        (∑ x ∈ S_no, ((PMF.uniformOfFintype (BitString N)) x).toReal) * ((1 : ℝ) / 128) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left
          (hacc_no (List.ofFn x) List.length_ofFn (Finset.mem_filter.mp hx).2)
          ENNReal.toReal_nonneg
    have h2 : ∑ x ∈ S_noᶜ, ((PMF.uniformOfFintype (BitString N)) x).toReal *
        acceptProb (List.ofFn x) ≤
        ∑ x ∈ S_noᶜ, ((PMF.uniformOfFintype (BitString N)) x).toReal := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hacc_le_one _) ENNReal.toReal_nonneg
    have hmass_no : (1 : ℝ) / 2 ≤ ∑ x ∈ S_no, ((PMF.uniformOfFintype (BitString N)) x).toReal := by
      have hunif : ∀ x : BitString N,
          ((PMF.uniformOfFintype (BitString N)) x).toReal = ((2 : ℝ) ^ N)⁻¹ := fun x => by
        simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
      simp_rw [hunif, Finset.sum_const, nsmul_eq_mul]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hN1 : 1 ≤ N := by omega
      have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [pow_succ']
      have hPn_r : (2 : ℝ) ^ (N - 1) ≤ (S_no.card : ℝ) := by exact_mod_cast hPn
      linarith
    have hcompl : ∑ x ∈ S_noᶜ, ((PMF.uniformOfFintype (BitString N)) x).toReal =
        1 - ∑ x ∈ S_no, ((PMF.uniformOfFintype (BitString N)) x).toReal := by
      linarith [Finset.sum_add_sum_compl S_no fun x =>
        ((PMF.uniformOfFintype (BitString N)) x).toReal,
        PMF.sum_toReal (PMF.uniformOfFintype (BitString N))]
    linarith
  -- Step 7: Contradict PRG security `advantage ≤ 1 / s ≤ 1 / 100`
  rw [hreal_eq, hideal_eq, Game.coe_advantage] at hSec
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, pow_one] at hSec
  have h1s : (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs_ge_100)
  have habs := le_abs_self
    (((pY.bind fun x => ProbComp.eval (verComp (List.ofFn x))) true).toReal -
      (((PMF.uniformOfFintype (BitString N)).bind fun x =>
        ProbComp.eval (verComp (List.ofFn x))) true).toReal)
  linarith

/-! ### Main Theorems (Theorems 4.7, 4.1, and 4.2) -/

/-- **Theorem 4.7**: If one-way functions exist, then `boundary-MINrK^{poly} ∉ ioPromiseBPP`. -/
theorem theorem_4_7 (hOWF : ∃ f : List Bool → List Bool, OneWay f) :
    boundaryMINrKPolyNotIn ioPromiseBPP := by
  classical
  obtain ⟨f, hf⟩ := hOWF
  intro t₁ t₂ ht₁ h₁₂
  let B : ∀ N, Finset (BitString N) := fun N =>
    Finset.univ.filter fun x : BitString N =>
      randTimeBounded (1 / 3) t₂.eval (List.ofFn x) + (Nat.log 2 N : ℕ∞) ≤ (N : ℕ∞)
  refine not_ioPromiseBPP_of_oneWay_and_bounds hf t₁ ht₁ (boundaryMINrK t₁.eval t₂.eval h₁₂) B
    ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with N hN
    have hlog3 : 3 ≤ Nat.log 2 N := by
      have h1 := Nat.log_mono_right (b := 2) hN
      have h16 : Nat.log 2 16 = 4 := by decide
      omega
    have hlogN : Nat.log 2 N ≤ N := Nat.le_of_lt (Nat.log_lt_self 2 (by omega))
    have hsub : B N ⊆ Finset.univ.filter fun x : BitString N =>
        randTimeBounded (1 / 3) t₂.eval (List.ofFn x) ≤ ((N - Nat.log 2 N : ℕ) : ℕ∞) := by
      intro x hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      cases hv : randTimeBounded (1 / 3) t₂.eval (List.ofFn x) with
      | top =>
        rw [hv] at hx
        exact absurd hx (not_le_of_gt (by simp))
      | coe k =>
        rw [hv] at hx
        have hk : k + Nat.log 2 N ≤ N := by exact_mod_cast hx
        exact_mod_cast (show k ≤ N - Nat.log 2 N by omega)
    have hlt := (Finset.card_le_card hsub).trans_lt
      (card_filter_randTimeBounded_oneThird_le_lt N t₂.eval (N - Nat.log 2 N))
    have hpow : 3 * 2 ^ (N - Nat.log 2 N + 1) ≤ 2 ^ (N - (Nat.log 2 N - 3)) := by
      have hexp : N - (Nat.log 2 N - 3) = (N - Nat.log 2 N + 1) + 2 := by omega
      calc 3 * 2 ^ (N - Nat.log 2 N + 1) ≤ 4 * 2 ^ (N - Nat.log 2 N + 1) := by omega
        _ = 2 ^ (N - (Nat.log 2 N - 3)) := by rw [hexp, pow_add]; ring
    exact le_of_lt (hlt.trans_le hpow)
  · filter_upwards with N x hxB hK hrK
    rw [mem_boundaryMINrK_yes, List.length_ofFn]
    refine ⟨hrK, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxB
    exact hxB
  · filter_upwards [eventually_ge_atTop 4] with N hN
    let S_no : Finset (BitString N) :=
      Finset.univ.filter fun x : BitString N =>
        List.ofFn x ∈ (boundaryMINrK t₁.eval t₂.eval h₁₂).no
    change 2 ^ (N - 1) ≤ S_no.card
    have hcompl_sub : S_noᶜ ⊆ Finset.univ.filter fun x : BitString N =>
        randTimeBounded (1 / 3) t₂.eval (List.ofFn x) ≤ ((N - 4 : ℕ) : ℕ∞) := by
      intro x hx
      simp only [S_no, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_boundaryMINrK_no, List.length_ofFn, not_le] at hx ⊢
      cases hv : randTimeBounded (1 / 3) t₂.eval (List.ofFn x) with
      | top =>
        rw [hv] at hx
        exact absurd hx (not_lt_of_ge (by simp))
      | coe k =>
        rw [hv] at hx
        have hk : k + 3 < N := by exact_mod_cast hx
        exact_mod_cast (show k ≤ N - 4 by omega)
    have hlt := (Finset.card_le_card hcompl_sub).trans_lt
      (card_filter_randTimeBounded_oneThird_le_lt N t₂.eval (N - 4))
    have hbad : S_noᶜ.card ≤ 2 ^ (N - 1) := by
      have hexp : N - 1 = (N - 4 + 1) + 2 := by omega
      have hpow : 3 * 2 ^ (N - 4 + 1) ≤ 2 ^ (N - 1) := by
        calc 3 * 2 ^ (N - 4 + 1) ≤ 4 * 2 ^ (N - 4 + 1) := by omega
          _ = 2 ^ (N - 1) := by rw [hexp, pow_add]; ring
      exact le_of_lt (hlt.trans_le hpow)
    have htot : S_no.card + S_noᶜ.card = 2 ^ N := by
      have h := Finset.card_add_card_compl S_no
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
    have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ']
    omega

/-- Deterministic boundary-hardness analogue of Theorem 4.7: if one-way functions exist, then
`boundary-MINK^{poly} ∉ ioPromiseBPP`. -/
theorem boundaryMINKPolyNotIn_ioPromiseBPP_of_oneWay (hOWF : ∃ f : List Bool →
    List Bool, OneWay f) :
    boundaryMINKPolyNotIn ioPromiseBPP := by
  classical
  obtain ⟨f, hf⟩ := hOWF
  intro t₁ t₂ ht₁ h₁₂
  let B : ∀ N, Finset (BitString N) := fun N =>
    Finset.univ.filter fun x : BitString N =>
      timeBounded t₂.eval (List.ofFn x) + (Nat.log 2 N : ℕ∞) ≤ (N : ℕ∞)
  refine not_ioPromiseBPP_of_oneWay_and_bounds hf t₁ ht₁ (boundaryMINK t₁.eval t₂.eval h₁₂) B
    ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with N hN
    have hlog3 : 3 ≤ Nat.log 2 N := by
      have h1 := Nat.log_mono_right (b := 2) hN
      have h16 : Nat.log 2 16 = 4 := by decide
      omega
    have hlogN : Nat.log 2 N ≤ N := Nat.le_of_lt (Nat.log_lt_self 2 (by omega))
    have hsub : B N ⊆ Finset.univ.filter fun x : BitString N =>
        timeBounded t₂.eval (List.ofFn x) ≤ ((N - Nat.log 2 N : ℕ) : ℕ∞) := by
      intro x hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      cases hv : timeBounded t₂.eval (List.ofFn x) with
      | top =>
        rw [hv] at hx
        exact absurd hx (not_le_of_gt (by simp))
      | coe k =>
        rw [hv] at hx
        have hk : k + Nat.log 2 N ≤ N := by exact_mod_cast hx
        exact_mod_cast (show k ≤ N - Nat.log 2 N by omega)
    have hlt := (Finset.card_le_card hsub).trans_lt
      (card_filter_timeBounded_le_lt N t₂.eval (N - Nat.log 2 N))
    have hpow : 2 ^ (N - Nat.log 2 N + 1) ≤ 2 ^ (N - (Nat.log 2 N - 3)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_of_lt (hlt.trans_le hpow)
  · filter_upwards with N x hxB hK _
    rw [mem_boundaryMINK_yes, List.length_ofFn]
    refine ⟨hK, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxB
    exact hxB
  · filter_upwards [eventually_ge_atTop 2] with N hN
    let S_no : Finset (BitString N) :=
      Finset.univ.filter fun x : BitString N =>
        List.ofFn x ∈ (boundaryMINK t₁.eval t₂.eval h₁₂).no
    change 2 ^ (N - 1) ≤ S_no.card
    have hcompl_sub : S_noᶜ ⊆ Finset.univ.filter fun x : BitString N =>
        timeBounded t₂.eval (List.ofFn x) ≤ ((N - 2 : ℕ) : ℕ∞) := by
      intro x hx
      simp only [S_no, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_boundaryMINK_no, List.length_ofFn, not_le] at hx ⊢
      cases hv : timeBounded t₂.eval (List.ofFn x) with
      | top =>
        rw [hv] at hx
        exact absurd hx (not_lt_of_ge (by simp))
      | coe k =>
        rw [hv] at hx
        have hk : k + 1 < N := by exact_mod_cast hx
        exact_mod_cast (show k ≤ N - 2 by omega)
    have hlt := (Finset.card_le_card hcompl_sub).trans_lt
      (card_filter_timeBounded_le_lt N t₂.eval (N - 2))
    have hbad : S_noᶜ.card ≤ 2 ^ (N - 1) := by
      have hexp : N - 2 + 1 = N - 1 := by omega
      rw [hexp] at hlt
      exact le_of_lt hlt
    have htot : S_no.card + S_noᶜ.card = 2 ^ N := by
      have h := Finset.card_add_card_compl S_no
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
    have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ']
    omega

/-- **Theorem 4.1 (Theorem 1.2)**: One-way functions exist if and only if
`boundary-MINrK^{poly} ∉ ioPromiseBPP`. -/
theorem theorem_4_1 :
    (∃ f : List Bool → List Bool, OneWay f) ↔ boundaryMINrKPolyNotIn ioPromiseBPP :=
  ⟨theorem_4_7, fun hHard => let ⟨_, hw⟩ := theorem_4_3 hHard; theorem_2_3 hw⟩

/-- **Theorem 4.2 (Theorem 1.1)**: Under the standard derandomization hypothesis
`E ⊈ ioSIZE[2^{ε n}]`, one-way functions exist if and only if
`boundary-MINK^{poly} ∉ ioPromiseBPP`. -/
theorem theorem_4_2 (hE : E_not_subset_ioSIZE) :
    (∃ f : List Bool → List Bool, OneWay f) ↔ boundaryMINKPolyNotIn ioPromiseBPP :=
  ⟨boundaryMINKPolyNotIn_ioPromiseBPP_of_oneWay,
    fun hHard => let ⟨_, hw⟩ := theorem_4_6 hE hHard; theorem_2_3 hw⟩

end Papers.lipics_itcs_2026_97
