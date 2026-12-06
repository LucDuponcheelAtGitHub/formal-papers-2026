module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2602_07235.Sampler

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Statement and Capacity Formulation for Multi-Bit LLM Watermarking

Formalizes the information-theoretic model of distortion-free multi-bit LLM watermarking from
Section 2 and the single-letter capacity formulation from Section 4 of `arXiv:2602.07235v2`.

## Main declarations

- `WatermarkScheme`: blocklength-`n`, `M`-message watermarking encoder and decoder using shared
  per-token secret keys in `S`.
- `IsDistortionFree`: marginal distortion-free constraint (Eq. (1)) requiring
  `𝔼_{S_t}[Q_{X_t | S_t, M = m}] = Q_{X_t}`.
- `IsMeasurableScheme`, `IsMeasurableTokenDist`: joint measurability conditions on the scheme
  and base token distribution random variable `Q : Ω_Q → PMF X`.
- `seqTokenPMF`, `seqTokenSampler`, `baseProbMeasure`, `schemeErrProb`: sequential token law,
  deterministic inverse-CDF sequential realization, product probability space, and decoding error
  probability `Pr(M ≠ M̂)`.
- `IsAchievableWatermarkRateFor`, `IsAchievableWatermarkRate`, `IsAchievableGeneralWatermarkRate`,
  `watermarkOperationalCapacity`: achievable watermarking rates (in bits/token) and operational
  watermarking capacity `R_cap`.
- `IsValidChannelRule`, `singleLetterMI`, `singleLetterCapacity`: feasible single-letter encoder
  rules `x(w, q)` satisfying `Pr(x(W, q) = x₀) = q(x₀)` and the single-letter mutual
  information supremum `sup_{P_W, x} I(W; X)` (in bits/token).

## Source correspondence

- Section 2 (`mydraft.tex:254-268`): `WatermarkScheme`, `IsDistortionFree`, `schemeErrProb`.
- Section 4 (`mydraft.tex:357-376`): `IsAchievableWatermarkRate`, `watermarkOperationalCapacity`,
  `IsValidChannelRule`, `singleLetterMI`, `singleLetterCapacity`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal

universe u v

section WatermarkDefinitions

/-- A multi-bit LLM watermarking scheme of blocklength `n` and `M` messages over vocabulary `X`
using shared per-token secret keys in `S`. -/
@[ext, nolint defsWithUnderscore]
structure WatermarkScheme (X S : Type*) (n M : ℕ) where
  /-- Step-`t` watermarked conditional distribution `Q_{X_t | M, S_{1:t}, X_{1:t-1}, Q_t}` over
  the token vocabulary `X`. -/
  stepDist : ∀ t : Fin n,
    Fin M → (Fin t.1 → S) → S → (Fin t.1 → X) → PMF X → PMF X
  /-- Message decoder `g : X^n × S^n → Fin M`. -/
  decoder : (Fin n → X) → (Fin n → S) → Fin M

attribute [nolint defsWithUnderscore] WatermarkScheme.stepDist WatermarkScheme.decoder

/-- Marginal distortion-free constraint (Eq. (1)): averaged over the current
shared secret key `S_t ~ P_S`, the watermarked distribution equals the base LLM distribution `q`.
-/
@[nolint defsWithUnderscore]
def IsDistortionFree {X S : Type*} [MeasurableSpace S] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) : Prop :=
  ∀ (t : Fin n) (m : Fin M) (x_prev : Fin t.1 → X) (q : PMF X) (x : X),
    Measurable (fun p : (Fin t.1 → S) × S ↦
      (scheme.stepDist t m p.1 p.2 x_prev q x).toReal) ∧
    ∀ s_prev : Fin t.1 → S,
      ∫ s, (scheme.stepDist t m s_prev s x_prev q x).toReal ∂P_S = (q x).toReal

lemma isDistortionFree_def {X S : Type*} [MeasurableSpace S] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) :
    IsDistortionFree scheme P_S =
      (∀ (t : Fin n) (m : Fin M) (x_prev : Fin t.1 → X) (q : PMF X) (x : X),
        Measurable (fun p : (Fin t.1 → S) × S ↦
          (scheme.stepDist t m p.1 p.2 x_prev q x).toReal) ∧
        ∀ s_prev : Fin t.1 → S,
          ∫ s, (scheme.stepDist t m s_prev s x_prev q x).toReal ∂P_S = (q x).toReal) := by rfl

lemma IsDistortionFree.measurable_step {X S : Type*} [MeasurableSpace S] {n M : ℕ}
    {scheme : WatermarkScheme X S n M} {P_S : Measure S}
    (h : IsDistortionFree scheme P_S) (t : Fin n) (m : Fin M)
    (s_prev : Fin t.1 → S) (x_prev : Fin t.1 → X) (q : PMF X) (x : X) :
    Measurable (fun s ↦ (scheme.stepDist t m s_prev s x_prev q x).toReal) :=
  (h t m x_prev q x).1.comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of a watermarking scheme relative to a token-distribution random variable
`Q : Ω_Q → PMF X`. -/
@[nolint defsWithUnderscore]
def IsMeasurableScheme {X S Ω_Q : Type*} [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X) : Prop :=
  (∀ (t : Fin n) (m : Fin M) (x_prev : Fin t.1 → X) (x : X),
    Measurable (fun p : (Fin t.1 → S) × S × Ω_Q ↦
      (scheme.stepDist t m p.1 p.2.1 x_prev (Q p.2.2) x).toReal)) ∧
  (∀ (x_vec : Fin n → X), Measurable (fun s : Fin n → S ↦ scheme.decoder x_vec s))

lemma isMeasurableScheme_def {X S Ω_Q : Type*} [MeasurableSpace S] [MeasurableSpace Ω_Q]
    {n M : ℕ} (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X) :
    IsMeasurableScheme scheme Q =
      ((∀ (t : Fin n) (m : Fin M) (x_prev : Fin t.1 → X) (x : X),
        Measurable (fun p : (Fin t.1 → S) × S × Ω_Q ↦
          (scheme.stepDist t m p.1 p.2.1 x_prev (Q p.2.2) x).toReal)) ∧
      (∀ (x_vec : Fin n → X), Measurable (fun s : Fin n → S ↦ scheme.decoder x_vec s))) := by rfl

/-- Measurability of a random token distribution `Q : Ω_Q → PMF X` into the simplex. -/
@[nolint defsWithUnderscore]
def IsMeasurableTokenDist {X Ω_Q : Type*} [MeasurableSpace Ω_Q] (Q : Ω_Q → PMF X) : Prop :=
  ∀ x : X, Measurable (fun ω ↦ (Q ω x).toReal)

lemma isMeasurableTokenDist_def {X Ω_Q : Type*} [MeasurableSpace Ω_Q] (Q : Ω_Q → PMF X) :
    IsMeasurableTokenDist Q = ∀ x : X, Measurable (fun ω ↦ (Q ω x).toReal) := by
  rfl

theorem IsMeasurableScheme.measurable_decoder {X S Ω_Q : Type*}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ}
    {scheme : WatermarkScheme X S n M} {Q : Ω_Q → PMF X}
    (h : IsMeasurableScheme scheme Q) :
    Measurable (fun p : (Fin n → X) × (Fin n → S) ↦ scheme.decoder p.1 p.2) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun p : (Fin n → X) × (Fin n → S) ↦ scheme.decoder p.1 p.2) ⁻¹' {m} =
      ⋃ x_vec : Fin n → X, {p | p.1 = x_vec} ∩ {p | scheme.decoder x_vec p.2 = m} := by
    ext ⟨x_vec, s⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hm; exact ⟨x_vec, rfl, hm⟩
    · rintro ⟨x', rfl, hm⟩; exact hm
  rw [hpre]
  refine MeasurableSet.iUnion fun x_vec ↦ MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton x_vec).preimage measurable_fst
  · exact ((measurableSet_singleton m).preimage (h.2 x_vec)).preimage measurable_snd

/-- Auxiliary prefix extraction from `Fin n → α` to `Fin t.1 → α` for `t : Fin n`. -/
@[nolint defsWithUnderscore]
def prefixFun {α : Type*} {n : ℕ} (t : Fin n) (f : Fin n → α) : Fin t.1 → α :=
  fun i ↦ f ⟨i.1, lt_trans i.2 t.2⟩

@[simp]
lemma prefixFun_apply {α : Type*} {n : ℕ} (t : Fin n) (f : Fin n → α) (i : Fin t.1) :
    prefixFun t f i = f ⟨i.1, lt_trans i.2 t.2⟩ := by
  rfl

/-- Unnormalized sequential product weight of generating token sequence `x_vec : Fin n → X` given
message `m`, secret sequence `s`, and token-distribution sequence `q_seq`. -/
@[nolint defsWithUnderscore]
noncomputable def seqTokenWeight {X S : Type*} {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (x_vec : Fin n → X) : ℝ≥0∞ :=
  ∏ t : Fin n, scheme.stepDist t m (prefixFun t s) (s t) (prefixFun t x_vec) (q_seq t) (x_vec t)

lemma seqTokenWeight_def {X S : Type*} {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (x_vec : Fin n → X) :
    seqTokenWeight scheme m s q_seq x_vec =
      ∏ t : Fin n,
        scheme.stepDist t m (prefixFun t s) (s t) (prefixFun t x_vec) (q_seq t) (x_vec t) := by rfl

private lemma seqTokenWeight_snoc {X S : Type*} {n M : ℕ}
    (scheme : WatermarkScheme X S (n + 1) M) (m : Fin M) (s : Fin (n + 1) → S)
    (q_seq : Fin (n + 1) → PMF X) (x_init : Fin n → X) (x_last : X) :
    let scheme' : WatermarkScheme X S n M :=
      { stepDist := fun t m' sp sc xp q ↦ scheme.stepDist t.castSucc m' sp sc xp q
        decoder := fun _ _ ↦ m }
    seqTokenWeight scheme m s q_seq (Fin.snoc x_init x_last) =
      seqTokenWeight scheme' m (Fin.init s) (Fin.init q_seq) x_init *
        scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s) (s (Fin.last n))
          x_init (q_seq (Fin.last n)) x_last := by
  intro scheme'
  simp only [seqTokenWeight, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpre_s : prefixFun i.castSucc s = prefixFun i (Fin.init s) := by ext j; rfl
    have hpre_x : prefixFun i.castSucc (Fin.snoc x_init x_last) = prefixFun i x_init := by
      ext j; simp [prefixFun, Fin.snoc, lt_trans j.2 i.2]
    simp [scheme', hpre_s, hpre_x, Fin.init]
  · have hpre_x : prefixFun (Fin.last n) (Fin.snoc x_init x_last) = x_init := by
      ext j; simp [prefixFun, Fin.snoc]
    simp [hpre_x, Fin.snoc_last]

private lemma sum_seqTokenWeight_aux {X S : Type*} [Fintype X] :
    ∀ (n M : ℕ) (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
      (q_seq : Fin n → PMF X),
      ∑ x_vec : Fin n → X, seqTokenWeight scheme m s q_seq x_vec = 1 := by
  intro n
  induction n with
  | zero =>
      intro M scheme m s q_seq
      simp [seqTokenWeight]
  | succ n ih =>
      intro M scheme m s q_seq
      let e : (Fin n → X) × X ≃ (Fin (n + 1) → X) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun f ↦ (Fin.init f, f (Fin.last n))
          left_inv := fun ⟨p, x⟩ ↦ Prod.ext (by ext j; simp) (by simp)
          right_inv := fun f ↦ Fin.snoc_init_self f }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      let scheme' : WatermarkScheme X S n M :=
        { stepDist := fun t m' sp sc xp q ↦
            scheme.stepDist t.castSucc m' sp sc xp q
          decoder := fun _ _ ↦ m }
      have hsplit : ∀ (x_init : Fin n → X) (x_last : X),
          seqTokenWeight scheme m s q_seq (e (x_init, x_last)) =
            seqTokenWeight scheme' m (Fin.init s) (Fin.init q_seq) x_init *
              scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s) (s (Fin.last n))
                x_init (q_seq (Fin.last n)) x_last :=
        fun x_init x_last ↦ seqTokenWeight_snoc scheme m s q_seq x_init x_last
      simp_rw [hsplit, ← Finset.mul_sum]
      have hlast : ∀ x_init : Fin n → X,
          ∑ x_last : X, scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s)
            (s (Fin.last n)) x_init (q_seq (Fin.last n)) x_last = 1 := fun x_init ↦ by
        rw [← tsum_fintype (L := SummationFilter.unconditional X)]
        exact (scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s)
          (s (Fin.last n)) x_init (q_seq (Fin.last n))).tsum_coe
      simp_rw [hlast, mul_one]
      exact ih M scheme' m (Fin.init s) (Fin.init q_seq)

/-- Joint `PMF` over length-`n` generated token sequences `(X_0, ..., X_{n-1})` conditioned on
message `m`, shared secret sequence `s`, and token distribution sequence `q_seq`. -/
@[nolint defsWithUnderscore]
noncomputable def seqTokenPMF {X S : Type*} [Fintype X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) : PMF (Fin n → X) :=
  PMF.ofFintype (seqTokenWeight scheme m s q_seq) (sum_seqTokenWeight_aux n M scheme m s q_seq)

@[simp]
theorem seqTokenPMF_apply {X S : Type*} [Fintype X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (x_vec : Fin n → X) :
    seqTokenPMF scheme m s q_seq x_vec = seqTokenWeight scheme m s q_seq x_vec := by rfl

/-- Prefix token generator up to step `k ≤ n` from independent local uniform seeds `r_seq`. -/
@[nolint defsWithUnderscore]
noncomputable def seqTokenPrefix {X S : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (r_seq : Fin n → unitInterval) :
    ∀ k : ℕ, k ≤ n → Fin k → X
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j =>
      if hj : j.1 < k then
        seqTokenPrefix scheme m s q_seq r_seq k (Nat.le_of_succ_le hk) ⟨j.1, hj⟩
      else
        let t : Fin n := ⟨k, hk⟩
        samplePMF
          (scheme.stepDist t m (prefixFun t s) (s t)
            (seqTokenPrefix scheme m s q_seq r_seq k (Nat.le_of_succ_le hk)) (q_seq t))
          (r_seq t)

lemma seqTokenPrefix_cast {X S : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (r_seq : Fin n → unitInterval) :
    ∀ (m' k : ℕ) (hm' : m' ≤ n) (hk : k ≤ m') (j : Fin k),
      seqTokenPrefix scheme m s q_seq r_seq m' hm' ⟨j.1, lt_of_lt_of_le j.2 hk⟩ =
        seqTokenPrefix scheme m s q_seq r_seq k (le_trans hk hm') j := by
  rcases scheme with ⟨_, _⟩
  intro m'
  induction m' with
  | zero =>
      intro k hm' hk j
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      exact Fin.elim0 j
  | succ m' ih =>
      intro k hm' hk j
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · have hjlt : j.1 < m' := lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp hlt)
        dsimp only [seqTokenPrefix]
        split_ifs
        exact ih k (Nat.le_of_succ_le hm') (Nat.lt_succ_iff.mp hlt) j

/-- Deterministic sequential token sampler mapping local independent seeds `r_seq : Fin n → [0, 1]`
and `(m, s, q_seq)` to `Fin n → X`, matching `seqTokenPMF` in distribution. -/
@[nolint defsWithUnderscore]
noncomputable def seqTokenSampler {X S : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (r_seq : Fin n → unitInterval) : Fin n → X :=
  seqTokenPrefix scheme m s q_seq r_seq n le_rfl

theorem seqTokenSampler_apply {X S : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) (r_seq : Fin n → unitInterval) (t : Fin n) :
    seqTokenSampler scheme m s q_seq r_seq t =
      samplePMF (scheme.stepDist t m (prefixFun t s) (s t)
        (prefixFun t (seqTokenSampler scheme m s q_seq r_seq)) (q_seq t)) (r_seq t) := by
  have h1 : seqTokenSampler scheme m s q_seq r_seq t =
      seqTokenPrefix scheme m s q_seq r_seq (t.1 + 1) t.2 ⟨t.1, Nat.lt_succ_self t.1⟩ := by
    simpa [seqTokenSampler] using
      seqTokenPrefix_cast scheme m s q_seq r_seq n (t.1 + 1) le_rfl t.2 ⟨t.1, Nat.lt_succ_self t.1⟩
  have h2 : prefixFun t (seqTokenSampler scheme m s q_seq r_seq) =
      seqTokenPrefix scheme m s q_seq r_seq t.1 t.2.le := by
    ext i
    exact seqTokenPrefix_cast scheme m s q_seq r_seq n t.1 le_rfl t.2.le i
  rw [h1, h2]
  simp [seqTokenPrefix]

private lemma measurable_seqTokenPrefix {X S Ω_Q : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X)
    (hmeas : IsMeasurableScheme scheme Q) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Measurable (fun p : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) ↦
        seqTokenPrefix scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2 k hk) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  | succ k ih =>
      intro hk
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j.1 < k
      · dsimp only [seqTokenPrefix]
        split_ifs
        exact (measurable_pi_apply ⟨j.1, hj⟩).comp (ih (Nat.le_of_succ_le hk))
      · dsimp only [seqTokenPrefix]
        split_ifs
        let t : Fin n := ⟨k, hk⟩
        have hprev_meas : Measurable
            (fun p : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) ↦
              seqTokenPrefix scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2 k
                (Nat.le_of_succ_le hk)) :=
          ih (Nat.le_of_succ_le hk)
        refine measurable_to_countable' fun x ↦ ?_
        have hpre : (fun p : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) ↦
            samplePMF (scheme.stepDist t p.1 (prefixFun t p.2.1) (p.2.1 t)
              (seqTokenPrefix scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2 k (Nat.le_of_succ_le hk))
              (Q (p.2.2.1 t))) (p.2.2.2 t)) ⁻¹' {x} =
            ⋃ (m : Fin M) (x_prev : Fin k → X),
              {p | p.1 = m} ∩
              {p | seqTokenPrefix scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2 k
                (Nat.le_of_succ_le hk) = x_prev} ∩
              {p | samplePMF (scheme.stepDist t m (prefixFun t p.2.1) (p.2.1 t)
                x_prev (Q (p.2.2.1 t))) (p.2.2.2 t) = x} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_ofPred_eq]
          constructor
          · intro hp; exact ⟨p.1, _, ⟨rfl, rfl⟩, hp⟩
          · rintro ⟨m, xp, ⟨hm, hxp⟩, hp⟩
            rw [← hm, ← hxp] at hp
            exact hp
        change MeasurableSet ((fun p : Fin M × (Fin n → S) × (Fin n → Ω_Q) ×
            (Fin n → unitInterval) ↦
            samplePMF (scheme.stepDist t p.1 (prefixFun t p.2.1) (p.2.1 t)
              (seqTokenPrefix scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2 k (Nat.le_of_succ_le hk))
              (Q (p.2.2.1 t))) (p.2.2.2 t)) ⁻¹' {x})
        rw [hpre]
        refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun x_prev ↦ ?_
        refine MeasurableSet.inter (MeasurableSet.inter
          ((measurableSet_singleton m).preimage measurable_fst)
          ((measurableSet_singleton x_prev).preimage hprev_meas)) ?_
        let qf : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) → PMF X :=
          fun p ↦ scheme.stepDist t m (prefixFun t p.2.1) (p.2.1 t) x_prev (Q (p.2.2.1 t))
        have hqf : ∀ y : X, Measurable (fun p ↦ (qf p y).toReal) := fun y ↦ by
          have hg : Measurable
              (fun p : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) ↦
                (prefixFun t p.2.1, p.2.1 t, p.2.2.1 t)) :=
            (measurable_pi_iff.mpr fun i ↦
              (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk
              (((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)).prodMk
                ((measurable_pi_apply t).comp
                  (measurable_fst.comp (measurable_snd.comp measurable_snd))))
          exact (hmeas.1 t m x_prev y).comp hg
        have hsamp := measurable_samplePMF_param qf hqf
        have hcomp := hsamp.comp (measurable_id.prodMk
          ((measurable_pi_apply t).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
        exact (measurableSet_singleton x).preimage hcomp

theorem measurable_seqTokenSampler {X S Ω_Q : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X)
    (hmeas : IsMeasurableScheme scheme Q) :
    Measurable (fun p : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) ↦
      seqTokenSampler scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2) :=
  measurable_seqTokenPrefix scheme Q hmeas n le_rfl

private lemma measurable_seqTokenPrefix_fixed {X S : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n M : ℕ} (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Measurable (fun r_seq : Fin n → unitInterval ↦
        seqTokenPrefix scheme m s q_seq r_seq k hk) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  | succ k ih =>
      intro hk
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j.1 < k
      · dsimp only [seqTokenPrefix]
        split_ifs
        exact (measurable_pi_apply ⟨j.1, hj⟩).comp (ih (Nat.le_of_succ_le hk))
      · dsimp only [seqTokenPrefix]
        split_ifs
        let t : Fin n := ⟨k, hk⟩
        have hprev_meas : Measurable (fun r_seq : Fin n → unitInterval ↦
            seqTokenPrefix scheme m s q_seq r_seq k (Nat.le_of_succ_le hk)) :=
          ih (Nat.le_of_succ_le hk)
        refine measurable_to_countable' fun x ↦ ?_
        have hpre : (fun r_seq : Fin n → unitInterval ↦
            samplePMF (scheme.stepDist t m (prefixFun t s) (s t)
              (seqTokenPrefix scheme m s q_seq r_seq k (Nat.le_of_succ_le hk)) (q_seq t))
              (r_seq t)) ⁻¹' {x} =
            ⋃ x_prev : Fin k → X,
              {r_seq | seqTokenPrefix scheme m s q_seq r_seq k
                (Nat.le_of_succ_le hk) = x_prev} ∩
              {r_seq | samplePMF (scheme.stepDist t m (prefixFun t s) (s t)
                x_prev (q_seq t)) (r_seq t) = x} := by
          ext r_seq
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_ofPred_eq]
          constructor
          · intro hr; exact ⟨_, rfl, hr⟩
          · rintro ⟨xp, hxp, hr⟩; rw [← hxp] at hr; exact hr
        rw [hpre]
        refine MeasurableSet.iUnion fun x_prev ↦ MeasurableSet.inter
          ((measurableSet_singleton x_prev).preimage hprev_meas) ?_
        have hsamp : Measurable (fun r_seq : Fin n → unitInterval ↦
            samplePMF (scheme.stepDist t m (prefixFun t s) (s t) x_prev (q_seq t))
              (r_seq t)) :=
          (measurable_samplePMF _).comp (measurable_pi_apply t)
        exact (measurableSet_singleton x).preimage hsamp

private lemma measurable_seqTokenSampler_fixed {X S : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n M : ℕ} (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
    (q_seq : Fin n → PMF X) :
    Measurable (seqTokenSampler scheme m s q_seq) :=
  measurable_seqTokenPrefix_fixed scheme m s q_seq n le_rfl

/-- Product probability measure on `(M, S^n, Ω_Q^n, R^n)` underlying a length-`n` watermarking
execution. -/
@[nolint defsWithUnderscore]
noncomputable def baseProbMeasure {S Ω_Q : Type*} [MeasurableSpace S] [MeasurableSpace Ω_Q]
    (n M : ℕ) [NeZero M] (P_S : Measure S) (P_Q : Measure Ω_Q) :
    Measure (Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval)) :=
  (PMF.uniformFintype (Fin M)).toMeasure.prod
    ((Measure.pi fun _ : Fin n ↦ P_S).prod
      ((Measure.pi fun _ : Fin n ↦ P_Q).prod
        (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))))

lemma baseProbMeasure_def {S Ω_Q : Type*} [MeasurableSpace S] [MeasurableSpace Ω_Q]
    (n M : ℕ) [NeZero M] (P_S : Measure S) (P_Q : Measure Ω_Q) :
    baseProbMeasure n M P_S P_Q =
      (PMF.uniformFintype (Fin M)).toMeasure.prod
        ((Measure.pi fun _ : Fin n ↦ P_S).prod
          ((Measure.pi fun _ : Fin n ↦ P_Q).prod
            (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)))) := by
  rfl

instance instIsProbabilityMeasureBaseProbMeasure {S Ω_Q : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω_Q] (n M : ℕ) [NeZero M]
    (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] :
    IsProbabilityMeasure (baseProbMeasure n M P_S P_Q) := by
  rw [baseProbMeasure_def]
  infer_instance

/-- Error probability `P_e = Pr(M ≠ decoder(X^n, S^n))` of a watermarking scheme under uniform
`M ∈ Fin M`, i.i.d. secrets `S^n ~ P_S^n`, and i.i.d. token distributions `Q^n ~ P_Q^n`. -/
@[nolint defsWithUnderscore]
noncomputable def schemeErrProb {X S Ω_Q : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) (P_Q : Measure Ω_Q)
    (Q : Ω_Q → PMF X) : ℝ :=
  (baseProbMeasure n M P_S P_Q).real
    {p | scheme.decoder (seqTokenSampler scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2) p.2.1 ≠ p.1}

lemma schemeErrProb_def {X S Ω_Q : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) (P_Q : Measure Ω_Q)
    (Q : Ω_Q → PMF X) :
    schemeErrProb scheme P_S P_Q Q =
      (baseProbMeasure n M P_S P_Q).real
        {p | scheme.decoder (seqTokenSampler scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2) p.2.1 ≠
          p.1} := by rfl

theorem schemeErrProb_nonneg {X S Ω_Q : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) (P_Q : Measure Ω_Q)
    (Q : Ω_Q → PMF X) :
    0 ≤ schemeErrProb scheme P_S P_Q Q := by
  rw [schemeErrProb_def scheme P_S P_Q Q]
  exact measureReal_nonneg

theorem schemeErrProb_le_one {X S Ω_Q : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    schemeErrProb scheme P_S P_Q Q ≤ 1 := by
  rw [schemeErrProb_def scheme P_S P_Q Q]
  exact measureReal_le_one

/-- Pushing forward `Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval))` along
`seqTokenSampler` yields `(seqTokenPMF scheme m s q_seq).toMeasure`. -/
theorem map_seqTokenSampler_pi {X S : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    ∀ (n M : ℕ) (scheme : WatermarkScheme X S n M) (m : Fin M) (s : Fin n → S)
      (q_seq : Fin n → PMF X),
      (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)).map
        (seqTokenSampler scheme m s q_seq) =
        (seqTokenPMF scheme m s q_seq).toMeasure := by
  intro n
  induction n with
  | zero =>
      intro M scheme m s q_seq
      refine Measure.ext_of_singleton fun x_vec ↦ ?_
      have hx : x_vec = fun i ↦ Fin.elim0 i := by ext i; exact Fin.elim0 i
      subst hx
      have hconst : seqTokenSampler scheme m s q_seq = fun _ ↦ (fun i ↦ Fin.elim0 i) := by
        ext r i; exact Fin.elim0 i
      rw [hconst, Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _
        (measurableSet_singleton _), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [seqTokenPMF, seqTokenWeight]
  | succ n ih =>
      intro M scheme m s q_seq
      let scheme' : WatermarkScheme X S n M :=
        { stepDist := fun t m' sp sc xp q ↦ scheme.stepDist t.castSucc m' sp sc xp q
          decoder := fun _ _ ↦ m }
      let equivR : (Fin n → unitInterval) × unitInterval ≃ᵐ (Fin (n + 1) → unitInterval) :=
        MeasurableEquiv.prodComm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitInterval) (Fin.last n)).symm
      have hequivR_apply : ∀ p : (Fin n → unitInterval) × unitInterval,
          equivR p = Fin.snoc p.1 p.2 := by
        intro ⟨r_init, r_last⟩
        ext i
        rw [show equivR (r_init, r_last) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitInterval)
              (Fin.last n)).symm (r_last, r_init) from rfl,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        cases i using Fin.lastCases with
        | cast j =>
            have hsucc : (Fin.last n).succAbove j = j.castSucc :=
              congrFun Fin.succAbove_last j
            rw [← hsucc]
            simp
        | last =>
            simp
      have hpi_eq : (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure unitInterval)) =
          ((Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)).prod
            (volume : Measure unitInterval)).map equivR := by
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ (volume : Measure unitInterval)) (Fin.last n)).symm
        have hcomm : MeasurePreserving Prod.swap
            ((Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)).prod
              (volume : Measure unitInterval))
            ((volume : Measure unitInterval).prod
              (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))) :=
          Measure.measurePreserving_swap
        exact (hmp.comp hcomm).map_eq.symm
      refine Measure.ext_of_singleton fun x_vec ↦ ?_
      have hsampler_meas : Measurable (seqTokenSampler scheme m s q_seq) :=
        measurable_seqTokenSampler_fixed scheme m s q_seq
      rw [Measure.map_apply hsampler_meas (measurableSet_singleton x_vec), hpi_eq,
        Measure.map_apply equivR.measurable (hsampler_meas (measurableSet_singleton x_vec)),
        PMF.toMeasure_apply_singleton _ x_vec (measurableSet_singleton x_vec)]
      have hpre : equivR ⁻¹' (seqTokenSampler scheme m s q_seq ⁻¹' {x_vec}) =
          {p : (Fin n → unitInterval) × unitInterval |
            seqTokenSampler scheme' m (Fin.init s) (Fin.init q_seq) p.1 = Fin.init x_vec ∧
            samplePMF (scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s)
              (s (Fin.last n)) (Fin.init x_vec) (q_seq (Fin.last n))) p.2 =
              x_vec (Fin.last n)} := by
        ext ⟨r_init, r_last⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hequivR_apply, Set.mem_ofPred_eq]
        have hinit_eq : Fin.init (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)) =
            seqTokenSampler scheme' m (Fin.init s) (Fin.init q_seq) r_init := by
          ext j
          clear hsampler_meas
          suffices hgen : ∀ (k : ℕ) (j' : Fin n), j'.1 = k →
              seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last) j'.castSucc =
                seqTokenSampler scheme' m (Fin.init s) (Fin.init q_seq) r_init j' from
            hgen j.1 j rfl
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
              intro j' hj'
              have h1 := seqTokenSampler_apply scheme m s q_seq
                (Fin.snoc r_init r_last) j'.castSucc
              have h2 := seqTokenSampler_apply scheme' m (Fin.init s) (Fin.init q_seq) r_init j'
              rw [h1, h2]
              have hpre_eq : prefixFun j'.castSucc
                  (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)) =
                  prefixFun j'
                    (seqTokenSampler scheme' m (Fin.init s) (Fin.init q_seq) r_init) := by
                ext l
                exact ihk l.1 (hj' ▸ l.2) ⟨l.1, lt_trans l.2 j'.2⟩ rfl
              have hps : prefixFun j'.castSucc s = prefixFun j' (Fin.init s) := by
                ext l; rfl
              simp [scheme', hpre_eq, hps, Fin.snoc, Fin.init_def]
        have hlast_eq : seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last) (Fin.last n) =
            samplePMF (scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s) (s (Fin.last n))
              (Fin.init (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)))
              (q_seq (Fin.last n))) r_last := by
          have h1 := seqTokenSampler_apply scheme m s q_seq (Fin.snoc r_init r_last) (Fin.last n)
          have hpre_init : prefixFun (Fin.last n)
              (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)) =
              Fin.init (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)) := by
            ext l; rfl
          simpa [hpre_init, Fin.snoc_last] using h1
        constructor
        · intro h
          have hinit' : Fin.init (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)) =
              Fin.init x_vec := congrArg Fin.init h
          have hlast' : seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last) (Fin.last n) =
              x_vec (Fin.last n) := congrFun h (Fin.last n)
          rw [hinit_eq] at hinit'
          refine ⟨hinit', ?_⟩
          rw [hlast_eq, hinit_eq, hinit'] at hlast'
          exact hlast'
        · rintro ⟨hinit', hlast'⟩
          ext i
          cases i using Fin.lastCases with
          | cast j =>
              change Fin.init (seqTokenSampler scheme m s q_seq (Fin.snoc r_init r_last)) j =
                Fin.init x_vec j
              rw [hinit_eq]
              exact congrFun hinit' j
          | last =>
              rw [hlast_eq, hinit_eq, hinit']
              exact hlast'
      rw [hpre]
      let A : Set (Fin n → unitInterval) :=
        {r_init | seqTokenSampler scheme' m (Fin.init s) (Fin.init q_seq) r_init = Fin.init x_vec}
      let B : Set unitInterval :=
        {r_last | samplePMF (scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s)
          (s (Fin.last n)) (Fin.init x_vec) (q_seq (Fin.last n))) r_last = x_vec (Fin.last n)}
      change ((Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)).prod
        (volume : Measure unitInterval)) (A ×ˢ B) = _
      rw [Measure.prod_prod]
      have hA_eq : (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)) A =
          (seqTokenPMF scheme' m (Fin.init s) (Fin.init q_seq)) (Fin.init x_vec) := by
        have hih := congrArg (fun μ ↦ μ {Fin.init x_vec})
          (ih M scheme' m (Fin.init s) (Fin.init q_seq))
        have hm' := measurable_seqTokenSampler_fixed scheme' m (Fin.init s) (Fin.init q_seq)
        rw [Measure.map_apply hm' (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hih
        exact hih
      have hB_eq : (volume : Measure unitInterval) B =
          scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s) (s (Fin.last n))
            (Fin.init x_vec) (q_seq (Fin.last n)) (x_vec (Fin.last n)) := by
        let qLast := scheme.stepDist (Fin.last n) m (prefixFun (Fin.last n) s) (s (Fin.last n))
          (Fin.init x_vec) (q_seq (Fin.last n))
        have hmap := congrArg (fun μ ↦ μ {x_vec (Fin.last n)}) (map_samplePMF_volume qLast)
        rw [Measure.map_apply (measurable_samplePMF qLast) (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hmap
        exact hmap
      rw [hA_eq, hB_eq, seqTokenPMF_apply, seqTokenPMF_apply]
      conv_rhs => rw [← Fin.snoc_init_self x_vec]
      exact (seqTokenWeight_snoc scheme m s q_seq (Fin.init x_vec) (x_vec (Fin.last n))).symm

end WatermarkDefinitions

section CapacityDefinitions

/-- A watermarking rate `R ≥ 0` (in bits/token) is achievable using a fixed secret space `S` and
key distribution `P_S` if there exists a family of distortion-free `k n`-bit watermarking schemes
with `(k n : ℝ) / n ≥ R` for all `n ≥ 1` whose decoding error probability tends to `0`. -/
@[nolint defsWithUnderscore]
def IsAchievableWatermarkRateFor {X Ω_Q : Type*} (S : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace S] [MeasurableSpace Ω_Q]
    (P_S : Measure S) (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (R : ℝ) : Prop :=
  0 ≤ R ∧ IsProbabilityMeasure P_S ∧
    ∃ (k : ℕ → ℕ) (scheme : ∀ n, WatermarkScheme X S n (2 ^ k n)),
      (∀ n, 1 ≤ n → R ≤ (k n : ℝ) / (n : ℝ)) ∧
      (∀ n, IsDistortionFree (scheme n) P_S) ∧
      (∀ n, IsMeasurableScheme (scheme n) Q) ∧
      Filter.Tendsto (fun n ↦ schemeErrProb (scheme n) P_S P_Q Q) Filter.atTop (nhds 0)

lemma isAchievableWatermarkRateFor_def {X Ω_Q : Type*} (S : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace S] [MeasurableSpace Ω_Q]
    (P_S : Measure S) (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (R : ℝ) :
    IsAchievableWatermarkRateFor S P_S P_Q Q R =
      (0 ≤ R ∧ IsProbabilityMeasure P_S ∧
        ∃ (k : ℕ → ℕ) (scheme : ∀ n, WatermarkScheme X S n (2 ^ k n)),
          (∀ n, 1 ≤ n → R ≤ (k n : ℝ) / (n : ℝ)) ∧
          (∀ n, IsDistortionFree (scheme n) P_S) ∧
          (∀ n, IsMeasurableScheme (scheme n) Q) ∧
          Filter.Tendsto (fun n ↦ schemeErrProb (scheme n) P_S P_Q Q) Filter.atTop (nhds 0)) := by
  rfl

/-- A watermarking rate `R ≥ 0` (in bits/token) is achievable for token distribution `(P_Q, Q)` if
there exist per-blocklength shared secret spaces `(S n, P_S n)` and distortion-free `k n`-bit
watermarking schemes with `(k n : ℝ) / n ≥ R` for all `n ≥ 1` and vanishing error probability. -/
@[nolint defsWithUnderscore]
def IsAchievableWatermarkRate {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (S : ℕ → Type u) (_ : ∀ n, MeasurableSpace (S n)) (P_S : ∀ n, Measure (S n)),
      (∀ n, IsProbabilityMeasure (P_S n)) ∧
      ∃ (k : ℕ → ℕ) (scheme : ∀ n, WatermarkScheme X (S n) n (2 ^ k n)),
        (∀ n, 1 ≤ n → R ≤ (k n : ℝ) / (n : ℝ)) ∧
        (∀ n, IsDistortionFree (scheme n) (P_S n)) ∧
        (∀ n, IsMeasurableScheme (scheme n) Q) ∧
        Filter.Tendsto (fun n ↦ schemeErrProb (scheme n) (P_S n) P_Q Q) Filter.atTop (nhds 0)

lemma isAchievableWatermarkRate_def {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (R : ℝ) :
    IsAchievableWatermarkRate P_Q Q R =
      (0 ≤ R ∧
        ∃ (S : ℕ → Type u) (_ : ∀ n, MeasurableSpace (S n)) (P_S : ∀ n, Measure (S n)),
          (∀ n, IsProbabilityMeasure (P_S n)) ∧
          ∃ (k : ℕ → ℕ) (scheme : ∀ n, WatermarkScheme X (S n) n (2 ^ k n)),
            (∀ n, 1 ≤ n → R ≤ (k n : ℝ) / (n : ℝ)) ∧
            (∀ n, IsDistortionFree (scheme n) (P_S n)) ∧
            (∀ n, IsMeasurableScheme (scheme n) Q) ∧
            Filter.Tendsto (fun n ↦ schemeErrProb (scheme n) (P_S n) P_Q Q)
              Filter.atTop (nhds 0)) := by
  rfl

theorem IsAchievableWatermarkRateFor.isAchievableWatermarkRate {X : Type u} {Ω_Q : Type v}
    {S : Type u} [Fintype X] [Nonempty X] [mS : MeasurableSpace S] [MeasurableSpace Ω_Q]
    {P_S : Measure S} {P_Q : Measure Ω_Q} {Q : Ω_Q → PMF X} {R : ℝ}
    (h : IsAchievableWatermarkRateFor S P_S P_Q Q R) :
    IsAchievableWatermarkRate P_Q Q R := by
  rw [isAchievableWatermarkRateFor_def] at h
  rw [isAchievableWatermarkRate_def]
  obtain ⟨hR, hPS, k, scheme, hrate, hdf, hm, herr⟩ := h
  exact ⟨hR, fun _ ↦ S, fun _ ↦ mS, fun _ ↦ P_S, fun _ ↦ hPS, k, scheme, hrate, hdf, hm, herr⟩

/-- General message-count variant of achievability allowing arbitrary `M n ≥ 1` with
`R ≤ Real.logb 2 (M n) / n` (in bits/token). -/
@[nolint defsWithUnderscore]
def IsAchievableGeneralWatermarkRate {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (S : ℕ → Type u) (_ : ∀ n, MeasurableSpace (S n)) (P_S : ∀ n, Measure (S n)),
      (∀ n, IsProbabilityMeasure (P_S n)) ∧
      ∃ (M : ℕ → ℕ) (_ : ∀ n, NeZero (M n)) (scheme : ∀ n, WatermarkScheme X (S n) n (M n)),
        (∀ n, 1 ≤ n → R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        (∀ n, IsDistortionFree (scheme n) (P_S n)) ∧
        (∀ n, IsMeasurableScheme (scheme n) Q) ∧
        Filter.Tendsto (fun n ↦ schemeErrProb (scheme n) (P_S n) P_Q Q) Filter.atTop (nhds 0)

lemma isAchievableGeneralWatermarkRate_def {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (R : ℝ) :
    IsAchievableGeneralWatermarkRate P_Q Q R =
      (0 ≤ R ∧
        ∃ (S : ℕ → Type u) (_ : ∀ n, MeasurableSpace (S n)) (P_S : ∀ n, Measure (S n)),
          (∀ n, IsProbabilityMeasure (P_S n)) ∧
          ∃ (M : ℕ → ℕ) (_ : ∀ n, NeZero (M n)) (scheme : ∀ n, WatermarkScheme X (S n) n (M n)),
            (∀ n, 1 ≤ n → R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
            (∀ n, IsDistortionFree (scheme n) (P_S n)) ∧
            (∀ n, IsMeasurableScheme (scheme n) Q) ∧
            Filter.Tendsto (fun n ↦ schemeErrProb (scheme n) (P_S n) P_Q Q)
              Filter.atTop (nhds 0)) := by
  rfl

theorem IsAchievableWatermarkRate.isAchievableGeneralWatermarkRate {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    {P_Q : Measure Ω_Q} {Q : Ω_Q → PMF X} {R : ℝ}
    (h : IsAchievableWatermarkRate P_Q Q R) :
    IsAchievableGeneralWatermarkRate P_Q Q R := by
  obtain ⟨hR, S, mS, P_S, hPS, k, scheme, hrate, hdf, hm, herr⟩ := h
  refine ⟨hR, S, mS, P_S, hPS, fun n ↦ 2 ^ k n, fun _ ↦ inferInstance, scheme, ?_, hdf, hm, herr⟩
  intro n hn
  have hlog : Real.logb 2 ((2 ^ k n : ℕ) : ℝ) = (k n : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
    simp
  rw [hlog]
  exact hrate n hn

/-- Zero rate `R = 0` is achievable for every vocabulary and measurable token distribution. -/
theorem isAchievableWatermarkRate_zero {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) {Q : Ω_Q → PMF X} (hQ : IsMeasurableTokenDist Q) :
    IsAchievableWatermarkRate P_Q Q 0 := by
  let zeroScheme : ∀ n, WatermarkScheme X PUnit n (2 ^ 0) := fun n ↦
    { stepDist := fun _ _ _ _ _ q ↦ q
      decoder := fun _ _ ↦ 0 }
  refine ⟨le_rfl, fun _ ↦ PUnit, fun _ ↦ ⊤, fun _ ↦ (PMF.pure PUnit.unit).toMeasure,
    fun _ ↦ inferInstance, fun _ ↦ 0, zeroScheme, ?_, ?_, ?_, ?_⟩
  · intro n _; simp
  · intro n t m x_prev q x
    dsimp only [zeroScheme]
    exact ⟨measurable_const, fun _ ↦ by simp⟩
  · intro n
    refine ⟨fun t m x_prev x ↦ ?_, fun _ ↦ measurable_const⟩
    exact (hQ x).comp (measurable_snd.comp measurable_snd)
  · have hzero : ∀ n, schemeErrProb (zeroScheme n)
        (PMF.pure PUnit.unit).toMeasure P_Q Q = 0 := fun n ↦ by
      rw [schemeErrProb_def]
      have hempty : {p : Fin (2 ^ 0) × (Fin n → PUnit) × (Fin n → Ω_Q) × (Fin n → unitInterval) |
          (0 : Fin (2 ^ 0)) ≠ p.1} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Fin.ext (by omega)
      change (baseProbMeasure n (2 ^ 0) (PMF.pure PUnit.unit).toMeasure P_Q).real
        {p : Fin (2 ^ 0) × (Fin n → PUnit) × (Fin n → Ω_Q) × (Fin n → unitInterval) |
          (0 : Fin (2 ^ 0)) ≠ p.1} = 0
      rw [hempty]
      simp
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Operational multi-bit watermarking capacity `R_cap` (in bits/token): the supremum of all
achievable distortion-free watermarking rates. -/
@[nolint defsWithUnderscore]
noncomputable def watermarkOperationalCapacity {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) : ℝ :=
  sSup {R : ℝ | IsAchievableWatermarkRate P_Q Q R}

lemma watermarkOperationalCapacity_def {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) :
    watermarkOperationalCapacity P_Q Q = sSup {R : ℝ | IsAchievableWatermarkRate P_Q Q R} := by
  rfl

/-- Feasibility of a single-letter encoder rule `(P_W, x_rule)` for Theorem 4.1
(Eq. (12)): `P_W` is a probability measure on `W`, `(w, ω) ↦ x_rule w (Q ω)` is
jointly measurable, and for every `q : PMF X` and token `a : X`,
`P_W {w | x_rule w q = a} = q a`. -/
@[nolint defsWithUnderscore]
def IsValidChannelRule {X W Ω_Q : Type*} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    (P_W : Measure W) (Q : Ω_Q → PMF X) (x_rule : W → PMF X → X) : Prop :=
  IsProbabilityMeasure P_W ∧
    Measurable (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2)) ∧
    (∀ (q : PMF X) (a : X), MeasurableSet {w : W | x_rule w q = a} ∧
      P_W {w : W | x_rule w q = a} = q a)

lemma isValidChannelRule_def {X W Ω_Q : Type*} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    (P_W : Measure W) (Q : Ω_Q → PMF X) (x_rule : W → PMF X → X) :
    IsValidChannelRule P_W Q x_rule =
      (IsProbabilityMeasure P_W ∧
        Measurable (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2)) ∧
        (∀ (q : PMF X) (a : X), MeasurableSet {w : W | x_rule w q = a} ∧
          P_W {w : W | x_rule w q = a} = q a)) := by
  rfl

/-- Single-letter mutual information `I(W; X)` (in bits/token) for `(W, Q) ~ P_W × P_Q` and
`X = x_rule W (Q ω)`. -/
@[nolint defsWithUnderscore]
noncomputable def singleLetterMI {X W Ω_Q : Type*} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    (P_W : Measure W) (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X)
    (x_rule : W → PMF X → X) : ℝ :=
  (mutualInfoRV Prod.fst (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2)) (P_W.prod P_Q)).toReal /
    Real.log 2

lemma singleLetterMI_def {X W Ω_Q : Type*} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    (P_W : Measure W) (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X)
    (x_rule : W → PMF X → X) :
    singleLetterMI P_W P_Q Q x_rule =
      (mutualInfoRV Prod.fst (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2)) (P_W.prod P_Q)).toReal /
        Real.log 2 := by
  rfl

theorem singleLetterMI_nonneg {X W Ω_Q : Type*} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    (P_W : Measure W) (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) (x_rule : W → PMF X → X) :
    0 ≤ singleLetterMI P_W P_Q Q x_rule :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- Single-letter watermarking capacity formula `\sup_{P_W, x(w, q)} I(W; X)` (in bits/token)
over alphabets `W` in the vocabulary universe `Type u`. -/
@[nolint defsWithUnderscore]
noncomputable def singleLetterCapacity {X : Type u} {Ω_Q : Type v}
    [MeasurableSpace X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) : ℝ :=
  sSup {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
    (x_rule : W → PMF X → X),
      @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
        r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule}

lemma singleLetterCapacity_def {X : Type u} {Ω_Q : Type v}
    [MeasurableSpace X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) (Q : Ω_Q → PMF X) :
    singleLetterCapacity P_Q Q =
      sSup {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
        (x_rule : W → PMF X → X),
          @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
            r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule} := by
  rfl

/-- Canonical inverse-CDF feasible channel rule on `ULift unitInterval`, establishing
nonemptiness of the single-letter feasible set whenever `IsMeasurableTokenDist Q`. -/
theorem exists_isValidChannelRule_unitInterval {X : Type u} {Ω_Q : Type v}
    [Finite X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] {Q : Ω_Q → PMF X} (hQ : IsMeasurableTokenDist Q) :
    ∃ (W : Type u) (_ : MeasurableSpace W) (P_W : Measure W) (x_rule : W → PMF X → X),
      IsValidChannelRule P_W Q x_rule := by
  let _ : Fintype X := Fintype.ofFinite X
  let m0 : MeasurableSpace unitInterval := inferInstance
  let mW : MeasurableSpace (ULift.{u} unitInterval) :=
    MeasurableSpace.comap ULift.down m0
  let _ : MeasurableSpace (ULift.{u} unitInterval) := mW
  let P_W : Measure (ULift.{u} unitInterval) := (volume : Measure unitInterval).map ULift.up
  have hup_meas : @Measurable unitInterval (ULift.{u} unitInterval) m0 mW ULift.up := by
    rw [measurable_iff_comap_le, show mW = MeasurableSpace.comap ULift.down m0 from rfl,
      MeasurableSpace.comap_comp]
    rw [show (ULift.down ∘ ULift.up : unitInterval → unitInterval) = id from rfl,
      MeasurableSpace.comap_id]
  have hdown_meas : @Measurable (ULift.{u} unitInterval) unitInterval mW inferInstance ULift.down :=
    comap_measurable ULift.down
  have hPW : IsProbabilityMeasure P_W :=
    (Measure.isProbabilityMeasure_map_iff hup_meas.aemeasurable).mpr inferInstance
  let x_rule : ULift.{u} unitInterval → PMF X → X := fun u q ↦ samplePMF q u.down
  have hjoint : Measurable (fun p : ULift.{u} unitInterval × Ω_Q ↦ x_rule p.1 (Q p.2)) :=
    (measurable_samplePMF_param Q hQ).comp (measurable_snd.prodMk (hdown_meas.comp measurable_fst))
  refine ⟨ULift.{u} unitInterval, mW, P_W, x_rule, hPW, hjoint, fun q a ↦ ?_⟩
  have hmeas_q : Measurable (fun w : ULift.{u} unitInterval ↦ x_rule w q) :=
    (measurable_samplePMF q).comp hdown_meas
  refine ⟨(measurableSet_singleton a).preimage hmeas_q, ?_⟩
  have hpre_eq : {w : ULift.{u} unitInterval | x_rule w q = a} =
      ULift.down ⁻¹' (samplePMF q ⁻¹' {a}) := rfl
  have hmap_down : P_W.map ULift.down = (volume : Measure unitInterval) := by
    rw [show P_W = (volume : Measure unitInterval).map ULift.up from rfl,
      Measure.map_map hdown_meas hup_meas]
    simp [Function.comp_def]
  rw [hpre_eq, ← Measure.map_apply hdown_meas
    ((measurableSet_singleton a).preimage (measurable_samplePMF q)), hmap_down,
    ← Measure.map_apply (measurable_samplePMF q) (measurableSet_singleton a),
    map_samplePMF_volume q, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]

end CapacityDefinitions

end Papers.arxiv_2602_07235
