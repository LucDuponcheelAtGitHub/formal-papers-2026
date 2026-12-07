module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Statistics.Sequential.InformationBound

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Verification-with-Transfer Model, Causal Information, and List Rate–Distortion

Base-2 information primitives (`binEntropyBase2` via `Real.binEntropy`, and `klb` via
`InformationTheory.binaryKLDiv`, `klp`, `klPMF`), candidate lists `ListCand Y n`, the list-coverage
rate–distortion function `Rn` on canonical `InformationTheory.DiscreteChannel` and
`InformationTheory.channelMutualInfo`, interleaved protocols `Proto`, causal auxiliary information
`baux` via normalized `PMF` posterior-predictives, stopping/accuracy predicates, and almost-sure to
pathwise verification-cap pruning (`Proto.prune`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

/-! ### Base-2 logarithms, binary entropy, and binary / finite relative entropy -/

section InfoHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp only [Real.logb, Real.log_mul hx hy, add_div]

private lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp only [Real.logb, Real.log_div hx hy, sub_div]

private lemma logb_two_inv (x : ℝ) : Real.logb 2 x⁻¹ = -Real.logb 2 x := by
  simp only [Real.logb, Real.log_inv, neg_div]

/-- Base-2 binary entropy $h_2(p) = \mathrm{binEntropy}(p) / \log 2$ in bits. -/
def binEntropyBase2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

lemma binEntropyBase2_def (p : ℝ) :
    binEntropyBase2 p = Real.binEntropy p / Real.log 2 := by rfl

lemma binEntropyBase2_eq_qaryEntropyBase (p : ℝ) :
    binEntropyBase2 p = Real.qaryEntropyBase 2 p := by
  simp [binEntropyBase2, Real.qaryEntropyBase_def]

lemma binEntropyBase2_eq_logb (p : ℝ) :
    binEntropyBase2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBase2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]; ring

@[simp] lemma binEntropyBase2_zero : binEntropyBase2 0 = 0 := by
  simp [binEntropyBase2_def]

@[simp] lemma binEntropyBase2_one : binEntropyBase2 1 = 0 := by
  simp [binEntropyBase2_def]

@[simp] lemma binEntropyBase2_one_sub (p : ℝ) :
    binEntropyBase2 (1 - p) = binEntropyBase2 p := by
  simp [binEntropyBase2_def]

lemma binEntropyBase2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binEntropyBase2 p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) log_two_pos.le

lemma binEntropyBase2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binEntropyBase2 p :=
  div_pos (Real.binEntropy_pos hp0 hp1) log_two_pos

lemma binEntropyBase2_le_one (p : ℝ) : binEntropyBase2 p ≤ 1 :=
  (div_le_one log_two_pos).mpr Real.binEntropy_le_log_two

/-- Binary relative entropy $\mathrm{kl}(a \| b)$ in bits, defined via
`InformationTheory.binaryKLDiv`.

Follows Lean's division and logarithm conventions (`x / 0 = 0`, `log 0 = 0`) whenever `b = 0` or
`b = 1`; statements requiring extended values impose positivity hypotheses explicitly. -/
def klb (a b : ℝ) : ℝ :=
  InformationTheory.binaryKLDiv a b / Real.log 2

lemma klb_def (a b : ℝ) :
    klb a b = InformationTheory.binaryKLDiv a b / Real.log 2 := by rfl

lemma klb_eq_logb (a b : ℝ) :
    klb a b = a * Real.logb 2 (a / b) + (1 - a) * Real.logb 2 ((1 - a) / (1 - b)) := by
  rw [klb_def, InformationTheory.binaryKLDiv_def, Real.logb, Real.logb]; ring

/-- One-sided binary relative entropy
$\mathrm{kl}_+(a \| b) = \mathrm{kl}(a \| b)\,\mathbf{1}\{a > b\}$ in bits. -/
def klp (a b : ℝ) : ℝ := if b < a then klb a b else 0

lemma klp_def (a b : ℝ) : klp a b = if b < a then klb a b else 0 := by rfl

lemma klp_of_le {a b : ℝ} (h : a ≤ b) : klp a b = 0 := by simp [klp, not_lt.mpr h]

lemma klp_of_lt {a b : ℝ} (h : b < a) : klp a b = klb a b := by simp [klp, h]

@[simp] lemma klb_self (a : ℝ) : klb a a = 0 := by
  simp [klb_def]

@[simp] lemma klp_self (a : ℝ) : klp a a = 0 := klp_of_le le_rfl

lemma klb_eq_klFun {a b : ℝ} (_ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) :
    klb a b =
      (b * (Real.log (a / b) * (a / b) + 1 - a / b) +
        (1 - b) * (Real.log ((1 - a) / (1 - b)) * ((1 - a) / (1 - b)) + 1 - (1 - a) / (1 - b))) /
        Real.log 2 := by
  rw [klb_eq_logb, Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  have t1 : a * Real.log (a / b) =
      b * (Real.log (a / b) * (a / b) + 1 - a / b) + a - b := by
    rcases eq_or_lt_of_le hb0 with rfl | hbpos
    · simp [h0 rfl]
    · have := hbpos.ne'; field_simp; ring
  have t2 : (1 - a) * Real.log ((1 - a) / (1 - b)) =
      (1 - b) * (Real.log ((1 - a) / (1 - b)) * ((1 - a) / (1 - b)) + 1 - (1 - a) / (1 - b)) +
        (1 - a) - (1 - b) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hb1) with h1b | h1bpos
    · have hb_one : b = 1 := by linarith
      simp [hb_one, h1 hb_one]
    · have := h1bpos.ne'; field_simp; ring
  linarith

private lemma real_mul_log_div_sub_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [hv]
  · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hupos.ne'))
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hupos hvpos)
    rw [inv_div] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
    have hvu : u * (1 - v / u) = u - v := by field_simp [hupos.ne']
    linarith

lemma klb_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) : 0 ≤ klb a b := by
  rw [klb_eq_logb, Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_nonneg ?_ log_two_pos.le
  have d1 := real_mul_log_div_sub_nonneg ha0 hb0 h0
  have d2 := real_mul_log_div_sub_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
    (fun h ↦ sub_eq_zero.mpr (h1 (by linarith)).symm)
  linarith

lemma klp_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : b = 0 → a = 0) : 0 ≤ klp a b := by
  rw [klp_def]
  split_ifs with hba
  · exact klb_nonneg ha0 ha1 hb0 hb1 h0 (fun hb_one ↦ by linarith)
  · exact le_rfl

/-- `klb a ·` is antitone on `(0, a]` when `a ≤ 1`. -/
lemma klb_antitone_right {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hya : y ≤ a) (ha1 : a ≤ 1)
    (hy1 : y < 1) : klb a y ≤ klb a x := by
  have hy : 0 < y := hx.trans_le hxy
  have hapos : 0 < a := hy.trans_le hya
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  rw [klb_eq_logb, klb_eq_logb]
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
  · simp only [sub_self, zero_mul, add_zero, one_mul, one_div, logb_two_inv]
    have hlog := div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le
    rw [← Real.logb, ← Real.logb] at hlog
    linarith
  · have e1 : Real.logb 2 (a / x) - Real.logb 2 (a / y) = Real.log (y / x) / Real.log 2 := by
      rw [Real.logb, Real.logb, ← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp
    have e2 : Real.logb 2 ((1 - a) / (1 - y)) - Real.logb 2 ((1 - a) / (1 - x)) =
        Real.log ((1 - x) / (1 - y)) / Real.log 2 := by
      have ha1' : 0 < 1 - a := sub_pos.mpr ha1_lt
      rw [Real.logb, Real.logb, ← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp
    have b1 : 1 - x / y ≤ Real.log (y / x) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
      rwa [inv_div] at this
    have b2 : Real.log ((1 - x) / (1 - y)) ≤ (1 - x) / (1 - y) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1x h1y)
    have b3 : (1 - a) * ((1 - x) / (1 - y) - 1) ≤ a * (1 - x / y) := by
      have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
      have hlhs : (1 - a) * ((1 - x) / (1 - y) - 1) = (1 - a) * (y - x) / (1 - y) := by
        field_simp; ring
      have hrhs : a * (1 - x / y) = a * (y - x) / y := by field_simp
      rw [hlhs, hrhs, div_le_div_iff₀ h1y hy]
      have hmid : (1 - a) * y ≤ a * (1 - y) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hmid hyx]
    have key : (1 - a) * (Real.logb 2 ((1 - a) / (1 - y)) - Real.logb 2 ((1 - a) / (1 - x))) ≤
        a * (Real.logb 2 (a / x) - Real.logb 2 (a / y)) := by
      rw [e1, e2, mul_div_assoc', mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ log_two_pos.le
      calc
        (1 - a) * Real.log ((1 - x) / (1 - y))
            ≤ (1 - a) * ((1 - x) / (1 - y) - 1) := mul_le_mul_of_nonneg_left b2 (by linarith)
        _ ≤ a * (1 - x / y) := b3
        _ ≤ a * Real.log (y / x) := mul_le_mul_of_nonneg_left b1 hapos.le
    linarith

lemma klp_antitone_right {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) : klp a y ≤ klp a x := by
  by_cases hya : y < a
  · have hxa : x < a := hxy.trans_lt hya
    rw [klp_of_lt hya, klp_of_lt hxa]
    exact klb_antitone_right hx hxy hya.le ha1 (hya.trans_le ha1)
  · rw [klp_of_le (not_lt.mp hya)]
    exact klp_nonneg ha0 ha1 hx.le (hxy.trans hy1) (fun hx0 ↦ absurd hx0 hx.ne')

lemma log_sum_le_bits {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, a i ≠ 0 → b i ≠ 0) :
    (∑ i ∈ s, a i) * Real.logb 2 ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.logb 2 (a i / b i) := by
  classical
  let s' := s.filter (fun i ↦ b i ≠ 0)
  have ha0 : ∀ i ∈ s, i ∉ s' → a i = 0 := fun i hi hi' ↦ by
    by_contra hai
    exact hi' (Finset.mem_filter.mpr ⟨hi, hab i hi hai⟩)
  have hsum_a : ∑ i ∈ s', a i = ∑ i ∈ s, a i :=
    Finset.sum_subset (Finset.filter_subset _ _) ha0
  have hsum_b : ∑ i ∈ s', b i = ∑ i ∈ s, b i :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' ↦ by
      by_contra hbi
      exact hi' (Finset.mem_filter.mpr ⟨hi, hbi⟩)
  have hsum_term : ∑ i ∈ s', a i * Real.logb 2 (a i / b i) =
      ∑ i ∈ s, a i * Real.logb 2 (a i / b i) :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' ↦ by simp [ha0 i hi hi']
  rw [← hsum_a, ← hsum_b, ← hsum_term]
  rcases s'.eq_empty_or_nonempty with h_empty | hs'
  · simp [h_empty]
  · have h := InformationTheory.sum_mul_log_div_le hs'
      (fun i hi ↦ ha i (Finset.filter_subset _ _ hi))
      (fun i hi ↦ lt_of_le_of_ne (hb i (Finset.filter_subset _ _ hi))
        (Ne.symm (Finset.mem_filter.mp hi).2))
    simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right h log_two_pos.le

lemma gibbs_bits {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, a i ≠ 0 → b i ≠ 0)
    (hmass : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i) :
    0 ≤ ∑ i ∈ s, a i * Real.logb 2 (a i / b i) := by
  refine le_trans ?_ (log_sum_le_bits s a b ha hb hab)
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0, zero_mul]
  · obtain ⟨i, hi, hai⟩ : ∃ i ∈ s, a i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : A = 0 := Finset.sum_eq_zero h
      linarith
    have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) (Ne.symm (hab i hi hai))
    have hBpos : 0 < B := lt_of_lt_of_le hbi_pos (Finset.single_le_sum hb hi)
    refine mul_nonneg hApos.le (div_nonneg (Real.log_nonneg ?_) log_two_pos.le)
    exact (one_le_div hBpos).mpr hmass

/-- Base-2 Kullback–Leibler divergence $D_{\mathrm{KL}}(q \| r)$ between finite `PMF`s. -/
def klPMF {Θ : Type*} [Fintype Θ] (q r : PMF Θ) : ℝ :=
  InformationTheory.discreteKLDiv (fun θ ↦ (q θ).toReal) (fun θ ↦ (r θ).toReal) / Real.log 2

lemma klPMF_def {Θ : Type*} [Fintype Θ] (q r : PMF Θ) :
    klPMF q r =
      InformationTheory.discreteKLDiv (fun θ ↦ (q θ).toReal) (fun θ ↦ (r θ).toReal) /
        Real.log 2 := by rfl

lemma klPMF_eq_sum {Θ : Type*} [Fintype Θ] (q r : PMF Θ) :
    klPMF q r = ∑ θ : Θ, (q θ).toReal * Real.logb 2 ((q θ).toReal / (r θ).toReal) := by
  rw [klPMF_def, discreteKLDiv_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

@[simp] lemma klPMF_self {Θ : Type*} [Fintype Θ] (q : PMF Θ) : klPMF q q = 0 := by
  simp [klPMF_def]

lemma klPMF_nonneg {Θ : Type*} [Fintype Θ] {q r : PMF Θ} (hqr : q.support ⊆ r.support) :
    0 ≤ klPMF q r := by
  rw [klPMF_def]
  refine div_nonneg (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) q.sum_toReal_eq_one r.sum_toReal_eq_one fun θ hr0 ↦ ?_)
    log_two_pos.le
  have hr_zero : r θ = 0 :=
    ((ENNReal.toReal_eq_zero_iff (r θ)).mp hr0).resolve_right (r.apply_ne_top θ)
  have hq_not_mem : θ ∉ q.support := fun hq ↦ (r.mem_support_iff θ).mp (hqr hq) hr_zero
  simp [(q.apply_eq_zero_iff θ).mpr hq_not_mem]

end InfoHelpers

/-! ### Candidate lists and list rate–distortion function -/

section ListsAndRD

/-- A candidate list $L \in \mathcal{L}_n$ of at most $n + 1$ target responses in `Y`. -/
@[ext] structure ListCand (Y : Type*) (n : ℕ) where
  /-- Underlying `Finset` of candidate target responses. -/
  val : Finset Y
  /-- Cardinality bound $|L| \le n + 1$. -/
  card_le : val.card ≤ n + 1

instance {Y : Type*} [DecidableEq Y] {n : ℕ} : DecidableEq (ListCand Y n) :=
  fun a b ↦ if h : a.val = b.val then isTrue (ListCand.ext h)
    else isFalse fun h' ↦ h (congrArg ListCand.val h')

instance {Y : Type*} (n : ℕ) : Inhabited (ListCand Y n) := ⟨⟨∅, Nat.zero_le _⟩⟩

instance {Y : Type*} [Fintype Y] (n : ℕ) : Fintype (ListCand Y n) :=
  Fintype.ofEquiv {L : Finset Y // L.card ≤ n + 1}
    { toFun := fun L ↦ ⟨L.1, L.2⟩
      invFun := fun L ↦ ⟨L.val, L.card_le⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Predicate expressing that candidate set `L` contains an accepted response for world `θ`. -/
@[expose] def Covers {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) : Prop :=
  ∃ y ∈ L, f θ y = true

instance {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) :
    Decidable (Covers f θ L) := by
  unfold Covers; infer_instance

lemma covers_def {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) :
    Covers f θ L = ∃ y ∈ L, f θ y = true := rfl

lemma covers_iff {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) :
    Covers f θ L ↔ ∃ y ∈ L, f θ y = true := Iff.rfl

@[simp] lemma covers_singleton {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (y : Y) :
    Covers f θ ({y} : Finset Y) ↔ f θ y = true := by
  simp [Covers]

@[simp] lemma not_covers_empty {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) :
    ¬ Covers f θ (∅ : Finset Y) := by
  simp [Covers]

lemma covers_mono {Θ Y : Type*} {f : Θ → Y → Bool} {θ : Θ} {L₁ L₂ : Finset Y}
    (h : L₁ ⊆ L₂) (hc : Covers f θ L₁) : Covers f θ L₂ :=
  let ⟨y, hy, hfy⟩ := hc; ⟨y, h hy, hfy⟩

/-- The binary coverage indicator
$c_{\theta L} = \mathbf{1}\{\exists y \in L : f_\theta(y) = 1\}$. -/
def cov {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) : ℝ :=
  if Covers f θ L then 1 else 0

lemma cov_def {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) :
    cov f θ L = if Covers f θ L then 1 else 0 := by rfl

@[simp] lemma cov_of_covers {Θ Y : Type*} {f : Θ → Y → Bool} {θ : Θ} {L : Finset Y}
    (h : Covers f θ L) : cov f θ L = 1 := by simp [cov, h]

@[simp] lemma cov_of_not_covers {Θ Y : Type*} {f : Θ → Y → Bool} {θ : Θ} {L : Finset Y}
    (h : ¬ Covers f θ L) : cov f θ L = 0 := by simp [cov, h]

@[simp] lemma cov_singleton {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (y : Y) :
    cov f θ ({y} : Finset Y) = if f θ y then 1 else 0 := by
  by_cases h : f θ y = true <;> simp [cov, Covers, h]

lemma cov_empty {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) :
    cov f θ (∅ : Finset Y) = 0 := by
  simp [cov]

lemma cov_nonneg {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) :
    0 ≤ cov f θ L := by
  unfold cov; split_ifs <;> norm_num

lemma cov_le_one {Θ Y : Type*} (f : Θ → Y → Bool) (θ : Θ) (L : Finset Y) :
    cov f θ L ≤ 1 := by
  unfold cov; split_ifs <;> norm_num

lemma cov_mono {Θ Y : Type*} {f : Θ → Y → Bool} {θ : Θ} {L₁ L₂ : Finset Y} (h : L₁ ⊆ L₂) :
    cov f θ L₁ ≤ cov f θ L₂ := by
  unfold cov
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (covers_mono h h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- Expected coverage $\mathbb{E}[c_{\Theta L}] = \sum_{\theta, L} q(\theta) W(L \mid \theta)
c_{\theta L}$ under a list channel `W : DiscreteChannel Θ (ListCand Y n)`. -/
def listCov {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ}
    (f : Θ → Y → Bool) (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) : ℝ :=
  ∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * cov f θ L.val

lemma listCov_def {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ}
    (f : Θ → Y → Bool) (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) :
    listCov f q W =
      ∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * cov f θ L.val := by rfl

lemma listCov_nonneg {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ}
    (f : Θ → Y → Bool) (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) :
    0 ≤ listCov f q W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (cov_nonneg _ _ _)

lemma listCov_le_one {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ}
    (f : Θ → Y → Bool) (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) :
    listCov f q W ≤ 1 := by
  calc
    listCov f q W
        ≤ ∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal :=
          Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun L _ ↦
            mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (cov_le_one _ _ _)
    _ = ∑ θ : Θ, (q θ).toReal * ∑ L : ListCand Y n, (W θ L).toReal :=
          Finset.sum_congr rfl fun θ _ ↦ by rw [← Finset.mul_sum]
    _ = 1 := by simp

/-- The list-coverage rate–distortion function $\mathcal{R}_n(q, s) = \inf \{I(\Theta; L) :
W \in \Delta(\mathcal{L}_n \mid \Theta),\ \mathbb{E} c_{\Theta L} \ge s\}$ of eq. (4), stated
on canonical `DiscreteChannel` and `channelMutualInfo`. -/
def Rn {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (s : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ W : DiscreteChannel Θ (ListCand Y n),
    s ≤ listCov f q W ∧ x = channelMutualInfo q W}

lemma Rn_def {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (s : ℝ) :
    Rn f n q s =
      sInf {x : ℝ | ∃ W : DiscreteChannel Θ (ListCand Y n),
        s ≤ listCov f q W ∧ x = channelMutualInfo q W} := by rfl

end ListsAndRD

/-! ### Interleaved protocols, exact verification, causal information, and pruning -/

section Protocols

/-- Finite-horizon interleaved protocol tree over world `Θ`, target responses `Y`, and
auxiliary reply alphabet `Z`:
- `stop out`: terminate and output candidate response `out`;
- `verify y next`: query target response `y` and branch on reply `Bool`;
- `call K next`: make an auxiliary call with stochastic kernel `K : DiscreteChannel Θ Z`;
- `rand μ next`: sample private learner randomness `μ : PMF Z` independent of `Θ`. -/
inductive Proto (Θ : Type*) (Y : Type*) (Z : Type*) : Type _ where
  | stop (out : Y) : Proto Θ Y Z
  | verify (y : Y) (next : Bool → Proto Θ Y Z) : Proto Θ Y Z
  | call (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) : Proto Θ Y Z
  | rand (μ : PMF Z) (next : Z → Proto Θ Y Z) : Proto Θ Y Z

/-- Exact binary verification channel `G(a) = PMF.pure a`. -/
@[expose] def exactVerifier : DiscreteChannel Bool Bool := fun b ↦ PMF.pure b

lemma exactVerifier_def (b : Bool) : exactVerifier b = PMF.pure b := by rfl

@[simp] lemma exactVerifier_apply (a b : Bool) :
    (exactVerifier a b).toReal = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [exactVerifier]
  · simp [exactVerifier, PMF.pure_apply, hab, Ne.symm hab]

namespace Proto

/-- Probability of the joint event `{acc = 1, N ≤ n}` in world `θ`. -/
@[expose] def succ {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → Θ → ℕ → ℝ
  | .stop out, θ, _ => if f θ out then 1 else 0
  | .verify _ _, _, 0 => 0
  | .verify y next, θ, n + 1 =>
      ∑ b : Bool, (G (f θ y) b).toReal * succ f G (next b) θ n
  | .call K next, θ, n => ∑ z : Z, (K θ z).toReal * succ f G (next z) θ n
  | .rand μ next, θ, n => ∑ z : Z, (μ z).toReal * succ f G (next z) θ n

/-- Unconstrained acceptance probability `P(acc = 1 | Θ = θ)` in world `θ`. -/
@[expose] def acc {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → Θ → ℝ
  | .stop out, θ => if f θ out then 1 else 0
  | .verify y next, θ => ∑ b : Bool, (G (f θ y) b).toReal * acc f G (next b) θ
  | .call K next, θ => ∑ z : Z, (K θ z).toReal * acc f G (next z) θ
  | .rand μ next, θ => ∑ z : Z, (μ z).toReal * acc f G (next z) θ

/-- Probability `P(N ≤ n | Θ = θ)` of making at most `n` verifications in world `θ`. -/
@[expose] def haltLe {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → Θ → ℕ → ℝ
  | .stop _, _, _ => 1
  | .verify _ _, _, 0 => 0
  | .verify y next, θ, n + 1 =>
      ∑ b : Bool, (G (f θ y) b).toReal * haltLe f G (next b) θ n
  | .call K next, θ, n => ∑ z : Z, (K θ z).toReal * haltLe f G (next z) θ n
  | .rand μ next, θ, n => ∑ z : Z, (μ z).toReal * haltLe f G (next z) θ n

/-- Expected number of auxiliary calls `E[Q | Θ = θ]` in world `θ`. -/
@[expose] def ecalls {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → Θ → ℝ
  | .stop _, _ => 0
  | .verify y next, θ => ∑ b : Bool, (G (f θ y) b).toReal * ecalls f G (next b) θ
  | .call K next, θ => 1 + ∑ z : Z, (K θ z).toReal * ecalls f G (next z) θ
  | .rand μ next, θ => ∑ z : Z, (μ z).toReal * ecalls f G (next z) θ

/-- Maximum number of target verifications along any path of a protocol. -/
@[expose] def vdepth {Θ Y Z : Type*} [Fintype Z] : Proto Θ Y Z → ℕ
  | .stop _ => 0
  | .verify _ next => 1 + max (vdepth (next true)) (vdepth (next false))
  | .call _ next => Finset.univ.sup fun z ↦ vdepth (next z)
  | .rand _ next => Finset.univ.sup fun z ↦ vdepth (next z)

/-- Maximum number of auxiliary calls along any path of a protocol. -/
@[expose] def qdepth {Θ Y Z : Type*} [Fintype Z] : Proto Θ Y Z → ℕ
  | .stop _ => 0
  | .verify _ next => max (qdepth (next true)) (qdepth (next false))
  | .call _ next => 1 + Finset.univ.sup fun z ↦ qdepth (next z)
  | .rand _ next => Finset.univ.sup fun z ↦ qdepth (next z)

/-- Maximum total number of calls `Q + N` (auxiliary calls plus target verifications) along any
path of a protocol. -/
@[expose] def tdepth {Θ Y Z : Type*} [Fintype Z] : Proto Θ Y Z → ℕ
  | .stop _ => 0
  | .verify _ next => 1 + max (tdepth (next true)) (tdepth (next false))
  | .call _ next => 1 + Finset.univ.sup fun z ↦ tdepth (next z)
  | .rand _ next => Finset.univ.sup fun z ↦ tdepth (next z)

/-- A protocol is target-only when it makes no auxiliary calls (though it may draw private
randomness `rand`). -/
@[expose] def IsTargetOnly {Θ Y Z : Type*} : Proto Θ Y Z → Prop
  | .stop _ => True
  | .verify _ next => IsTargetOnly (next true) ∧ IsTargetOnly (next false)
  | .call _ _ => False
  | .rand _ next => ∀ z, IsTargetOnly (next z)

/-- A protocol is source-first when every auxiliary call strictly precedes every target
verification. -/
@[expose] def IsSourceFirst {Θ Y Z : Type*} : Proto Θ Y Z → Prop
  | .stop _ => True
  | .verify _ next => IsTargetOnly (next true) ∧ IsTargetOnly (next false)
  | .call _ next => ∀ z, IsSourceFirst (next z)
  | .rand _ next => ∀ z, IsSourceFirst (next z)

/-- Prior-averaged success under the stopped event `P(acc = 1, N ≤ n)`. -/
@[expose] def pSucc {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * succ f G t θ n

/-- Prior-averaged unconstrained success `P(acc = 1)`. -/
@[expose] def pAcc {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * acc f G t θ

/-- Prior-averaged expected auxiliary calls `E[Q]`. -/
@[expose] def pEcalls {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * ecalls f G t θ

/-- `Proto.prune t n` forces halting after at most `n` target verifications on every path. -/
@[expose] def prune {Θ Y Z : Type*} : Proto Θ Y Z → ℕ → Proto Θ Y Z
  | .stop out, _ => .stop out
  | .verify y _, 0 => .stop y
  | .verify y next, n + 1 => .verify y fun b ↦ prune (next b) n
  | .call K next, n => .call K fun z ↦ prune (next z) n
  | .rand μ next, n => .rand μ fun z ↦ prune (next z) n

section SimpEquations

variable {Θ Y Z : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)

@[simp] lemma succ_stop [Fintype Z] (out : Y) (θ : Θ) (n : ℕ) :
    succ (Z := Z) f G (.stop out) θ n = if f θ out then 1 else 0 := by rfl

@[simp] lemma succ_verify_zero [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    succ f G (.verify y next) θ 0 = 0 := by rfl

@[simp] lemma succ_verify_succ [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) (n : ℕ) :
    succ f G (.verify y next) θ (n + 1) =
      ∑ b : Bool, (G (f θ y) b).toReal * succ f G (next b) θ n := by rfl

@[simp] lemma succ_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z)
    (θ : Θ) (n : ℕ) :
    succ f G (.call K next) θ n = ∑ z : Z, (K θ z).toReal * succ f G (next z) θ n := by rfl

@[simp] lemma succ_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) (n : ℕ) :
    succ f G (.rand μ next) θ n = ∑ z : Z, (μ z).toReal * succ f G (next z) θ n := by rfl

@[simp] lemma acc_stop [Fintype Z] (out : Y) (θ : Θ) :
    acc (Z := Z) f G (.stop out) θ = if f θ out then 1 else 0 := by rfl

@[simp] lemma acc_verify [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    acc f G (.verify y next) θ = ∑ b : Bool, (G (f θ y) b).toReal * acc f G (next b) θ := by rfl

@[simp] lemma acc_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    acc f G (.call K next) θ = ∑ z : Z, (K θ z).toReal * acc f G (next z) θ := by rfl

@[simp] lemma acc_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    acc f G (.rand μ next) θ = ∑ z : Z, (μ z).toReal * acc f G (next z) θ := by rfl

@[simp] lemma haltLe_stop [Fintype Z] (out : Y) (θ : Θ) (n : ℕ) :
    haltLe (Z := Z) f G (.stop out) θ n = 1 := by rfl

@[simp] lemma haltLe_verify_zero [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    haltLe f G (.verify y next) θ 0 = 0 := by rfl

@[simp] lemma haltLe_verify_succ [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z)
    (θ : Θ) (n : ℕ) :
    haltLe f G (.verify y next) θ (n + 1) =
      ∑ b : Bool, (G (f θ y) b).toReal * haltLe f G (next b) θ n := by rfl

@[simp] lemma haltLe_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z)
    (θ : Θ) (n : ℕ) :
    haltLe f G (.call K next) θ n = ∑ z : Z, (K θ z).toReal * haltLe f G (next z) θ n := by rfl

@[simp] lemma haltLe_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) (n : ℕ) :
    haltLe f G (.rand μ next) θ n = ∑ z : Z, (μ z).toReal * haltLe f G (next z) θ n := by rfl

@[simp] lemma ecalls_stop [Fintype Z] (out : Y) (θ : Θ) :
    ecalls (Z := Z) f G (.stop out) θ = 0 := by rfl

@[simp] lemma ecalls_verify [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    ecalls f G (.verify y next) θ =
      ∑ b : Bool, (G (f θ y) b).toReal * ecalls f G (next b) θ := by rfl

@[simp] lemma ecalls_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z)
    (θ : Θ) :
    ecalls f G (.call K next) θ = 1 + ∑ z : Z, (K θ z).toReal * ecalls f G (next z) θ := by rfl

@[simp] lemma ecalls_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    ecalls f G (.rand μ next) θ = ∑ z : Z, (μ z).toReal * ecalls f G (next z) θ := by rfl

@[simp] lemma vdepth_stop [Fintype Z] (out : Y) :
    vdepth (Θ := Θ) (Z := Z) (.stop out) = 0 := by rfl

@[simp] lemma vdepth_verify [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) :
    vdepth (.verify y next) = 1 + max (vdepth (next true)) (vdepth (next false)) := by rfl

@[simp] lemma vdepth_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) :
    vdepth (.call K next) = Finset.univ.sup fun z ↦ vdepth (next z) := by rfl

@[simp] lemma vdepth_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) :
    vdepth (.rand μ next) = Finset.univ.sup fun z ↦ vdepth (next z) := by rfl

@[simp] lemma qdepth_stop [Fintype Z] (out : Y) :
    qdepth (Θ := Θ) (Z := Z) (.stop out) = 0 := by rfl

@[simp] lemma qdepth_verify [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) :
    qdepth (.verify y next) = max (qdepth (next true)) (qdepth (next false)) := by rfl

@[simp] lemma qdepth_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) :
    qdepth (.call K next) = 1 + Finset.univ.sup fun z ↦ qdepth (next z) := by rfl

@[simp] lemma qdepth_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) :
    qdepth (.rand μ next) = Finset.univ.sup fun z ↦ qdepth (next z) := by rfl

@[simp] lemma tdepth_stop [Fintype Z] (out : Y) :
    tdepth (Θ := Θ) (Z := Z) (.stop out) = 0 := by rfl

@[simp] lemma tdepth_verify [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z) :
    tdepth (.verify y next) = 1 + max (tdepth (next true)) (tdepth (next false)) := by rfl

@[simp] lemma tdepth_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) :
    tdepth (.call K next) = 1 + Finset.univ.sup fun z ↦ tdepth (next z) := by rfl

@[simp] lemma tdepth_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z) :
    tdepth (.rand μ next) = Finset.univ.sup fun z ↦ tdepth (next z) := by rfl

@[simp] lemma isTargetOnly_stop (out : Y) : IsTargetOnly (Θ := Θ) (Z := Z) (.stop out) := trivial

@[simp] lemma isTargetOnly_verify (y : Y) (next : Bool → Proto Θ Y Z) :
    IsTargetOnly (.verify y next) ↔ IsTargetOnly (next true) ∧ IsTargetOnly (next false) :=
  Iff.rfl

@[simp] lemma not_isTargetOnly_call (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) :
    ¬ IsTargetOnly (.call K next) := id

@[simp] lemma isTargetOnly_rand (μ : PMF Z) (next : Z → Proto Θ Y Z) :
    IsTargetOnly (.rand μ next) ↔ ∀ z, IsTargetOnly (next z) := Iff.rfl

@[simp] lemma isSourceFirst_stop (out : Y) : IsSourceFirst (Θ := Θ) (Z := Z) (.stop out) := trivial

@[simp] lemma isSourceFirst_verify (y : Y) (next : Bool → Proto Θ Y Z) :
    IsSourceFirst (.verify y next) ↔ IsTargetOnly (next true) ∧ IsTargetOnly (next false) :=
  Iff.rfl

@[simp] lemma isSourceFirst_call (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) :
    IsSourceFirst (.call K next) ↔ ∀ z, IsSourceFirst (next z) := Iff.rfl

@[simp] lemma isSourceFirst_rand (μ : PMF Z) (next : Z → Proto Θ Y Z) :
    IsSourceFirst (.rand μ next) ↔ ∀ z, IsSourceFirst (next z) := Iff.rfl

lemma pSucc_def [Fintype Θ] [Fintype Z] (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ) :
    t.pSucc f G q n = ∑ θ : Θ, (q θ).toReal * succ f G t θ n := by rfl

lemma pAcc_def [Fintype Θ] [Fintype Z] (t : Proto Θ Y Z) (q : PMF Θ) :
    t.pAcc f G q = ∑ θ : Θ, (q θ).toReal * acc f G t θ := by rfl

lemma pEcalls_def [Fintype Θ] [Fintype Z] (t : Proto Θ Y Z) (q : PMF Θ) :
    t.pEcalls f G q = ∑ θ : Θ, (q θ).toReal * ecalls f G t θ := by rfl

@[simp] lemma prune_stop (out : Y) (n : ℕ) :
    prune (Θ := Θ) (Z := Z) (.stop out) n = .stop out := by rfl

@[simp] lemma prune_verify_zero (y : Y) (next : Bool → Proto Θ Y Z) :
    prune (.verify y next) 0 = .stop y := by rfl

@[simp] lemma prune_verify_succ (y : Y) (next : Bool → Proto Θ Y Z) (n : ℕ) :
    prune (.verify y next) (n + 1) = .verify y fun b ↦ prune (next b) n := by rfl

@[simp] lemma prune_call (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (n : ℕ) :
    prune (.call K next) n = .call K fun z ↦ prune (next z) n := by rfl

@[simp] lemma prune_rand (μ : PMF Z) (next : Z → Proto Θ Y Z) (n : ℕ) :
    prune (.rand μ next) n = .rand μ fun z ↦ prune (next z) n := by rfl

end SimpEquations

end Proto

/-! ### Posterior predictive, causal auxiliary charge, and `B_aux` -/

/-- Posterior-predictive distribution `K̄(z | w) = (∑_θ w_θ K(z | θ)) / ∑_θ w_θ` on `Z` (taking an
arbitrary fixed distribution when `∑_θ w_θ = 0`). -/
def pred {Θ Z : Type*} [Fintype Θ] [Fintype Z] (w : Θ → ℝ)
    (K : DiscreteChannel Θ Z) (z : Z) : ℝ :=
  if ∑ θ : Θ, w θ = 0 then (Fintype.card Z : ℝ)⁻¹ else
    (∑ θ : Θ, w θ * (K θ z).toReal) / ∑ θ : Θ, w θ

lemma pred_def {Θ Z : Type*} [Fintype Θ] [Fintype Z] (w : Θ → ℝ)
    (K : DiscreteChannel Θ Z) (z : Z) :
    pred w K z =
      if ∑ θ : Θ, w θ = 0 then (Fintype.card Z : ℝ)⁻¹ else
        (∑ θ : Θ, w θ * (K θ z).toReal) / ∑ θ : Θ, w θ := by rfl

lemma pred_nonneg {Θ Z : Type*} [Fintype Θ] [Fintype Z] {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ Z) (z : Z) : 0 ≤ pred w K z := by
  rw [pred_def]; split_ifs
  · positivity
  · exact div_nonneg (Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun θ _ ↦ hw θ)

lemma pred_sum {Θ Z : Type*} [Fintype Θ] [Fintype Z] [Nonempty Z] (w : Θ → ℝ)
    (K : DiscreteChannel Θ Z) : ∑ z : Z, pred w K z = 1 := by
  by_cases hsum : ∑ θ : Θ, w θ = 0
  · simp [pred_def, hsum, (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card Z : ℝ) ≠ 0)]
  · simp only [pred_def, hsum, ↓reduceIte]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hK : ∑ θ : Θ, ∑ z : Z, w θ * (K θ z).toReal = ∑ θ : Θ, w θ :=
      Finset.sum_congr rfl fun θ _ ↦ by rw [← Finset.mul_sum, (K θ).sum_toReal_eq_one, mul_one]
    rw [hK, div_self hsum]

lemma pred_pos {Θ Z : Type*} [Fintype Θ] [Fintype Z] {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ Z) {θ : Θ} {z : Z}
    (hpos : 0 < w θ * (K θ z).toReal) : 0 < pred w K z := by
  have hwθ : 0 < w θ := by
    by_contra hle
    have h0 : w θ = 0 := le_antisymm (not_lt.mp hle) (hw θ)
    simp [h0] at hpos
  have hS : 0 < ∑ θ' : Θ, w θ' :=
    lt_of_lt_of_le hwθ (Finset.single_le_sum (fun θ' _ ↦ hw θ') (Finset.mem_univ θ))
  simp only [pred_def, hS.ne', ↓reduceIte]
  exact div_pos (lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun θ' ↦ w θ' * (K θ' z).toReal)
      (fun θ' _ ↦ mul_nonneg (hw θ') ENNReal.toReal_nonneg) (Finset.mem_univ θ))) hS

/-- Normalized posterior `PMF Θ` proportional to nonnegative weights `w` with positive sum. -/
def weightPMF {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ)
    (hpos : 0 < ∑ θ : Θ, w θ) : PMF Θ :=
  PMF.ofFintype (fun θ ↦ ENNReal.ofReal (w θ / ∑ θ' : Θ, w θ')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ div_nonneg (hw θ) hpos.le),
      ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])

lemma weightPMF_toReal {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ)
    (hpos : 0 < ∑ θ : Θ, w θ) (θ : Θ) :
    (weightPMF w hw hpos θ).toReal = w θ / ∑ θ' : Θ, w θ' := by
  rw [weightPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hw θ) hpos.le)]

/-- Expected auxiliary charge $\sum_\theta w_\theta D_{\mathrm{KL}}(K(\cdot \mid \theta) \|
\overline{K})$ at a node with joint weights `w`. -/
def charge {Θ Z : Type*} [Fintype Θ] [Fintype Z] (w : Θ → ℝ)
    (K : DiscreteChannel Θ Z) : ℝ :=
  ∑ θ : Θ, ∑ z : Z, w θ * (K θ z).toReal * Real.logb 2 ((K θ z).toReal / pred w K z)

lemma charge_def {Θ Z : Type*} [Fintype Θ] [Fintype Z] (w : Θ → ℝ)
    (K : DiscreteChannel Θ Z) :
    charge w K =
      ∑ θ : Θ, ∑ z : Z, w θ * (K θ z).toReal * Real.logb 2 ((K θ z).toReal / pred w K z) := by
  rfl

/-- Bridge connecting nodewise `charge` to canonical `InformationTheory.channelMutualInfo` on the
normalized posterior `weightPMF`. -/
theorem charge_eq_sum_mul_channelMutualInfo {Θ Z : Type*} [Fintype Θ] [Fintype Z]
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hpos : 0 < ∑ θ : Θ, w θ)
    (K : DiscreteChannel Θ Z) :
    charge w K = (∑ θ : Θ, w θ) * channelMutualInfo (weightPMF w hw hpos) K := by
  have hS : (∑ θ' : Θ, w θ') ≠ 0 := hpos.ne'
  rw [channelMutualInfo_eq_sum, charge_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpred : (channelOutputPMF (weightPMF w hw hpos) K z).toReal = pred w K z := by
    simp only [toReal_channelOutputPMF_apply, pred_def, hS, ↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun θ' _ ↦ ?_
    rw [weightPMF_toReal, div_mul_eq_mul_div]
  rw [hpred, weightPMF_toReal]
  field_simp [hS]

theorem charge_nonneg {Θ Z : Type*} [Fintype Θ] [Fintype Z] {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ Z) : 0 ≤ charge w K := by
  have hsum : 0 ≤ ∑ θ : Θ, w θ := Finset.sum_nonneg fun θ _ ↦ hw θ
  rcases eq_or_lt_of_le hsum with h0 | hpos
  · have hw0 : ∀ θ, w θ = 0 := fun θ ↦
      le_antisymm ((Finset.single_le_sum (fun θ' _ ↦ hw θ') (Finset.mem_univ θ)).trans h0.symm.le)
        (hw θ)
    simp [charge_def, hw0]
  · rw [charge_eq_sum_mul_channelMutualInfo hw hpos K]
    exact mul_nonneg hpos.le (channelMutualInfo_nonneg _ K)

/-- Causal auxiliary information $B_{\mathrm{aux}}$ of eq. (3), weighted at the root by `w`. -/
@[expose] def Proto.baux {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → (Θ → ℝ) → ℝ
  | .stop _, _ => 0
  | .verify y next, w =>
      ∑ b : Bool, baux f G (next b) fun θ ↦ w θ * (G (f θ y) b).toReal
  | .call K next, w =>
      charge w K + ∑ z : Z, baux f G (next z) fun θ ↦ w θ * (K θ z).toReal
  | .rand μ next, w =>
      ∑ z : Z, baux f G (next z) fun θ ↦ w θ * (μ z).toReal

@[simp] lemma Proto.baux_stop {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (out : Y) (w : Θ → ℝ) :
    Proto.baux (Z := Z) f G (.stop out) w = 0 := by rfl

@[simp] lemma Proto.baux_verify {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (y : Y)
    (next : Bool → Proto Θ Y Z) (w : Θ → ℝ) :
    Proto.baux f G (.verify y next) w =
      ∑ b : Bool, Proto.baux f G (next b) fun θ ↦ w θ * (G (f θ y) b).toReal := by rfl

@[simp] lemma Proto.baux_call {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (K : DiscreteChannel Θ Z)
    (next : Z → Proto Θ Y Z) (w : Θ → ℝ) :
    Proto.baux f G (.call K next) w =
      charge w K + ∑ z : Z, Proto.baux f G (next z) fun θ ↦ w θ * (K θ z).toReal := by rfl

@[simp] lemma Proto.baux_rand {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (μ : PMF Z)
    (next : Z → Proto Θ Y Z) (w : Θ → ℝ) :
    Proto.baux f G (.rand μ next) w =
      ∑ z : Z, Proto.baux f G (next z) fun θ ↦ w θ * (μ z).toReal := by rfl

lemma Proto.baux_nonneg {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) {w : Θ → ℝ}, (∀ θ, 0 ≤ w θ) → 0 ≤ t.baux f G w
  | .stop _, _, _ => le_rfl
  | .verify _ next, _, hw =>
      Finset.sum_nonneg fun b _ ↦
        (next b).baux_nonneg f G fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
  | .call K next, _, hw =>
      add_nonneg (charge_nonneg hw K) <|
        Finset.sum_nonneg fun z _ ↦
          (next z).baux_nonneg f G fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
  | .rand _ next, _, hw =>
      Finset.sum_nonneg fun z _ ↦
        (next z).baux_nonneg f G fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg

/-! ### Pathwise bounds and almost-sure to pathwise cap pruning -/

namespace Proto

lemma succ_nonneg {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), 0 ≤ succ f G t θ n
  | .stop out, θ, _ => by dsimp [succ]; split_ifs <;> norm_num
  | .verify _ _, _, 0 => le_rfl
  | .verify y next, θ, n + 1 =>
      Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (succ_nonneg f G (next b) θ n)
  | .call K next, θ, n =>
      Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (succ_nonneg f G (next z) θ n)
  | .rand μ next, θ, n =>
      Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (succ_nonneg f G (next z) θ n)

lemma haltLe_nonneg {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), 0 ≤ haltLe f G t θ n
  | .stop _, _, _ => zero_le_one
  | .verify _ _, _, 0 => le_rfl
  | .verify _ next, θ, n + 1 =>
      Finset.sum_nonneg fun b _ ↦
        mul_nonneg ENNReal.toReal_nonneg (haltLe_nonneg f G (next b) θ n)
  | .call _ next, θ, n =>
      Finset.sum_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (haltLe_nonneg f G (next z) θ n)
  | .rand _ next, θ, n =>
      Finset.sum_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (haltLe_nonneg f G (next z) θ n)

lemma succ_le_haltLe {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), succ f G t θ n ≤ haltLe f G t θ n
  | .stop out, θ, _ => by dsimp [succ, haltLe]; split_ifs <;> norm_num
  | .verify _ _, _, 0 => le_rfl
  | .verify y next, θ, n + 1 =>
      Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (succ_le_haltLe f G (next b) θ n) ENNReal.toReal_nonneg
  | .call K next, θ, n =>
      Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (succ_le_haltLe f G (next z) θ n) ENNReal.toReal_nonneg
  | .rand μ next, θ, n =>
      Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (succ_le_haltLe f G (next z) θ n) ENNReal.toReal_nonneg

lemma haltLe_le_one {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), haltLe f G t θ n ≤ 1
  | .stop _, _, _ => le_rfl
  | .verify _ _, _, 0 => zero_le_one
  | .verify y next, θ, n + 1 => by
      dsimp [haltLe]
      exact (G (f θ y)).sum_toReal_mul_le Finset.univ zero_le_one
        fun b _ ↦ haltLe_le_one f G (next b) θ n
  | .call K next, θ, n => by
      dsimp [haltLe]
      exact (K θ).sum_toReal_mul_le Finset.univ zero_le_one
        fun z _ ↦ haltLe_le_one f G (next z) θ n
  | .rand μ next, θ, n => by
      dsimp [haltLe]
      exact μ.sum_toReal_mul_le Finset.univ zero_le_one
        fun z _ ↦ haltLe_le_one f G (next z) θ n

lemma succ_le_one {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (θ : Θ) (n : ℕ) :
    succ f G t θ n ≤ 1 :=
  (succ_le_haltLe f G t θ n).trans (haltLe_le_one f G t θ n)

lemma succ_le_acc {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), succ f G t θ n ≤ acc f G t θ
  | .stop out, θ, _ => le_rfl
  | .verify y next, θ, 0 => by
      dsimp [succ, acc]
      refine Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      clear y
      induction next b with
      | stop out => dsimp [acc]; split_ifs <;> norm_num
      | verify _ _ ih => exact Finset.sum_nonneg fun b' _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih b')
      | call _ _ ih => exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih z)
      | rand _ _ ih => exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih z)
  | .verify y next, θ, n + 1 =>
      Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (succ_le_acc f G (next b) θ n) ENNReal.toReal_nonneg
  | .call K next, θ, n =>
      Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (succ_le_acc f G (next z) θ n) ENNReal.toReal_nonneg
  | .rand μ next, θ, n =>
      Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (succ_le_acc f G (next z) θ n) ENNReal.toReal_nonneg

lemma succ_eq_acc_of_vdepth_le {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ {t : Proto Θ Y Z} {n : ℕ}, t.vdepth ≤ n → ∀ θ : Θ, succ f G t θ n = acc f G t θ
  | .stop _, _, _, _ => rfl
  | .verify _ _, 0, hv, _ => by simp [vdepth] at hv
  | .verify y next, n + 1, hv, θ => by
      have hv' : max (next true).vdepth (next false).vdepth ≤ n := by
        dsimp [vdepth] at hv; omega
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      cases b <;>
        [rw [succ_eq_acc_of_vdepth_le f G (le_trans (le_max_right _ _) hv')];
         rw [succ_eq_acc_of_vdepth_le f G (le_trans (le_max_left _ _) hv')]]
  | .call K next, n, hv, θ =>
      Finset.sum_congr rfl fun z _ ↦ by
        have hzv : (next z).vdepth ≤ n :=
          (Finset.le_sup (f := fun z' ↦ (next z').vdepth) (Finset.mem_univ z)).trans hv
        rw [succ_eq_acc_of_vdepth_le f G hzv]
  | .rand μ next, n, hv, θ =>
      Finset.sum_congr rfl fun z _ ↦ by
        have hzv : (next z).vdepth ≤ n :=
          (Finset.le_sup (f := fun z' ↦ (next z').vdepth) (Finset.mem_univ z)).trans hv
        rw [succ_eq_acc_of_vdepth_le f G hzv]

lemma vdepth_prune_le {Θ Y Z : Type*} [Fintype Z] :
    ∀ (t : Proto Θ Y Z) (n : ℕ), (t.prune n).vdepth ≤ n
  | .stop _, _ => Nat.zero_le _
  | .verify _ _, 0 => Nat.zero_le _
  | .verify y next, n + 1 => by
      dsimp [prune, vdepth]
      have ht := vdepth_prune_le (next true) n
      have hf := vdepth_prune_le (next false) n
      omega
  | .call K next, n =>
      Finset.sup_le fun z _ ↦ vdepth_prune_le (next z) n
  | .rand μ next, n =>
      Finset.sup_le fun z _ ↦ vdepth_prune_le (next z) n

private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (_ : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1)
    {a : α} (ha : (μ a).toReal ≠ 0) : g a = 1 := by
  have hdiff : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    have h1 := μ.sum_toReal_eq_one
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hsum, sub_self]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hdiff a (Finset.mem_univ a)
  rcases mul_eq_zero.mp hterm0 with h0 | h1
  · exact absurd h0 ha
  · exact sub_eq_zero.mp h1 |>.symm

private lemma prune_succ_eq_of_haltLe {Θ Y Z : Type*} [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ),
      haltLe f G t θ n = 1 →
      succ f G (t.prune n) θ n = succ f G t θ n ∧
        acc f G t θ = succ f G t θ n ∧
        ecalls f G (t.prune n) θ = ecalls f G t θ
  | .stop out, θ, _, _ => ⟨rfl, rfl, rfl⟩
  | .verify _ _, _, 0, hh => by simp [haltLe] at hh
  | .verify y next, θ, n + 1, hh => by
      dsimp [haltLe] at hh
      have hsub : ∀ b : Bool, (G (f θ y) b).toReal ≠ 0 → haltLe f G (next b) θ n = 1 :=
        fun b hb ↦ pmf_sum_mul_eq_one_imp (fun b' ↦ haltLe_nonneg f G (next b') θ n)
          (fun b' ↦ haltLe_le_one f G (next b') θ n) hh hb
      dsimp [prune, succ, acc, ecalls]
      refine ⟨Finset.sum_congr rfl fun b _ ↦ ?_, Finset.sum_congr rfl fun b _ ↦ ?_,
        Finset.sum_congr rfl fun b _ ↦ ?_⟩ <;>
      · by_cases hb : (G (f θ y) b).toReal = 0
        · simp [hb]
        · have ih := prune_succ_eq_of_haltLe f G (next b) θ n (hsub b hb)
          first | rw [ih.1] | rw [ih.2.1] | rw [ih.2.2]
  | .call K next, θ, n, hh => by
      dsimp [haltLe] at hh
      have hsub : ∀ z : Z, (K θ z).toReal ≠ 0 → haltLe f G (next z) θ n = 1 :=
        fun z hz ↦ pmf_sum_mul_eq_one_imp (fun z' ↦ haltLe_nonneg f G (next z') θ n)
          (fun z' ↦ haltLe_le_one f G (next z') θ n) hh hz
      dsimp [prune, succ, acc, ecalls]
      refine ⟨Finset.sum_congr rfl fun z _ ↦ ?_, Finset.sum_congr rfl fun z _ ↦ ?_,
        congrArg (1 + ·) (Finset.sum_congr rfl fun z _ ↦ ?_)⟩ <;>
      · by_cases hz : (K θ z).toReal = 0
        · simp [hz]
        · have ih := prune_succ_eq_of_haltLe f G (next z) θ n (hsub z hz)
          first | rw [ih.1] | rw [ih.2.1] | rw [ih.2.2]
  | .rand μ next, θ, n, hh => by
      dsimp [haltLe] at hh
      have hsub : ∀ z : Z, (μ z).toReal ≠ 0 → haltLe f G (next z) θ n = 1 :=
        fun z hz ↦ pmf_sum_mul_eq_one_imp (fun z' ↦ haltLe_nonneg f G (next z') θ n)
          (fun z' ↦ haltLe_le_one f G (next z') θ n) hh hz
      dsimp [prune, succ, acc, ecalls]
      refine ⟨Finset.sum_congr rfl fun z _ ↦ ?_, Finset.sum_congr rfl fun z _ ↦ ?_,
        Finset.sum_congr rfl fun z _ ↦ ?_⟩ <;>
      · by_cases hz : (μ z).toReal = 0
        · simp [hz]
        · have ih := prune_succ_eq_of_haltLe f G (next z) θ n (hsub z hz)
          first | rw [ih.1] | rw [ih.2.1] | rw [ih.2.2]

private lemma baux_prune_eq {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (n : ℕ) (w : Θ → ℝ),
      (∀ θ, 0 ≤ w θ) →
      (∀ θ, 0 < w θ → haltLe f G t θ n = 1) →
      (t.prune n).baux f G w = t.baux f G w
  | .stop _, _, _, _, _ => rfl
  | .verify _ _, 0, w, hw, hhalt => by
      have hw0 : ∀ θ, w θ = 0 := fun θ ↦ by
        rcases eq_or_lt_of_le (hw θ) with h0 | hpos
        · exact h0.symm
        · have h1 := hhalt θ hpos; simp [haltLe] at h1
      have hzero : ∀ (t' : Proto Θ Y Z) (w' : Θ → ℝ),
          (∀ θ, w' θ = 0) → t'.baux f G w' = 0 := fun t' ↦ by
        induction t' with
        | stop _ => intro _ _; rfl
        | verify _ _ ih =>
            intro w' hw'
            dsimp [baux]
            refine Finset.sum_eq_zero fun b _ ↦ ih b _ fun θ ↦ by simp [hw' θ]
        | call K' _ ih =>
            intro w' hw'
            dsimp [baux]
            have hc : charge w' K' = 0 := by simp [charge, hw']
            rw [hc, zero_add]
            exact Finset.sum_eq_zero fun z _ ↦ ih z _ fun θ ↦ by simp [hw' θ]
        | rand _ _ ih =>
            intro w' hw'
            dsimp [baux]
            exact Finset.sum_eq_zero fun z _ ↦ ih z _ fun θ ↦ by simp [hw' θ]
      rw [prune, baux, hzero _ w hw0]
  | .verify y next, n + 1, w, hw, hhalt => by
      dsimp [prune, baux]
      refine Finset.sum_congr rfl fun b _ ↦
        baux_prune_eq f G (next b) n _ (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
          fun θ hpos ↦ ?_
      have hwpos : 0 < w θ :=
        lt_of_le_of_ne (hw θ) (fun h0 ↦ by simp [← h0] at hpos)
      have hbpos : (G (f θ y) b).toReal ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hh := hhalt θ hwpos
      dsimp [haltLe] at hh
      exact pmf_sum_mul_eq_one_imp (fun b' ↦ haltLe_nonneg f G (next b') θ n)
        (fun b' ↦ haltLe_le_one f G (next b') θ n) hh hbpos
  | .call K next, n, w, hw, hhalt => by
      dsimp [prune, baux]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦
        baux_prune_eq f G (next z) n _ (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
          fun θ hpos ↦ ?_
      have hwpos : 0 < w θ :=
        lt_of_le_of_ne (hw θ) (fun h0 ↦ by simp [← h0] at hpos)
      have hzpos : (K θ z).toReal ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hh := hhalt θ hwpos
      dsimp [haltLe] at hh
      exact pmf_sum_mul_eq_one_imp (fun z' ↦ haltLe_nonneg f G (next z') θ n)
        (fun z' ↦ haltLe_le_one f G (next z') θ n) hh hzpos
  | .rand μ next, n, w, hw, hhalt => by
      dsimp [prune, baux]
      refine Finset.sum_congr rfl fun z _ ↦
        baux_prune_eq f G (next z) n _ (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
          fun θ hpos ↦ ?_
      have hwpos : 0 < w θ :=
        lt_of_le_of_ne (hw θ) (fun h0 ↦ by simp [← h0] at hpos)
      have hzpos : (μ z).toReal ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hh := hhalt θ hwpos
      dsimp [haltLe] at hh
      exact pmf_sum_mul_eq_one_imp (fun z' ↦ haltLe_nonneg f G (next z') θ n)
        (fun z' ↦ haltLe_le_one f G (next z') θ n) hh hzpos

/-- **Almost-sure to pathwise cap reduction**: any protocol with $N \le n$ `q`-almost surely can
be pruned to `t' := t.prune n` with pathwise cap `vdepth t' ≤ n`, identical causal cost `B_aux`,
identical accuracy, and identical expected calls. -/
theorem as_to_sure {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (q : PMF Θ) (t : Proto Θ Y Z) (n : ℕ)
    (has : ∀ θ ∈ q.support, t.haltLe f G θ n = 1) :
    let t' := t.prune n
    t'.vdepth ≤ n ∧
      t'.pSucc f G q n = t.pAcc f G q ∧
      t'.pSucc f G q n = t.pSucc f G q n ∧
      t'.pEcalls f G q = t.pEcalls f G q ∧
      t'.baux f G (fun θ ↦ (q θ).toReal) = t.baux f G (fun θ ↦ (q θ).toReal) := by
  dsimp only
  refine ⟨vdepth_prune_le t n, ?_, ?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hq : θ ∈ q.support
    · have h := prune_succ_eq_of_haltLe f G t θ n (has θ hq)
      rw [h.1, h.2.1]
    · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hq
      simp [hq0]
  · refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hq : θ ∈ q.support
    · rw [(prune_succ_eq_of_haltLe f G t θ n (has θ hq)).1]
    · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hq
      simp [hq0]
  · refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hq : θ ∈ q.support
    · rw [(prune_succ_eq_of_haltLe f G t θ n (has θ hq)).2.2]
    · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hq
      simp [hq0]
  · refine baux_prune_eq f G t n (fun θ ↦ (q θ).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      fun θ hpos ↦ has θ ?_
    rw [PMF.mem_support_iff]
    intro h0
    simp [h0] at hpos

end Proto

end Protocols

end Papers.arxiv_2610_12211

end
