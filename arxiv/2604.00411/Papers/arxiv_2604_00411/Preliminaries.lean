module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for DPF-Based Error-Detecting Private Information Retrieval

This module formalizes the foundational cryptographic and information-theoretic definitions
from Section 2 of Ke, Zhang, Wang, and Wang (`arXiv:2604.00411v1`):

1. **Concrete bit-string encodings** `zmodEncode` and `pairEncode` providing injective
   `List Bool` encodings for residue rings `ZMod (p ^ τ)` and pairs of bit strings.
2. **Point functions** `pointFunction n α β : Fin n → G` taking value `β` at `α` and `0` elsewhere.
3. **Information-theoretic Distributed Point Functions (itDPF)** `ItDPFScheme`: key generation
   `gen`, deterministic per-server evaluation `eval`, concrete injective bit-string key encoding
   `encodeKey` (with derived worst-case length `ItDPFScheme.keyBitLen`), correctness, perfect
   `t`-privacy, negligible-distance statistical `t`-privacy, and the implication from perfect to
   statistical `t`-privacy.
4. **Information-theoretic Error-Detecting Private Information Retrieval (itED-PIR)**
   `ItEDPIRScheme`: randomized query generation `que`, deterministic answering `ans`,
   deterministic reconstruction `reconstruct` returning `Option Data` (`none` representing `⊥`),
   concrete injective bit-string encodings `encodeQuery` and `encodeAns` (with derived
   `queryBitLen`, `ansBitLen`, `queryAnswerBits`, and `commComplexity`), correctness, perfect and
   statistical `t`-privacy, the verification experiment `ItEDPIRScheme.verExperiment` and
   `(v, ε)`-verifiability.
5. **Information-theoretic Authenticated PIR (itAPIR)** `apirScheme`: the dual-DPF-key reference
   construction over `ZMod p`.

## Main declarations

- `Papers.arxiv_2604_00411.zmodEncode`, `zmodEncode_length`, `zmodEncode_injective`
- `Papers.arxiv_2604_00411.prefixEncode`, `pairEncode`, `pairEncode_injective`
- `Papers.arxiv_2604_00411.pointFunction`
- `Papers.arxiv_2604_00411.IsNegligible`
- `Papers.arxiv_2604_00411.ItDPFScheme`, `ItDPFScheme.keyBitLen`, `ItDPFScheme.IsCorrect`,
  `ItDPFScheme.IsPerfectPrivate`, `ItDPFScheme.IsStatisticallyPrivateWith`,
  `ItDPFScheme.IsStatisticallyPrivate`, `ItDPFScheme.IsPerfectPrivate.isStatisticallyPrivate`
- `Papers.arxiv_2604_00411.ItEDPIRScheme`, `ItEDPIRScheme.IsCorrect`,
  `ItEDPIRScheme.IsPerfectPrivate`, `ItEDPIRScheme.IsStatisticallyPrivateWith`,
  `ItEDPIRScheme.IsStatisticallyPrivate`, `ItEDPIRScheme.IsPerfectPrivate.isStatisticallyPrivate`,
  `ItEDPIRScheme.verExperiment`, `ItEDPIRScheme.IsVerifiable`,
  `ItEDPIRScheme.queryBitLen`, `ItEDPIRScheme.ansBitLen`,
  `ItEDPIRScheme.queryAnswerBits`, `ItEDPIRScheme.commComplexity`
- `Papers.arxiv_2604_00411.apirScheme`

## Source correspondence

- `arxiv_ver.tex` (Section 2, Definitions 1–10, Fig. 1–2).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2604_00411

/-! ### Concrete Bit-String Encodings -/

section BitStringEncoding

/-- Canonical fixed-width little-endian binary encoding of an element of `ZMod m` into a
bit string of length `Nat.clog 2 m`. -/
@[expose] def zmodEncode (m : ℕ) (u : ZMod m) : List Bool :=
  List.ofFn (fun i : Fin (Nat.clog 2 m) ↦ u.val.testBit i.1)

/-- The encoded bit-length of any element of `ZMod m` is `Nat.clog 2 m`. -/
@[simp]
theorem zmodEncode_length (m : ℕ) (u : ZMod m) :
    (zmodEncode m u).length = Nat.clog 2 m := by
  simp [zmodEncode]

/-- For any positive modulus `m` (`[NeZero m]`), `zmodEncode m` is injective. -/
theorem zmodEncode_injective (m : ℕ) [NeZero m] :
    Function.Injective (zmodEncode m) := by
  intro u v huv
  have hlen : (zmodEncode m u).length = Nat.clog 2 m := zmodEncode_length m u
  have hbit : ∀ i : ℕ, i < Nat.clog 2 m → u.val.testBit i = v.val.testBit i := by
    intro i hi
    have hget : (zmodEncode m u)[i]'(by rw [hlen]; exact hi) =
        (zmodEncode m v)[i]'(by rw [zmodEncode_length]; exact hi) := by
      simp only [huv]
    simpa [zmodEncode] using hget
  have hu_lt : u.val < 2 ^ Nat.clog 2 m :=
    lt_of_lt_of_le (ZMod.val_lt u) (Nat.le_pow_clog (by norm_num) m)
  have hv_lt : v.val < 2 ^ Nat.clog 2 m :=
    lt_of_lt_of_le (ZMod.val_lt v) (Nat.le_pow_clog (by norm_num) m)
  have hval : u.val = v.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < Nat.clog 2 m
    · exact hbit i hi
    · have hi' : Nat.clog 2 m ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ Nat.clog 2 m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi'
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu_lt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_lt hpow)]
  exact ZMod.val_injective m hval

/-- Prefix-free bit-string encoding of `s : List Bool`: doubles each data bit with a `true`
continuation marker and terminates with `false`. -/
@[expose] def prefixEncode (s : List Bool) : List Bool :=
  s.flatMap (fun b ↦ [true, b]) ++ [false]

/-- Length of `prefixEncode s` is `2 * s.length + 1`. -/
@[simp]
theorem prefixEncode_length (s : List Bool) :
    (prefixEncode s).length = 2 * s.length + 1 := by
  induction s with
  | nil => simp [prefixEncode]
  | cons b t ih =>
    simp only [prefixEncode, List.flatMap_cons, List.cons_append, List.length_cons,
      List.length_append, List.length_nil] at ih ⊢
    omega

private lemma prefixEncode_prefix_inj {s₁ s₂ r₁ r₂ : List Bool}
    (h : prefixEncode s₁ ++ r₁ = prefixEncode s₂ ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil =>
      simp only [prefixEncode, List.flatMap_nil, List.nil_append, List.cons_append,
        List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons b₂ t₂ =>
      simp only [prefixEncode, List.flatMap_nil, List.nil_append, List.flatMap_cons,
        List.cons_append, List.cons.injEq, Bool.false_eq_true, false_and] at h
  | cons b₁ t₁ ih =>
    cases s₂ with
    | nil =>
      simp only [prefixEncode, List.flatMap_cons, List.cons_append, List.flatMap_nil,
        List.nil_append, List.cons.injEq, Bool.true_eq_false, false_and] at h
    | cons b₂ t₂ =>
      simp only [prefixEncode, List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
      rcases h with ⟨rfl, hrest⟩
      rcases ih hrest with ⟨ht, hr⟩
      exact ⟨congrArg (b₁ :: ·) ht, hr⟩

/-- Injective bit-string encoding for pairs of bit strings `(s₁, s₂)`. -/
@[expose] def pairEncode (s₁ s₂ : List Bool) : List Bool :=
  prefixEncode s₁ ++ s₂

/-- Length of `pairEncode s₁ s₂` is `2 * s₁.length + 1 + s₂.length`. -/
@[simp]
theorem pairEncode_length (s₁ s₂ : List Bool) :
    (pairEncode s₁ s₂).length = 2 * s₁.length + 1 + s₂.length := by
  simp [pairEncode]

/-- `pairEncode` is injective in both arguments. -/
theorem pairEncode_injective {s₁ s₂ t₁ t₂ : List Bool}
    (h : pairEncode s₁ s₂ = pairEncode t₁ t₂) : s₁ = t₁ ∧ s₂ = t₂ :=
  prefixEncode_prefix_inj h

end BitStringEncoding

/-! ### Point Functions and Negligible Functions -/

section PointFunction

variable {G : Type*} [Zero G]

/-- The point function `f_{α, β} : Fin n → G` that evaluates to `β` at `α` and `0` elsewhere. -/
@[expose] def pointFunction (n : ℕ) (α : Fin n) (β : G) : Fin n → G :=
  fun i ↦ if i = α then β else 0

/-- Unfolding lemma for `pointFunction`. -/
theorem pointFunction_def (n : ℕ) (α : Fin n) (β : G) (i : Fin n) :
    pointFunction n α β i = if i = α then β else 0 := rfl

/-- Evaluating `pointFunction n α β` at the target index `α` yields `β`. -/
@[simp]
theorem pointFunction_self (n : ℕ) (α : Fin n) (β : G) :
    pointFunction n α β α = β := by
  simp [pointFunction]

/-- Evaluating `pointFunction n α β` at any index `i ≠ α` yields `0`. -/
@[simp]
theorem pointFunction_of_ne (n : ℕ) {α i : Fin n} (β : G) (h : i ≠ α) :
    pointFunction n α β i = 0 := by
  simp [pointFunction, h]

end PointFunction

/-- A nonnegative real-valued function `δ : ℕ → ℝ` is negligible in the security parameter `λ` if
for every polynomial degree `c : ℕ`, `δ λ * λ ^ c = O(1)` as `λ → ∞`. -/
@[expose] def IsNegligible (δ : ℕ → ℝ) : Prop :=
  (∀ lam : ℕ, 0 ≤ δ lam) ∧
    ∀ c : ℕ, (fun lam : ℕ ↦ δ lam * (lam : ℝ) ^ c) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))

/-- The identically zero function is negligible. -/
theorem isNegligible_zero : IsNegligible (fun _ : ℕ ↦ (0 : ℝ)) := by
  refine ⟨fun _ ↦ le_refl 0, fun c ↦ ?_⟩
  simp only [zero_mul]
  exact Asymptotics.isBigO_zero _ _

/-! ### Statistical Distance on Arbitrary Probability Mass Functions -/

section StatisticalDistance

/-- Statistical (total-variation) distance between two probability mass functions `P` and `Q`
over an arbitrary type `α`: `(1 / 2) * ∑' x : α, |(P x).toReal - (Q x).toReal|`. -/
@[expose] noncomputable def pmfStatDist {α : Type*} (P Q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : α, |(P x).toReal - (Q x).toReal|

/-- Definitional unfolding of `pmfStatDist`. -/
theorem pmfStatDist_def {α : Type*} (P Q : PMF α) :
    pmfStatDist P Q = (1 / 2 : ℝ) * ∑' x : α, |(P x).toReal - (Q x).toReal| := rfl

/-- On a finite type, `pmfStatDist` coincides with `Computability.statisticalDistance`. -/
theorem pmfStatDist_eq_statisticalDistance {α : Type*} [Fintype α] (P Q : PMF α) :
    pmfStatDist P Q = Computability.statisticalDistance P Q := by
  rw [pmfStatDist, Computability.statisticalDistance_def, tsum_fintype]

/-- Statistical distance is nonnegative. -/
theorem pmfStatDist_nonneg {α : Type*} (P Q : PMF α) :
    0 ≤ pmfStatDist P Q :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _)

/-- Statistical distance from a distribution to itself is zero. -/
@[simp]
theorem pmfStatDist_self {α : Type*} (P : PMF α) :
    pmfStatDist P P = 0 := by
  simp [pmfStatDist]

/-- Statistical distance is symmetric. -/
theorem pmfStatDist_comm {α : Type*} (P Q : PMF α) :
    pmfStatDist P Q = pmfStatDist Q P := by
  simp only [pmfStatDist]
  congr 1
  refine tsum_congr fun x ↦ ?_
  exact abs_sub_comm _ _

/-- Real-valued probabilities of a `PMF` are summable. -/
theorem pmf_summable_toReal {α : Type*} (P : PMF α) :
    Summable (fun x : α ↦ (P x).toReal) := by
  have hsum : ∑' x : α, P x ≠ ⊤ := by
    rw [P.tsum_coe]
    exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hsum

/-- The real-valued probabilities of a `PMF` sum to `1`. -/
theorem pmf_tsum_toReal {α : Type*} (P : PMF α) :
    ∑' x : α, (P x).toReal = 1 := by
  have hsum : ∑' x : α, P x ≠ ⊤ := by
    rw [P.tsum_coe]
    exact ENNReal.one_ne_top
  have h := ENNReal.tsum_toReal_eq (fun x ↦ P.apply_ne_top x)
  rw [P.tsum_coe, ENNReal.toReal_one] at h
  exact h.symm

/-- The absolute differences `|(P x).toReal - (Q x).toReal|` are summable for any `P Q : PMF α`. -/
theorem pmfStatDist_abs_summable {α : Type*} (P Q : PMF α) :
    Summable (fun x : α ↦ |(P x).toReal - (Q x).toReal|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    ((pmf_summable_toReal P).add (pmf_summable_toReal Q))
  calc |(P x).toReal - (Q x).toReal|
      ≤ |(P x).toReal| + |(Q x).toReal| := abs_sub _ _
    _ = (P x).toReal + (Q x).toReal := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]

/-- The distinguishing advantage of any randomized distinguisher `D : α → PMF β` at any target
output `b : β` is bounded above by `pmfStatDist P Q`, with no finiteness restriction on `α`. -/
theorem distinguishing_advantage_le_pmfStatDist {α β : Type*} (P Q : PMF α)
    (D : α → PMF β) (b : β) :
    |(P.bind D b).toReal - (Q.bind D b).toReal| ≤ pmfStatDist P Q := by
  have hbind : ∀ R : PMF α,
      (R.bind D b).toReal = ∑' x : α, (R x).toReal * (D x b).toReal := by
    intro R
    rw [PMF.bind_apply]
    have hne : ∀ x : α, R x * D x b ≠ ⊤ := fun x ↦
      ENNReal.mul_ne_top (R.apply_ne_top x) ((D x).apply_ne_top b)
    rw [ENNReal.tsum_toReal_eq hne]
    refine tsum_congr fun x ↦ ENNReal.toReal_mul
  have hsum_prod : ∀ R : PMF α, Summable (fun x : α ↦ (R x).toReal * (D x b).toReal) := by
    intro R
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x ↦ ?_) (pmf_summable_toReal R)
    have hD1 : (D x b).toReal ≤ 1 := by
      have hle : D x b ≤ 1 := (D x).coe_le_one b
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hD1
  have hsum_diff : Summable (fun x : α ↦ (P x).toReal - (Q x).toReal) :=
    (pmf_summable_toReal P).sub (pmf_summable_toReal Q)
  have hzero : ∑' x : α, ((P x).toReal - (Q x).toReal) * (1 / 2 : ℝ) = 0 := by
    rw [tsum_mul_right, (pmf_summable_toReal P).tsum_sub (pmf_summable_toReal Q),
      pmf_tsum_toReal P, pmf_tsum_toReal Q, sub_self, zero_mul]
  have heq : (P.bind D b).toReal - (Q.bind D b).toReal =
      ∑' x : α, ((P x).toReal - (Q x).toReal) * ((D x b).toReal - 1 / 2) := by
    rw [hbind P, hbind Q, ← (hsum_prod P).tsum_sub (hsum_prod Q)]
    have hprod_sub : Summable (fun x : α ↦ (P x).toReal * (D x b).toReal -
        (Q x).toReal * (D x b).toReal) :=
      (hsum_prod P).sub (hsum_prod Q)
    have hhalf_sum : Summable (fun x : α ↦ ((P x).toReal - (Q x).toReal) * (1 / 2 : ℝ)) :=
      hsum_diff.mul_right (1 / 2 : ℝ)
    have hsub_zero : (∑' x : α, ((P x).toReal * (D x b).toReal -
          (Q x).toReal * (D x b).toReal)) =
        (∑' x : α, ((P x).toReal * (D x b).toReal - (Q x).toReal * (D x b).toReal)) -
          ∑' x : α, ((P x).toReal - (Q x).toReal) * (1 / 2 : ℝ) := by
      rw [hzero, sub_zero]
    rw [hsub_zero, ← hprod_sub.tsum_sub hhalf_sum]
    refine tsum_congr fun x ↦ by ring
  have hterm_le : ∀ x : α,
      |((P x).toReal - (Q x).toReal) * ((D x b).toReal - 1 / 2)| ≤
        (1 / 2 : ℝ) * |(P x).toReal - (Q x).toReal| := by
    intro x
    have hD0 : 0 ≤ (D x b).toReal := ENNReal.toReal_nonneg
    have hD1 : (D x b).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top ((D x).coe_le_one b)).trans_eq ENNReal.toReal_one
    have habs : |(D x b).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hsum_rhs : Summable (fun x : α ↦ (1 / 2 : ℝ) * |(P x).toReal - (Q x).toReal|) :=
    (pmfStatDist_abs_summable P Q).mul_left (1 / 2 : ℝ)
  have hsum_lhs : Summable (fun x : α ↦
      ‖((P x).toReal - (Q x).toReal) * ((D x b).toReal - 1 / 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ hterm_le x) hsum_rhs
  rw [heq]
  calc |∑' x : α, ((P x).toReal - (Q x).toReal) * ((D x b).toReal - 1 / 2)|
      = ‖∑' x : α, ((P x).toReal - (Q x).toReal) * ((D x b).toReal - 1 / 2)‖ := rfl
    _ ≤ ∑' x : α, ‖((P x).toReal - (Q x).toReal) * ((D x b).toReal - 1 / 2)‖ :=
        norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' x : α, (1 / 2 : ℝ) * |(P x).toReal - (Q x).toReal| :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = pmfStatDist P Q := by rw [pmfStatDist, tsum_mul_left]

/-- Convexity of `pmfStatDist` under mixing by a finite distribution `μ : PMF ι`. -/
theorem pmfStatDist_bind_fintype_le {α ι : Type*} [Fintype ι] (μ : PMF ι)
    (f₀ f₁ : ι → PMF α) :
    pmfStatDist (μ.bind f₀) (μ.bind f₁) ≤
      ∑ i : ι, (μ i).toReal * pmfStatDist (f₀ i) (f₁ i) := by
  have hbind : ∀ (f : ι → PMF α) (x : α),
      ((μ.bind f) x).toReal = ∑ i : ι, (μ i).toReal * (f i x).toReal := by
    intro f x
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    · intro i _
      exact ENNReal.mul_ne_top (μ.apply_ne_top i) ((f i).apply_ne_top x)
  have hpoint : ∀ x : α,
      |((μ.bind f₀) x).toReal - ((μ.bind f₁) x).toReal| ≤
        ∑ i : ι, (μ i).toReal * |(f₀ i x).toReal - (f₁ i x).toReal| := by
    intro x
    rw [hbind f₀ x, hbind f₁ x, ← Finset.sum_sub_distrib]
    calc |∑ i : ι, ((μ i).toReal * (f₀ i x).toReal - (μ i).toReal * (f₁ i x).toReal)|
        ≤ ∑ i : ι, |(μ i).toReal * (f₀ i x).toReal - (μ i).toReal * (f₁ i x).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, (μ i).toReal * |(f₀ i x).toReal - (f₁ i x).toReal| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hsumm : ∀ i : ι,
      Summable (fun x : α ↦ (μ i).toReal * |(f₀ i x).toReal - (f₁ i x).toReal|) :=
    fun i ↦ (pmfStatDist_abs_summable (f₀ i) (f₁ i)).mul_left (μ i).toReal
  have hsum_fin : Summable (fun x : α ↦
      ∑ i : ι, (μ i).toReal * |(f₀ i x).toReal - (f₁ i x).toReal|) :=
    summable_sum fun i _ ↦ hsumm i
  have htsum_le :
      (∑' x : α, |((μ.bind f₀) x).toReal - ((μ.bind f₁) x).toReal|) ≤
        ∑' x : α, ∑ i : ι, (μ i).toReal * |(f₀ i x).toReal - (f₁ i x).toReal| :=
    (pmfStatDist_abs_summable _ _).tsum_le_tsum hpoint hsum_fin
  have hswap :
      (∑' x : α, ∑ i : ι, (μ i).toReal * |(f₀ i x).toReal - (f₁ i x).toReal|) =
        ∑ i : ι, (μ i).toReal * ∑' x : α, |(f₀ i x).toReal - (f₁ i x).toReal| := by
    rw [Summable.tsum_finsetSum fun i _ ↦ hsumm i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tsum_mul_left]
  calc pmfStatDist (μ.bind f₀) (μ.bind f₁)
      = (1 / 2 : ℝ) * ∑' x : α, |((μ.bind f₀) x).toReal - ((μ.bind f₁) x).toReal| := rfl
    _ ≤ (1 / 2 : ℝ) * ∑ i : ι, (μ i).toReal * ∑' x : α, |(f₀ i x).toReal - (f₁ i x).toReal| := by
        gcongr
        exact htsum_le.trans_eq hswap
    _ = ∑ i : ι, (μ i).toReal * pmfStatDist (f₀ i) (f₁ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pmfStatDist_def]
        ring

end StatisticalDistance

/-! ### Information-Theoretic Distributed Point Function (itDPF) -/

/-- An `ℓ`-server information-theoretic Distributed Point Function (itDPF) scheme over domain
`Fin n` with output additive group `G` and key space `Key`, equipped with a concrete injective
bit-string encoding `encodeKey` of keys. -/
structure ItDPFScheme (ℓ n : ℕ) (G Key : Type*) where
  /-- Randomized key generation algorithm `Gen(1^λ, f)` producing one key per server. -/
  gen : ℕ → (Fin n → G) → PMF (Fin ℓ → Key)
  /-- Deterministic evaluation algorithm `Eval_j(k_j, i)` for server `j`. -/
  eval : Fin ℓ → Key → Fin n → G
  /-- Concrete injective bit-string encoding of server keys. -/
  encodeKey : Key → List Bool
  /-- Injectivity of `encodeKey`. -/
  encodeKey_injective : Function.Injective encodeKey
  /-- Boundedness of encoded key bit-lengths across `gen` supports at each security parameter
  `λ`. -/
  keyBitLen_bdd : ∀ lam : ℕ,
    BddAbove { m : ℕ | ∃ (f : Fin n → G) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (gen lam f).support ∧ m = (encodeKey (k j)).length }

namespace ItDPFScheme

variable {ℓ n : ℕ} {G Key : Type*}

/-- Worst-case key bit-length `L_DPF(λ)` across all point functions `f_{α, β}`, keys in the
support of `gen(1^λ, f_{α, β})`, and servers `j ∈ Fin ℓ`, derived from `encodeKey`. -/
@[expose] noncomputable def keyBitLen [Zero G] (dpf : ItDPFScheme ℓ n G Key) (lam : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (α : Fin n) (β : G) (k : Fin ℓ → Key) (j : Fin ℓ),
    k ∈ (dpf.gen lam (pointFunction n α β)).support ∧ m = (dpf.encodeKey (k j)).length }

/-- The set of key bit-lengths over point functions at `lam` is bounded above. -/
theorem keyBitLen_point_bdd [Zero G] (dpf : ItDPFScheme ℓ n G Key) (lam : ℕ) :
    BddAbove { m : ℕ | ∃ (α : Fin n) (β : G) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (dpf.gen lam (pointFunction n α β)).support ∧ m = (dpf.encodeKey (k j)).length } := by
  rcases dpf.keyBitLen_bdd lam with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro m ⟨α, β, k, j, hk, rfl⟩
  exact hB ⟨pointFunction n α β, k, j, hk, rfl⟩

/-- Every key produced in the support of `dpf.gen lam (pointFunction n α β)` has encoded bit-length
at most `dpf.keyBitLen lam`. -/
theorem encodeKey_length_le_keyBitLen [Zero G] (dpf : ItDPFScheme ℓ n G Key) (lam : ℕ)
    (α : Fin n) (β : G) (k : Fin ℓ → Key) (j : Fin ℓ)
    (hk : k ∈ (dpf.gen lam (pointFunction n α β)).support) :
    (dpf.encodeKey (k j)).length ≤ dpf.keyBitLen lam :=
  le_csSup (dpf.keyBitLen_point_bdd lam) ⟨α, β, k, j, hk, rfl⟩

/-- If every key generated at `lam` has bit-length at most `L`, then `dpf.keyBitLen lam ≤ L`. -/
theorem keyBitLen_le [Zero G] (dpf : ItDPFScheme ℓ n G Key) (lam L : ℕ)
    (hL : ∀ (α : Fin n) (β : G) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (dpf.gen lam (pointFunction n α β)).support → (dpf.encodeKey (k j)).length ≤ L) :
    dpf.keyBitLen lam ≤ L := by
  apply csSup_le'
  rintro m ⟨α, β, k, j, hk, rfl⟩
  exact hL α β k j hk

/-- When `0 < n`, `0 < ℓ`, and every key generated at `lam` has constant encoded bit-length `L`,
`dpf.keyBitLen lam = L`. -/
theorem keyBitLen_eq_of_const [Zero G] (dpf : ItDPFScheme ℓ n G Key) (hn : 0 < n) (hℓ : 0 < ℓ)
    (lam L : ℕ)
    (hL : ∀ (α : Fin n) (β : G) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (dpf.gen lam (pointFunction n α β)).support → (dpf.encodeKey (k j)).length = L) :
    dpf.keyBitLen lam = L := by
  let α₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  rcases (dpf.gen lam (pointFunction n α₀ 0)).support_nonempty with ⟨k₀, hk₀⟩
  have hmem : L ∈ { m : ℕ | ∃ (α : Fin n) (β : G) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (dpf.gen lam (pointFunction n α β)).support ∧ m = (dpf.encodeKey (k j)).length } :=
    ⟨α₀, 0, k₀, j₀, hk₀, (hL α₀ 0 k₀ j₀ hk₀).symm⟩
  exact le_antisymm (dpf.keyBitLen_le lam L fun α β k j hk ↦ le_of_eq (hL α β k j hk))
    (le_csSup (dpf.keyBitLen_point_bdd lam) hmem)

/-- Marginal key distribution visible to a coalition `T : Finset (Fin ℓ)` of servers. -/
@[expose] noncomputable def genMarginal (dpf : ItDPFScheme ℓ n G Key) (T : Finset (Fin ℓ))
    (lam : ℕ) (f : Fin n → G) : PMF (T → Key) :=
  (dpf.gen lam f).map (fun k (j : T) ↦ k j.1)

/-- Definitional unfolding of `ItDPFScheme.genMarginal`. -/
@[simp]
theorem genMarginal_def (dpf : ItDPFScheme ℓ n G Key) (T : Finset (Fin ℓ)) (lam : ℕ)
    (f : Fin n → G) :
    dpf.genMarginal T lam f = (dpf.gen lam f).map (fun k (j : T) ↦ k j.1) := rfl

/-- An itDPF scheme `dpf` is correct if for every security parameter `λ`, target index `α`, and
payload `β`, every key tuple in the support of `gen(1^λ, f_{α, β})` sums to `f_{α, β}(i)` at
every index `i` (equivalently, holds with probability `1`). -/
@[expose] def IsCorrect [AddCommMonoid G] (dpf : ItDPFScheme ℓ n G Key) : Prop :=
  ∀ (lam : ℕ) (α : Fin n) (β : G) (k : Fin ℓ → Key),
    k ∈ (dpf.gen lam (pointFunction n α β)).support →
      ∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i

/-- Equivalent probability-`1` formulation of itDPF correctness (Definition 2). -/
theorem isCorrect_iff_prob_one [AddCommMonoid G] [DecidableEq G] (dpf : ItDPFScheme ℓ n G Key) :
    dpf.IsCorrect ↔
      ∀ (lam : ℕ) (α : Fin n) (β : G),
        ((dpf.gen lam (pointFunction n α β)).bind fun k ↦
          PMF.pure (decide (∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i)))
          true = 1 := by
  constructor
  · intro hcorr lam α β
    rw [PMF.bind_apply]
    have heq : (fun k ↦ dpf.gen lam (pointFunction n α β) k *
        PMF.pure (decide (∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i))
          true) = fun k ↦ dpf.gen lam (pointFunction n α β) k := by
      ext k
      by_cases hk : k ∈ (dpf.gen lam (pointFunction n α β)).support
      · simp [decide_eq_true (hcorr lam α β k hk)]
      · rw [PMF.mem_support_iff, not_not] at hk
        simp [hk]
    rw [heq]
    exact (dpf.gen lam (pointFunction n α β)).tsum_coe
  · classical
    intro hprob lam α β k hk i
    have h1 := hprob lam α β
    rw [PMF.bind_apply] at h1
    by_contra hne
    have hnot : ¬ ∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i :=
      fun hall ↦ hne (hall i)
    have hle : ∑' k', (dpf.gen lam (pointFunction n α β) k') *
        PMF.pure (decide (∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k' j) i = pointFunction n α β i))
          true ≤ ∑' k', if k' = k then 0 else dpf.gen lam (pointFunction n α β) k' := by
      refine tsum_le_tsum fun k' ↦ ?_
      by_cases hkk' : k' = k
      · subst hkk'
        simp [decide_eq_false hnot]
      · simp only [hkk', ↓reduceIte]
        by_cases hdec : ∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k' j) i = pointFunction n α β i
        · simp [decide_eq_true hdec]
        · simp [decide_eq_false hdec]
    rw [h1] at hle
    have hsum_lt : (∑' k', if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') +
        dpf.gen lam (pointFunction n α β) k = 1 := by
      have heq : (fun k' ↦ (if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') +
          if k' = k then dpf.gen lam (pointFunction n α β) k else 0) =
          fun k' ↦ dpf.gen lam (pointFunction n α β) k' := by
        ext k'
        split_ifs with h <;> simp [h]
      rw [← tsum_ite_eq k (fun _ ↦ dpf.gen lam (pointFunction n α β) k), ← tsum_add, heq]
      exact (dpf.gen lam (pointFunction n α β)).tsum_coe
    have hpos : 0 < dpf.gen lam (pointFunction n α β) k :=
      pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hk)
    have hlt1 :
        (∑' k', if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') < 1 := by
      by_contra hge
      push Not at hge
      have htop : (1 : ℝ≥0∞) < 1 := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) + 0 := (add_zero 1).symm
          _ < (∑' k', if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') +
              dpf.gen lam (pointFunction n α β) k :=
            ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hpos
          _ = 1 := hsum_lt
      exact lt_irrefl 1 htop
    exact not_le_of_gt hlt1 hle

/-- An itDPF scheme `dpf` is perfectly `t`-private if for every coalition `T` of at most `t`
servers, the marginal key distribution `genMarginal T lam (pointFunction n α β)` is independent
of `(α, β)`. -/
@[expose] def IsPerfectPrivate [Zero G] (dpf : ItDPFScheme ℓ n G Key) (t : ℕ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (β₀ β₁ : G) (T : Finset (Fin ℓ)),
    T.card ≤ t →
      dpf.genMarginal T lam (pointFunction n α₀ β₀) =
        dpf.genMarginal T lam (pointFunction n α₁ β₁)

/-- Quantitative statistical `t`-privacy with explicit statistical distance bound `δ(λ)`. -/
@[expose] def IsStatisticallyPrivateWith [Zero G] (dpf : ItDPFScheme ℓ n G Key)
    (t : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (β₀ β₁ : G) (T : Finset (Fin ℓ)),
    T.card ≤ t →
      pmfStatDist
        (dpf.genMarginal T lam (pointFunction n α₀ β₀))
        (dpf.genMarginal T lam (pointFunction n α₁ β₁)) ≤ δ lam

/-- An itDPF scheme `dpf` is statistically `t`-private if there exists a negligible function `δ`
bounding the statistical distance between `T`-coalition key marginals for all `|T| ≤ t`. -/
@[expose] def IsStatisticallyPrivate [Zero G] (dpf : ItDPFScheme ℓ n G Key)
    (t : ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, IsNegligible δ ∧ dpf.IsStatisticallyPrivateWith t δ

/-- Perfect `t`-privacy implies quantitative statistical `t`-privacy with bound `0`. -/
theorem IsPerfectPrivate.isStatisticallyPrivateWith [Zero G]
    {dpf : ItDPFScheme ℓ n G Key} {t : ℕ} (h : dpf.IsPerfectPrivate t) :
    dpf.IsStatisticallyPrivateWith t (fun _ ↦ 0) := by
  intro lam α₀ α₁ β₀ β₁ T hT
  rw [h lam α₀ α₁ β₀ β₁ T hT, pmfStatDist_self]

/-- Perfect `t`-privacy is strictly stronger than statistical `t`-privacy (Remark 1). -/
theorem IsPerfectPrivate.isStatisticallyPrivate [Zero G]
    {dpf : ItDPFScheme ℓ n G Key} {t : ℕ} (h : dpf.IsPerfectPrivate t) :
    dpf.IsStatisticallyPrivate t :=
  ⟨fun _ ↦ 0, isNegligible_zero, h.isStatisticallyPrivateWith⟩

end ItDPFScheme

/-! ### Information-Theoretic Error-Detecting PIR (itED-PIR) -/

/-- An `ℓ`-server information-theoretic error-detecting Private Information Retrieval (itED-PIR)
scheme for `n`-entry databases over `Data`, with reconstruction outputting `Option Data`
(`some d` for a recovered block `d` and `none` for the error symbol `⊥`), equipped with concrete
injective bit-string encodings `encodeQuery` and `encodeAns` for server queries and answers. -/
structure ItEDPIRScheme (ℓ n : ℕ) (Data Query Ans Aux : Type*) where
  /-- Randomized client query generation `Que(1^λ, n, α)` returning server queries and `aux`. -/
  que : ℕ → Fin n → PMF ((Fin ℓ → Query) × Aux)
  /-- Deterministic server answering algorithm `Ans(x, q_j, j)`. -/
  ans : (Fin n → Data) → Query → Fin ℓ → Ans
  /-- Deterministic client reconstruction `Rec({a_j}, aux)` returning `some x_α` or `none` (`⊥`). -/
  reconstruct : (Fin ℓ → Ans) → Aux → Option Data
  /-- Concrete injective bit-string encoding of server queries. -/
  encodeQuery : Query → List Bool
  /-- Injectivity of `encodeQuery`. -/
  encodeQuery_injective : Function.Injective encodeQuery
  /-- Concrete injective bit-string encoding of server answers. -/
  encodeAns : Ans → List Bool
  /-- Injectivity of `encodeAns`. -/
  encodeAns_injective : Function.Injective encodeAns
  /-- Boundedness of encoded query bit-lengths across `que` supports at each `λ`. -/
  queryBitLen_bdd : ∀ lam : ℕ,
    BddAbove { m : ℕ | ∃ (α : Fin n) (p : (Fin ℓ → Query) × Aux) (j : Fin ℓ),
      p ∈ (que lam α).support ∧ m = (encodeQuery (p.1 j)).length }
  /-- Boundedness of encoded answer bit-lengths across `que` supports at each `λ`. -/
  ansBitLen_bdd : ∀ lam : ℕ,
    BddAbove { m : ℕ | ∃ (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux) (j : Fin ℓ),
      p ∈ (que lam α).support ∧ m = (encodeAns (ans x (p.1 j) j)).length }

namespace ItEDPIRScheme

variable {ℓ n : ℕ} {Data Query Ans Aux : Type*}

/-- Marginal query distribution visible to a coalition `T : Finset (Fin ℓ)` of servers. -/
@[expose] noncomputable def queMarginal (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (T : Finset (Fin ℓ)) (lam : ℕ) (α : Fin n) : PMF (T → Query) :=
  (pir.que lam α).map (fun p (j : T) ↦ p.1 j.1)

/-- Definitional unfolding of `ItEDPIRScheme.queMarginal`. -/
@[simp]
theorem queMarginal_def (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (T : Finset (Fin ℓ))
    (lam : ℕ) (α : Fin n) :
    pir.queMarginal T lam α = (pir.que lam α).map (fun p (j : T) ↦ p.1 j.1) := rfl

/-- An itED-PIR scheme `pir` is correct if honest responses from all `ℓ` servers cause
`reconstruct` to output `some (x α)` on every `(q, aux)` in the support of `que`. -/
@[expose] def IsCorrect (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) : Prop :=
  ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux),
    p ∈ (pir.que lam α).support →
      pir.reconstruct (fun j ↦ pir.ans x (p.1 j) j) p.2 = some (x α)

/-- Equivalent probability-`1` formulation of itED-PIR correctness (Definition 6). -/
theorem isCorrect_iff_prob_one [DecidableEq Data] (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) :
    pir.IsCorrect ↔
      ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n),
        ((pir.que lam α).bind fun p ↦
          PMF.pure (decide (pir.reconstruct (fun j ↦ pir.ans x (p.1 j) j) p.2 = some (x α))))
          true = 1 := by
  constructor
  · intro hcorr lam x α
    rw [PMF.bind_apply]
    have heq : (fun p ↦ pir.que lam α p *
        PMF.pure (decide (pir.reconstruct (fun j ↦ pir.ans x (p.1 j) j) p.2 = some (x α)))
          true) = fun p ↦ pir.que lam α p := by
      ext p
      by_cases hp : p ∈ (pir.que lam α).support
      · simp [decide_eq_true (hcorr lam x α p hp)]
      · rw [PMF.mem_support_iff, not_not] at hp
        simp [hp]
    rw [heq]
    exact (pir.que lam α).tsum_coe
  · classical
    intro hprob lam x α p hp
    have h1 := hprob lam x α
    rw [PMF.bind_apply] at h1
    by_contra hne
    have hle : ∑' p', (pir.que lam α p') *
        PMF.pure (decide (pir.reconstruct (fun j ↦ pir.ans x (p'.1 j) j) p'.2 = some (x α)))
          true ≤ ∑' p', if p' = p then 0 else pir.que lam α p' := by
      refine tsum_le_tsum fun p' ↦ ?_
      by_cases hpp' : p' = p
      · subst hpp'
        simp [decide_eq_false hne]
      · simp only [hpp', ↓reduceIte]
        by_cases hdec : pir.reconstruct (fun j ↦ pir.ans x (p'.1 j) j) p'.2 = some (x α)
        · simp [decide_eq_true hdec]
        · simp [decide_eq_false hdec]
    rw [h1] at hle
    have hsum_lt : (∑' p', if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') +
        pir.que lam α p = 1 := by
      have heq : (fun p' ↦ (if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') +
          if p' = p then pir.que lam α p else 0) = fun p' ↦ pir.que lam α p' := by
        ext p'
        split_ifs with h <;> simp [h]
      rw [← tsum_ite_eq p (fun _ ↦ pir.que lam α p), ← tsum_add, heq]
      exact (pir.que lam α).tsum_coe
    have hpos : 0 < pir.que lam α p :=
      pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hp)
    have hlt1 : (∑' p', if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') < 1 := by
      by_contra hge
      push Not at hge
      have htop : (1 : ℝ≥0∞) < 1 := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) + 0 := (add_zero 1).symm
          _ < (∑' p', if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') + pir.que lam α p :=
            ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hpos
          _ = 1 := hsum_lt
      exact lt_irrefl 1 htop
    exact not_le_of_gt hlt1 hle

/-- An itED-PIR scheme `pir` is perfectly `t`-private if for every coalition `T` with `|T| ≤ t`,
the query marginal `queMarginal T lam α` is independent of the target index `α`. -/
@[expose] def IsPerfectPrivate (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (t : ℕ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (T : Finset (Fin ℓ)),
    T.card ≤ t → pir.queMarginal T lam α₀ = pir.queMarginal T lam α₁

/-- Quantitative statistical `t`-privacy with explicit statistical distance bound `δ(λ)`. -/
@[expose] def IsStatisticallyPrivateWith
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (t : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (T : Finset (Fin ℓ)),
    T.card ≤ t →
      pmfStatDist (pir.queMarginal T lam α₀) (pir.queMarginal T lam α₁) ≤ δ lam

/-- An itED-PIR scheme `pir` is statistically `t`-private if there exists a negligible function `δ`
bounding the statistical distance between `T`-coalition query marginals for all `|T| ≤ t`. -/
@[expose] def IsStatisticallyPrivate
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (t : ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, IsNegligible δ ∧ pir.IsStatisticallyPrivateWith t δ

/-- Perfect `t`-privacy implies quantitative statistical `t`-privacy with bound `0`. -/
theorem IsPerfectPrivate.isStatisticallyPrivateWith
    {pir : ItEDPIRScheme ℓ n Data Query Ans Aux} {t : ℕ} (h : pir.IsPerfectPrivate t) :
    pir.IsStatisticallyPrivateWith t (fun _ ↦ 0) := by
  intro lam α₀ α₁ T hT
  rw [h lam α₀ α₁ T hT, pmfStatDist_self]

/-- Perfect `t`-privacy is strictly stronger than statistical `t`-privacy (Remark 2). -/
theorem IsPerfectPrivate.isStatisticallyPrivate
    {pir : ItEDPIRScheme ℓ n Data Query Ans Aux} {t : ℕ} (h : pir.IsPerfectPrivate t) :
    pir.IsStatisticallyPrivate t :=
  ⟨fun _ ↦ 0, isNegligible_zero, h.isStatisticallyPrivateWith⟩

/-- The verification security experiment `EXP^{Ver}_{A, Γ}(n, x, α, V)` (Fig. 1).
Given a randomized adversary `adv : (V → Query) → PMF (V → Ans)` controlling coalition `V`,
the experiment returns `true` (`1`) iff the reconstructed output lies outside
`{some (x α), none}`. -/
@[expose] noncomputable def verExperiment [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ) (x : Fin n → Data) (α : Fin n)
    (V : Finset (Fin ℓ)) (adv : (V → Query) → PMF (V → Ans)) : PMF Bool :=
  (pir.que lam α).bind fun p ↦
    (adv (fun j : V ↦ p.1 j.1)).bind fun aHat ↦
      let a' : Fin ℓ → Ans := fun j ↦
        if hj : j ∈ V then aHat ⟨j, hj⟩ else pir.ans x (p.1 j) j
      let res := pir.reconstruct a' p.2
      PMF.pure (decide (res ≠ some (x α) ∧ res ≠ none))

/-- Definitional unfolding of `ItEDPIRScheme.verExperiment`. -/
@[simp]
theorem verExperiment_def [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ) (x : Fin n → Data) (α : Fin n)
    (V : Finset (Fin ℓ)) (adv : (V → Query) → PMF (V → Ans)) :
    pir.verExperiment lam x α V adv =
      (pir.que lam α).bind fun p ↦
        (adv (fun j : V ↦ p.1 j.1)).bind fun aHat ↦
          let a' : Fin ℓ → Ans := fun j ↦
            if hj : j ∈ V then aHat ⟨j, hj⟩ else pir.ans x (p.1 j) j
          let res := pir.reconstruct a' p.2
          PMF.pure (decide (res ≠ some (x α) ∧ res ≠ none)) := rfl

/-- An itED-PIR scheme `pir` is `(v, ε)`-verifiable if for every coalition `V` with `|V| ≤ v`,
every database `x`, every target index `α`, and every adversary `adv`, the probability that
`verExperiment` outputs `true` is at most `ε`. -/
@[expose] def IsVerifiable [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (v : ℕ) (eps : ℝ) : Prop :=
  ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Query) → PMF (V → Ans)),
      V.card ≤ v → ((pir.verExperiment lam x α V adv) true).toReal ≤ eps

/-- Quantitative verifiability with a security-parameter-dependent error bound `eps : ℕ → ℝ`. -/
@[expose] def IsStatisticallyVerifiable [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (v : ℕ) (eps : ℕ → ℝ) : Prop :=
  ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Query) → PMF (V → Ans)),
      V.card ≤ v → ((pir.verExperiment lam x α V adv) true).toReal ≤ eps lam

/-- Worst-case encoded bit-length `|q_j|` of the query sent to server `j` on `que(1^λ, n, α)`,
derived from `encodeQuery`. -/
@[expose] noncomputable def queryBitLen (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam : ℕ) (α : Fin n) (j : Fin ℓ) : ℕ :=
  sSup { m : ℕ | ∃ p ∈ (pir.que lam α).support, m = (pir.encodeQuery (p.1 j)).length }

/-- Worst-case encoded bit-length `|a_j|` of the answer returned by server `j` on database `x` and
queries from `que(1^λ, n, α)`, derived from `encodeAns`. -/
@[expose] noncomputable def ansBitLen (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam : ℕ) (x : Fin n → Data) (α : Fin n) (j : Fin ℓ) : ℕ :=
  sSup { m : ℕ | ∃ p ∈ (pir.que lam α).support,
    m = (pir.encodeAns (pir.ans x (p.1 j) j)).length }

/-- Worst-case total query and answer bits exchanged for a fixed database `x` and index `α`. -/
@[expose] noncomputable def queryAnswerBits (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam : ℕ) (x : Fin n → Data) (α : Fin n) : ℕ :=
  sSup { m : ℕ | ∃ p ∈ (pir.que lam α).support,
    m = ∑ j : Fin ℓ,
      ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length) }

/-- Definitional unfolding of `ItEDPIRScheme.queryAnswerBits`. -/
theorem queryAnswerBits_def (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ)
    (x : Fin n → Data) (α : Fin n) :
    pir.queryAnswerBits lam x α =
      sSup { m : ℕ | ∃ p ∈ (pir.que lam α).support,
        m = ∑ j : Fin ℓ,
          ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length) } :=
  rfl

/-- Worst-case communication complexity `CC_Γ(n)` over all databases `x`, indices `α`, and query
samples in the support of `que(1^λ, n, α)` (Definition 10). -/
@[expose] noncomputable def commComplexity (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux),
    p ∈ (pir.que lam α).support ∧
      m = ∑ j : Fin ℓ,
        ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length) }

/-- The set of query bit-lengths for `(lam, α, j)` is bounded above. -/
theorem queryBitLen_local_bdd (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam : ℕ) (α : Fin n) (j : Fin ℓ) :
    BddAbove { m : ℕ | ∃ p ∈ (pir.que lam α).support,
      m = (pir.encodeQuery (p.1 j)).length } := by
  rcases pir.queryBitLen_bdd lam with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro m ⟨p, hp, rfl⟩
  exact hB ⟨α, p, j, hp, rfl⟩

/-- The set of answer bit-lengths for `(lam, x, α, j)` is bounded above. -/
theorem ansBitLen_local_bdd (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam : ℕ) (x : Fin n → Data) (α : Fin n) (j : Fin ℓ) :
    BddAbove { m : ℕ | ∃ p ∈ (pir.que lam α).support,
      m = (pir.encodeAns (pir.ans x (p.1 j) j)).length } := by
  rcases pir.ansBitLen_bdd lam with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro m ⟨p, hp, rfl⟩
  exact hB ⟨x, α, p, j, hp, rfl⟩

/-- The set of total communication bit-lengths for `(lam)` is bounded above. -/
theorem commComplexity_bdd (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ) :
    BddAbove { m : ℕ | ∃ (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux),
      p ∈ (pir.que lam α).support ∧
        m = ∑ j : Fin ℓ,
          ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length) } := by
  rcases pir.queryBitLen_bdd lam with ⟨Bq, hBq⟩
  rcases pir.ansBitLen_bdd lam with ⟨Ba, hBa⟩
  refine ⟨ℓ * (Bq + Ba), ?_⟩
  rintro m ⟨x, α, p, hp, rfl⟩
  calc ∑ j : Fin ℓ,
        ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length)
      ≤ ∑ _j : Fin ℓ, (Bq + Ba) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Nat.add_le_add (hBq ⟨α, p, j, hp, rfl⟩) (hBa ⟨x, α, p, j, hp, rfl⟩)
    _ = ℓ * (Bq + Ba) := by simp [Finset.sum_const, smul_eq_mul]

/-- Upper bound on `commComplexity lam` from uniform upper bounds on per-server query and answer
bit-lengths. -/
theorem commComplexity_le_of_bounds (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (lam Q A : ℕ)
    (hQ : ∀ (α : Fin n) (p : (Fin ℓ → Query) × Aux) (j : Fin ℓ),
      p ∈ (pir.que lam α).support → (pir.encodeQuery (p.1 j)).length ≤ Q)
    (hA : ∀ (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux) (j : Fin ℓ),
      p ∈ (pir.que lam α).support → (pir.encodeAns (pir.ans x (p.1 j) j)).length ≤ A) :
    pir.commComplexity lam ≤ ℓ * (Q + A) := by
  apply csSup_le'
  rintro m ⟨x, α, p, hp, rfl⟩
  calc ∑ j : Fin ℓ,
        ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length)
      ≤ ∑ _j : Fin ℓ, (Q + A) := by
        refine Finset.sum_le_sum fun j _ ↦ Nat.add_le_add (hQ α p j hp) (hA x α p j hp)
    _ = ℓ * (Q + A) := by simp [Finset.sum_const, smul_eq_mul]

/-- When `0 < n` and `Data` is nonempty, if every query/answer realization over `que lam α` has
constant total bit-length `c`, then `commComplexity lam = c`. -/
theorem commComplexity_eq_of_const [Nonempty Data] (hn : 0 < n)
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam c : ℕ)
    (hconst : ∀ (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux),
      p ∈ (pir.que lam α).support →
        ∑ j : Fin ℓ,
          ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length) = c) :
    pir.commComplexity lam = c := by
  let x₀ : Fin n → Data := fun _ ↦ Classical.arbitrary Data
  let α₀ : Fin n := ⟨0, hn⟩
  rcases (pir.que lam α₀).support_nonempty with ⟨p₀, hp₀⟩
  have hmem : c ∈ { m : ℕ | ∃ (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux),
      p ∈ (pir.que lam α).support ∧
        m = ∑ j : Fin ℓ,
          ((pir.encodeQuery (p.1 j)).length + (pir.encodeAns (pir.ans x (p.1 j) j)).length) } :=
    ⟨x₀, α₀, p₀, hp₀, (hconst x₀ α₀ p₀ hp₀).symm⟩
  refine le_antisymm ?_ (le_csSup (pir.commComplexity_bdd lam) hmem)
  apply csSup_le'
  rintro m ⟨x, α, p, hp, rfl⟩
  exact le_of_eq (hconst x α p hp)

end ItEDPIRScheme

/-! ### Information-Theoretic Authenticated PIR (itAPIR, Fig. 2) -/

section APIR

/-- Dual-key itAPIR scheme over the prime field `ZMod p` constructed from an itDPF scheme `dpf`
with output group `(ZMod p, +)` (Fig. 2). Each query consists of two itDPF keys `(k_{j,1}, k_{j,2})`
for `f_{α, 1}` and `f_{α, β}` respectively, encoded concretely via `pairEncode`. -/
@[expose] noncomputable def apirScheme {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) :
    ItEDPIRScheme ℓ n Bool (Key × Key) (ZMod p × ZMod p) (ZMod p)ˣ where
  que lam α :=
    (PMF.uniformFintype (ZMod p)ˣ).bind fun β ↦
      (dpf.gen lam (pointFunction n α 1)).bind fun k₁ ↦
        (dpf.gen lam (pointFunction n α (β : ZMod p))).bind fun k₂ ↦
          PMF.pure (fun j ↦ (k₁ j, k₂ j), β)
  ans x q j :=
    (∑ i : Fin n, (if x i then (1 : ZMod p) else 0) * dpf.eval j q.1 i,
     ∑ i : Fin n, (if x i then (1 : ZMod p) else 0) * dpf.eval j q.2 i)
  reconstruct a β :=
    let r₁ : ZMod p := ∑ j : Fin ℓ, (a j).1
    let r₂ : ZMod p := ∑ j : Fin ℓ, (a j).2
    if (β : ZMod p) * r₁ = r₂ then
      if r₁ = 0 then some false else if r₁ = 1 then some true else none
    else
      none
  encodeQuery q := pairEncode (dpf.encodeKey q.1) (dpf.encodeKey q.2)
  encodeQuery_injective := by
    intro q₁ q₂ h
    obtain ⟨h1, h2⟩ := pairEncode_injective h
    exact Prod.ext (dpf.encodeKey_injective h1) (dpf.encodeKey_injective h2)
  encodeAns a := zmodEncode p a.1 ++ zmodEncode p a.2
  encodeAns_injective := by
    intro a₁ a₂ h
    have hlen : (zmodEncode p a₁.1).length = (zmodEncode p a₂.1).length := by
      simp [zmodEncode_length]
    have hsplit := List.append_inj h hlen
    exact Prod.ext (zmodEncode_injective p hsplit.1) (zmodEncode_injective p hsplit.2)
  queryBitLen_bdd lam := by
    rcases dpf.keyBitLen_bdd lam with ⟨B, hB⟩
    refine ⟨2 * B + 1 + B, ?_⟩
    rintro m ⟨α, q, j, hq, rfl⟩
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq
    obtain ⟨β, _, k₁, hk₁, k₂, hk₂, rfl⟩ := hq
    have h1 : (dpf.encodeKey (k₁ j)).length ≤ B :=
      hB ⟨pointFunction n α 1, k₁, j, hk₁, rfl⟩
    have h2 : (dpf.encodeKey (k₂ j)).length ≤ B :=
      hB ⟨pointFunction n α (β : ZMod p), k₂, j, hk₂, rfl⟩
    simp only [pairEncode_length]
    omega
  ansBitLen_bdd lam := by
    refine ⟨2 * Nat.clog 2 p, ?_⟩
    rintro m ⟨x, α, q, j, _, rfl⟩
    simp [List.length_append, zmodEncode_length, two_mul]

/-- Unfolding lemma for `(apirScheme dpf).que`. -/
@[simp]
theorem apirScheme_que {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (lam : ℕ) (α : Fin n) :
    (apirScheme dpf).que lam α =
      (PMF.uniformFintype (ZMod p)ˣ).bind fun β ↦
        (dpf.gen lam (pointFunction n α 1)).bind fun k₁ ↦
          (dpf.gen lam (pointFunction n α (β : ZMod p))).bind fun k₂ ↦
            PMF.pure (fun j ↦ (k₁ j, k₂ j), β) := rfl

/-- Unfolding lemma for `(apirScheme dpf).encodeQuery`. -/
@[simp]
theorem apirScheme_encodeQuery {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (q : Key × Key) :
    (apirScheme dpf).encodeQuery q =
      pairEncode (dpf.encodeKey q.1) (dpf.encodeKey q.2) := rfl

/-- Unfolding lemma for `(apirScheme dpf).encodeAns`. -/
@[simp]
theorem apirScheme_encodeAns {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (a : ZMod p × ZMod p) :
    (apirScheme dpf).encodeAns a = zmodEncode p a.1 ++ zmodEncode p a.2 := rfl

/-- The per-server query bit-length in `apirScheme` is bounded by `3 * dpf.keyBitLen lam + 1`
under `pairEncode`. -/
theorem apirScheme_queryBitLen_le {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (lam : ℕ) (α : Fin n) (j : Fin ℓ) :
    (apirScheme dpf).queryBitLen lam α j ≤ 3 * dpf.keyBitLen lam + 1 := by
  apply csSup_le'
  rintro m ⟨q, hq, rfl⟩
  simp only [apirScheme_que, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq
  obtain ⟨β, _, k₁, hk₁, k₂, hk₂, rfl⟩ := hq
  have h1 := dpf.encodeKey_length_le_keyBitLen lam α 1 k₁ j hk₁
  have h2 := dpf.encodeKey_length_le_keyBitLen lam α (β : ZMod p) k₂ j hk₂
  simp only [apirScheme_encodeQuery, pairEncode_length]
  omega

/-- Per-server query bit-length in `apirScheme dpf` equals `3 * dpf.keyBitLen lam + 1` under
`pairEncode` when every key generated for `(lam, α, j)` has constant encoded bit-length
`dpf.keyBitLen lam`. -/
theorem apirScheme_queryBitLen {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (lam : ℕ) (α : Fin n) (j : Fin ℓ)
    (hconst : ∀ (β : (ZMod p)ˣ) (k : Fin ℓ → Key),
      k ∈ (dpf.gen lam (pointFunction n α (β : ZMod p))).support →
        (dpf.encodeKey (k j)).length = dpf.keyBitLen lam) :
    (apirScheme dpf).queryBitLen lam α j = 3 * dpf.keyBitLen lam + 1 := by
  rcases ((apirScheme dpf).que lam α).support_nonempty with ⟨q₀, hq₀⟩
  have hq₀' := hq₀
  simp only [apirScheme_que, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₀'
  obtain ⟨β, _, k₁, hk₁, k₂, hk₂, rfl⟩ := hq₀'
  have h1 : (dpf.encodeKey (k₁ j)).length = dpf.keyBitLen lam := by
    simpa using hconst 1 k₁ hk₁
  have h2 : (dpf.encodeKey (k₂ j)).length = dpf.keyBitLen lam := hconst β k₂ hk₂
  have hmem : 3 * dpf.keyBitLen lam + 1 ∈
      { m : ℕ | ∃ q ∈ ((apirScheme dpf).que lam α).support,
        m = ((apirScheme dpf).encodeQuery (q.1 j)).length } := by
    refine ⟨(fun j ↦ (k₁ j, k₂ j), β), hq₀, ?_⟩
    simp only [apirScheme_encodeQuery, pairEncode_length, h1, h2]
    omega
  exact le_antisymm (apirScheme_queryBitLen_le dpf lam α j)
    (le_csSup ((apirScheme dpf).queryBitLen_local_bdd lam α j) hmem)

/-- The per-server answer bit-length in `apirScheme` is `2 * Nat.clog 2 p`. -/
theorem apirScheme_ansBitLen {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (lam : ℕ) (x : Fin n → Bool) (α : Fin n) (j : Fin ℓ) :
    (apirScheme dpf).ansBitLen lam x α j = 2 * Nat.clog 2 p := by
  rcases ((apirScheme dpf).que lam α).support_nonempty with ⟨p₀, hp₀⟩
  have hmem : 2 * Nat.clog 2 p ∈
      { m : ℕ | ∃ q ∈ (apirScheme dpf).que lam α |>.support,
        m = ((apirScheme dpf).encodeAns ((apirScheme dpf).ans x (q.1 j) j)).length } :=
    ⟨p₀, hp₀, by simp only [apirScheme_encodeAns, List.length_append, zmodEncode_length, two_mul]⟩
  refine le_antisymm ?_ (le_csSup ((apirScheme dpf).ansBitLen_local_bdd lam x α j) hmem)
  apply csSup_le'
  rintro m ⟨q, _, rfl⟩
  simp only [apirScheme_encodeAns, List.length_append, zmodEncode_length, two_mul]
  exact le_refl _

end APIR

end Papers.arxiv_2604_00411
