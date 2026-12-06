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
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Machinery for Sparse `PromiseBPP` Language Compression

This internal helper module provides the arithmetic, martingale density, shifted dyadic
quantization, polynomial-time decoding, and Hoeffding concentration infrastructure used to prove
Theorem 2.5 in `Papers.lipics_itcs_2026_97.LanguageCompression`.
-/

public section

namespace Papers.lipics_itcs_2026_97.LC

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Elementary Log, Conversion, and Size Helpers -/

theorem natLog2_eq_size_sub_one (m : ℕ) : Nat.log 2 m = m.size - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : m < 2 ^ m.size := Nat.lt_size_self m
    have h2 : 2 ^ (m.size - 1) ≤ m := by
      have hpos : 0 < m.size := Nat.size_pos.mpr hm
      by_contra hlt
      push Not at hlt
      have hle : m.size ≤ m.size - 1 := Nat.size_le.mpr hlt
      omega
    have hlo : m.size - 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) h2
    have hhi : Nat.log 2 m < m.size := Nat.log_lt_of_lt_pow (by omega) h1
    omega

theorem computableInPolyTime_unary_log2 :
    ComputableInPolyTime (Nat.log 2) encUnary encUnary := by
  have h : ComputableInPolyTime (fun m : ℕ => m.size - 1) encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.binary_size.comp ComputableInPolyTime.unary_to_binary).prod
        (.const 1))
  convert h using 1
  funext m
  exact natLog2_eq_size_sub_one m

private theorem computableInPolyTime_binary_eq' {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) encIn encBool := by
  have h1 := ComputableInPolyTime.binary_le' hf hg
  have h2 := ComputableInPolyTime.binary_le' hg hf
  have h := ComputableInPolyTime.ite h1 h2 (.const false)
  convert h using 1
  funext a
  by_cases hle : f a ≤ g a
  · simp [hle, le_antisymm_iff]
  · have hne : f a ≠ g a := fun heq => hle (le_of_eq heq)
    simp [hle, hne]

/-- Converts binary word `w` to a unary natural number bounded above by `B` (defaulting to `0`). -/
@[expose] def boundedBinaryToUnary (B : ℕ) (w : List Bool) : ℕ :=
  ((List.range (B + 1)).find? fun i => decide (i = BitString.binaryValue w)).getD 0

theorem boundedBinaryToUnary_eq {B : ℕ} {w : List Bool} (hw : BitString.binaryValue w ≤ B) :
    boundedBinaryToUnary B w = BitString.binaryValue w := by
  unfold boundedBinaryToUnary
  have hfind : ((List.range (B + 1)).find? fun i => decide (i = BitString.binaryValue w)) =
      some (BitString.binaryValue w) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, BitString.binaryValue w, by simp; omega, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range]
    simp [Nat.ne_of_lt hj]
  simp [hfind]

theorem computableInPolyTime_boundedBinaryToUnary {α : Type} {encIn : α ↪ List Bool}
    {B : α → ℕ} {w : α → List Bool}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => boundedBinaryToUnary (B a) (w a)) encIn encUnary := by
  have hrange : ComputableInPolyTime (fun a => List.range (B a + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hB (.const 1))
  have htest :
      ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = BitString.binaryValue (w p.1)))
        (encPair encIn encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
    have h2 : ComputableInPolyTime (fun p : α × ℕ => BitString.binaryValue (w p.1))
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp
        (hw.comp (ComputableInPolyTime.fst encIn encUnary))
    exact computableInPolyTime_binary_eq' h1 h2
  have hfind : ComputableInPolyTime
      (fun a => (List.range (B a + 1)).find? fun i => decide (i = BitString.binaryValue (w a)))
      encIn (encOption encUnary) :=
    ComputableInPolyTime.findWithInput hrange htest
  exact (ComputableInPolyTime.optionGetD encUnary).comp (hfind.prod (.const 0))

theorem four_mul_exp_neg_twelve_le (n : ℕ) :
    4 * (n : ℝ) * Real.exp (-12 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
  have hpos : (0 : ℝ) < Real.exp (12 * ((n : ℝ) + 1)) := Real.exp_pos _
  have hlin : 12 * ((n : ℝ) + 1) + 1 ≤ Real.exp (12 * ((n : ℝ) + 1)) :=
    Real.add_one_le_exp _
  rw [show (-12 * ((n : ℝ) + 1) : ℝ) = -(12 * ((n : ℝ) + 1)) by ring, Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

theorem size_pow_le_mul (a m : ℕ) : (a ^ m).size ≤ m * a.size + 1 := by
  have hlt : a ^ m < 2 ^ (m * a.size + 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · calc a ^ m < (2 ^ a.size) ^ m := Nat.pow_lt_pow_left (Nat.lt_size_self a) (by omega)
        _ = 2 ^ (a.size * m) := (pow_mul 2 a.size m).symm
        _ = 2 ^ (m * a.size) := by rw [Nat.mul_comm]
        _ < 2 ^ (m * a.size + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact Nat.size_le.mpr hlt

/-! ### Exact Prefix Densities and Cut-Point Analysis -/

/-- Acceptance probability of verifier `V` on input `x` over `R` uniform random bits. -/
@[expose] noncomputable def accProb (V : List Bool × List Bool → Bool) (R : ℕ)
    (x : List Bool) : ℝ :=
  (acceptCount V x R : ℝ) / (2 : ℝ) ^ R

theorem accProb_nonneg (V : List Bool × List Bool → Bool) (R : ℕ) (x : List Bool) :
    0 ≤ accProb V R x := by
  unfold accProb
  positivity

theorem accProb_le_one (V : List Bool × List Bool → Bool) (R : ℕ) (x : List Bool) :
    accProb V R x ≤ 1 := by
  unfold accProb
  rw [div_le_one (by positivity)]
  have hle : acceptCount V x R ≤ 2 ^ R := by
    simpa [acceptCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin R → Bool)) _
  exact_mod_cast hle

/-- Average acceptance probability of `V` over uniform length-`n` extensions of prefix `u`. -/
@[expose] noncomputable def prefixDensity (V : List Bool × List Bool → Bool) (R n : ℕ)
    (u : List Bool) : ℝ :=
  (∑ t : BitString (n - u.length), accProb V R (u ++ List.ofFn t)) / (2 : ℝ) ^ (n - u.length)

theorem prefixDensity_nonneg (V : List Bool × List Bool → Bool) (R n : ℕ)
    (u : List Bool) : 0 ≤ prefixDensity V R n u := by
  unfold prefixDensity
  exact div_nonneg (Finset.sum_nonneg fun t _ => accProb_nonneg V R _) (by positivity)

theorem prefixDensity_le_one (V : List Bool × List Bool → Bool) (R n : ℕ)
    (u : List Bool) : prefixDensity V R n u ≤ 1 := by
  unfold prefixDensity
  rw [div_le_one (by positivity)]
  calc ∑ t : BitString (n - u.length), accProb V R (u ++ List.ofFn t)
      ≤ ∑ _t : BitString (n - u.length), (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => accProb_le_one V R _
    _ = (2 : ℝ) ^ (n - u.length) := by
        simp [Fintype.card_bool]

theorem prefixDensity_leaf (V : List Bool × List Bool → Bool) (R n : ℕ)
    {u : List Bool} (hu : u.length = n) :
    prefixDensity V R n u = accProb V R u := by
  unfold prefixDensity
  have hsub : n - u.length = 0 := by omega
  rw [hsub]
  simp

theorem prefixDensity_martingale (V : List Bool × List Bool → Bool) (R n : ℕ)
    {u : List Bool} (hu : u.length < n) :
    prefixDensity V R n u =
      (prefixDensity V R n (u ++ [false]) + prefixDensity V R n (u ++ [true])) / 2 := by
  set rem := n - (u.length + 1)
  have hrem1 : n - u.length = rem + 1 := by omega
  have hlen0 : n - (u ++ [false]).length = rem := by simp [rem]
  have hlen1 : n - (u ++ [true]).length = rem := by simp [rem]
  unfold prefixDensity
  rw [hlen0, hlen1]
  have heq : ∑ t : BitString (n - u.length), accProb V R (u ++ List.ofFn t) =
      (∑ s : BitString rem, accProb V R ((u ++ [false]) ++ List.ofFn s)) +
      (∑ s : BitString rem, accProb V R ((u ++ [true]) ++ List.ofFn s)) := by
    let e : BitString (n - u.length) ≃ Bool × BitString rem :=
      (Equiv.arrowCongr (finCongr hrem1) (Equiv.refl Bool)).trans
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨b, g⟩ => by ext <;> simp }
    have hlist_ofFn : ∀ (b : Bool) (s : BitString rem),
        List.ofFn (e.symm (b, s)) = b :: List.ofFn s := by
      intro b s
      apply List.ext_getElem
      · simp [hrem1]
      · intro i h1 h2
        rw [List.getElem_ofFn]
        cases i with
        | zero => rfl
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn]
          rfl
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
    · rw [hlist_ofFn false s]; simp
    · rw [hlist_ofFn true s]; simp
  rw [heq, hrem1, pow_succ]
  field_simp

/-! ### Shifted Dyadic Quantization and Exact Integer Interval Arithmetic -/

/-- Grid resolution parameter `D(k, n) = n^(k+2) + 1` for shifted dyadic quantization. -/
@[expose] def paramD (k n : ℕ) : ℕ := n ^ (k + 2) + 1
/-- Number of candidate grid shifts `S(n) = n + 1`. -/
@[expose] def paramS (n : ℕ) : ℕ := n + 1
/-- Number of Monte Carlo samples per branch in the arithmetic-coding decompressor. -/
@[expose] def paramN (k n : ℕ) : ℕ :=
  24 * (n + 1) * (4 * n ^ k * paramD k n * paramS n) ^ 2

theorem exists_good_shift (m S : ℕ) (hS : m < S) (val : Fin m → ℝ) :
    ∃ θ < S, ∀ (j : Fin m) (z : ℤ),
      1 / (4 * (S : ℝ)) ≤ |val j + (θ : ℝ) / (S : ℝ) - (z : ℝ)| := by
  classical
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hS)
  let bad (j : Fin m) : Finset (Fin S) :=
    Finset.univ.filter fun θ : Fin S =>
      ∃ z : ℤ, |val j + (θ.1 : ℝ) / (S : ℝ) - (z : ℝ)| < 1 / (4 * (S : ℝ))
  have hcard_one : ∀ j : Fin m, (bad j).card ≤ 1 := by
    intro j
    refine Finset.card_le_one.mpr fun θ₁ h₁ θ₂ h₂ => ?_
    obtain ⟨z₁, hz₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨z₂, hz₂⟩ := (Finset.mem_filter.mp h₂).2
    have hdiff : |((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (S : ℝ) - ((z₁ - z₂ : ℤ) : ℝ)| <
        1 / (2 * (S : ℝ)) := by
      have heq : ((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (S : ℝ) - ((z₁ - z₂ : ℤ) : ℝ) =
          (val j + (θ₁.1 : ℝ) / (S : ℝ) - (z₁ : ℝ)) -
            (val j + (θ₂.1 : ℝ) / (S : ℝ) - (z₂ : ℝ)) := by push_cast; ring
      rw [heq]
      calc |_ - _| ≤ |val j + (θ₁.1 : ℝ) / (S : ℝ) - (z₁ : ℝ)| +
              |val j + (θ₂.1 : ℝ) / (S : ℝ) - (z₂ : ℝ)| := abs_sub _ _
        _ < 1 / (4 * (S : ℝ)) + 1 / (4 * (S : ℝ)) := add_lt_add hz₁ hz₂
        _ = 1 / (2 * (S : ℝ)) := by ring
    have hint_lt : |((θ₁.1 : ℤ) - (θ₂.1 : ℤ) - (S : ℤ) * (z₁ - z₂) : ℤ)| < (1 : ℤ) := by
      have hr : |(((θ₁.1 : ℤ) - (θ₂.1 : ℤ) - (S : ℤ) * (z₁ - z₂) : ℤ) : ℝ)| < 1 / 2 := by
        have heq : (((θ₁.1 : ℤ) - (θ₂.1 : ℤ) - (S : ℤ) * (z₁ - z₂) : ℤ) : ℝ) =
            (S : ℝ) * (((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (S : ℝ) - ((z₁ - z₂ : ℤ) : ℝ)) := by
          push_cast; field_simp
        rw [heq, abs_mul, abs_of_pos hSpos]
        have := mul_lt_mul_of_pos_left hdiff hSpos
        have hrhs : (S : ℝ) * (1 / (2 * (S : ℝ))) = 1 / 2 := by field_simp
        linarith
      have hr1 : |(((θ₁.1 : ℤ) - (θ₂.1 : ℤ) - (S : ℤ) * (z₁ - z₂) : ℤ) : ℝ)| < 1 := by linarith
      exact_mod_cast hr1
    have hzero : (θ₁.1 : ℤ) - (θ₂.1 : ℤ) - (S : ℤ) * (z₁ - z₂) = 0 := by
      have habs := abs_lt.mp hint_lt
      omega
    have hlt1 : (θ₁.1 : ℤ) < (S : ℤ) := by exact_mod_cast θ₁.2
    have hlt2 : (θ₂.1 : ℤ) < (S : ℤ) := by exact_mod_cast θ₂.2
    have hdz : z₁ - z₂ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (S : ℤ) * (z₁ - z₂) ≤ -(S : ℤ) := by nlinarith
        omega
      · have : (S : ℤ) ≤ (S : ℤ) * (z₁ - z₂) := by nlinarith
        omega
    have hval : θ₁.1 = θ₂.1 := by
      have h0 : (θ₁.1 : ℤ) = (θ₂.1 : ℤ) := by rw [hdz, mul_zero, sub_zero] at hzero; omega
      exact_mod_cast h0
    exact Fin.ext hval
  have hunion : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin S)).card := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ j : Fin m, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ => hcard_one j
      _ = m := by simp
      _ < S := hS
      _ = (Finset.univ : Finset (Fin S)).card := by simp
  obtain ⟨θ, -, hθ⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨θ.1, θ.2, fun j z => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hθ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ θ, z, hlt⟩⟩)

/-- Quantizes empirical acceptance counts `(c₀, c₁)` into `{1, …, D - 1}` with shift `θ / S`. -/
@[expose] def quantizeCounts (D S θ c₀ c₁ : ℕ) : ℕ :=
  let tot := c₀ + c₁
  let raw := if tot = 0 then D / 2 else (c₀ * D * S + θ * tot) / (tot * S)
  min (D - 1) (max 1 raw)

theorem quantizeCounts_eq_exact {D S θ c₀ c₁ N : ℕ} {μ₀ μ₁ ε : ℝ}
    (hD : 1 ≤ D) (hS : 1 ≤ S) (hN : 0 < N)
    (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hsum : 0 < μ₀ + μ₁)
    (hε_pos : 0 < ε)
    (hε_sum : 2 * ε ≤ (μ₀ + μ₁) / 3)
    (hε_err : ε / ((μ₀ + μ₁) / 2) < 1 / (4 * (D : ℝ) * (S : ℝ)))
    (hc₀ : |(c₀ : ℝ) / (N : ℝ) - μ₀| < ε)
    (hc₁ : |(c₁ : ℝ) / (N : ℝ) - μ₁| < ε)
    (hsep : ∀ z : ℤ, 1 / (4 * (S : ℝ)) ≤
      |(μ₀ / (μ₀ + μ₁)) * (D : ℝ) + (θ : ℝ) / (S : ℝ) - (z : ℝ)|) :
    quantizeCounts D S θ c₀ c₁ =
      min (D - 1) (max 1 ⌊(μ₀ / (μ₀ + μ₁)) * (D : ℝ) + (θ : ℝ) / (S : ℝ)⌋₊) := by
  set μh₀ : ℝ := (c₀ : ℝ) / (N : ℝ)
  set μh₁ : ℝ := (c₁ : ℝ) / (N : ℝ)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hμh_sum : (μ₀ + μ₁) / 2 < μh₀ + μh₁ := by
    have h0 := (abs_lt.mp hc₀).1
    have h1 := (abs_lt.mp hc₁).1
    linarith
  have htot_pos_R : (0 : ℝ) < (c₀ + c₁ : ℕ) := by
    have : μh₀ + μh₁ = ((c₀ + c₁ : ℕ) : ℝ) / (N : ℝ) := by simp [μh₀, μh₁, add_div]
    have hpos : 0 < μh₀ + μh₁ := by linarith
    rw [this, div_pos_iff_of_pos_right hNR] at hpos
    exact hpos
  have htot_pos : 0 < c₀ + c₁ := by exact_mod_cast htot_pos_R
  have hphat : |μh₀ / (μh₀ + μh₁) - μ₀ / (μ₀ + μ₁)| < 1 / (4 * (D : ℝ) * (S : ℝ)) := by
    have hpos_h : 0 < μh₀ + μh₁ := by linarith
    have heq : μh₀ / (μh₀ + μh₁) - μ₀ / (μ₀ + μ₁) =
        ((μh₀ - μ₀) * μ₁ + μ₀ * (μ₁ - μh₁)) / ((μh₀ + μh₁) * (μ₀ + μ₁)) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos hpos_h hsum)]
    have hnum : |(μh₀ - μ₀) * μ₁ + μ₀ * (μ₁ - μh₁)| ≤ ε * (μ₀ + μ₁) := by
      calc |(μh₀ - μ₀) * μ₁ + μ₀ * (μ₁ - μh₁)|
          ≤ |(μh₀ - μ₀) * μ₁| + |μ₀ * (μ₁ - μh₁)| := abs_add_le _ _
        _ = |μh₀ - μ₀| * μ₁ + μ₀ * |μh₁ - μ₁| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hμ₁, abs_of_nonneg hμ₀, abs_sub_comm μ₁ μh₁]
        _ ≤ ε * μ₁ + μ₀ * ε := by
            have h0 : |μh₀ - μ₀| ≤ ε := hc₀.le
            have h1 : |μh₁ - μ₁| ≤ ε := hc₁.le
            nlinarith
        _ = ε * (μ₀ + μ₁) := by ring
    calc |(μh₀ - μ₀) * μ₁ + μ₀ * (μ₁ - μh₁)| / ((μh₀ + μh₁) * (μ₀ + μ₁))
        ≤ (ε * (μ₀ + μ₁)) / ((μh₀ + μh₁) * (μ₀ + μ₁)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ε / (μh₀ + μh₁) := by field_simp
      _ < ε / ((μ₀ + μ₁) / 2) := div_lt_div_of_pos_left hε_pos (by positivity) hμh_sum
      _ < 1 / (4 * (D : ℝ) * (S : ℝ)) := hε_err
  set xExact : ℝ := (μ₀ / (μ₀ + μ₁)) * (D : ℝ) + (θ : ℝ) / (S : ℝ)
  set xHat : ℝ := (μh₀ / (μh₀ + μh₁)) * (D : ℝ) + (θ : ℝ) / (S : ℝ)
  have hx_close : |xHat - xExact| < 1 / (4 * (S : ℝ)) := by
    have heq : xHat - xExact = (μh₀ / (μh₀ + μh₁) - μ₀ / (μ₀ + μ₁)) * (D : ℝ) := by
      simp [xHat, xExact]; ring
    rw [heq, abs_mul, abs_of_pos hDR]
    calc |μh₀ / (μh₀ + μh₁) - μ₀ / (μ₀ + μ₁)| * (D : ℝ)
        < (1 / (4 * (D : ℝ) * (S : ℝ))) * (D : ℝ) := mul_lt_mul_of_pos_right hphat hDR
      _ = 1 / (4 * (S : ℝ)) := by field_simp
  have hxExact_nonneg : 0 ≤ xExact := by positivity
  set a : ℕ := ⌊xExact⌋₊
  have ha_le : (a : ℝ) ≤ xExact := Nat.floor_le hxExact_nonneg
  have ha_lt : xExact < (a : ℝ) + 1 := Nat.lt_floor_add_one xExact
  have hsep_lo : 1 / (4 * (S : ℝ)) ≤ xExact - (a : ℝ) := by
    have h := hsep (a : ℤ)
    rw [Int.cast_natCast, abs_of_nonneg (by linarith)] at h
    exact h
  have hsep_hi : 1 / (4 * (S : ℝ)) ≤ ((a : ℝ) + 1) - xExact := by
    have h := hsep ((a + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith)] at h
    linarith
  have hxHat_lo : (a : ℝ) ≤ xHat := by linarith [(abs_lt.mp hx_close).1]
  have hxHat_hi : xHat < (a : ℝ) + 1 := by linarith [(abs_lt.mp hx_close).2]
  have hdiv_eq : (c₀ * D * S + θ * (c₀ + c₁)) / ((c₀ + c₁) * S) = a := by
    have hratio_c : μh₀ / (μh₀ + μh₁) = (c₀ : ℝ) / ((c₀ + c₁ : ℕ) : ℝ) := by
      simp only [μh₀, μh₁, Nat.cast_add]
      field_simp
    have hreal : xHat = ((c₀ * D * S + θ * (c₀ + c₁) : ℕ) : ℝ) / (((c₀ + c₁) * S : ℕ) : ℝ) := by
      simp only [xHat, hratio_c]
      push_cast
      have htotR : (0 : ℝ) < (c₀ : ℝ) + (c₁ : ℝ) := by exact_mod_cast htot_pos
      field_simp
    rw [hreal] at hxHat_lo hxHat_hi
    have hden_pos : (0 : ℝ) < (((c₀ + c₁) * S : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos] at hxHat_lo
    rw [div_lt_iff₀ hden_pos] at hxHat_hi
    have hnat_lo : a * ((c₀ + c₁) * S) ≤ c₀ * D * S + θ * (c₀ + c₁) := by
      exact_mod_cast hxHat_lo
    have hnat_hi : c₀ * D * S + θ * (c₀ + c₁) < (a + 1) * ((c₀ + c₁) * S) := by
      have : ((c₀ * D * S + θ * (c₀ + c₁) : ℕ) : ℝ) <
          (((a + 1) * ((c₀ + c₁) * S) : ℕ) : ℝ) := by
        have hx' := hxHat_hi
        push_cast at hx' ⊢
        linarith
      exact_mod_cast this
    have hden_nat : 0 < (c₀ + c₁) * S := Nat.mul_pos htot_pos hS
    have h1 : a ≤ (c₀ * D * S + θ * (c₀ + c₁)) / ((c₀ + c₁) * S) :=
      (Nat.le_div_iff_mul_le hden_nat).mpr hnat_lo
    have h2 : (c₀ * D * S + θ * (c₀ + c₁)) / ((c₀ + c₁) * S) < a + 1 :=
      (Nat.div_lt_iff_lt_mul hden_nat).mpr hnat_hi
    omega
  unfold quantizeCounts
  simp only [Nat.ne_of_gt htot_pos, ↓reduceIte, hdiv_eq]

theorem widthFactor_ge {D S θ : ℕ} {p : ℝ} {b : Bool}
    (hD : 2 ≤ D) (hθ : θ < S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := min (D - 1) (max 1 ⌊p * (D : ℝ) + (θ : ℝ) / (S : ℝ)⌋₊)
    let w : ℝ := if b then ((D - q : ℕ) : ℝ) / (D : ℝ) else (q : ℝ) / (D : ℝ)
    let pb : ℝ := if b then 1 - p else p
    pb - 1 / (D : ℝ) ≤ w := by
  intro q w pb
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hθ)
  have hθ_nonneg : (0 : ℝ) ≤ (θ : ℝ) / (S : ℝ) := by positivity
  have hθ_lt_one : (θ : ℝ) / (S : ℝ) < 1 := by
    rw [div_lt_one hS_pos]
    exact_mod_cast hθ
  have hval_nonneg : 0 ≤ p * (D : ℝ) + (θ : ℝ) / (S : ℝ) := by positivity
  set f := ⌊p * (D : ℝ) + (θ : ℝ) / (S : ℝ)⌋₊
  have hf_le : (f : ℝ) ≤ p * (D : ℝ) + (θ : ℝ) / (S : ℝ) := Nat.floor_le hval_nonneg
  have hf_gt : p * (D : ℝ) + (θ : ℝ) / (S : ℝ) - 1 < (f : ℝ) := by
    linarith [Nat.lt_floor_add_one (p * (D : ℝ) + (θ : ℝ) / (S : ℝ))]
  have hq_le : q ≤ D := by omega
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, w, pb]
    rw [le_div_iff₀ hDR]
    have hlhs : (p - 1 / (D : ℝ)) * (D : ℝ) = p * (D : ℝ) - 1 := by field_simp
    rw [hlhs]
    by_cases hcap : D - 1 ≤ max 1 f
    · have hq_eq : q = D - 1 := Nat.min_eq_left hcap
      rw [hq_eq, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      nlinarith
    · have hq_eq : q = max 1 f := Nat.min_eq_right (by omega)
      have hfq : (f : ℝ) ≤ (q : ℝ) := by
        rw [hq_eq]
        exact_mod_cast le_max_right 1 f
      linarith
  · simp only [↓reduceIte, w, pb]
    rw [le_div_iff₀ hDR, Nat.cast_sub hq_le]
    have hlhs : (1 - p - 1 / (D : ℝ)) * (D : ℝ) = (D : ℝ) - p * (D : ℝ) - 1 := by field_simp
    rw [hlhs]
    by_cases hfl : f = 0
    · have hq_eq : q = 1 := by
        have : max 1 f = 1 := by omega
        have : min (D - 1) 1 = 1 := by omega
        simp [q, f, hfl]; omega
      rw [hq_eq, Nat.cast_one]
      nlinarith
    · have hq_le_f : q ≤ f := by
        have h1 : max 1 f = f := by omega
        calc q ≤ max 1 f := Nat.min_le_right _ _
          _ = f := h1
      have hqf : (q : ℝ) ≤ (f : ℝ) := by exact_mod_cast hq_le_f
      linarith

/-! ### Exact Integer Interval Evolution -/

/-- Single exact integer interval-subdivision step for bit `b` with cut `q / D`. -/
@[expose] def intervalStep (D : ℕ) (lo width powD q : ℕ) (b : Bool) : ℕ × ℕ × ℕ :=
  if !b then
    (lo * D, width * q, powD * D)
  else
    (lo * D + width * q, width * (D - q), powD * D)

/-- Iterates `intervalStep` along quantized splits `qs` and bits `bs` starting from `[0, 1)`. -/
@[expose] def exactIntervalLoop (D : ℕ) (qs : List ℕ) (bs : List Bool) : ℕ × ℕ × ℕ :=
  (qs.zip bs).foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) (0, 1, 1)

theorem exactIntervalLoop_invariant (D : ℕ) (qs : List ℕ) (bs : List Bool)
    (hq : ∀ q ∈ qs, 1 ≤ q ∧ q ≤ D - 1) (hD : 2 ≤ D) :
    let st := exactIntervalLoop D qs bs
    st.1 + st.2.1 ≤ st.2.2 ∧ st.2.2 = D ^ (min qs.length bs.length) := by
  have hgen : ∀ (l : List (ℕ × Bool)) (lo width powD : ℕ),
      (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ D - 1) →
      lo + width ≤ powD →
      let st := l.foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) (lo, width, powD)
      st.1 + st.2.1 ≤ st.2.2 ∧ st.2.2 = powD * D ^ l.length := by
    intro l
    induction l with
    | nil =>
      intro lo width powD _ hinv
      simp [hinv]
    | cons p tl ih =>
      intro lo width powD hp hinv
      simp only [List.foldl_cons, List.length_cons]
      have hp0 := hp p (List.mem_cons_self ..)
      have htl : ∀ p' ∈ tl, 1 ≤ p'.1 ∧ p'.1 ≤ D - 1 :=
        fun p' hp' => hp p' (List.mem_cons_of_mem p hp')
      have hstep :
          (intervalStep D lo width powD p.1 p.2).1 +
            (intervalStep D lo width powD p.1 p.2).2.1 ≤
          (intervalStep D lo width powD p.1 p.2).2.2 := by
        cases p.2
        · simp only [intervalStep, Bool.not_false, ↓reduceIte]
          have h1 : width * p.1 ≤ width * D := Nat.mul_le_mul_left width (by omega)
          have h2 : lo * D + width * D = (lo + width) * D := (Nat.add_mul lo width D).symm
          have h3 : (lo + width) * D ≤ powD * D := Nat.mul_le_mul_right D hinv
          linarith
        · simp only [intervalStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h1 : width * p.1 + width * (D - p.1) = width * D := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
          have h2 : lo * D + width * D = (lo + width) * D := (Nat.add_mul lo width D).symm
          have h3 : (lo + width) * D ≤ powD * D := Nat.mul_le_mul_right D hinv
          calc lo * D + width * p.1 + width * (D - p.1)
              = lo * D + (width * p.1 + width * (D - p.1)) := Nat.add_assoc ..
            _ = lo * D + width * D := by rw [h1]
            _ = (lo + width) * D := h2
            _ ≤ powD * D := h3
      have hpow_eq : (intervalStep D lo width powD p.1 p.2).2.2 = powD * D := by
        cases p.2 <;> simp [intervalStep]
      have hrec := ih _ _ _ htl hstep
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, hpow_eq, pow_succ']
      ring
  have hzip_q : ∀ p ∈ qs.zip bs, 1 ≤ p.1 ∧ p.1 ≤ D - 1 :=
    fun p hp => hq p.1 (List.of_mem_zip hp).1
  have h := hgen (qs.zip bs) 0 1 1 hzip_q (by omega)
  simpa [exactIntervalLoop, List.length_zip] using h

theorem exactIntervalLoop_width_prod (D : ℕ) (qs : List ℕ) (bs : List Bool) :
    ((exactIntervalLoop D qs bs).2.1 : ℝ) =
      ((qs.zip bs).map fun p => if p.2 then ((D - p.1 : ℕ) : ℝ) else (p.1 : ℝ)).prod := by
  have hgen : ∀ (l : List (ℕ × Bool)) (lo width powD : ℕ),
      ((l.foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2)
          (lo, width, powD)).2.1 : ℝ) =
        (width : ℝ) * (l.map fun p => if p.2 then ((D - p.1 : ℕ) : ℝ) else (p.1 : ℝ)).prod := by
    intro l
    induction l with
    | nil => intro lo width powD; simp
    | cons p tl ih =>
      intro lo width powD
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih]
      cases p.2 <;> simp [intervalStep, mul_assoc]
  simpa [exactIntervalLoop] using hgen (qs.zip bs) 0 1 1

theorem exactIntervalLoop_monotone (D : ℕ) (l₁ l₂ : List (ℕ × Bool))
    (lo width powD : ℕ) (hl₂ : ∀ p ∈ l₂, p.1 ≤ D) :
    let st₁ := l₁.foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) (lo, width, powD)
    let st₂ := (l₁ ++ l₂).foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2)
      (lo, width, powD)
    st₁.1 * D ^ l₂.length ≤ st₂.1 ∧
    st₂.1 + st₂.2.1 ≤ (st₁.1 + st₁.2.1) * D ^ l₂.length := by
  dsimp only
  rw [List.foldl_append]
  have haux : ∀ (l : List (ℕ × Bool)) (s : ℕ × ℕ × ℕ),
      (∀ p ∈ l, p.1 ≤ D) →
      s.1 * D ^ l.length ≤
        (l.foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) s).1 ∧
      (l.foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) s).1 +
        (l.foldl (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) s).2.1 ≤
        (s.1 + s.2.1) * D ^ l.length := by
    intro l
    induction l with
    | nil => intro s _; simp
    | cons p tl ih =>
      intro s hp_all
      simp only [List.foldl_cons, List.length_cons]
      have hp := hp_all p (List.mem_cons_self ..)
      have htl : ∀ p' ∈ tl, p'.1 ≤ D := fun p' hp' => hp_all p' (List.mem_cons_of_mem p hp')
      have hrec := ih (intervalStep D s.1 s.2.1 s.2.2 p.1 p.2) htl
      have h1 : s.1 * D ≤ (intervalStep D s.1 s.2.1 s.2.2 p.1 p.2).1 := by
        cases p.2 <;> simp [intervalStep]
      have h2 : (intervalStep D s.1 s.2.1 s.2.2 p.1 p.2).1 +
          (intervalStep D s.1 s.2.1 s.2.2 p.1 p.2).2.1 ≤ (s.1 + s.2.1) * D := by
        cases p.2
        · simp only [intervalStep, Bool.not_false, ↓reduceIte]
          have : s.2.1 * p.1 ≤ s.2.1 * D := Nat.mul_le_mul_left _ hp
          linarith [Nat.add_mul s.1 s.2.1 D]
        · simp only [intervalStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hsub : s.2.1 * p.1 + s.2.1 * (D - p.1) = s.2.1 * D := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hp]
          have hmul : (s.1 + s.2.1) * D = s.1 * D + s.2.1 * D := Nat.add_mul s.1 s.2.1 D
          exact le_of_eq (calc s.1 * D + s.2.1 * p.1 + s.2.1 * (D - p.1)
              = s.1 * D + (s.2.1 * p.1 + s.2.1 * (D - p.1)) := Nat.add_assoc ..
            _ = s.1 * D + s.2.1 * D := by rw [hsub]
            _ = (s.1 + s.2.1) * D := hmul.symm)
      refine ⟨?_, ?_⟩
      · calc s.1 * D ^ (tl.length + 1)
            = (s.1 * D) * D ^ tl.length := by rw [pow_succ']; ring
          _ ≤ (intervalStep D s.1 s.2.1 s.2.2 p.1 p.2).1 * D ^ tl.length :=
              Nat.mul_le_mul_right _ h1
          _ ≤ _ := hrec.1
      · calc _ ≤ ((intervalStep D s.1 s.2.1 s.2.2 p.1 p.2).1 +
                (intervalStep D s.1 s.2.1 s.2.2 p.1 p.2).2.1) * D ^ tl.length := hrec.2
          _ ≤ ((s.1 + s.2.1) * D) * D ^ tl.length := Nat.mul_le_mul_right _ h2
          _ = (s.1 + s.2.1) * D ^ (tl.length + 1) := by rw [pow_succ']; ring
  exact haux l₂ _ hl₂

/-! ### The Uniform PPT Decompressor -/

/-- Extracts the `idx`-th contiguous block of `L` bits from `coins`. -/
@[expose] def sliceSample (coins : List Bool) (L idx : ℕ) : List Bool :=
  (coins.drop (idx * L)).take L

/-- Counts how many of `N` Monte Carlo samples accept prefix `v ++ [b]` under verifier `V`. -/
@[expose] def countAcceptsForPrefix (V : List Bool × List Bool → Bool) (n R N : ℕ)
    (coins : List Bool) (v : List Bool) (b : Bool) (blockIdx : ℕ) : ℕ :=
  let L := n + R
  let sufLen := n - (v.length + 1)
  (List.range N).countP fun s =>
    let w := sliceSample coins L (blockIdx * N + s)
    V (v ++ [b] ++ w.take sufLen, w.drop n)

/-- Parameter bundle passed to each step of the arithmetic-coding decompressor. -/
structure DecodeParams where
  /-- Target output bitstring length. -/
  n : ℕ
  /-- Verifier randomness length `r(n)`. -/
  R : ℕ
  /-- Dyadic quantization grid resolution. -/
  D : ℕ
  /-- Number of candidate grid shifts. -/
  S : ℕ
  /-- Monte Carlo sample count per branch. -/
  N : ℕ
  /-- Chosen grid shift index `< S`. -/
  θ : ℕ
  /-- Denominator `2 ^ zLen` for the encoded arithmetic-coding point. -/
  pow2Z : ℕ
  /-- Integer numerator of the encoded arithmetic-coding point. -/
  Z : ℕ
  /-- Shared random tape supplying all Monte Carlo samples. -/
  coins : List Bool

/-- Single decoding step advancing the reconstructed prefix and integer subinterval. -/
@[expose] def decodeStep (V : List Bool × List Bool → Bool) (par : DecodeParams)
    (st : List Bool × ℕ × ℕ × ℕ) (j : ℕ) : List Bool × ℕ × ℕ × ℕ :=
  let (v, lo, width, powD) := st
  let c₀ := countAcceptsForPrefix V par.n par.R par.N par.coins v false (2 * j)
  let c₁ := countAcceptsForPrefix V par.n par.R par.N par.coins v true (2 * j + 1)
  let q := quantizeCounts par.D par.S par.θ c₀ c₁
  let goFalse := decide (par.Z * (powD * par.D) < (lo * par.D + width * q) * par.pow2Z)
  if goFalse then
    (v ++ [false], lo * par.D, width * q, powD * par.D)
  else
    (v ++ [true], lo * par.D + width * q, width * (par.D - q), powD * par.D)

/-- Recovers the logarithm parameter `g` from the length and leading parity bit of encoding `y`. -/
@[expose] def parsedG (y : List Bool) : ℕ :=
  Nat.log 2 y.length + if y.headD false then 1 else 0

/-- Recovers the original string length `n` from `k` and the compressed encoding `y`. -/
@[expose] def parsedN (k : ℕ) (y : List Bool) : ℕ :=
  y.length + (k - 3) * parsedG y

/-- Total number of random bits drawn by the decompressor for target length `n`. -/
@[expose] def totalCoinsForN (k : ℕ) (r : Polynomial ℕ) (n : ℕ) : ℕ :=
  2 * n * paramN k n * (n + r.eval n)

/-- Deterministic core of the decompressor on encoding `y` and explicit random tape `coins`. -/
@[expose] def decodeWithCoins (k : ℕ) (r : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (y coins : List Bool) : List Bool :=
  let g := parsedG y
  let n := parsedN k y
  let B := 4 * y.length + 4
  let iStar := boundedBinaryToUnary B ((y.drop 1).take (g + 1))
  let θ := BitString.binaryValue ((y.drop (g + 2)).take (g + 1))
  let uStar := (y.drop (2 * g + 3)).take (iStar + 1)
  let m := n - (iStar + 1)
  let zLen := m + 4 - k * g
  let Z := BitString.binaryValue ((y.drop (2 * g + 3 + (iStar + 1))).take zLen)
  let par : DecodeParams :=
    { n := n, R := r.eval n, D := paramD k n, S := paramS n, N := paramN k n,
      θ := θ, pow2Z := 2 ^ zLen, Z := Z, coins := coins }
  ((List.range m).foldl (decodeStep V par) (uStar, 0, 1, 1)).1

/-- Uniform PPT decompressor reconstructing a string from its compressed description `y`. -/
@[expose] noncomputable def compressorDecompressor (k : ℕ) (r : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (y : List Bool) : ProbComp (List Bool) :=
  (fun coins => decodeWithCoins k r V y coins) <$>
    BitString.sampleList (totalCoinsForN k r (parsedN k y))

/-! ### Polynomial-Time Certification of `compressorDecompressor` -/

private def encDecodeParams : DecodeParams ↪ List Bool :=
  let toTuple : DecodeParams ↪
      ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × List Bool) :=
    ⟨fun p => ((((p.n, p.R), (p.D, p.S)), ((p.N, p.θ), (p.pow2Z, p.Z))), p.coins),
     fun a b h => by
       cases a; cases b; simp only [Prod.mk.injEq] at h
       rcases h with ⟨⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩, rfl⟩; rfl⟩
  toTuple.trans (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encNat encNat))
    (encPair (encPair encUnary encNat) (encPair encNat encNat))) encBits)

private theorem computableInPolyTime_parsedG :
    ComputableInPolyTime parsedG encBits encUnary := by
  have hlog := computableInPolyTime_unary_log2.comp ComputableInPolyTime.length_bits
  have hhead : ComputableInPolyTime (fun y : List Bool => y.headD false) encBits encBool := by
    convert ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.id' (encIn := encBits)) (.const 0) false using 1
    funext y; cases y <;> rfl
  exact ComputableInPolyTime.unary_add' hlog (ComputableInPolyTime.ite hhead (.const 1) (.const 0))

private theorem computableInPolyTime_parsedN (k : ℕ) :
    ComputableInPolyTime (parsedN k) encBits encUnary :=
  ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits
    (ComputableInPolyTime.unary_mul' (.const (k - 3)) computableInPolyTime_parsedG)

private theorem computableInPolyTime_paramD_unary (k : ℕ) :
    ComputableInPolyTime (paramD k) encUnary encUnary := by unfold paramD; fun_prop

private theorem computableInPolyTime_paramS_unary :
    ComputableInPolyTime paramS encUnary encUnary := by unfold paramS; fun_prop

private theorem computableInPolyTime_paramN_unary (k : ℕ) :
    ComputableInPolyTime (paramN k) encUnary encUnary := by unfold paramN paramD paramS; fun_prop

private theorem computableInPolyTime_totalCoinsForN (k : ℕ) (r : Polynomial ℕ) :
    ComputableInPolyTime (totalCoinsForN k r) encUnary encUnary := by
  unfold totalCoinsForN
  have hN := computableInPolyTime_paramN_unary k
  have hr : ComputableInPolyTime (fun n => r.eval n) encUnary encUnary := by fun_prop
  exact .unary_mul' (.unary_mul' (.unary_mul' (.const 2) .id') hN) (.unary_add' .id' hr)

private theorem computableInPolyTime_decodeParams (k : ℕ) (r : Polynomial ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let y := p.1
        let coins := p.2
        let g := parsedG y
        let n := parsedN k y
        let B := 4 * y.length + 4
        let iStar := boundedBinaryToUnary B ((y.drop 1).take (g + 1))
        let θ := BitString.binaryValue ((y.drop (g + 2)).take (g + 1))
        let m := n - (iStar + 1)
        let zLen := m + 4 - k * g
        let Z := BitString.binaryValue ((y.drop (2 * g + 3 + (iStar + 1))).take zLen)
        ({ n := n, R := r.eval n, D := paramD k n, S := paramS n, N := paramN k n,
           θ := θ, pow2Z := 2 ^ zLen, Z := Z, coins := coins } : DecodeParams))
      (encPair encBits encBits) encDecodeParams := by
  have hy := ComputableInPolyTime.fst encBits encBits
  have hcoins := ComputableInPolyTime.snd encBits encBits
  have hg := computableInPolyTime_parsedG.comp hy
  have hn := (computableInPolyTime_parsedN k).comp hy
  have hR := (show ComputableInPolyTime (fun n => r.eval n) encUnary encUnary by fun_prop).comp hn
  have hD := ComputableInPolyTime.unary_to_binary.comp
    ((computableInPolyTime_paramD_unary k).comp hn)
  have hS := ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_paramS_unary.comp hn)
  have hN := (computableInPolyTime_paramN_unary k).comp hn
  have hB := ComputableInPolyTime.unary_add'
    (.unary_mul' (.const 4) (ComputableInPolyTime.length_bits.comp hy)) (.const 4)
  have hgi1 := ComputableInPolyTime.unary_add' hg (.const 1)
  have hiBits := ComputableInPolyTime.bitsTakeWithInput (.bitsDropWithInput hy (.const 1)) hgi1
  have hiStar := computableInPolyTime_boundedBinaryToUnary hB hiBits
  have hθBits := ComputableInPolyTime.bitsTakeWithInput
    (.bitsDropWithInput hy (.unary_add' hg (.const 2))) hgi1
  have hθ := ComputableInPolyTime.bitsBinaryValue.comp hθBits
  have hm := ComputableInPolyTime.unary_sub' hn (.unary_add' hiStar (.const 1))
  have hzLen := ComputableInPolyTime.unary_sub'
    (.unary_add' hm (.const 4)) (.unary_mul' (.const k) hg)
  have hpow2Z := ComputableInPolyTime.binary_two_pow.comp hzLen
  have hzOff := ComputableInPolyTime.unary_add'
    (.unary_add' (.unary_mul' (.const 2) hg) (.const 3)) (.unary_add' hiStar (.const 1))
  have hZ := ComputableInPolyTime.bitsBinaryValue.comp
    (.bitsTakeWithInput (.bitsDropWithInput hy hzOff) hzLen)
  have htuple :=
    ((((hn.prod hR).prod (hD.prod hS)).prod ((hN.prod hθ).prod (hpow2Z.prod hZ))).prod hcoins)
  exact htuple.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_decodeStep
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) :
    let encSt := encPair encBits (encPair encNat (encPair encNat encNat))
    ComputableInPolyTime (fun q : (DecodeParams × (List Bool × ℕ × ℕ × ℕ)) × ℕ =>
        decodeStep V q.1.1 q.1.2 q.2)
      (encPair (encPair encDecodeParams encSt) encUnary) encSt := by
  intro encSt
  let encIn := encPair (encPair encDecodeParams encSt) encUnary
  have hparT : ComputableInPolyTime
      (fun q : (DecodeParams × (List Bool × ℕ × ℕ × ℕ)) × ℕ =>
        ((((q.1.1.n, q.1.1.R), (q.1.1.D, q.1.1.S)),
          ((q.1.1.N, q.1.1.θ), (q.1.1.pow2Z, q.1.1.Z))), q.1.1.coins))
      encIn
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encNat encNat))
        (encPair (encPair encUnary encNat) (encPair encNat encNat))) encBits) :=
    ((ComputableInPolyTime.fst encDecodeParams encSt).comp
      (ComputableInPolyTime.fst (encPair encDecodeParams encSt) encUnary)).of_enc_eq fun _ => rfl
  have hparFst := (ComputableInPolyTime.fst _ _).comp hparT
  have hcoins := (ComputableInPolyTime.snd _ _).comp hparT
  have hparLL := (ComputableInPolyTime.fst _ _).comp hparFst
  have hparLR := (ComputableInPolyTime.snd _ _).comp hparFst
  have hparnR := (ComputableInPolyTime.fst _ _).comp hparLL
  have hparDS := (ComputableInPolyTime.snd _ _).comp hparLL
  have hparNθ := (ComputableInPolyTime.fst _ _).comp hparLR
  have hparPZ := (ComputableInPolyTime.snd _ _).comp hparLR
  have hn := (ComputableInPolyTime.fst _ _).comp hparnR
  have hR := (ComputableInPolyTime.snd _ _).comp hparnR
  have hD := (ComputableInPolyTime.fst _ _).comp hparDS
  have hS := (ComputableInPolyTime.snd _ _).comp hparDS
  have hN := (ComputableInPolyTime.fst _ _).comp hparNθ
  have hθ := (ComputableInPolyTime.snd _ _).comp hparNθ
  have hpow2Z := (ComputableInPolyTime.fst _ _).comp hparPZ
  have hZ := (ComputableInPolyTime.snd _ _).comp hparPZ
  have hst := (ComputableInPolyTime.snd encDecodeParams encSt).comp
    (ComputableInPolyTime.fst (encPair encDecodeParams encSt) encUnary)
  have hv := (ComputableInPolyTime.fst _ _).comp hst
  have hnums := (ComputableInPolyTime.snd _ _).comp hst
  have hlo := (ComputableInPolyTime.fst _ _).comp hnums
  have hwp := (ComputableInPolyTime.snd _ _).comp hnums
  have hwidth := (ComputableInPolyTime.fst _ _).comp hwp
  have hpowD := (ComputableInPolyTime.snd _ _).comp hwp
  have hj := ComputableInPolyTime.snd (encPair encDecodeParams encSt) encUnary
  have hcount (b : Bool) (blk : ((DecodeParams × (List Bool × ℕ × ℕ × ℕ)) × ℕ) → ℕ)
      (hblk : ComputableInPolyTime blk encIn encUnary) :
      ComputableInPolyTime
        (fun q => countAcceptsForPrefix V q.1.1.n q.1.1.R q.1.1.N q.1.1.coins q.1.2.1 b (blk q))
        encIn encNat := by
    have hrange : ComputableInPolyTime (fun q => List.range q.1.1.N) encIn (encList encUnary) :=
      ComputableInPolyTime.range.comp hN
    let encP := encPair encIn encUnary
    have hfst : ComputableInPolyTime (fun p : _ × ℕ => p.1) encP encIn := .fst encIn encUnary
    have hs : ComputableInPolyTime (fun p : _ × ℕ => p.2) encP encUnary := .snd encIn encUnary
    have hL : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.n + p.1.1.1.R) encP encUnary :=
      ComputableInPolyTime.unary_add' (hn.comp hfst) (hR.comp hfst)
    have hidx : ComputableInPolyTime (fun p : _ × ℕ => (blk p.1 * p.1.1.1.N + p.2) *
        (p.1.1.1.n + p.1.1.1.R)) encP encUnary :=
      ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (hblk.comp hfst) (hN.comp hfst)) hs) hL
    have hw : ComputableInPolyTime
        (fun p : _ × ℕ => sliceSample p.1.1.1.coins (p.1.1.1.n + p.1.1.1.R)
          (blk p.1 * p.1.1.1.N + p.2)) encP encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hcoins.comp hfst) hidx) hL
    have hsufLen : ComputableInPolyTime
        (fun p : _ × ℕ => p.1.1.1.n - (p.1.1.2.1.length + 1)) encP encUnary :=
      ComputableInPolyTime.unary_sub' (hn.comp hfst)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits.comp (hv.comp hfst))
          (.const 1))
    have hxCand : ComputableInPolyTime
        (fun p : _ × ℕ => p.1.1.2.1 ++ [b] ++
          (sliceSample p.1.1.1.coins (p.1.1.1.n + p.1.1.1.R)
            (blk p.1 * p.1.1.1.N + p.2)).take (p.1.1.1.n - (p.1.1.2.1.length + 1)))
        encP encBits :=
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (hv.comp hfst) (.const [b]))
        (ComputableInPolyTime.bitsTakeWithInput hw hsufLen)
    have hrc : ComputableInPolyTime
        (fun p : _ × ℕ =>
          (sliceSample p.1.1.1.coins (p.1.1.1.n + p.1.1.1.R)
            (blk p.1 * p.1.1.1.N + p.2)).drop p.1.1.1.n)
        encP encBits :=
      ComputableInPolyTime.bitsDropWithInput hw (hn.comp hfst)
    have htest : ComputableInPolyTime
        (fun p : _ × ℕ =>
          let w := sliceSample p.1.1.1.coins (p.1.1.1.n + p.1.1.1.R) (blk p.1 * p.1.1.1.N + p.2)
          V (p.1.1.2.1 ++ [b] ++ w.take (p.1.1.1.n - (p.1.1.2.1.length + 1)),
            w.drop p.1.1.1.n))
        encP encBool :=
      hV.comp (hxCand.prod hrc)
    have hcntU : ComputableInPolyTime
        (fun q => countAcceptsForPrefix V q.1.1.n q.1.1.R q.1.1.N q.1.1.coins q.1.2.1 b (blk q))
        encIn encUnary :=
      ComputableInPolyTime.countPWith htest .id' hrange
    exact ComputableInPolyTime.unary_to_binary.comp hcntU
  have hc₀ := hcount false (fun q => 2 * q.2) (ComputableInPolyTime.unary_mul' (.const 2) hj)
  have hc₁ := hcount true (fun q => 2 * q.2 + 1)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hj) (.const 1))
  have htot := ComputableInPolyTime.binary_add' hc₀ hc₁
  have hraw : ComputableInPolyTime
      (fun q =>
        let c₀ :=
          countAcceptsForPrefix V q.1.1.n q.1.1.R q.1.1.N q.1.1.coins q.1.2.1 false (2 * q.2)
        let c₁ :=
          countAcceptsForPrefix V q.1.1.n q.1.1.R q.1.1.N q.1.1.coins q.1.2.1 true (2 * q.2 + 1)
        let tot := c₀ + c₁
        if tot = 0 then q.1.1.D / 2
        else (c₀ * q.1.1.D * q.1.1.S + q.1.1.θ * tot) / (tot * q.1.1.S))
      encIn encNat := by
    have hcond := computableInPolyTime_binary_eq' htot (.const 0)
    have hthen := ComputableInPolyTime.binary_div' hD (.const 2)
    have hnum := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hc₀ hD) hS)
      (ComputableInPolyTime.binary_mul' hθ htot)
    have hden := ComputableInPolyTime.binary_mul' htot hS
    have helse := ComputableInPolyTime.binary_div' hnum hden
    exact ComputableInPolyTime.ite_decide hcond hthen helse
  have hq : ComputableInPolyTime
      (fun q =>
        let c₀ :=
          countAcceptsForPrefix V q.1.1.n q.1.1.R q.1.1.N q.1.1.coins q.1.2.1 false (2 * q.2)
        let c₁ :=
          countAcceptsForPrefix V q.1.1.n q.1.1.R q.1.1.N q.1.1.coins q.1.2.1 true (2 * q.2 + 1)
        quantizeCounts q.1.1.D q.1.1.S q.1.1.θ c₀ c₁)
      encIn encNat :=
    ComputableInPolyTime.binary_min'
      (ComputableInPolyTime.binary_sub' hD (.const 1))
      (ComputableInPolyTime.binary_max' (.const 1) hraw)
  have hloD := ComputableInPolyTime.binary_mul' hlo hD
  have hwq := ComputableInPolyTime.binary_mul' hwidth hq
  have hmid := ComputableInPolyTime.binary_add' hloD hwq
  have hpowDD := ComputableInPolyTime.binary_mul' hpowD hD
  have hgoFalse := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_mul' hZ hpowDD)
    (ComputableInPolyTime.binary_mul' hmid hpow2Z)
  have hvF := ComputableInPolyTime.bitsAppend hv (.const [false])
  have hvT := ComputableInPolyTime.bitsAppend hv (.const [true])
  have hwT := ComputableInPolyTime.binary_mul' hwidth
    (ComputableInPolyTime.binary_sub' hD hq)
  have hstF := hvF.prod (hloD.prod (hwq.prod hpowDD))
  have hstT := hvT.prod (hmid.prod (hwT.prod hpowDD))
  exact ComputableInPolyTime.ite hgoFalse hstF hstT

private theorem computableInPolyTime_decodeWithCoins (k : ℕ) (r : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) :
    ComputableInPolyTime (fun p : List Bool × List Bool => decodeWithCoins k r V p.1 p.2)
      (encPair encBits encBits) encBits := by
  let encSt := encPair encBits (encPair encNat (encPair encNat encNat))
  let mkPar : List Bool × List Bool → DecodeParams := fun p =>
    let y := p.1
    let g := parsedG y
    let n := parsedN k y
    let B := 4 * y.length + 4
    let iStar := boundedBinaryToUnary B ((y.drop 1).take (g + 1))
    let θ := BitString.binaryValue ((y.drop (g + 2)).take (g + 1))
    let m := n - (iStar + 1)
    let zLen := m + 4 - k * g
    let Z := BitString.binaryValue ((y.drop (2 * g + 3 + (iStar + 1))).take zLen)
    { n := n, R := r.eval n, D := paramD k n, S := paramS n, N := paramN k n,
      θ := θ, pow2Z := 2 ^ zLen, Z := Z, coins := p.2 }
  let mkList : List Bool × List Bool → List ℕ := fun p =>
    let y := p.1
    let g := parsedG y
    let n := parsedN k y
    let iStar := boundedBinaryToUnary (4 * y.length + 4) ((y.drop 1).take (g + 1))
    List.range (n - (iStar + 1))
  let mkInit : List Bool × List Bool → List Bool × ℕ × ℕ × ℕ := fun p =>
    let y := p.1
    let g := parsedG y
    let iStar := boundedBinaryToUnary (4 * y.length + 4) ((y.drop 1).take (g + 1))
    ((y.drop (2 * g + 3)).take (iStar + 1), 0, 1, 1)
  have hpar := computableInPolyTime_decodeParams k r
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
      (encPair encBits encBits) encBits := .fst encBits encBits
  have hg : ComputableInPolyTime (fun p : List Bool × List Bool => parsedG p.1)
      (encPair encBits encBits) encUnary := computableInPolyTime_parsedG.comp hy
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => parsedN k p.1)
      (encPair encBits encBits) encUnary := (computableInPolyTime_parsedN k).comp hy
  have hB : ComputableInPolyTime (fun p : List Bool × List Bool => 4 * p.1.length + 4)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 4) (ComputableInPolyTime.length_bits.comp hy))
      (.const 4)
  have hiStar : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        boundedBinaryToUnary (4 * p.1.length + 4) ((p.1.drop 1).take (parsedG p.1 + 1)))
      (encPair encBits encBits) encUnary :=
    computableInPolyTime_boundedBinaryToUnary hB
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hy (.const 1))
        (ComputableInPolyTime.unary_add' hg (.const 1)))
  have hlist : ComputableInPolyTime mkList (encPair encBits encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.unary_add' hiStar (.const 1)))
  have huStar : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (p.1.drop (2 * parsedG p.1 + 3)).take
          (boundedBinaryToUnary (4 * p.1.length + 4) ((p.1.drop 1).take (parsedG p.1 + 1)) + 1))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hy
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2) hg) (.const 3)))
      (ComputableInPolyTime.unary_add' hiStar (.const 1))
  have hinit : ComputableInPolyTime mkInit (encPair encBits encBits) encSt :=
    huStar.prod
      ((ComputableInPolyTime.const (0 : ℕ)).prod
        ((ComputableInPolyTime.const (1 : ℕ)).prod (ComputableInPolyTime.const (1 : ℕ))))
  have hstep := computableInPolyTime_decodeStep hV
  have hstep_inv : ∀ (par : DecodeParams) (st : List Bool × ℕ × ℕ × ℕ) (j : ℕ),
      st.2.1 + st.2.2.1 ≤ st.2.2.2 →
      let st' := decodeStep V par st j
      st'.1.length = st.1.length + 1 ∧
      st'.2.1 + st'.2.2.1 ≤ st'.2.2.2 ∧
      st'.2.2.2 = st.2.2.2 * par.D := by
    intro par ⟨v, lo, width, powD⟩ j hinv
    unfold decodeStep
    dsimp only
    set c₀ := countAcceptsForPrefix V par.n par.R par.N par.coins v false (2 * j)
    set c₁ := countAcceptsForPrefix V par.n par.R par.N par.coins v true (2 * j + 1)
    set q := quantizeCounts par.D par.S par.θ c₀ c₁
    have hq_le : q ≤ par.D := by
      have : q ≤ par.D - 1 := Nat.min_le_left _ _
      omega
    split_ifs
    · refine ⟨by simp, ?_, rfl⟩
      have h1 : width * q ≤ width * par.D := Nat.mul_le_mul_left width hq_le
      have h2 : (lo + width) * par.D ≤ powD * par.D := Nat.mul_le_mul_right par.D hinv
      linarith [Nat.add_mul lo width par.D]
    · refine ⟨by simp, ?_, rfl⟩
      have h1 : width * q + width * (par.D - q) = width * par.D := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hq_le]
      have h2 : (lo + width) * par.D ≤ powD * par.D := Nat.mul_le_mul_right par.D hinv
      calc lo * par.D + width * q + width * (par.D - q)
          = lo * par.D + (width * q + width * (par.D - q)) := Nat.add_assoc ..
        _ = lo * par.D + width * par.D := by rw [h1]
        _ = (lo + width) * par.D := (Nat.add_mul lo width par.D).symm
        _ ≤ powD * par.D := h2
  have hfold_inv : ∀ (par : DecodeParams) (u₀ : List Bool) (l : List ℕ),
      let st := l.foldl (decodeStep V par) (u₀, 0, 1, 1)
      st.1.length = u₀.length + l.length ∧
      st.2.1 + st.2.2.1 ≤ st.2.2.2 ∧
      st.2.2.2 = par.D ^ l.length := by
    intro par u₀ l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton tl a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      have h := hstep_inv par (tl.foldl (decodeStep V par) (u₀, 0, 1, 1)) a ih.2.1
      refine ⟨by omega, h.2.1, ?_⟩
      rw [h.2.2, ih.2.2, pow_succ]
  let Bfn : List Bool × List Bool → ℕ := fun p =>
    let n := parsedN k p.1
    2 * (p.1.length + n) + 1 + 6 * (n * ((k + 2) * (n + 1) + 3) + 1) + 10
  have hB : PolyBounded (fun p => (encPair encBits encBits p).length) Bfn := by
    refine ⟨fun L => 100 * (k + 4) ^ 3 * (L + 1) ^ 3, by fun_prop, fun p => ?_⟩
    have hylen : p.1.length ≤ (encPair encBits encBits p).length := by
      simp only [encPair_apply, length_frame, List.length_append, encBits_apply]; omega
    have hlog : Nat.log 2 p.1.length ≤ p.1.length := Nat.log_le_self 2 p.1.length
    have hg_le : parsedG p.1 ≤ p.1.length + 1 := by
      unfold parsedG
      split_ifs <;> omega
    have hn_le : parsedN k p.1 ≤ (k + 1) * (p.1.length + 1) := by
      unfold parsedN
      have h1 : (k - 3) * parsedG p.1 ≤ k * (p.1.length + 1) :=
        Nat.mul_le_mul (Nat.sub_le k 3) hg_le
      have h2 : (k + 1) * (p.1.length + 1) = k * (p.1.length + 1) + (p.1.length + 1) := by ring
      omega
    set L := (encPair encBits encBits p).length
    set n := parsedN k p.1
    have hnL : n ≤ (k + 1) * (L + 1) :=
      hn_le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hylen 1))
    dsimp only [Bfn]
    have h1 : n + 1 ≤ (k + 2) * (L + 1) := by
      have : (k + 1) * (L + 1) + 1 ≤ (k + 2) * (L + 1) := by nlinarith
      omega
    have h2 : (k + 2) * (n + 1) + 3 ≤ (k + 4) ^ 2 * (L + 1) := by
      have : (k + 2) * (n + 1) ≤ (k + 2) * ((k + 2) * (L + 1)) := Nat.mul_le_mul_left _ h1
      nlinarith
    have h3 : n * ((k + 2) * (n + 1) + 3) ≤ (k + 4) ^ 3 * (L + 1) ^ 2 := by
      have hna : n ≤ (k + 4) * (L + 1) := hnL.trans (by nlinarith)
      calc n * ((k + 2) * (n + 1) + 3)
          ≤ ((k + 4) * (L + 1)) * ((k + 4) ^ 2 * (L + 1)) := Nat.mul_le_mul hna h2
        _ = (k + 4) ^ 3 * (L + 1) ^ 2 := by ring
    have h4 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h5 : (k + 4) ^ 3 * (L + 1) ^ 2 ≤ (k + 4) ^ 3 * (L + 1) ^ 3 := Nat.mul_le_mul_left _ h4
    have h6 : 1 ≤ (k + 4) ^ 3 * (L + 1) ^ 3 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h7 : p.1.length + n ≤ (k + 4) ^ 3 * (L + 1) ^ 3 := by
      have : p.1.length + n ≤ (k + 2) * (L + 1) := by nlinarith
      have : (k + 2) * (L + 1) ≤ (k + 4) ^ 3 * (L + 1) ^ 3 := by
        have hka : k + 2 ≤ (k + 4) ^ 3 := by nlinarith
        have hLa : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
        exact Nat.mul_le_mul hka hLa
      omega
    have hmul : 100 * (k + 4) ^ 3 * (L + 1) ^ 3 = 100 * ((k + 4) ^ 3 * (L + 1) ^ 3) := by ring
    change 2 * (p.1.length + n) + 1 + 6 * (n * ((k + 2) * (n + 1) + 3) + 1) + 10 ≤
      100 * (k + 4) ^ 3 * (L + 1) ^ 3
    omega
  have hstates : ∀ p, ∀ i ≤ (mkList p).length,
      (encSt (((mkList p).take i).foldl (decodeStep V (mkPar p)) (mkInit p))).length ≤ Bfn p := by
    intro p i hi
    have hlen_l : ((mkList p).take i).length = i := by
      rw [List.length_take, Nat.min_eq_left hi]
    have hi_le_n : i ≤ parsedN k p.1 := by
      have : (mkList p).length = parsedN k p.1 -
          (boundedBinaryToUnary (4 * p.1.length + 4)
            ((p.1.drop 1).take (parsedG p.1 + 1)) + 1) := by
        simp [mkList]
      omega
    have hinv := hfold_inv (mkPar p) (mkInit p).1 ((mkList p).take i)
    rw [hlen_l] at hinv
    set st := ((mkList p).take i).foldl (decodeStep V (mkPar p)) (mkInit p)
    have hD_pos : 1 ≤ paramD k (parsedN k p.1) := by simp [paramD]
    have hD_size : (paramD k (parsedN k p.1)).size ≤ (k + 2) * (parsedN k p.1 + 1) + 3 := by
      unfold paramD
      have h1 : (parsedN k p.1 ^ (k + 2) + 1).size ≤ (parsedN k p.1 ^ (k + 2)).size + 2 := by
        calc (parsedN k p.1 ^ (k + 2) + 1).size
            ≤ (parsedN k p.1 ^ (k + 2)).size + (1 : ℕ).size + 1 := Nat.size_add_le _ _
          _ = (parsedN k p.1 ^ (k + 2)).size + 2 := by rfl
      have h2 : (parsedN k p.1 ^ (k + 2)).size ≤ (k + 2) * (parsedN k p.1).size + 1 :=
        size_pow_le_mul _ _
      have h3 : (parsedN k p.1).size ≤ parsedN k p.1 + 1 :=
        Nat.size_le.mpr (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide)
          (Nat.lt_succ_self _)))
      nlinarith
    have hpow_le : st.2.2.2 ≤ paramD k (parsedN k p.1) ^ parsedN k p.1 := by
      rw [hinv.2.2]
      exact Nat.pow_le_pow_right hD_pos hi_le_n
    have hsz_pow : (paramD k (parsedN k p.1) ^ parsedN k p.1).size ≤
        parsedN k p.1 * ((k + 2) * (parsedN k p.1 + 1) + 3) + 1 := by
      calc (paramD k (parsedN k p.1) ^ parsedN k p.1).size
          ≤ parsedN k p.1 * (paramD k (parsedN k p.1)).size + 1 := size_pow_le_mul _ _
        _ ≤ parsedN k p.1 * ((k + 2) * (parsedN k p.1 + 1) + 3) + 1 := by gcongr
    have hsz_lo : st.2.1.size ≤ parsedN k p.1 * ((k + 2) * (parsedN k p.1 + 1) + 3) + 1 :=
      (Nat.size_le_size (by omega : st.2.1 ≤ st.2.2.2)).trans
        ((Nat.size_le_size hpow_le).trans hsz_pow)
    have hsz_w : st.2.2.1.size ≤ parsedN k p.1 * ((k + 2) * (parsedN k p.1 + 1) + 3) + 1 :=
      (Nat.size_le_size (by omega : st.2.2.1 ≤ st.2.2.2)).trans
        ((Nat.size_le_size hpow_le).trans hsz_pow)
    have hsz_p : st.2.2.2.size ≤ parsedN k p.1 * ((k + 2) * (parsedN k p.1 + 1) + 3) + 1 :=
      (Nat.size_le_size hpow_le).trans hsz_pow
    have hv_le : st.1.length ≤ p.1.length + parsedN k p.1 := by
      have hu : (mkInit p).1.length ≤ p.1.length := by
        simp only [mkInit, List.length_take, List.length_drop]
        omega
      omega
    simp only [encSt, length_encPair, encBits_apply, encNat_apply, Nat.size_eq_bits_len]
    dsimp only [Bfn]
    omega
  have hfold := ComputableInPolyTime.foldlWith hpar hlist hinit hstep hB hstates
  exact (ComputableInPolyTime.fst encBits (encPair encNat (encPair encNat encNat))).comp hfold

theorem isPPTOn_compressorDecompressor (k : ℕ) (r : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) :
    IsPPTOn encBits encBits (compressorDecompressor k r V) := by
  have hcount : ComputableInPolyTime (fun y => totalCoinsForN k r (parsedN k y))
      encBits encUnary :=
    (computableInPolyTime_totalCoinsForN k r).comp (computableInPolyTime_parsedN k)
  exact (isPPTOn_sampleList.preprocess hcount).map_with
    (computableInPolyTime_decodeWithCoins k r hV)

/-! ### Coordinate Projection of Uniform BitStrings for Hoeffding Concentration -/

private theorem map_uniformOfFintype_coordProj {M K : ℕ} (idx : Fin K ↪ Fin M) :
    (PMF.uniformOfFintype (BitString M)).map (fun w : BitString M => fun i : Fin K => w (idx i)) =
      PMF.uniformOfFintype (BitString K) := by
  classical
  let compl := {j : Fin M // j ∉ Set.range idx}
  let e : Fin M ≃ Fin K ⊕ compl :=
    { toFun := fun j =>
        if h : j ∈ Set.range idx then Sum.inl (Classical.choose h) else Sum.inr ⟨j, h⟩
      invFun := Sum.elim idx Subtype.val
      left_inv := fun j => by
        by_cases h : j ∈ Set.range idx
        · simp [h, Classical.choose_spec h]
        · simp [h]
      right_inv := fun s => by
        cases s with
        | inl i =>
          have h : idx i ∈ Set.range idx := ⟨i, rfl⟩
          simp only [Sum.elim_inl, h, ↓reduceDIte]
          congr 1
          exact idx.injective (Classical.choose_spec h)
        | inr j =>
          simp [j.2] }
  let eqv : BitString M ≃ BitString K × (compl → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hproj : ∀ w : BitString M, (fun i : Fin K => w (idx i)) = (eqv w).1 := by
    intro w
    ext i
    simp [eqv, e]
  ext z
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp_rw [hproj, PMF.uniformOfFintype_apply]
  rw [← Equiv.sum_comp eqv.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (BitString M) =
        Fintype.card (BitString K) * Fintype.card (compl → Bool) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr eqv
    rw [hcard, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    have hne0 : (Fintype.card (compl → Bool) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnetop : (Fintype.card (compl → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← mul_assoc, mul_comm (Fintype.card (compl → Bool) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
  · intro b _ hbz
    simp [hbz.symm]
  · intro hz; exact absurd (Finset.mem_univ z) hz

theorem block_hoeffding_bound (V : List Bool × List Bool → Bool) (n R N total : ℕ)
    (v : List Bool) (b : Bool) (blockIdx : ℕ) (hv : v.length < n)
    (hblock : (blockIdx + 1) * N * (n + R) ≤ total)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((BitString.uniformList total).toOuterMeasure
      {coins | ε ≤ |(countAcceptsForPrefix V n R N coins v b blockIdx : ℝ) / (N : ℝ) -
        prefixDensity V R n (v ++ [b])|}).toReal ≤
      2 * Real.exp (-(N * ε ^ 2) / 2) := by
  classical
  set L := n + R
  set sufLen := n - (v.length + 1)
  have hLpos : 0 < L := by omega
  let extract : BitString total → (Fin N → BitString sufLen × BitString R) :=
    fun w s =>
      (fun i => w ⟨(blockIdx * N + s.1) * L + i.1, by
        have hs : s.1 + 1 ≤ N := s.2
        have h1 : (blockIdx * N + s.1) * L + L ≤ (blockIdx + 1) * N * L := by
          have : blockIdx * N + s.1 + 1 ≤ (blockIdx + 1) * N := by nlinarith
          nlinarith
        omega⟩,
       fun i => w ⟨(blockIdx * N + s.1) * L + n + i.1, by
        have hs : s.1 + 1 ≤ N := s.2
        have h1 : (blockIdx * N + s.1) * L + L ≤ (blockIdx + 1) * N * L := by
          have : blockIdx * N + s.1 + 1 ≤ (blockIdx + 1) * N := by nlinarith
          nlinarith
        omega⟩)
  have hpush : (PMF.uniformOfFintype (BitString total)).map extract =
      PMF.uniformOfFintype (Fin N → BitString sufLen × BitString R) := by
    let K := N * (sufLen + R)
    let eK : Fin K ≃ Fin N × (Fin sufLen ⊕ Fin R) :=
      (finProdFinEquiv.symm).trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)
    let idxFun : Fin K → Fin total := fun p =>
      match eK p with
      | (s, Sum.inl i) =>
        ⟨(blockIdx * N + s.1) * L + i.1, by
          have hs : s.1 + 1 ≤ N := s.2
          have h1 : (blockIdx * N + s.1) * L + L ≤ (blockIdx + 1) * N * L := by
            have : blockIdx * N + s.1 + 1 ≤ (blockIdx + 1) * N := by nlinarith
            nlinarith
          omega⟩
      | (s, Sum.inr i) =>
        ⟨(blockIdx * N + s.1) * L + n + i.1, by
          have hs : s.1 + 1 ≤ N := s.2
          have h1 : (blockIdx * N + s.1) * L + L ≤ (blockIdx + 1) * N * L := by
            have : blockIdx * N + s.1 + 1 ≤ (blockIdx + 1) * N := by nlinarith
            nlinarith
          omega⟩
    have hdiv_eq : ∀ q r : ℕ, r < L → (q * L + r) / L = q := fun q r hr => by
      rw [Nat.mul_comm q L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hidx_inj : Function.Injective idxFun := by
      intro p₁ p₂ hp
      apply eK.injective
      rcases h1 : eK p₁ with ⟨s₁, c₁⟩
      rcases h2 : eK p₂ with ⟨s₂, c₂⟩
      simp only [idxFun, h1, h2] at hp
      have hval := congrArg Fin.val hp
      cases c₁ with
      | inl i₁ =>
        cases c₂ with
        | inl i₂ =>
          simp only at hval
          have hq1 := hdiv_eq (blockIdx * N + s₁.1) i₁.1 (by omega)
          have hq2 := hdiv_eq (blockIdx * N + s₂.1) i₂.1 (by omega)
          have hs_eq : s₁.1 = s₂.1 := by
            have : blockIdx * N + s₁.1 = blockIdx * N + s₂.1 := by rw [← hq1, hval, hq2]
            omega
          have hi_eq : i₁.1 = i₂.1 := by rw [hs_eq] at hval; omega
          exact Prod.ext (Fin.ext hs_eq) (congrArg Sum.inl (Fin.ext hi_eq))
        | inr i₂ =>
          simp only at hval
          have hq1 := hdiv_eq (blockIdx * N + s₁.1) i₁.1 (by omega)
          have hq2 := hdiv_eq (blockIdx * N + s₂.1) (n + i₂.1) (by omega)
          have hval' : (blockIdx * N + s₁.1) * L + i₁.1 =
              (blockIdx * N + s₂.1) * L + (n + i₂.1) := by omega
          have hs_eq : s₁.1 = s₂.1 := by
            have : blockIdx * N + s₁.1 = blockIdx * N + s₂.1 := by rw [← hq1, hval', hq2]
            omega
          rw [hs_eq] at hval
          omega
      | inr i₁ =>
        cases c₂ with
        | inl i₂ =>
          simp only at hval
          have hq1 := hdiv_eq (blockIdx * N + s₁.1) (n + i₁.1) (by omega)
          have hq2 := hdiv_eq (blockIdx * N + s₂.1) i₂.1 (by omega)
          have hval' : (blockIdx * N + s₁.1) * L + (n + i₁.1) =
              (blockIdx * N + s₂.1) * L + i₂.1 := by omega
          have hs_eq : s₁.1 = s₂.1 := by
            have : blockIdx * N + s₁.1 = blockIdx * N + s₂.1 := by rw [← hq1, hval', hq2]
            omega
          rw [hs_eq] at hval
          omega
        | inr i₂ =>
          simp only at hval
          have hq1 := hdiv_eq (blockIdx * N + s₁.1) (n + i₁.1) (by omega)
          have hq2 := hdiv_eq (blockIdx * N + s₂.1) (n + i₂.1) (by omega)
          have hval' : (blockIdx * N + s₁.1) * L + (n + i₁.1) =
              (blockIdx * N + s₂.1) * L + (n + i₂.1) := by omega
          have hs_eq : s₁.1 = s₂.1 := by
            have : blockIdx * N + s₁.1 = blockIdx * N + s₂.1 := by rw [← hq1, hval', hq2]
            omega
          have hi_eq : i₁.1 = i₂.1 := by rw [hs_eq] at hval; omega
          exact Prod.ext (Fin.ext hs_eq) (congrArg Sum.inr (Fin.ext hi_eq))
    let eqvOut : BitString K ≃ (Fin N → BitString sufLen × BitString R) :=
      ((Equiv.arrowCongr eK (Equiv.refl Bool)).trans (Equiv.curry _ _ _)).trans
        (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _)
    let idxEmb : Fin K ↪ Fin total := ⟨idxFun, hidx_inj⟩
    have hcomp : extract = eqvOut ∘ fun w : BitString total => fun p : Fin K => w (idxEmb p) := by
      funext w s
      ext i
      · simp [extract, eqvOut, idxEmb, idxFun, Equiv.curry, Equiv.sumArrowEquivProdArrow]
      · simp [extract, eqvOut, idxEmb, idxFun, Equiv.curry, Equiv.sumArrowEquivProdArrow]
    rw [hcomp, ← PMF.map_comp, map_uniformOfFintype_coordProj idxEmb]
    ext y
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (eqvOut.symm y)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr eqvOut]
    · intro x hx
      have : y ≠ eqvOut x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
      simp [this]
  let score : BitString sufLen × BitString R → ℝ :=
    fun p => if V (v ++ [b] ++ List.ofFn p.1, List.ofFn p.2) then 1 else 0
  have hscore_bd : ∀ a, |score a| ≤ 1 := by
    intro a; dsimp only [score]; split_ifs <;> norm_num
  have hmean : 𝔼 a : BitString sufLen × BitString R, score a = prefixDensity V R n (v ++ [b]) := by
    have hlen_vb : n - (v ++ [b]).length = sufLen := by simp [sufLen]
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Fintype.sum_prod_type]
    unfold prefixDensity accProb acceptCount
    rw [hlen_vb]
    have hinner : ∀ t : BitString sufLen,
        (∑ r : BitString R, score (t, r)) =
          ((Finset.univ.filter fun r : BitString R =>
            V (v ++ [b] ++ List.ofFn t, List.ofFn r) = true).card : ℝ) := by
      intro t
      simp [score, Finset.sum_boole]
    simp_rw [hinner]
    rw [← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ sufLen)]
  have hcount_eq : ∀ w : BitString total,
      (countAcceptsForPrefix V n R N (List.ofFn w) v b blockIdx : ℝ) =
        ∑ s : Fin N, score (extract w s) := by
    intro w
    have htake_eq : ∀ (s : ℕ) (hlt : s < N),
        (sliceSample (List.ofFn w) L (blockIdx * N + s)).take sufLen =
          List.ofFn (extract w ⟨s, hlt⟩).1 := fun s hlt => by
      apply List.ext_getElem
      · simp only [sliceSample, List.length_take, List.length_drop, List.length_ofFn]
        have h1 : (blockIdx * N + s) * L + L ≤ total := by
          have : blockIdx * N + s + 1 ≤ (blockIdx + 1) * N := by nlinarith
          nlinarith
        omega
      · intro i h1 h2
        simp [sliceSample, extract, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hdrop_eq : ∀ (s : ℕ) (hlt : s < N),
        (sliceSample (List.ofFn w) L (blockIdx * N + s)).drop n =
          List.ofFn (extract w ⟨s, hlt⟩).2 := fun s hlt => by
      apply List.ext_getElem
      · simp only [sliceSample, List.length_drop, List.length_take, List.length_ofFn]
        have h1 : (blockIdx * N + s) * L + L ≤ total := by
          have : blockIdx * N + s + 1 ≤ (blockIdx + 1) * N := by nlinarith
          nlinarith
        omega
      · intro i h1 h2
        simp [sliceSample, extract, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
          Nat.add_assoc]
    unfold countAcceptsForPrefix
    dsimp only
    rw [List.countP_eq_length_filter]
    have hcard_eq : ((List.range N).filter fun s =>
        let sl := sliceSample (List.ofFn w) L (blockIdx * N + s)
        V (v ++ [b] ++ sl.take sufLen, sl.drop n)).length =
        (Finset.univ.filter fun s : Fin N =>
          V (v ++ [b] ++ List.ofFn (extract w s).1, List.ofFn (extract w s).2) = true).card := by
      have hlist_nodup : ((List.range N).filter fun s =>
          let sl := sliceSample (List.ofFn w) L (blockIdx * N + s)
          V (v ++ [b] ++ sl.take sufLen, sl.drop n)).Nodup :=
        (List.nodup_range).filter _
      rw [← List.toFinset_card_of_nodup hlist_nodup]
      refine Finset.card_bij (fun s hs => ⟨s, (List.mem_range.mp (List.mem_filter.mp
          (List.mem_toFinset.mp hs)).1)⟩) ?_ ?_ ?_
      · intro s hs
        have hs' := List.mem_filter.mp (List.mem_toFinset.mp hs)
        have hlt : s < N := List.mem_range.mp hs'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hV := hs'.2
        rwa [← htake_eq s hlt, ← hdrop_eq s hlt]
      · intro s₁ _ s₂ _ h
        exact congrArg Fin.val h
      · intro x hx
        have hV := (Finset.mem_filter.mp hx).2
        refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr x.2, ?_⟩),
          Fin.ext rfl⟩
        dsimp only
        rwa [htake_eq x.1 x.2, hdrop_eq x.1 x.2]
    rw [hcard_eq]
    simp [score, Finset.sum_boole]
  have hhoeff := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le
    (m := N) score hscore_bd hε
  rw [hmean] at hhoeff
  have hmap_le : (BitString.uniformList total).toOuterMeasure
      {coins | ε ≤ |(countAcceptsForPrefix V n R N coins v b blockIdx : ℝ) / (N : ℝ) -
        prefixDensity V R n (v ++ [b])|} ≤
      (PMF.uniformOfFintype (Fin N → BitString sufLen × BitString R)).toOuterMeasure
        {ω | ε ≤ |(∑ j, score (ω j)) / (N : ℝ) - prefixDensity V R n (v ++ [b])|} := by
    rw [← hpush, BitString.uniformList, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine le_of_eq (congrArg _ ?_)
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcount_eq w]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmap_le.trans hhoeff)).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

end Papers.lipics_itcs_2026_97.LC
