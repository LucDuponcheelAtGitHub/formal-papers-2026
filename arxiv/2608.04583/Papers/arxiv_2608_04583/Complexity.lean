module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_04583.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runtime and Exponential-Time Analysis of `SR-GED`

This module formalizes the asymptotic complexity definitions (`IsBigOStar`, `IsStrictlySublinear`,
`IsPolyBounded`, `main.tex:260-262`), the exact recurrence analysis for `SR-GED`
(`thm:runtime`, `main.tex:525-577`), the `O*((4 + ε)^n)` exponential-time and polynomial-space
theorem (`thm:exptime`, `main.tex:600-633`), and its two corollaries for strictly sublinear
separators and hereditary graph classes (`main.tex:635-644`).

## Main definitions

* `Papers.arxiv_2608_04583.IsBigOStar`, `Papers.arxiv_2608_04583.IsStrictlySublinear`,
  `Papers.arxiv_2608_04583.IsPolyBounded`: asymptotic complexity predicates (`main.tex:260-262`).
* `Papers.arxiv_2608_04583.levelSize`, `Papers.arxiv_2608_04583.recursionDepth`,
  `Papers.arxiv_2608_04583.separatorProd`: level sizes `n_i = ⌊α^i n⌋`, recursion depth
  `d = ⌊log_{1/α} n⌋`, and product factor `∏_{i=0}^d n_i^{s(n_i)}` (`main.tex:529-533`).

## Main results

* `Papers.arxiv_2608_04583.srGedTime_runtime_uniform` and
  `Papers.arxiv_2608_04583.srGedTime_isBigOStar` (`thm:runtime`, `main.tex:525-535`).
* `Papers.arxiv_2608_04583.srGedTime_expTime` (`thm:exptime`, `main.tex:600-603`):
  `s(n) = o(n / log^2 n)` implies `O*((4 + ε)^n)` time and polynomial space.
* `Papers.arxiv_2608_04583.srGedTime_expTime_of_sublinear` (Corollary, `main.tex:635-638`) and
  `Papers.arxiv_2608_04583.srGedTime_expTime_hereditary` (Corollary, `main.tex:642-644`).
-/

public section

namespace Papers.arxiv_2608_04583

open scoped BigOperators
open Asymptotics Filter

/-! ### 1. Asymptotic Notions (`main.tex:260-262`) -/

section Asymptotics

/-- Exponential-time `O*` notation: `f(n) = O*(g(n))` iff `f(n) = O(n^k * g(n))` for some
constant polynomial degree `k : ℕ` (`main.tex:262`). -/
def IsBigOStar (f g : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, f =O[atTop] (fun n ↦ (n : ℝ) ^ k * g n)

/-- A function `f : ℕ → ℝ` is *strictly sublinear* if `f(n) = O(n^(1 - ε))` for some fixed
`ε ∈ (0, 1]` (`main.tex:261`). -/
def IsStrictlySublinear (f : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ f =O[atTop] (fun n ↦ (n : ℝ) ^ (1 - ε))

/-- A function `f : ℕ → ℝ` is polynomially bounded (`O(n^k)` for some `k : ℕ`). -/
def IsPolyBounded (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, f =O[atTop] (fun n ↦ (n : ℝ) ^ k)

/-- `IsBigOStar` is monotone under eventually valid pointwise bounds. -/
theorem IsBigOStar.of_eventually_le {f g h : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : IsBigOStar g h) : IsBigOStar f h := by
  rcases hg with ⟨k, hk⟩
  refine ⟨k, (IsBigO.of_bound 1 ?_).trans hk⟩
  filter_upwards [hf, hfg] with n hfn hle
  rw [one_mul, Real.norm_of_nonneg hfn, Real.norm_of_nonneg (hfn.trans hle)]
  exact hle

/-- Construct `IsStrictlySublinear` from an `O(n^(1 - ε))` witness with `ε ∈ (0, 1]`. -/
theorem isStrictlySublinear_of_isBigO {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hf : f =O[atTop] (fun n ↦ (n : ℝ) ^ (1 - ε))) : IsStrictlySublinear f :=
  ⟨ε, hε0, hε1, hf⟩

/-- Unpack `IsStrictlySublinear f` into its witnessing exponent `ε ∈ (0, 1]` and `O(n^(1 - ε))`
bound. -/
theorem IsStrictlySublinear.exists_isBigO {f : ℕ → ℝ} (h : IsStrictlySublinear f) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ f =O[atTop] (fun n ↦ (n : ℝ) ^ (1 - ε)) :=
  h

end Asymptotics

/-! ### 2. Recurrence Analysis (`thm:runtime`, `main.tex:525-577`) -/

section RuntimeAnalysis

/-- Level-`i` subproblem size `n_i = ⌊α^i * n⌋₊` (`main.tex:529`). -/
noncomputable def levelSize (α : ℝ) (n i : ℕ) : ℕ :=
  ⌊α ^ i * (n : ℝ)⌋₊

/-- Recursion depth `d(α, n) = ⌊log_{1/α} n⌋₊` (`main.tex:530`). -/
noncomputable def recursionDepth (α : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.logb (1 / α) (n : ℝ)⌋₊

/-- Product factor `∏_{i=0}^d n_i^{s(n_i)}` from Theorem `thm:runtime` (`main.tex:533`). -/
noncomputable def separatorProd (α : ℝ) (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (recursionDepth α n + 1),
    ((levelSize α n i : ℝ) ^ (s (levelSize α n i)))

/-- Monotone upper-bound recurrence `T̃(m)` dominating `srGedTime` on all `(α, s)`-separable graphs
of size `m` (`main.tex:554-555`). -/
private noncomputable def runtimeUpper (α : ℝ) (s : ℕ → ℕ) (params : SrGedCostParams)
    (hα1 : α < 1) : ℕ → ℕ
  | 0 => params.c₀
  | m + 1 =>
    have hlt : ⌊α * ((m + 1 : ℕ) : ℝ)⌋₊ < m + 1 := by
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h1 : α * ((m + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by nlinarith
      by_cases hnn : 0 ≤ α * ((m + 1 : ℕ) : ℝ)
      · exact (Nat.floor_lt hnn).mpr h1
      · rw [Nat.floor_of_nonpos (le_of_not_ge hnn)]
        exact Nat.succ_pos m
    let n := m + 1
    params.c₁ * n ^ 2 * n ^ s n +
      n ^ s n * (params.c₂ * n ^ 3 +
        2 ^ n * (params.c₃ * n ^ 2 + 2 * runtimeUpper α s params hα1 ⌊α * (n : ℝ)⌋₊))
termination_by m => m
decreasing_by exact hlt

private lemma runtimeUpper_mono {α : ℝ} {s : ℕ → ℕ} (params : SrGedCostParams)
    (hα0 : 0 < α) (hα1 : α < 1) (hs : Monotone s) :
    Monotone (runtimeUpper α s params hα1) := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha; exact le_rfl
    | succ b =>
      cases a with
      | zero =>
        rw [runtimeUpper, runtimeUpper]
        have hlt_b : ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊ < b + 1 := by
          have hpos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos b)
          exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
        have hbase : params.c₀ ≤ runtimeUpper α s params hα1 ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊ := by
          have h0 : runtimeUpper α s params hα1 0 = params.c₀ := by rw [runtimeUpper]
          rw [← h0]
          exact ih ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊ hlt_b (Nat.zero_le _)
        have hpow1 : 1 ≤ (b + 1) ^ s (b + 1) := Nat.one_le_pow _ _ (Nat.succ_pos b)
        have hpow2 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
        have hmul : params.c₀ ≤ (b + 1) ^ s (b + 1) * (2 ^ (b + 1) * (2 * params.c₀)) := by
          calc params.c₀ ≤ 1 * (1 * (2 * params.c₀)) := by omega
            _ ≤ (b + 1) ^ s (b + 1) * (2 ^ (b + 1) * (2 * params.c₀)) :=
              Nat.mul_le_mul hpow1 (Nat.mul_le_mul hpow2 le_rfl)
        calc
          params.c₀ ≤ (b + 1) ^ s (b + 1) * (2 ^ (b + 1) * (2 * params.c₀)) := hmul
          _ ≤ (b + 1) ^ s (b + 1) * (2 ^ (b + 1) *
                (2 * runtimeUpper α s params hα1 ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊)) := by gcongr
          _ ≤ _ := by
            have h1' : 2 ^ (b + 1) * (2 * runtimeUpper α s params hα1 ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊) ≤
                params.c₂ * (b + 1) ^ 3 +
                  2 ^ (b + 1) * (params.c₃ * (b + 1) ^ 2 +
                    2 * runtimeUpper α s params hα1 ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊) := by
              have := Nat.mul_le_mul_left (2 ^ (b + 1))
                (Nat.le_add_left (2 * runtimeUpper α s params hα1 ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊)
                  (params.c₃ * (b + 1) ^ 2))
              omega
            exact (Nat.mul_le_mul_left _ h1').trans (Nat.le_add_left _ _)
      | succ a =>
        rw [runtimeUpper, runtimeUpper]
        have hlt_b : ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊ < b + 1 := by
          have hpos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos b)
          exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
        have hfl_le : ⌊α * ((a + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊α * ((b + 1 : ℕ) : ℝ)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hα0.le)
        have hrec := ih _ hlt_b hfl_le
        have hs_le : s (a + 1) ≤ s (b + 1) := hs hab
        have hpow_s : (a + 1) ^ s (a + 1) ≤ (b + 1) ^ s (b + 1) :=
          (Nat.pow_le_pow_left hab _).trans (Nat.pow_le_pow_right (Nat.succ_pos b) hs_le)
        have hsq : (a + 1) ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left hab 2
        have hcb : (a + 1) ^ 3 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left hab 3
        have h2pow : 2 ^ (a + 1) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) hab
        gcongr

private lemma srGedTime_le_runtimeUpper {α : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hα0 : 0 < α) (hα1 : α < 1) (hs : Monotone s) :
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
      IsAlphaBalancedSeparable G α s →
      srGedTime (balancedSeparatorStrategy α s threshold) params s n G H ≤
        runtimeUpper α s params hα1 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H hG
    by_cases hn : threshold < n
    · have hn' : (balancedSeparatorStrategy α s threshold).threshold < n := hn
      cases n with
      | zero => omega
      | succ m =>
        rw [runtimeUpper]
        let split := (balancedSeparatorStrategy α s threshold).choose G hn
        have hspec := balancedSeparatorStrategy_spec hn hα1 hs hG
        have hlt := ncard_lt_of_nonemptySeparatorSplit split
        have hG₁ : IsAlphaBalancedSeparable (G.comap (fun i : Fin split.V₁.ncard ↦
            (finNcardEquiv split.V₁ i).1)) α s := by
          have he : (G.comap (fun i ↦ (finNcardEquiv split.V₁ i).1)) ≃g (G.induce split.V₁) :=
            { toEquiv := finNcardEquiv split.V₁, map_rel_iff' := Iff.rfl }
          exact (hG.induce split.V₁).of_iso he.symm
        have hG₂ : IsAlphaBalancedSeparable (G.comap (fun i : Fin split.V₂.ncard ↦
            (finNcardEquiv split.V₂ i).1)) α s := by
          have he : (G.comap (fun i ↦ (finNcardEquiv split.V₂ i).1)) ≃g (G.induce split.V₂) :=
            { toEquiv := finNcardEquiv split.V₂, map_rel_iff' := Iff.rfl }
          exact (hG.induce split.V₂).of_iso he.symm
        have hn₁_le : split.V₁.ncard ≤ ⌊α * ((m + 1 : ℕ) : ℝ)⌋₊ := Nat.le_floor hspec.2.1
        have hn₂_le : split.V₂.ncard ≤ ⌊α * ((m + 1 : ℕ) : ℝ)⌋₊ := Nat.le_floor hspec.2.2
        have hmono := runtimeUpper_mono params hα0 hα1 hs
        exact srGedTime_le_step (balancedSeparatorStrategy α s threshold) params s G H hn' hspec.1
          (fun H₁ ↦ (ih _ hlt.1 _ H₁ hG₁).trans (hmono hn₁_le))
          (fun H₂ ↦ (ih _ hlt.2 _ H₂ hG₂).trans (hmono hn₂_le))
    · have hn' : ¬ (balancedSeparatorStrategy α s threshold).threshold < n := hn
      rw [srGedTime_of_le (balancedSeparatorStrategy α s threshold) params s G H hn']
      have h0 : params.c₀ = runtimeUpper α s params hα1 0 := by rw [runtimeUpper]
      rw [h0]
      exact runtimeUpper_mono params hα0 hα1 hs (Nat.zero_le n)

/-- Unrolling the linear recurrence `runtimeUpper`: for every `n ≥ 1`, `runtimeUpper` is bounded
by `(c₀ + (d + 1) * C * n^3) * 2^(d + 1) * 2^(∑_{i=0}^d n_i) * ∏_{i=0}^d n_i^{s(n_i)}`. -/
private lemma runtimeUpper_unroll {α : ℝ} {s : ℕ → ℕ} (params : SrGedCostParams)
    (hα0 : 0 < α) (hα1 : α < 1) (hs : Monotone s) (n : ℕ) (hn : 1 ≤ n) :
    let d := recursionDepth α n
    let C := params.c₁ + params.c₂ + params.c₃
    (runtimeUpper α s params hα1 n : ℝ) ≤
      ((params.c₀ : ℝ) + ((d + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3) *
        (2 : ℝ) ^ (d + 1) *
        (2 : ℝ) ^ (∑ i ∈ Finset.range (d + 1), levelSize α n i) *
        separatorProd α s n := by
  let d := recursionDepth α n
  let C := params.c₁ + params.c₂ + params.c₃
  let b : ℕ → ℕ := fun m ↦ 2 * 2 ^ m * m ^ s m
  have hstep : ∀ (m : ℕ), 1 ≤ m →
      runtimeUpper α s params hα1 m ≤
        C * m ^ 3 * (m ^ s m * 2 ^ m) + b m * runtimeUpper α s params hα1 ⌊α * (m : ℝ)⌋₊ := by
    intro m hm
    cases m with
    | zero => omega
    | succ k =>
      rw [runtimeUpper]
      have hpow2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hsq_le_cb : (k + 1) ^ 2 ≤ (k + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
      have h1 : params.c₁ * (k + 1) ^ 2 * (k + 1) ^ s (k + 1) ≤
          params.c₁ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) := by
        have hmul1 : params.c₁ * (k + 1) ^ 2 ≤ params.c₁ * (k + 1) ^ 3 :=
          Nat.mul_le_mul_left _ hsq_le_cb
        have hmul2 := Nat.le_mul_of_pos_right ((k + 1) ^ s (k + 1)) (by omega : 0 < 2 ^ (k + 1))
        exact Nat.mul_le_mul hmul1 hmul2
      have h2 : (k + 1) ^ s (k + 1) * (params.c₂ * (k + 1) ^ 3) ≤
          params.c₂ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) := by
        have := Nat.le_mul_of_pos_right ((k + 1) ^ s (k + 1)) (by omega : 0 < 2 ^ (k + 1))
        calc (k + 1) ^ s (k + 1) * (params.c₂ * (k + 1) ^ 3)
          = params.c₂ * (k + 1) ^ 3 * (k + 1) ^ s (k + 1) := by ring
          _ ≤ params.c₂ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) :=
            Nat.mul_le_mul_left _ this
      have h3 : (k + 1) ^ s (k + 1) * (2 ^ (k + 1) * (params.c₃ * (k + 1) ^ 2)) ≤
          params.c₃ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) := by
        have hmul1 : params.c₃ * (k + 1) ^ 2 ≤ params.c₃ * (k + 1) ^ 3 :=
          Nat.mul_le_mul_left _ hsq_le_cb
        calc (k + 1) ^ s (k + 1) * (2 ^ (k + 1) * (params.c₃ * (k + 1) ^ 2))
          = (params.c₃ * (k + 1) ^ 2) * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) := by ring
          _ ≤ (params.c₃ * (k + 1) ^ 3) * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) :=
            Nat.mul_le_mul_right _ hmul1
      have h4 : (k + 1) ^ s (k + 1) * (2 ^ (k + 1) *
          (2 * runtimeUpper α s params hα1 ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊)) =
          b (k + 1) * runtimeUpper α s params hα1 ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊ := by
        dsimp only [b]; ring
      calc
        params.c₁ * (k + 1) ^ 2 * (k + 1) ^ s (k + 1) +
            (k + 1) ^ s (k + 1) * (params.c₂ * (k + 1) ^ 3 +
              2 ^ (k + 1) * (params.c₃ * (k + 1) ^ 2 +
                2 * runtimeUpper α s params hα1 ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊))
          = params.c₁ * (k + 1) ^ 2 * (k + 1) ^ s (k + 1) +
              (k + 1) ^ s (k + 1) * (params.c₂ * (k + 1) ^ 3) +
              (k + 1) ^ s (k + 1) * (2 ^ (k + 1) * (params.c₃ * (k + 1) ^ 2)) +
              (k + 1) ^ s (k + 1) * (2 ^ (k + 1) *
                (2 * runtimeUpper α s params hα1 ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊)) := by ring
        _ ≤ params.c₁ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) +
              params.c₂ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) +
              params.c₃ * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) +
              b (k + 1) * runtimeUpper α s params hα1 ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊ := by omega
        _ = C * (k + 1) ^ 3 * ((k + 1) ^ s (k + 1) * 2 ^ (k + 1)) +
              b (k + 1) * runtimeUpper α s params hα1 ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊ := by
            dsimp only [C]; ring
  have hlevel_ge_one : ∀ i ∈ Finset.range (d + 1), 1 ≤ levelSize α n i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hinv_gt : 1 < 1 / α := one_lt_one_div hα0 hα1
    have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
    have hi_le : (i : ℝ) ≤ Real.logb (1 / α) (n : ℝ) := by
      have h1 : (i : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp hi)
      have h2 : (d : ℝ) ≤ Real.logb (1 / α) (n : ℝ) := by
        apply Nat.floor_le
        rw [Real.logb]
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlog_pos.le
      exact h1.trans h2
    rw [Real.logb, le_div_iff₀ hlog_pos] at hi_le
    have hpow_le : (1 / α) ^ i ≤ (n : ℝ) := by
      have hlog_pow : Real.log ((1 / α) ^ i) ≤ Real.log (n : ℝ) := by
        rw [Real.log_pow]; exact hi_le
      exact (Real.log_le_log_iff (pow_pos (by positivity) i) (by positivity)).mp hlog_pow
    have h1_le : (1 : ℝ) ≤ α ^ i * (n : ℝ) := by
      rw [one_div, inv_pow] at hpow_le
      have hαi : (0 : ℝ) < α ^ i := pow_pos hα0 i
      calc (1 : ℝ) = α ^ i * (α ^ i)⁻¹ := (mul_inv_cancel₀ hαi.ne').symm
        _ ≤ α ^ i * (n : ℝ) := mul_le_mul_of_nonneg_left hpow_le hαi.le
    exact Nat.le_floor (by simpa using h1_le)
  have hlevel_top_zero : levelSize α n (d + 1) = 0 := by
    have hinv_gt : 1 < 1 / α := one_lt_one_div hα0 hα1
    have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
    have hd_lt : Real.logb (1 / α) (n : ℝ) < ((d + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    rw [Real.logb, div_lt_iff₀ hlog_pos] at hd_lt
    have hlt_pow : (n : ℝ) < (1 / α) ^ (d + 1) := by
      have hlog_lt : Real.log (n : ℝ) < Real.log ((1 / α) ^ (d + 1)) := by
        rw [Real.log_pow]; exact hd_lt
      exact (Real.log_lt_log_iff (by positivity) (pow_pos (by positivity) _)).mp hlog_lt
    have hlt1 : α ^ (d + 1) * (n : ℝ) < 1 := by
      rw [one_div, inv_pow] at hlt_pow
      have hαd : (0 : ℝ) < α ^ (d + 1) := pow_pos hα0 (d + 1)
      calc α ^ (d + 1) * (n : ℝ) < α ^ (d + 1) * (α ^ (d + 1))⁻¹ :=
            mul_lt_mul_of_pos_left hlt_pow hαd
        _ = 1 := mul_inv_cancel₀ hαd.ne'
    exact Nat.floor_eq_zero.mpr hlt1
  have hlevel_le_n : ∀ i, levelSize α n i ≤ n := by
    intro i
    have hαi : α ^ i ≤ 1 := pow_le_one₀ hα0.le hα1.le
    have : α ^ i * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le this
  have hlevel_step : ∀ i, ⌊α * (levelSize α n i : ℝ)⌋₊ ≤ levelSize α n (i + 1) := by
    intro i
    apply Nat.floor_mono
    have h1 : (levelSize α n i : ℝ) ≤ α ^ i * (n : ℝ) := Nat.floor_le (by positivity)
    calc α * (levelSize α n i : ℝ) ≤ α * (α ^ i * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hα0.le
      _ = α ^ (i + 1) * (n : ℝ) := by rw [pow_succ']; ring
  have hb_ge_one : ∀ i ∈ Finset.range (d + 1), 1 ≤ b (levelSize α n i) := by
    intro i hi
    have h1 := hlevel_ge_one i hi
    have h2 : 1 ≤ 2 ^ levelSize α n i := Nat.one_le_two_pow
    have h3 : 1 ≤ levelSize α n i ^ s (levelSize α n i) := Nat.one_le_pow _ _ (by omega)
    dsimp only [b]
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ 2 * 2 ^ levelSize α n i * levelSize α n i ^ s (levelSize α n i) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
  have htail : ∀ (k : ℕ), k ≤ d + 1 →
      runtimeUpper α s params hα1 (levelSize α n (d + 1 - k)) ≤
        (params.c₀ + k * (C * n ^ 3)) *
          ∏ j ∈ Finset.Ico (d + 1 - k) (d + 1), b (levelSize α n j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hlevel_top_zero, zero_mul, add_zero, Finset.Ico_self,
        Finset.prod_empty, mul_one]
      rw [runtimeUpper]
    | succ k ih =>
      intro hk
      let idx := d + 1 - (k + 1)
      have hidx_lt : idx < d + 1 := by omega
      have hidx_succ : idx + 1 = d + 1 - k := by omega
      have hni_ge1 : 1 ≤ levelSize α n idx :=
        hlevel_ge_one idx (Finset.mem_range.mpr hidx_lt)
      have hni_le_n : levelSize α n idx ≤ n := hlevel_le_n idx
      have hrec : runtimeUpper α s params hα1 ⌊α * (levelSize α n idx : ℝ)⌋₊ ≤
          (params.c₀ + k * (C * n ^ 3)) *
            ∏ j ∈ Finset.Ico (idx + 1) (d + 1), b (levelSize α n j) := by
        calc
          runtimeUpper α s params hα1 ⌊α * (levelSize α n idx : ℝ)⌋₊
            ≤ runtimeUpper α s params hα1 (levelSize α n (idx + 1)) :=
              runtimeUpper_mono params hα0 hα1 hs (hlevel_step idx)
          _ = runtimeUpper α s params hα1 (levelSize α n (d + 1 - k)) := by rw [hidx_succ]
          _ ≤ (params.c₀ + k * (C * n ^ 3)) *
                ∏ j ∈ Finset.Ico (d + 1 - k) (d + 1), b (levelSize α n j) := ih (by omega)
          _ = (params.c₀ + k * (C * n ^ 3)) *
                ∏ j ∈ Finset.Ico (idx + 1) (d + 1), b (levelSize α n j) := by rw [hidx_succ]
      have hprod_split :
          ∏ j ∈ Finset.Ico idx (d + 1), b (levelSize α n j) =
            b (levelSize α n idx) * ∏ j ∈ Finset.Ico (idx + 1) (d + 1), b (levelSize α n j) := by
        have hico : Finset.Ico idx (d + 1) = insert idx (Finset.Ico (idx + 1) (d + 1)) := by
          ext j
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hico, Finset.prod_insert (by simp)]
      have hprod_ge1 : 1 ≤ ∏ j ∈ Finset.Ico (idx + 1) (d + 1), b (levelSize α n j) := by
        apply Finset.one_le_prod
        intro j hj
        exact hb_ge_one j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      have ha_le :
          C * levelSize α n idx ^ 3 * (levelSize α n idx ^ s (levelSize α n idx) *
              2 ^ levelSize α n idx) ≤
            (C * n ^ 3) * ∏ j ∈ Finset.Ico idx (d + 1), b (levelSize α n j) := by
        rw [hprod_split]
        have hcb : levelSize α n idx ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hni_le_n 3
        have h1 : levelSize α n idx ^ s (levelSize α n idx) * 2 ^ levelSize α n idx ≤
            b (levelSize α n idx) := by
          dsimp only [b]
          calc
            levelSize α n idx ^ s (levelSize α n idx) * 2 ^ levelSize α n idx
              = 1 * (2 ^ levelSize α n idx * levelSize α n idx ^ s (levelSize α n idx)) := by ring
            _ ≤ 2 * (2 ^ levelSize α n idx * levelSize α n idx ^ s (levelSize α n idx)) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = 2 * 2 ^ levelSize α n idx * levelSize α n idx ^ s (levelSize α n idx) := by ring
        have h2 : b (levelSize α n idx) ≤
            b (levelSize α n idx) * ∏ j ∈ Finset.Ico (idx + 1) (d + 1), b (levelSize α n j) :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left C hcb) (h1.trans h2)
      have hstep_idx := hstep (levelSize α n idx) hni_ge1
      calc
        runtimeUpper α s params hα1 (levelSize α n idx)
          ≤ C * levelSize α n idx ^ 3 * (levelSize α n idx ^ s (levelSize α n idx) *
                2 ^ levelSize α n idx) +
              b (levelSize α n idx) * runtimeUpper α s params hα1 ⌊α * (levelSize α n idx : ℝ)⌋₊ :=
            hstep_idx
        _ ≤ (C * n ^ 3) * ∏ j ∈ Finset.Ico idx (d + 1), b (levelSize α n j) +
              b (levelSize α n idx) * ((params.c₀ + k * (C * n ^ 3)) *
                ∏ j ∈ Finset.Ico (idx + 1) (d + 1), b (levelSize α n j)) :=
            Nat.add_le_add ha_le (Nat.mul_le_mul_left _ hrec)
        _ = (params.c₀ + (k + 1) * (C * n ^ 3)) *
              ∏ j ∈ Finset.Ico idx (d + 1), b (levelSize α n j) := by
            rw [hprod_split]; ring
  have hmain := htail (d + 1) le_rfl
  simp only [Nat.sub_self, levelSize, pow_zero, one_mul, Nat.floor_natCast,
    Nat.Ico_zero_eq_range] at hmain
  have hprod_eq :
      ((∏ j ∈ Finset.range (d + 1), b (levelSize α n j) : ℕ) : ℝ) =
        (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (∑ i ∈ Finset.range (d + 1), levelSize α n i) *
          separatorProd α s n := by
    push_cast [b, separatorProd]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum]
  have hmain_r : (runtimeUpper α s params hα1 n : ℝ) ≤
      (((params.c₀ + (d + 1) * (C * n ^ 3)) *
        ∏ j ∈ Finset.range (d + 1), b (levelSize α n j) : ℕ) : ℝ) := by
    exact_mod_cast hmain
  rw [Nat.cast_mul, hprod_eq] at hmain_r
  refine hmain_r.trans_eq ?_
  dsimp only [d, C]
  push_cast
  ring

/-- **Theorem `thm:runtime` (uniform form)** (`main.tex:525-535`): for any non-decreasing
`s : ℕ → ℕ`, `α ∈ (0, 1)` (in particular `α ∈ [1/2, 1)`), and cost parameters `params`, there
exist constants `M > 0` and polynomial degree `k : ℕ` (depending only on `α` and `params`) such
that for every `n ≥ 1` and all graphs `G, H` on `Fin n` with `G` `(α, s)`-balanced-separable,
`srGedTime` is bounded by
`M * n^k * (2 ^ (n / (1 - α)) * ∏_{i=0}^d n_i^{s(n_i)})`. -/
theorem srGedTime_runtime_uniform {α : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hα0 : 0 < α) (hα1 : α < 1) (hs : Monotone s) :
    ∃ (M : ℝ) (k : ℕ), 0 < M ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (G H : SimpleGraph (Fin n)),
          IsAlphaBalancedSeparable G α s →
          (srGedTime (balancedSeparatorStrategy α s threshold) params s n G H : ℝ) ≤
            M * (n : ℝ) ^ k *
              ((2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n) := by
  let C : ℕ := params.c₁ + params.c₂ + params.c₃
  let p : ℕ := ⌈Real.logb (1 / α) 2⌉₊
  let invLog : ℝ := 1 / Real.log (1 / α)
  have hinv_gt : 1 < 1 / α := one_lt_one_div hα0 hα1
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
  have hinvLog_pos : 0 < invLog := by positivity
  have hc0_pos : (0 : ℝ) < (params.c₀ : ℝ) := Nat.cast_pos.mpr (by have := params.hc₀; omega)
  let M : ℝ := 2 * ((params.c₀ : ℝ) + (invLog + 1) * (C : ℝ))
  have hM_pos : 0 < M := by positivity
  refine ⟨M, p + 4, hM_pos, fun n hn G H hG ↦ ?_⟩
  have h1 : (srGedTime (balancedSeparatorStrategy α s threshold) params s n G H : ℝ) ≤
      (runtimeUpper α s params hα1 n : ℝ) := by
    exact_mod_cast srGedTime_le_runtimeUpper params hα0 hα1 hs n G H hG
  have h2 := runtimeUpper_unroll params hα0 hα1 hs n hn
  have hsum_geo :
      ((∑ i ∈ Finset.range (recursionDepth α n + 1), levelSize α n i : ℕ) : ℝ) ≤
        (1 / (1 - α)) * (n : ℝ) := by
    have hterm : ∀ i ∈ Finset.range (recursionDepth α n + 1),
        (levelSize α n i : ℝ) ≤ α ^ i * (n : ℝ) := fun i _ ↦ Nat.floor_le (by positivity)
    have hpow_nn : 0 ≤ α ^ (recursionDepth α n + 1) := pow_nonneg hα0.le _
    calc
      ((∑ i ∈ Finset.range (recursionDepth α n + 1), levelSize α n i : ℕ) : ℝ)
        = ∑ i ∈ Finset.range (recursionDepth α n + 1), (levelSize α n i : ℝ) := by push_cast; rfl
      _ ≤ ∑ i ∈ Finset.range (recursionDepth α n + 1), α ^ i * (n : ℝ) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (recursionDepth α n + 1), α ^ i) * (n : ℝ) := by
            rw [Finset.sum_mul]
      _ = ((1 - α ^ (recursionDepth α n + 1)) / (1 - α)) * (n : ℝ) := by
            rw [geom_sum_eq hα1.ne]
            have hne : α - 1 ≠ 0 := by linarith
            have hne' : 1 - α ≠ 0 := by linarith
            congr 1
            field_simp
            ring
      _ ≤ (1 / (1 - α)) * (n : ℝ) := by
            have hdiv : (1 - α ^ (recursionDepth α n + 1)) / (1 - α) ≤ 1 / (1 - α) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
  have h2pow_sum :
      (2 : ℝ) ^ (∑ i ∈ Finset.range (recursionDepth α n + 1), levelSize α n i) ≤
        (2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum_geo
  have hd_le_log : (recursionDepth α n : ℝ) ≤ Real.logb (1 / α) (n : ℝ) := by
    apply Nat.floor_le
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlog_pos.le
  have h2pow_d : (2 : ℝ) ^ (recursionDepth α n + 1) ≤ 2 * (n : ℝ) ^ p := by
    rw [pow_succ', ← Real.rpow_natCast (2 : ℝ) (recursionDepth α n)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_bound : (recursionDepth α n : ℝ) * Real.log 2 ≤ (p : ℝ) * Real.log (n : ℝ) := by
      have hp_ge : Real.logb (1 / α) 2 ≤ (p : ℝ) := Nat.le_ceil _
      rw [Real.logb, div_le_iff₀ hlog_pos] at hp_ge
      rw [Real.logb] at hd_le_log
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      calc
        (recursionDepth α n : ℝ) * Real.log 2
          ≤ (Real.log (n : ℝ) / Real.log (1 / α)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hd_le_log hlog2_pos.le
        _ ≤ (Real.log (n : ℝ) / Real.log (1 / α)) * ((p : ℝ) * Real.log (1 / α)) :=
            mul_le_mul_of_nonneg_left hp_ge (div_nonneg hlogn_nn hlog_pos.le)
        _ = (p : ℝ) * Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
    have hrpow : (2 : ℝ) ^ (recursionDepth α n : ℝ) ≤ (n : ℝ) ^ p := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.rpow_natCast (n : ℝ) p,
        Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hd_le_n : ((recursionDepth α n + 1 : ℕ) : ℝ) ≤ (invLog + 1) * (n : ℝ) := by
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ))
      linarith
    have hd_r : (recursionDepth α n : ℝ) ≤ invLog * (n : ℝ) := by
      calc (recursionDepth α n : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 / α) := hd_le_log
        _ = invLog * Real.log (n : ℝ) := by dsimp only [invLog]; ring
        _ ≤ invLog * (n : ℝ) := mul_le_mul_of_nonneg_left hlogn_le hinvLog_pos.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith
  have hpoly :
      ((params.c₀ : ℝ) + ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3) *
          (2 : ℝ) ^ (recursionDepth α n + 1) ≤
        M * (n : ℝ) ^ (p + 4) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    have hpref :
        (params.c₀ : ℝ) + ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3 ≤
          ((params.c₀ : ℝ) + (invLog + 1) * (C : ℝ)) * (n : ℝ) ^ 4 := by
      have hterm1 : (params.c₀ : ℝ) ≤ (params.c₀ : ℝ) * (n : ℝ) ^ 4 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hn4
      have hterm2 : ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3 ≤
          (invLog + 1) * (C : ℝ) * (n : ℝ) ^ 4 := by
        calc
          ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3
            ≤ ((invLog + 1) * (n : ℝ)) * (C : ℝ) * (n : ℝ) ^ 3 := by gcongr
          _ = (invLog + 1) * (C : ℝ) * (n : ℝ) ^ 4 := by ring
      linarith
    calc
      ((params.c₀ : ℝ) + ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3) *
          (2 : ℝ) ^ (recursionDepth α n + 1)
        ≤ (((params.c₀ : ℝ) + (invLog + 1) * (C : ℝ)) * (n : ℝ) ^ 4) * (2 * (n : ℝ) ^ p) :=
          mul_le_mul hpref h2pow_d (by positivity) (by positivity)
      _ = M * (n : ℝ) ^ (p + 4) := by dsimp only [M]; rw [pow_add]; ring
  have hsep_nn : 0 ≤ separatorProd α s n := by
    unfold separatorProd
    exact Finset.prod_nonneg (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
  calc
    (srGedTime (balancedSeparatorStrategy α s threshold) params s n G H : ℝ)
      ≤ ((params.c₀ : ℝ) + ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3) *
          (2 : ℝ) ^ (recursionDepth α n + 1) *
          (2 : ℝ) ^ (∑ i ∈ Finset.range (recursionDepth α n + 1), levelSize α n i) *
          separatorProd α s n := h1.trans h2
    _ ≤ (M * (n : ℝ) ^ (p + 4)) * (2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n := by
        have hmul1 :
            ((params.c₀ : ℝ) + ((recursionDepth α n + 1 : ℕ) : ℝ) * (C : ℝ) * (n : ℝ) ^ 3) *
              (2 : ℝ) ^ (recursionDepth α n + 1) *
              (2 : ℝ) ^ (∑ i ∈ Finset.range (recursionDepth α n + 1), levelSize α n i) ≤
            (M * (n : ℝ) ^ (p + 4)) * (2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) :=
          mul_le_mul hpoly h2pow_sum (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hmul1 hsep_nn
    _ = M * (n : ℝ) ^ (p + 4) * ((2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n) := by
        ring

/-- **Theorem `thm:runtime` (`O*` form)** (`main.tex:525-535`): for any sequence of pairs
`(G n, H n)` on `Fin n` where `G n` is `(α, s)`-balanced-separable (`α ∈ [1/2, 1)`, `Monotone s`),
`srGedTime` runs in `O*(2 ^ (n / (1 - α)) * ∏_{i=0}^d n_i^{s(n_i)})`. -/
theorem srGedTime_isBigOStar {α : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) (hs : Monotone s)
    (G H : ∀ n : ℕ, SimpleGraph (Fin n)) (hG : ∀ n, IsAlphaBalancedSeparable (G n) α s) :
    IsBigOStar
      (fun n ↦ (srGedTime (balancedSeparatorStrategy α s threshold) params s n (G n) (H n) : ℝ))
      (fun n ↦ (2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨M, k, _, hbound⟩ :=
    srGedTime_runtime_uniform (threshold := threshold) params hα0 hα_hi hs
  refine ⟨k, IsBigO.of_bound M ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnn : 0 ≤ (srGedTime (balancedSeparatorStrategy α s threshold) params s n (G n) (H n) : ℝ) :=
    Nat.cast_nonneg _
  have hsep_nn : 0 ≤ separatorProd α s n :=
    Finset.prod_nonneg (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
  have hrhs_nn : 0 ≤ (n : ℝ) ^ k * ((2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n) :=
    by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrhs_nn]
  calc
    (srGedTime (balancedSeparatorStrategy α s threshold) params s n (G n) (H n) : ℝ)
      ≤ M * (n : ℝ) ^ k * ((2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n) :=
        hbound n hn (G n) (H n) (hG n)
    _ = M * ((n : ℝ) ^ k * ((2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s n)) := by ring

/-! ### 3. Exponential-Time Theorem and Corollaries (`thm:exptime`, `main.tex:600-644`) -/

/-- **Theorem `thm:exptime`** (`main.tex:600-633`): for every `ε > 0`, `β ∈ (0, 1)`, and
non-decreasing `s : ℕ → ℕ` with `s(n) = o(n / (log n)^2)`, there is a balanced separator
configuration `(α, s')` of `SR-GED` (from repaired `lemma:balance-sep`) that computes `GED` in
`O*((4 + ε)^n)` time and polynomial (`O(n^2 log n)`) space on every family of `(β, s)`-separable
graphs. -/
theorem srGedTime_expTime {ε β : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : Monotone s)
    (hs_o : (fun n : ℕ ↦ (s n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        IsAlphaBalancedSeparable G β s → IsAlphaBalancedSeparable G α s') ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, IsAlphaBalancedSeparable (G n) β s) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  let lam : ℝ := (1 / 2) * Real.logb 2 ((4 + ε) / 4)
  have hlam : 0 < lam := by
    have hgt1 : 1 < (4 + ε) / 4 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlognum : 0 < Real.log ((4 + ε) / 4) := Real.log_pos hgt1
    dsimp only [lam]
    rw [Real.logb]
    positivity
  let μ : ℝ := 1 / 2 - 1 / (2 + lam)
  have hμ0 : 0 < μ := by
    dsimp only [μ]
    have h2lam : 2 < 2 + lam := by linarith
    have : 1 / (2 + lam) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h2lam
    linarith
  let α : ℝ := 1 / 2 + μ
  have hα_lo : 1 / 2 < α := by dsimp only [α]; linarith
  have hα_hi : α < 1 := by
    dsimp only [α, μ]
    have : 0 < 1 / (2 + lam) := by positivity
    linarith
  have hα0 : 0 < α := by linarith
  have h1subα : 1 / (1 - α) = 2 + lam := by
    dsimp only [α, μ]
    have hne : 2 + lam ≠ 0 := by linarith
    field_simp
    ring
  let cμ : ℕ := rebalanceFactor β μ
  let s' : ℕ → ℕ := fun n ↦ cμ * s n
  have hs' : Monotone s' := fun a b hab ↦ Nat.mul_le_mul_left cμ (hs hab)
  have hrebal : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsAlphaBalancedSeparable G β s → IsAlphaBalancedSeparable G α s' :=
    fun _ _ hG ↦ isAlphaBalancedSeparable_rebalance hμ0 hβ0 hβ1 hs hG
  refine ⟨α, s', hα_lo, hα_hi, hs', hrebal, fun G H hG ↦ ⟨?_, ?_⟩⟩
  · have hrt := srGedTime_isBigOStar (threshold := threshold) params hα_lo.le hα_hi hs' G H
      (fun n ↦ hrebal n (G n) (hG n))
    have hbound :
        ∀ᶠ n : ℕ in atTop,
          (2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s' n ≤ (4 + ε) ^ n := by
      have hinv_gt : 1 < 1 / α := one_lt_one_div hα0 hα_hi
      have hlog_inv_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let K : ℝ := ((cμ : ℝ) + 1) * (1 / Real.log (1 / α) + 1) / Real.log 2
      have hK_pos : 0 < K := by positivity
      have hsmall : ∀ᶠ n : ℕ in atTop,
          ‖(s n : ℝ)‖ ≤ (lam / K) * ‖(n : ℝ) / (Real.log (n : ℝ)) ^ 2‖ :=
        hs_o.bound (div_pos hlam hK_pos)
      filter_upwards [hsmall, eventually_ge_atTop 3] with n hn hn3
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
        have h3 : Real.exp 1 < (n : ℝ) := by
          have := Real.exp_one_lt_d9
          have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hsn_le : (s n : ℝ) ≤ (lam / K) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (by positivity)] at hn
        exact hn
      have hprod_le : separatorProd α s' n ≤ (2 : ℝ) ^ (lam * (n : ℝ)) := by
        have hni_le : ∀ i ∈ Finset.range (recursionDepth α n + 1),
            ((levelSize α n i : ℝ) ^ (s' (levelSize α n i))) ≤ (n : ℝ) ^ (s' n) := by
          intro i _
          have hle_n : levelSize α n i ≤ n := by
            have : α ^ i * (n : ℝ) ≤ (n : ℝ) :=
              mul_le_of_le_one_left hn_pos.le (pow_le_one₀ hα0.le hα_hi.le)
            exact Nat.floor_le_of_le this
          have hle_r : (levelSize α n i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
          have hs'_le : s' (levelSize α n i) ≤ s' n := hs' hle_n
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          calc
            (levelSize α n i : ℝ) ^ s' (levelSize α n i)
              ≤ (n : ℝ) ^ s' (levelSize α n i) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hle_r _
            _ ≤ (n : ℝ) ^ s' n := pow_le_pow_right₀ hn1 hs'_le
        have hstep1 : separatorProd α s' n ≤ ((n : ℝ) ^ s' n) ^ (recursionDepth α n + 1) := by
          unfold separatorProd
          calc
            ∏ i ∈ Finset.range (recursionDepth α n + 1),
                (levelSize α n i : ℝ) ^ s' (levelSize α n i)
              ≤ ∏ _i ∈ Finset.range (recursionDepth α n + 1), (n : ℝ) ^ s' n := by
                gcongr with i hi
                exact hni_le i hi
            _ = ((n : ℝ) ^ s' n) ^ (recursionDepth α n + 1) := by
                rw [Finset.prod_const, Finset.card_range]
        have hd_le : ((recursionDepth α n + 1 : ℕ) : ℝ) ≤
            (1 / Real.log (1 / α) + 1) * Real.log (n : ℝ) := by
          have hd : (recursionDepth α n : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 / α) := by
            apply Nat.floor_le
            rw [Real.logb]
            exact div_nonneg hlogn_pos.le hlog_inv_pos.le
          push_cast
          have : (1 / Real.log (1 / α)) * Real.log (n : ℝ) = Real.log (n : ℝ) / Real.log (1 / α) :=
            by ring
          nlinarith
        have hexp_le :
            ((recursionDepth α n + 1 : ℕ) : ℝ) * (s' n : ℝ) * Real.log (n : ℝ) ≤
              lam * (n : ℝ) * Real.log 2 := by
          have hs'_r : (s' n : ℝ) = (cμ : ℝ) * (s n : ℝ) := by dsimp only [s']; push_cast; rfl
          have hcμ_le : (cμ : ℝ) ≤ (cμ : ℝ) + 1 := by linarith
          calc
            ((recursionDepth α n + 1 : ℕ) : ℝ) * (s' n : ℝ) * Real.log (n : ℝ)
              ≤ ((1 / Real.log (1 / α) + 1) * Real.log (n : ℝ)) *
                  (((cμ : ℝ) + 1) * (s n : ℝ)) * Real.log (n : ℝ) := by
                rw [hs'_r]
                gcongr
            _ = (((cμ : ℝ) + 1) * (1 / Real.log (1 / α) + 1)) * (s n : ℝ) *
                  (Real.log (n : ℝ)) ^ 2 := by ring
            _ ≤ (((cμ : ℝ) + 1) * (1 / Real.log (1 / α) + 1)) *
                  ((lam / K) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) *
                  (Real.log (n : ℝ)) ^ 2 := by
                gcongr
            _ = lam * (n : ℝ) * Real.log 2 := by
                dsimp only [K]
                have hne1 : ((cμ : ℝ) + 1) ≠ 0 := by positivity
                have hne2 : (1 / Real.log (1 / α) + 1) ≠ 0 := by positivity
                field_simp [hne1, hne2, hlogn_pos.ne', hlog2_pos.ne']
        have hstep2 : ((n : ℝ) ^ s' n) ^ (recursionDepth α n + 1) ≤ (2 : ℝ) ^ (lam * (n : ℝ)) := by
          rw [← pow_mul, ← Real.rpow_natCast (n : ℝ), Real.rpow_def_of_pos hn_pos,
            Real.rpow_def_of_pos (by norm_num)]
          apply Real.exp_le_exp.mpr
          push_cast at hexp_le ⊢
          linarith
        exact hstep1.trans hstep2
      have h4eps : (2 : ℝ) ^ ((2 + 2 * lam) * (n : ℝ)) = (4 + ε) ^ n := by
        have h2lam : (2 : ℝ) ^ (2 * lam) = (4 + ε) / 4 := by
          have h2l : 2 * lam = Real.logb 2 ((4 + ε) / 4) := by dsimp only [lam]; ring
          rw [h2l, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        have hbase : (2 : ℝ) ^ (2 + 2 * lam) = 4 + ε := by
          rw [Real.rpow_add (by norm_num), Real.rpow_two, h2lam]
          ring
        rw [← Real.rpow_natCast (4 + ε) n, ← hbase, ← Real.rpow_mul (by norm_num)]
      calc
        (2 : ℝ) ^ ((1 / (1 - α)) * (n : ℝ)) * separatorProd α s' n
          ≤ (2 : ℝ) ^ ((2 + lam) * (n : ℝ)) * (2 : ℝ) ^ (lam * (n : ℝ)) := by
            rw [h1subα]
            exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (2 : ℝ) ^ ((2 + 2 * lam) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ = (4 + ε) ^ n := h4eps
    rcases hrt with ⟨k, hk⟩
    refine ⟨k, hk.trans (IsBigO.of_bound 1 ?_)⟩
    filter_upwards [hbound, eventually_ge_atTop 1] with n hbn _
    have hsep_nn : 0 ≤ separatorProd α s' n :=
      Finset.prod_nonneg (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbn (by positivity)
  · refine ⟨3, IsBigO.of_bound (2 * (params.cMem : ℝ)) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsp := srGedSpace_general_bound (balancedSeparatorStrategy α s' threshold) params n
      (G n) (H n)
    have hspr : (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) : ℝ) ≤
        (params.cMem : ℝ) * ((n : ℝ) ^ 3 + 1) := by exact_mod_cast hsp
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    nlinarith

/-- Helper: any function `s : ℕ → ℕ` with `s(n) = O(n^(1 - δ))` (`δ > 0`) is dominated by a
monotone function `sMono(n) = o(n / (log n)^2)`. -/
private lemma exists_monotone_littleO_of_sublinear {s : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hs : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ))) :
    ∃ sMono : ℕ → ℕ, Monotone sMono ∧ (∀ n, s n ≤ sMono n) ∧
      (fun n : ℕ ↦ (sMono n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  let sMono : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup s
  have hmono : Monotone sMono := fun a b hab ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
  have hle : ∀ n, s n ≤ sMono n := fun n ↦
    Finset.le_sup (f := s) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_lt1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have h1sub_pos : 0 < 1 - δ' := by linarith
  have hs_O' : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ')) := by
    refine hs.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  obtain ⟨C, hC⟩ := hs_O'.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let M : ℝ := max (max C 1) ((sMono N₀ : ℝ) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : (0 : ℝ) < (sMono N₀ : ℝ) + 1)
    (le_max_right _ _)
  have hsMono_O : (fun n : ℕ ↦ (sMono n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ')) := by
    refine IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hsup_le : ∀ k ∈ Finset.range (n + 1), (s k : ℝ) ≤ M * (n : ℝ) ^ (1 - δ') := by
      intro k hk
      have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkN : N₀ ≤ k
      · have h1 := hN₀ k hkN
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at h1
        have hC_le_M : C ≤ M := (le_max_left C 1).trans (le_max_left _ _)
        have hpow : (k : ℝ) ^ (1 - δ') ≤ (n : ℝ) ^ (1 - δ') :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk_le_n) h1sub_pos.le
        calc (s k : ℝ) ≤ C * (k : ℝ) ^ (1 - δ') := h1
          _ ≤ M * (n : ℝ) ^ (1 - δ') :=
            mul_le_mul hC_le_M hpow (by positivity) hM_pos.le
      · have h1 : s k ≤ sMono N₀ :=
          Finset.le_sup (f := s) (Finset.mem_range.mpr (by omega))
        have h1r : (s k : ℝ) ≤ (sMono N₀ : ℝ) := by exact_mod_cast h1
        have h2 : (sMono N₀ : ℝ) ≤ M :=
          (by linarith : (sMono N₀ : ℝ) ≤ (sMono N₀ : ℝ) + 1).trans (le_max_right _ _)
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ') := Real.one_le_rpow hn1 h1sub_pos.le
        nlinarith
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1)) hne s
    have hcast : (sMono n : ℝ) = (s k : ℝ) := by
      dsimp only [sMono]
      exact_mod_cast hkeq
    rw [hcast]
    exact hsup_le k hk
  have hpow_littleO :
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ')) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    have hlog := isLittleO_log_rpow_atTop (show 0 < δ' / 2 by positivity)
    have hlog_nat : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (δ' / 2)) :=
      hlog.comp_tendsto tendsto_natCast_atTop_atTop
    have hlog_sq : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ') := by
      have hmul := hlog_nat.mul hlog_nat
      refine hmul.congr' ?_ ?_
      · filter_upwards with n; ring
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
        congr 1; ring
    rw [isLittleO_iff] at hlog_sq ⊢
    intro c hc
    filter_upwards [hlog_sq hc, eventually_ge_atTop 3] with n hn hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact Real.log_pos this
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn ⊢
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - δ') * (n : ℝ) ^ δ' := by
      rw [← Real.rpow_add hn_pos]
      simp
    rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogn_pos 2)]
    calc
      (n : ℝ) ^ (1 - δ') * (Real.log (n : ℝ)) ^ 2
        ≤ (n : ℝ) ^ (1 - δ') * (c * (n : ℝ) ^ δ') :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = c * ((n : ℝ) ^ (1 - δ') * (n : ℝ) ^ δ') := by ring
      _ = c * (n : ℝ) := by rw [← hsplit]
  exact ⟨sMono, hmono, hle, hsMono_O.trans_isLittleO hpow_littleO⟩

/-- **Corollary** (`main.tex:635-638`): for any `ε > 0`, `β ∈ (0, 1)`, `δ > 0`, and separator bound
`s(n) = O(n^(1 - δ))`, `SR-GED` computes `GED` in `O*((4 + ε)^n)` time and polynomial space on
every family of `(β, s)`-balanced-separable graphs. -/
theorem srGedTime_expTime_of_sublinear {ε β δ : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (hs : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ))) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        IsAlphaBalancedSeparable G β s → IsAlphaBalancedSeparable G α s') ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, IsAlphaBalancedSeparable (G n) β s) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  obtain ⟨sMono, hmono, hle, hsMono_o⟩ := exists_monotone_littleO_of_sublinear hδ hs
  obtain ⟨α, s', hα_lo, hα_hi, hs', hrebal, hres⟩ :=
    srGedTime_expTime (threshold := threshold) params hε hβ0 hβ1 hmono hsMono_o
  refine ⟨α, s', hα_lo, hα_hi, hs',
    fun n G hG ↦ hrebal n G (hG.mono_s hle),
    fun G H hG ↦ hres G H (fun n ↦ (hG n).mono_s hle)⟩

/-- **Corollary** (`main.tex:642-644`): if `𝒞` is a hereditary graph class in which every graph
admits a strictly sublinear `β`-separator (`β ∈ (0, 1)`), then for every `ε > 0`, `SR-GED` computes
`GED(G, H)` in `O*((4 + ε)^n)` time and polynomial space for all `G ∈ 𝒞`. -/
theorem srGedTime_expTime_hereditary {𝒞 : ∀ {X : Type}, SimpleGraph X → Prop}
    {ε β : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hher : IsHereditaryClass 𝒞)
    (hsub : IsStrictlySublinear (fun n : ℕ ↦ (s n : ℝ)))
    (hsep : ∀ {X : Type} (G : SimpleGraph X), 𝒞 G →
      ∃ S : Set X, IsAlphaSeparator G β S ∧ S.ncard ≤ s (Nat.card X)) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, 𝒞 (G n)) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  have hcls : IsClassAlphaBalancedSeparable 𝒞 β s :=
    isClassAlphaBalancedSeparable_of_hereditary hher hsep
  rcases hsub with ⟨δ, hδ, -, hsO⟩
  obtain ⟨α, s', hα_lo, hα_hi, hs', -, hres⟩ :=
    srGedTime_expTime_of_sublinear (threshold := threshold) params hε hβ0 hβ1 hδ hsO
  exact ⟨α, s', hα_lo, hα_hi, hs', fun G H hG ↦ hres G H (fun n ↦ hcls.apply (G n) (hG n))⟩

end RuntimeAnalysis

end Papers.arxiv_2608_04583
