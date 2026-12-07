module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Shared Definitions and Carrier Bridges for `arXiv:2610.39637v1`

This module records the standing set, sumset, and asymptotic density conventions from Section 1
(`sections/intro.tex`) and Section 7 (`sections/kr.tex`) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), bridging
them directly to canonical `Mathlib` and `PaperLib` carriers:

* Pointwise sumsets `B + C` (`Set.instAdd`), restricted sumsets `Set.restrictedAdd B B`, and
  discrete abelian Følner sequences and upper Banach density (`AddCommGroup.IsFolnerSeq`,
  `AddCommGroup.upperBanachDensity`).
* Upper natural density `Dynamics.upperNaturalDensity` and interval upper Banach density
  `Dynamics.upperBanachDensityNat` on `ℕ`.
* Harmonic upper and lower logarithmic densities (`upperHarmonicLogDensity`,
  `lowerHarmonicLogDensity`) and positive-start lower Banach density (`lowerBanachDensityNat`).

## Main declarations

* `Papers.arxiv_2610_39637.posNatSet`, `Papers.arxiv_2610_39637.primeNatSet`,
  `Papers.arxiv_2610_39637.primeIntSet`: standing sets `ℕ_{≥ 1}` and prime sets in `ℕ` and `ℤ`.
* `Papers.arxiv_2610_39637.sumset`, `Papers.arxiv_2610_39637.sumset_eq_add`: bridge to
  pointwise `B + C`.
* `Papers.arxiv_2610_39637.harmonicPrefixSum`,
  `Papers.arxiv_2610_39637.upperHarmonicLogDensity`,
  `Papers.arxiv_2610_39637.lowerHarmonicLogDensity`: harmonic logarithmic densities.
* `Papers.arxiv_2610_39637.minPosNatIntervalCount`,
  `Papers.arxiv_2610_39637.lowerBanachDensityNat`: lower Banach density on `ℕ_{≥ 1}`.

## Source correspondence

* `sections/intro.tex` (Section 1, lines 54–71):
  standing conventions for `ℕ = {1, 2, ...}`, primes `ℙ`, sumsets, natural/Banach densities, and
  harmonic logarithmic densities.
* `sections/kr.tex` (Section 7, lines 13–18):
  lower Banach density `d_*(A)`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise

namespace Papers.arxiv_2610_39637

/-- The positive integers `{1, 2, 3, ...}`, denoted `\mathbb{N}` in `arXiv:2610.39637v1`. -/
@[expose]
def posNatSet : Set ℕ :=
  Set.Ici 1

lemma posNatSet_def : posNatSet = Set.Ici 1 :=
  rfl

@[simp, grind =]
lemma mem_posNatSet_iff {n : ℕ} : n ∈ posNatSet ↔ 1 ≤ n :=
  Iff.rfl

/-- The set `{p : ℕ | Nat.Prime p}` of prime natural numbers. -/
@[expose]
def primeNatSet : Set ℕ :=
  {p : ℕ | Nat.Prime p}

lemma primeNatSet_def : primeNatSet = {p : ℕ | Nat.Prime p} :=
  rfl

@[simp, grind =]
lemma mem_primeNatSet_iff {p : ℕ} : p ∈ primeNatSet ↔ Nat.Prime p :=
  Iff.rfl

/-- The set `{z : ℤ | ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = z}` of prime integers. -/
@[expose]
def primeIntSet : Set ℤ :=
  {z : ℤ | ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = z}

lemma primeIntSet_def : primeIntSet = {z : ℤ | ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = z} :=
  rfl

@[simp, grind =]
lemma mem_primeIntSet_iff {z : ℤ} : z ∈ primeIntSet ↔ ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = z :=
  Iff.rfl

/-- Pointwise sumset `{x | ∃ b ∈ B, ∃ c ∈ C, x = b + c}` of two subsets of an additive magma,
equal to Mathlib's pointwise `B + C`. -/
@[expose]
def sumset {α : Type*} [Add α] (B C : Set α) : Set α :=
  {x : α | ∃ b ∈ B, ∃ c ∈ C, x = b + c}

lemma sumset_def {α : Type*} [Add α] (B C : Set α) :
    sumset B C = {x : α | ∃ b ∈ B, ∃ c ∈ C, x = b + c} :=
  rfl

@[simp, grind =]
lemma mem_sumset_iff {α : Type*} [Add α] {B C : Set α} {x : α} :
    x ∈ sumset B C ↔ ∃ b ∈ B, ∃ c ∈ C, x = b + c :=
  Iff.rfl

/-- `sumset B C` coincides with Mathlib's pointwise addition `B + C`. -/
theorem sumset_eq_add {α : Type*} [Add α] (B C : Set α) :
    sumset B C = B + C := by
  ext x
  simp only [mem_sumset_iff, Set.mem_add]
  exact ⟨fun ⟨b, hb, c, hc, hx⟩ ↦ ⟨b, hb, c, hc, hx.symm⟩,
    fun ⟨b, hb, c, hc, hx⟩ ↦ ⟨b, hb, c, hc, hx.symm⟩⟩

/-- Harmonic partial sum `∑_{n ∈ A ∩ [1, N]} 1 / n` over `[1, N]`. -/
@[expose]
noncomputable def harmonicPrefixSum (A : Set ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, A.indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) n

lemma harmonicPrefixSum_def (A : Set ℕ) (N : ℕ) :
    harmonicPrefixSum A N =
      ∑ n ∈ Finset.Icc 1 N, A.indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) n :=
  rfl

/-- Upper harmonic logarithmic density
`\limsup_{N \to \infty} (1 / \log N) \sum_{n \in A \cap [N]} 1 / n`. -/
@[expose]
noncomputable def upperHarmonicLogDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) Filter.atTop

lemma upperHarmonicLogDensity_def (A : Set ℕ) :
    upperHarmonicLogDensity A =
      Filter.limsup (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) Filter.atTop :=
  rfl

/-- Lower harmonic logarithmic density
`\liminf_{N \to \infty} (1 / \log N) \sum_{n \in A \cap [N]} 1 / n`. -/
@[expose]
noncomputable def lowerHarmonicLogDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) Filter.atTop

lemma lowerHarmonicLogDensity_def (A : Set ℕ) :
    lowerHarmonicLogDensity A =
      Filter.liminf (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) Filter.atTop :=
  rfl

/-- Minimal cardinality `\inf_{M \ge 1} |A \cap [M, M + H)|` over windows of length `H` in
`ℕ_{≥ 1}`. -/
@[expose]
noncomputable def minPosNatIntervalCount (A : Set ℕ) (H : ℕ) : ℕ :=
  sInf ((fun M : ℕ ↦ (A ∩ Set.Ico M (M + H)).ncard) '' Set.Ici 1)

lemma minPosNatIntervalCount_def (A : Set ℕ) (H : ℕ) :
    minPosNatIntervalCount A H =
      sInf ((fun M : ℕ ↦ (A ∩ Set.Ico M (M + H)).ncard) '' Set.Ici 1) :=
  rfl

/-- Lower Banach density `d_*(A) = \lim_{H \to \infty} \inf_{M \ge 1} |A \cap [M, M + H)| / H` on
`ℕ_{≥ 1}`, defined by superadditivity as `\sup_{H \ge 1} \inf_{M \ge 1} |A \cap [M, M + H)| / H`. -/
@[expose]
noncomputable def lowerBanachDensityNat (A : Set ℕ) : ℝ :=
  sSup ((fun H : ℕ ↦ (minPosNatIntervalCount A H : ℝ) / (H : ℝ)) '' Set.Ici 1)

lemma lowerBanachDensityNat_def (A : Set ℕ) :
    lowerBanachDensityNat A =
      sSup ((fun H : ℕ ↦ (minPosNatIntervalCount A H : ℝ) / (H : ℝ)) '' Set.Ici 1) :=
  rfl

/-- Nonnegativity of `harmonicPrefixSum A N`. -/
theorem harmonicPrefixSum_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ harmonicPrefixSum A N := by
  classical
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs <;> positivity

end Papers.arxiv_2610_39637
