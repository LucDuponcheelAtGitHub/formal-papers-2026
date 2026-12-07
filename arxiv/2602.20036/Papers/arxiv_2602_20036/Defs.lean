module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "A unified
   parametric approach to the Erdős–Straus conjecture with explicit solutions for a set of
   integers of natural density one", arXiv:2602.20036v2 (dated 2026-03-22),
   https://arxiv.org/abs/2602.20036v2. Original paper copyright (c) 2026 Philemon Urbain Mballa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.EgyptianFraction.Basic
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Parametric Approach to Egyptian Fractions (`arXiv:2602.20036v2`)

This module defines the paper-specific predicates and functions from Philemon Urbain Mballa's
preprint (`arXiv:2602.20036v2`, dated 2026-03-22, `main.tex`) on top
of the canonical `PaperLib` carriers `Nat.HasThreeTermEgyptianRep`, `Nat.IsErdosStrausSol`,
`Nat.IsErdosStrausSolution`, `Nat.ErdosStrausConjecture`, `Nat.SierpinskiConjecture`, and
`Nat.SchinzelEgyptianConjecture`.

## Main declarations

- `Papers.arxiv_2602_20036.IsEgyptianThreeSol`: positivity-guarded 5-argument predicate for
  $\frac{k}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ in cleared natural-number arithmetic.
- `Papers.arxiv_2602_20036.HasSymmetricEgyptianThreeSol`: existence of a symmetric ($y = z$)
  three-term Egyptian fraction solution.
- `Papers.arxiv_2602_20036.parametricDiscriminant`: the parametric discriminant
  $F_{x,t}^{(k)}(n) = t^2(kx - n)^2 - 2nxt$.
- `Papers.arxiv_2602_20036.admissibleDomain`,
  `Papers.arxiv_2602_20036.admissibleDomainFinset`,
  `Papers.arxiv_2602_20036.admissibleDomainMin`,
  `Papers.arxiv_2602_20036.admissibleDomainMax`,
  `Papers.arxiv_2602_20036.admissibleDomainInf`,
  `Papers.arxiv_2602_20036.admissibleDomainBound`: the admissible domain
  $\mathcal{D}_{x,t}^{(k)}$ and its extrema.
- `Papers.arxiv_2602_20036.oneModFourHasThreeModFourPrime`,
  `Papers.arxiv_2602_20036.oneModFourAllPrimesOneModFour`: the sets $\mathcal{A}$ and
  $\mathcal{B}$ partitioning $\{n \ge 1 : n \equiv 1 \pmod 4\}$.
-/

public section

namespace Papers.arxiv_2602_20036

/-! ### Three-term Egyptian fraction predicates and parametric discriminant -/

/-- Positivity-guarded predicate for a three-term Egyptian fraction representation
$\frac{k}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ with positive natural numbers
`n, x, y, z`, expressed in cleared natural-number arithmetic matching
`Nat.HasThreeTermEgyptianRep` and `Nat.IsErdosStrausSol`. -/
@[expose] def IsEgyptianThreeSol (k n x y z : ℕ) : Prop :=
  0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k * x * y * z = n * (y * z + x * z + x * y)

/-- Definitional unfolding for `IsEgyptianThreeSol`. -/
lemma isEgyptianThreeSol_def (k n x y z : ℕ) :
    IsEgyptianThreeSol k n x y z ↔
      0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k * x * y * z = n * (y * z + x * z + x * y) :=
  Iff.rfl

/-- Symmetry of `IsEgyptianThreeSol` in the last two denominators `y` and `z`. -/
theorem IsEgyptianThreeSol.symm_yz {k n x y z : ℕ} (h : IsEgyptianThreeSol k n x y z) :
    IsEgyptianThreeSol k n x z y := by
  refine ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, ?_⟩
  calc k * x * z * y = k * x * y * z := by ring
    _ = n * (y * z + x * z + x * y) := h.2.2.2.2
    _ = n * (z * y + x * y + x * z) := by ring

/-- Any `IsEgyptianThreeSol k n x y z` witnesses canonical `Nat.HasThreeTermEgyptianRep k n`. -/
theorem IsEgyptianThreeSol.hasThreeTermEgyptianRep {k n x y z : ℕ}
    (h : IsEgyptianThreeSol k n x y z) : PaperLib.Nat.HasThreeTermEgyptianRep k n :=
  PaperLib.Nat.hasThreeTermEgyptianRep_of_eq x y z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Equivalence between `Nat.HasThreeTermEgyptianRep k n` and existence of `x, y, z`
satisfying `IsEgyptianThreeSol k n x y z`. -/
theorem hasThreeTermEgyptianRep_iff_exists_isEgyptianThreeSol {k n : ℕ} :
    PaperLib.Nat.HasThreeTermEgyptianRep k n ↔ ∃ x y z : ℕ, IsEgyptianThreeSol k n x y z := by
  rw [PaperLib.Nat.hasThreeTermEgyptianRep_iff_nat]
  refine ⟨fun ⟨hn, x, y, z, hx, hy, hz, heq⟩ ↦ ⟨x, y, z, hn, hx, hy, hz, heq⟩,
    fun ⟨x, y, z, hn, hx, hy, hz, heq⟩ ↦ ⟨hn, x, y, z, hx, hy, hz, heq⟩⟩

/-- For $k = 4$, `IsEgyptianThreeSol 4 n x y z` coincides with canonical
`Nat.IsErdosStrausSol n x y z`. -/
@[simp]
theorem isEgyptianThreeSol_four_iff_isErdosStrausSol {n x y z : ℕ} :
    IsEgyptianThreeSol 4 n x y z ↔ PaperLib.Nat.IsErdosStrausSol n x y z := by
  rw [isEgyptianThreeSol_def, PaperLib.Nat.isErdosStrausSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- When denominators are ordered `x ≤ y ≤ z`, `IsEgyptianThreeSol 4 n x y z` coincides with
canonical `Nat.IsErdosStrausSolution n x y z`. -/
theorem isEgyptianThreeSol_four_iff_isErdosStrausSolution {n x y z : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z) :
    IsEgyptianThreeSol 4 n x y z ↔ PaperLib.Nat.IsErdosStrausSolution n x y z :=
  isEgyptianThreeSol_four_iff_isErdosStrausSol.trans
    (PaperLib.Nat.isErdosStrausSol_iff_isErdosStrausSolution hxy hyz)

/-- Existence of a symmetric solution ($y = z$) to
$\frac{k}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ in positive natural numbers. -/
@[expose] def HasSymmetricEgyptianThreeSol (k n : ℕ) : Prop :=
  ∃ x y : ℕ, IsEgyptianThreeSol k n x y y

/-- Definitional unfolding for `HasSymmetricEgyptianThreeSol`. -/
lemma hasSymmetricEgyptianThreeSol_def (k n : ℕ) :
    HasSymmetricEgyptianThreeSol k n ↔ ∃ x y : ℕ, IsEgyptianThreeSol k n x y y :=
  Iff.rfl

/-- Any symmetric solution gives a canonical three-term Egyptian fraction representation. -/
theorem HasSymmetricEgyptianThreeSol.hasThreeTermEgyptianRep {k n : ℕ}
    (h : HasSymmetricEgyptianThreeSol k n) : PaperLib.Nat.HasThreeTermEgyptianRep k n :=
  let ⟨_, _, hsol⟩ := h
  hsol.hasThreeTermEgyptianRep

/-- Any symmetric Erdős–Straus solution yields an ordered canonical
`Nat.IsErdosStrausSolution`. -/
theorem HasSymmetricEgyptianThreeSol.exists_isErdosStrausSolution {n : ℕ}
    (h : HasSymmetricEgyptianThreeSol 4 n) :
    ∃ x y z : ℕ, PaperLib.Nat.IsErdosStrausSolution n x y z := by
  rcases h with ⟨x, y, hsol⟩
  obtain ⟨x', y', z', hxy, hyz, hsol'⟩ :=
    (isEgyptianThreeSol_four_iff_isErdosStrausSol.mp hsol).exists_sorted
  exact ⟨x', y', z', (PaperLib.Nat.isErdosStrausSol_iff_isErdosStrausSolution hxy hyz).mp hsol'⟩

/-- The fundamental parametric discriminant function
$F_{x,t}^{(k)}(n) = t^2 (kx - n)^2 - 2nxt$ in $\mathbb{Z}$. -/
@[expose] def parametricDiscriminant (k x t n : ℕ) : ℤ :=
  (t : ℤ) ^ 2 * ((k : ℤ) * x - n) ^ 2 - 2 * n * x * t

/-- Definitional unfolding for `parametricDiscriminant`. -/
lemma parametricDiscriminant_def (k x t n : ℕ) :
    parametricDiscriminant k x t n = (t : ℤ) ^ 2 * ((k : ℤ) * x - n) ^ 2 - 2 * n * x * t :=
  rfl

/-! ### Admissible domain $\mathcal{D}_{x,t}^{(k)}$ and its extrema -/

/-- The admissible domain
$\mathcal{D}_{x,t}^{(k)} = \{ n \in \mathbb{N} \mid N_1 \le n,\ n < kx,\
\frac{2nx}{(kx-n)^2} \le t \}$. -/
@[expose] def admissibleDomain (k N₁ x t : ℕ) : Set ℕ :=
  {n : ℕ | N₁ ≤ n ∧ n < k * x ∧ 2 * (n : ℝ) * x / ((k : ℝ) * x - n) ^ 2 ≤ t}

/-- Definitional unfolding for `admissibleDomain`. -/
lemma admissibleDomain_def (k N₁ x t : ℕ) :
    admissibleDomain k N₁ x t =
      {n : ℕ | N₁ ≤ n ∧ n < k * x ∧ 2 * (n : ℝ) * x / ((k : ℝ) * x - n) ^ 2 ≤ t} :=
  rfl

/-- Membership characterization for `admissibleDomain`. -/
@[simp, grind =]
lemma mem_admissibleDomain_iff {k N₁ x t n : ℕ} :
    n ∈ admissibleDomain k N₁ x t ↔
      N₁ ≤ n ∧ n < k * x ∧ 2 * (n : ℝ) * x / ((k : ℝ) * x - n) ^ 2 ≤ t :=
  Iff.rfl

/-- The admissible domain $\mathcal{D}_{x,t}^{(k)}$ is finite for all `k, N₁, x, t`. -/
theorem finite_admissibleDomain (k N₁ x t : ℕ) : (admissibleDomain k N₁ x t).Finite :=
  (Finset.range (k * x)).finite_toSet.subset fun _ hn ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr hn.2.1)

/-- `Finset` view of the admissible domain $\mathcal{D}_{x,t}^{(k)}$. -/
noncomputable def admissibleDomainFinset (k N₁ x t : ℕ) : Finset ℕ :=
  (finite_admissibleDomain k N₁ x t).toFinset

/-- Membership characterization for `admissibleDomainFinset`. -/
@[simp, grind =]
lemma mem_admissibleDomainFinset_iff {k N₁ x t n : ℕ} :
    n ∈ admissibleDomainFinset k N₁ x t ↔ n ∈ admissibleDomain k N₁ x t :=
  (finite_admissibleDomain k N₁ x t).mem_toFinset

/-- Nonemptiness equivalence between `admissibleDomainFinset` and
`admissibleDomain`. -/
lemma admissibleDomainFinset_nonempty_iff {k N₁ x t : ℕ} :
    (admissibleDomainFinset k N₁ x t).Nonempty ↔ (admissibleDomain k N₁ x t).Nonempty := by
  simp [Finset.Nonempty, Set.Nonempty]

/-- Minimum element $m_{x,t} = \min \mathcal{D}_{x,t}^{(k)}$ of a nonempty admissible domain. -/
@[expose] noncomputable def admissibleDomainMin (k N₁ x t : ℕ)
    (hD : (admissibleDomain k N₁ x t).Nonempty) : ℕ :=
  (admissibleDomainFinset k N₁ x t).min' (admissibleDomainFinset_nonempty_iff.mpr hD)

/-- Maximum element $N_{x,t} = \max \mathcal{D}_{x,t}^{(k)}$ of a nonempty admissible domain. -/
@[expose] noncomputable def admissibleDomainMax (k N₁ x t : ℕ)
    (hD : (admissibleDomain k N₁ x t).Nonempty) : ℕ :=
  (admissibleDomainFinset k N₁ x t).max' (admissibleDomainFinset_nonempty_iff.mpr hD)

/-- Minimum value $L_{x,t} = \min_{n \in \mathcal{D}_{x,t}^{(k)}} F_{x,t}^{(k)}(n)$ on
$\mathcal{D}_{x,t}^{(k)}$. -/
@[expose] noncomputable def admissibleDomainInf (k N₁ x t : ℕ)
    (hD : (admissibleDomain k N₁ x t).Nonempty) : ℤ :=
  ((admissibleDomainFinset k N₁ x t).image (parametricDiscriminant k x t)).min'
    ((admissibleDomainFinset_nonempty_iff.mpr hD).image _)

/-- Upper bound $C(x, t) = F_{x,t}^{(k)}(m_{x,t})$ of $F_{x,t}^{(k)}$ on
$\mathcal{D}_{x,t}^{(k)}$. -/
@[expose] noncomputable def admissibleDomainBound (k N₁ x t : ℕ)
    (hD : (admissibleDomain k N₁ x t).Nonempty) : ℤ :=
  parametricDiscriminant k x t (admissibleDomainMin k N₁ x t hD)

/-! ### Sets $\mathcal{A}$ and $\mathcal{B}$ in $n \equiv 1 \pmod 4$ -/

/-- The set $\mathcal{A}$ of integers $n \ge 1$ with $n \equiv 1 \pmod 4$ admitting at least one
prime divisor $p \equiv 3 \pmod 4$ (`main.tex`, `lines 570–573`). -/
@[expose] def oneModFourHasThreeModFourPrime : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n % 4 = 1 ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n}

/-- Definitional unfolding for `oneModFourHasThreeModFourPrime`. -/
lemma oneModFourHasThreeModFourPrime_def :
    oneModFourHasThreeModFourPrime =
      {n : ℕ | 1 ≤ n ∧ n % 4 = 1 ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n} :=
  rfl

/-- Membership characterization for `oneModFourHasThreeModFourPrime`. -/
@[simp, grind =]
lemma mem_oneModFourHasThreeModFourPrime_iff {n : ℕ} :
    n ∈ oneModFourHasThreeModFourPrime ↔
      1 ≤ n ∧ n % 4 = 1 ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n :=
  Iff.rfl

/-- The exceptional set $\mathcal{B}$ of integers $n \ge 1$ with $n \equiv 1 \pmod 4$ all of whose
prime divisors satisfy $p \equiv 1 \pmod 4$ (`main.tex`, `lines 578–581`). -/
@[expose] def oneModFourAllPrimesOneModFour : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n % 4 = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1}

/-- Definitional unfolding for `oneModFourAllPrimesOneModFour`. -/
lemma oneModFourAllPrimesOneModFour_def :
    oneModFourAllPrimesOneModFour =
      {n : ℕ | 1 ≤ n ∧ n % 4 = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1} :=
  rfl

/-- Membership characterization for `oneModFourAllPrimesOneModFour`. -/
@[simp, grind =]
lemma mem_oneModFourAllPrimesOneModFour_iff {n : ℕ} :
    n ∈ oneModFourAllPrimesOneModFour ↔
      1 ≤ n ∧ n % 4 = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1 :=
  Iff.rfl

end Papers.arxiv_2602_20036
