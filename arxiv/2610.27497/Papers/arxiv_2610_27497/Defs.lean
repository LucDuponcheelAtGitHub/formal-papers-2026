module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "On a Notion of Density
   Related to Restricted Diophantine Approximation", arXiv:2610.27497v1,
   https://arxiv.org/abs/2610.27497v1. Original paper copyright (c) 2026 Chance Sanford, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AbstractDensity
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Diophantine Density, Dirichlet's Approximation Theorem, and Basic Properties

Formalizes Sections 1–2 of *On a Notion of Density Related to Restricted Diophantine
Approximation* (`arXiv:2610.27497v1`, `main_generalized.tex`):

- **Dirichlet's approximation theorem (Theorem 1)**: quantitative nearest-integer bounds
  `dirichlet_distInt_bound` ($\min_{1 \le n \le N} \|n\xi\| \le (\lfloor N \rfloor + 1)^{-1}
  < N^{-1}$ for real $N \ge 1$) and `dirichlet_distInt_nat`.
- **Diophantine density (`IsDiophantineExp`, `diophantineDensity`)**: admissibility of
  decay exponents $\delta \in \mathbb{R}$ and the supremum definition $\delta(\mathcal{A})$ on
  `Set ℕ+` (with $\delta(\varnothing) = 0$).
- **Abstract density axioms (Theorem 3, Propositions 1–4)**: bounds
  $0 \le \delta(\mathcal{A}) \le 1$, monotonicity, full density $\delta(\mathbb{N}^+) = 1$,
  vanishing on finite subsets, and the `PNat.IsAbstractDensity` witness
  `isAbstractDensity_diophantineDensity`.
- **Non-homogeneity, non-translation-invariance, and Iyer's comparison (Propositions 5–6)**: full
  density $\delta(m\mathbb{N}^+) = 1$ for $m \ge 2$ (refuting $(-1)$-homogeneity and the
  Leonetti–Tringali upper-density axioms), vanishing on the right translate $2m\mathbb{N}^+ + m$
  (refuting translation invariance), and full Diophantine density of Iyer's strong approximating
  sets.

## Main declarations

- `Papers.arxiv_2610_27497.dirichlet_distInt_bound`,
  `Papers.arxiv_2610_27497.dirichlet_distInt_nat`: Dirichlet's approximation theorem in
  nearest-integer form.
- `Papers.arxiv_2610_27497.IsDiophantineExp`, `Papers.arxiv_2610_27497.diophantineDensity`:
  Diophantine approximation exponents and Diophantine density on `Set ℕ+`.
- `Papers.arxiv_2610_27497.diophantineDensity_nonneg`,
  `Papers.arxiv_2610_27497.diophantineDensity_le_one`,
  `Papers.arxiv_2610_27497.diophantineDensity_mono`,
  `Papers.arxiv_2610_27497.diophantineDensity_univ`,
  `Papers.arxiv_2610_27497.diophantineDensity_eq_zero_of_finite`,
  `Papers.arxiv_2610_27497.isAbstractDensity_diophantineDensity`: verification of the
  Di Nasso–Jin abstract density axioms.
- `Papers.arxiv_2610_27497.diophantineDensity_dilate_univ`,
  `Papers.arxiv_2610_27497.not_isNegOneHomogeneous_diophantineDensity`,
  `Papers.arxiv_2610_27497.not_isUpperDensity_diophantineDensity`,
  `Papers.arxiv_2610_27497.diophantineDensity_shiftRight_two_mul_dilate`,
  `Papers.arxiv_2610_27497.not_isTranslationInvariant_diophantineDensity`: multiples of $m$ and
  failure of $(-1)$-homogeneity and translation invariance.
- `Papers.arxiv_2610_27497.IsHeilbronnSet`, `Papers.arxiv_2610_27497.IsHSet`,
  `Papers.arxiv_2610_27497.IsStrongApproxSet`,
  `Papers.arxiv_2610_27497.IsStrongApproxSet.diophantineDensity_eq_one`: Heilbronn,
  $\mathcal{H}$-set, and strong approximating set predicates.

## Source correspondence

- `main_generalized.tex` (Sections 1–2):
  - Theorem 1 (Dirichlet): `dirichlet_distInt_bound`, `dirichlet_distInt_nat`.
  - Definition 1 (Diophantine density): `IsDiophantineExp`, `diophantineDensity`.
  - Proposition 1: `diophantineDensity_univ`.
  - Proposition 2: `diophantineDensity_eq_zero_of_finite`.
  - Proposition 3: `diophantineDensity_mono`.
  - Proposition 4: `diophantineDensity_nonneg`, `diophantineDensity_le_one`.
  - Theorem 3: `isAbstractDensity_diophantineDensity`.
  - Proposition 5: `diophantineDensity_dilate_univ`,
    `not_isNegOneHomogeneous_diophantineDensity`, `not_isUpperDensity_diophantineDensity`.
  - Proposition 6: `diophantineDensity_shiftRight_two_mul_dilate`,
    `not_isTranslationInvariant_diophantineDensity`.
  - Section 2 Iyer comparison (lines 247–265): `IsHeilbronnSet`, `IsHSet`,
    `IsStrongApproxSet`, `IsStrongApproxSet.diophantineDensity_eq_one`.
-/

public section

open Filter PNat Set
open scoped Topology

namespace Papers.arxiv_2610_27497

/-! ### Dirichlet's Approximation Theorem (Nearest-Integer Form) -/

/-- **Dirichlet's approximation theorem** (Theorem 1, real threshold form): for any
$\xi \in \mathbb{R}$ and $N \ge 1$, there exists an integer $n$ with $1 \le n \le N$ such that
$\|n\xi\|_{\mathbb{Z}} \le (\lfloor N \rfloor + 1)^{-1} < N^{-1}$. -/
theorem dirichlet_distInt_bound (ξ : ℝ) {N : ℝ} (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ N ∧
      Real.distInt ((n : ℝ) * ξ) ≤ ((Nat.floor N : ℝ) + 1)⁻¹ ∧
      ((Nat.floor N : ℝ) + 1)⁻¹ < N⁻¹ := by
  have hm_pos : 0 < Nat.floor N := Nat.floor_pos.mpr hN
  obtain ⟨n, hn_pos, hn_le, happrox⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hm_pos
  have hN_nonneg : 0 ≤ N := zero_le_one.trans hN
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  refine ⟨n, hn_pos, ?_, ?_, ?_⟩
  · exact (by exact_mod_cast hn_le : (n : ℝ) ≤ (Nat.floor N : ℝ)).trans (Nat.floor_le hN_nonneg)
  · rw [Real.distInt_def]
    simpa only [one_div] using happrox
  · exact inv_strictAnti₀ hN_pos (Nat.lt_floor_add_one N)

/-- **Dirichlet's approximation theorem** (Theorem 1, natural threshold form): for any
$\xi \in \mathbb{R}$ and $N \in \mathbb{N}$ with $1 \le N$, there exists $n \in \{1, \dots, N\}$
with $\|n\xi\|_{\mathbb{Z}} \le (N + 1)^{-1}$. -/
theorem dirichlet_distInt_nat (ξ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ Real.distInt ((n : ℝ) * ξ) ≤ ((N : ℝ) + 1)⁻¹ := by
  obtain ⟨n, hn_pos, hn_le, happrox⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hN
  refine ⟨n, hn_pos, hn_le, ?_⟩
  rw [Real.distInt_def]
  simpa only [one_div] using happrox

/-! ### Diophantine Density Definition and Core API -/

section DiophantineDensityDefs

/-- An exponent $\delta \in \mathbb{R}$ is *admissible* for $\mathcal{A} \subseteq \mathbb{N}^+$
if there exist $C \in \mathbb{R}$ and $q_0 \in \mathbb{N}^+$ such that for every coprime pair
$(p, q) \in \mathbb{Z} \times \mathbb{N}^+$ with $q \ge q_0$, there is $v \in \mathcal{A}$ with
$v < q$ and $\|vp/q\|_{\mathbb{Z}} \le C q^{-\delta}$. -/
@[expose]
def IsDiophantineExp (A : Set ℕ+) (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ q₀ : ℕ+, ∀ (p : ℤ) (q : ℕ+), IsCoprime p (q : ℤ) → q₀ ≤ q →
    ∃ v ∈ A, (v : ℕ) < (q : ℕ) ∧
      Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤ C * ((q : ℕ) : ℝ) ^ (-δ)

/-- Definitional unfolding of `IsDiophantineExp`. -/
theorem isDiophantineExp_def (A : Set ℕ+) (δ : ℝ) :
    IsDiophantineExp A δ =
      (∃ C : ℝ, ∃ q₀ : ℕ+, ∀ (p : ℤ) (q : ℕ+), IsCoprime p (q : ℤ) → q₀ ≤ q →
        ∃ v ∈ A, (v : ℕ) < (q : ℕ) ∧
          Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤ C * ((q : ℕ) : ℝ) ^ (-δ)) :=
  rfl

/-- Logical characterization of `IsDiophantineExp`. -/
theorem isDiophantineExp_iff {A : Set ℕ+} {δ : ℝ} :
    IsDiophantineExp A δ ↔
      ∃ C : ℝ, ∃ q₀ : ℕ+, ∀ (p : ℤ) (q : ℕ+), IsCoprime p (q : ℤ) → q₀ ≤ q →
        ∃ v ∈ A, (v : ℕ) < (q : ℕ) ∧
          Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤ C * ((q : ℕ) : ℝ) ^ (-δ) :=
  Iff.rfl

/-- No exponent is admissible for the empty set $\varnothing$. -/
@[simp]
theorem not_isDiophantineExp_empty (δ : ℝ) : ¬ IsDiophantineExp ∅ δ := by
  rintro ⟨C, q₀, h⟩
  obtain ⟨v, hv, -⟩ := h 1 q₀ isCoprime_one_left le_rfl
  exact hv

/-- Any admissible exponent yields a positive constant $C > 0$ and threshold $q_0 \ge 2$. -/
theorem IsDiophantineExp.exists_pos_const {A : Set ℕ+} {δ : ℝ} (h : IsDiophantineExp A δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ+, 2 ≤ (q₀ : ℕ) ∧
      ∀ (p : ℤ) (q : ℕ+), IsCoprime p (q : ℤ) → q₀ ≤ q →
        ∃ v ∈ A, (v : ℕ) < (q : ℕ) ∧
          Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤ C * ((q : ℕ) : ℝ) ^ (-δ) := by
  obtain ⟨C, q₀, hq₀⟩ := h
  let C' : ℝ := max C 1
  let q₀' : ℕ+ := max q₀ 2
  refine ⟨C', by positivity, q₀', ?_, fun p q hcop hq ↦ ?_⟩
  · change 2 ≤ (max q₀ 2 : ℕ+)
    exact le_max_right q₀ 2
  · have hq0 : q₀ ≤ q := (le_max_left q₀ 2).trans hq
    obtain ⟨v, hvA, hvq, hdist⟩ := hq₀ p q hcop hq0
    have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
    have hrpow_nonneg : 0 ≤ ((q : ℕ) : ℝ) ^ (-δ) := Real.rpow_nonneg hq_pos.le _
    exact ⟨v, hvA, hvq, hdist.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hrpow_nonneg)⟩

/-- Monotonicity of `IsDiophantineExp` in the set argument. -/
theorem IsDiophantineExp.mono {A B : Set ℕ+} (hAB : A ⊆ B) {δ : ℝ}
    (h : IsDiophantineExp A δ) : IsDiophantineExp B δ := by
  obtain ⟨C, q₀, hq₀⟩ := h
  refine ⟨C, q₀, fun p q hcop hq ↦ ?_⟩
  obtain ⟨v, hvA, hvq, hdist⟩ := hq₀ p q hcop hq
  exact ⟨v, hAB hvA, hvq, hdist⟩

/-- Downward closure of `IsDiophantineExp` in the exponent $\delta$. -/
theorem IsDiophantineExp.anti {A : Set ℕ+} {δ₁ δ₂ : ℝ} (h : IsDiophantineExp A δ₂)
    (hle : δ₁ ≤ δ₂) : IsDiophantineExp A δ₁ := by
  obtain ⟨C, hCpos, q₀, _, hq₀⟩ := h.exists_pos_const
  refine ⟨C, q₀, fun p q hcop hq ↦ ?_⟩
  obtain ⟨v, hvA, hvq, hdist⟩ := hq₀ p q hcop hq
  have hq1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hrpow : ((q : ℕ) : ℝ) ^ (-δ₂) ≤ ((q : ℕ) : ℝ) ^ (-δ₁) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hle)
  exact ⟨v, hvA, hvq, hdist.trans (mul_le_mul_of_nonneg_left hrpow hCpos.le)⟩

/-- For every nonempty subset $\mathcal{A} \subseteq \mathbb{N}^+$, the exponent $0$ is
admissible. -/
theorem isDiophantineExp_zero_of_nonempty {A : Set ℕ+} (hA : A.Nonempty) :
    IsDiophantineExp A 0 := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨1 / 2, a + 1, fun p q _ hq ↦ ?_⟩
  have ha_lt : (a : ℕ) < (q : ℕ) := by
    have hq' : (a : ℕ) + 1 ≤ (q : ℕ) := hq
    omega
  refine ⟨a, ha, ha_lt, ?_⟩
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact Real.distInt_le_half _

private lemma one_div_le_distInt_int_div {m : ℤ} {q : ℕ+}
    (hndvd : ¬ ((q : ℕ) : ℤ) ∣ m) :
    1 / ((q : ℕ) : ℝ) ≤ Real.distInt ((m : ℝ) / ((q : ℕ) : ℝ)) := by
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((m : ℝ) / ((q : ℕ) : ℝ))
  rw [hk]
  have hne : m - k * ((q : ℕ) : ℤ) ≠ 0 := by
    intro h0
    have heq : m = ((q : ℕ) : ℤ) * k := by linarith
    exact hndvd ⟨k, heq⟩
  have h1 : (1 : ℝ) ≤ |((m - k * ((q : ℕ) : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have heq_div : (m : ℝ) / ((q : ℕ) : ℝ) - k =
      ((m - k * ((q : ℕ) : ℤ) : ℤ) : ℝ) / ((q : ℕ) : ℝ) := by
    push_cast
    field_simp [hq_pos.ne']
  rw [heq_div, abs_div, abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right h1 hq_pos.le

/-- No exponent strictly greater than $1$ can be admissible for any subset
$\mathcal{A} \subseteq \mathbb{N}^+$. -/
theorem IsDiophantineExp.le_one {A : Set ℕ+} {δ : ℝ} (h : IsDiophantineExp A δ) : δ ≤ 1 := by
  by_contra! hδ
  obtain ⟨C, _, q₀, _, hq₀⟩ := h.exists_pos_const
  have hdiff : 0 < δ - 1 := sub_pos.mpr hδ
  have hgrow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (δ - 1)) atTop atTop :=
    (tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop
  obtain ⟨qN, hqN_ge, hqN_big⟩ :=
    ((eventually_ge_atTop (max (q₀ : ℕ) 2)).and (hgrow.eventually (eventually_gt_atTop C))).exists
  let q : ℕ+ := ⟨qN, by omega⟩
  have hq_ge : q₀ ≤ q := by
    change (q₀ : ℕ) ≤ qN
    exact le_trans (le_max_left _ _) hqN_ge
  obtain ⟨v, _, hvq, hdist⟩ := hq₀ 1 q isCoprime_one_left hq_ge
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hndvd : ¬ ((q : ℕ) : ℤ) ∣ ((v : ℕ) : ℤ) := by
    intro hdvd
    have hle : (q : ℕ) ≤ (v : ℕ) :=
      Int.ofNat_le.mp (Int.le_of_dvd (Int.natCast_pos.mpr v.pos) hdvd)
    omega
  have hlow : 1 / ((q : ℕ) : ℝ) ≤ Real.distInt ((v : ℝ) * (1 : ℤ) / ((q : ℕ) : ℝ)) := by
    have hmul : (v : ℝ) * ((1 : ℤ) : ℝ) / ((q : ℕ) : ℝ) = (((v : ℕ) : ℤ) : ℝ) / ((q : ℕ) : ℝ) := by
      simp
    rw [hmul]
    exact one_div_le_distInt_int_div hndvd
  have hcomb : 1 / ((q : ℕ) : ℝ) ≤ C * ((q : ℕ) : ℝ) ^ (-δ) := hlow.trans hdist
  have hrpow : ((q : ℕ) : ℝ) ^ (δ - 1) ≤ C := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hq_pos.le δ)
    have hlhs : ((q : ℕ) : ℝ) ^ δ * (1 / ((q : ℕ) : ℝ)) = ((q : ℕ) : ℝ) ^ (δ - 1) := by
      rw [one_div, ← Real.rpow_neg_one, mul_comm, ← Real.rpow_add hq_pos, neg_add_eq_sub]
    have hrhs : ((q : ℕ) : ℝ) ^ δ * (C * ((q : ℕ) : ℝ) ^ (-δ)) = C := by
      rw [mul_left_comm, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  exact hqN_big.not_ge hrpow

/-- The *Diophantine density* $\delta(\mathcal{A})$ of $\mathcal{A} \subseteq \mathbb{N}^+$:
defined as $\sup\{\delta \in \mathbb{R} : \mathrm{IsDiophantineExp}(\mathcal{A}, \delta)\}$ when
$\mathcal{A}$ is nonempty, and $0$ when $\mathcal{A} = \varnothing$. -/
@[expose]
noncomputable def diophantineDensity (A : Set ℕ+) : ℝ :=
  @ite _ A.Nonempty (Classical.propDecidable A.Nonempty) (sSup {δ : ℝ | IsDiophantineExp A δ}) 0

/-- Definitional unfolding of `diophantineDensity`. -/
theorem diophantineDensity_def (A : Set ℕ+) :
    diophantineDensity A =
      @ite _ A.Nonempty (Classical.propDecidable A.Nonempty)
        (sSup {δ : ℝ | IsDiophantineExp A δ}) 0 :=
  rfl

/-- The empty set has Diophantine density $0$. -/
@[simp, grind =]
theorem diophantineDensity_empty : diophantineDensity ∅ = 0 := by
  rw [diophantineDensity_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦
    absurd h Set.not_nonempty_empty

/-- On a nonempty subset $\mathcal{A} \subseteq \mathbb{N}^+$, `diophantineDensity A` equals
`sSup {δ : ℝ | IsDiophantineExp A δ}`. -/
theorem diophantineDensity_eq_sSup_of_nonempty {A : Set ℕ+} (hA : A.Nonempty) :
    diophantineDensity A = sSup {δ : ℝ | IsDiophantineExp A δ} := by
  rw [diophantineDensity_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hA h

/-- The admissible exponent set of any subset $\mathcal{A} \subseteq \mathbb{N}^+$ is bounded above
by $1$. -/
theorem bddAbove_isDiophantineExp (A : Set ℕ+) : BddAbove {δ : ℝ | IsDiophantineExp A δ} :=
  ⟨1, fun _ h ↦ h.le_one⟩

/-- Any admissible exponent $\delta$ satisfies $\delta \le \delta(\mathcal{A})$. -/
theorem le_diophantineDensity {A : Set ℕ+} {δ : ℝ} (h : IsDiophantineExp A δ) :
    δ ≤ diophantineDensity A := by
  have hAne : A.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    subst hnot
    exact not_isDiophantineExp_empty δ h
  rw [diophantineDensity_eq_sSup_of_nonempty hAne]
  exact le_csSup (bddAbove_isDiophantineExp A) h

/-- Every exponent strictly below $\delta(\mathcal{A})$ (with $\mathcal{A}$ nonempty) is
admissible. -/
theorem isDiophantineExp_of_lt_diophantineDensity {A : Set ℕ+} (hA : A.Nonempty) {δ : ℝ}
    (hδ : δ < diophantineDensity A) : IsDiophantineExp A δ := by
  rw [diophantineDensity_eq_sSup_of_nonempty hA] at hδ
  obtain ⟨δ', hδ', hlt⟩ :=
    (lt_csSup_iff (bddAbove_isDiophantineExp A) ⟨0, isDiophantineExp_zero_of_nonempty hA⟩).mp hδ
  exact hδ'.anti hlt.le

/-- Every positive exponent strictly below $\delta(\mathcal{A})$ is admissible (forcing
$\mathcal{A}$ to be nonempty). -/
theorem isDiophantineExp_of_pos_lt_diophantineDensity {A : Set ℕ+} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < diophantineDensity A) : IsDiophantineExp A δ := by
  have hAne : A.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    subst hnot
    rw [diophantineDensity_empty] at hδ
    linarith
  exact isDiophantineExp_of_lt_diophantineDensity hAne hδ

end DiophantineDensityDefs

/-! ### Abstract Density Axioms -/

section AbstractDensityProperties

/-- Lower bound $0 \le \delta(\mathcal{A})$ for every subset
$\mathcal{A} \subseteq \mathbb{N}^+$. -/
theorem diophantineDensity_nonneg (A : Set ℕ+) : 0 ≤ diophantineDensity A := by
  by_cases hA : A.Nonempty
  · exact le_diophantineDensity (isDiophantineExp_zero_of_nonempty hA)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, diophantineDensity_empty]

/-- Upper bound $\delta(\mathcal{A}) \le 1$ for every subset
$\mathcal{A} \subseteq \mathbb{N}^+$. -/
theorem diophantineDensity_le_one (A : Set ℕ+) : diophantineDensity A ≤ 1 := by
  by_cases hA : A.Nonempty
  · rw [diophantineDensity_eq_sSup_of_nonempty hA]
    exact csSup_le ⟨0, isDiophantineExp_zero_of_nonempty hA⟩ fun _ h ↦ h.le_one
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, diophantineDensity_empty]
    exact zero_le_one

/-- Monotonicity: if $\mathcal{A} \subseteq \mathcal{B} \subseteq \mathbb{N}^+$, then
$\delta(\mathcal{A}) \le \delta(\mathcal{B})$. -/
theorem diophantineDensity_mono {A B : Set ℕ+} (hAB : A ⊆ B) :
    diophantineDensity A ≤ diophantineDensity B := by
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    rw [diophantineDensity_eq_sSup_of_nonempty hA,
      diophantineDensity_eq_sSup_of_nonempty hB]
    exact csSup_le_csSup (bddAbove_isDiophantineExp B)
      ⟨0, isDiophantineExp_zero_of_nonempty hA⟩ fun _ h ↦ h.mono hAB
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, diophantineDensity_empty]
    exact diophantineDensity_nonneg B

/-- Full density of $\mathbb{N}^+$: $\delta(\mathbb{N}^+) = 1$. -/
@[simp]
theorem diophantineDensity_univ : diophantineDensity Set.univ = 1 := by
  refine le_antisymm (diophantineDensity_le_one Set.univ) (le_diophantineDensity ?_)
  refine ⟨1, 2, fun p q hcop hq ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hcop
  let qZ : ℤ := (q : ℕ)
  have hqZ_pos : 0 < qZ := Int.natCast_pos.mpr q.pos
  have hq2 : 2 ≤ (q : ℕ) := hq
  let r : ℤ := a % qZ
  have hr0 : 0 ≤ r := Int.emod_nonneg a hqZ_pos.ne'
  have hr_lt : r < qZ := Int.emod_lt_of_pos a hqZ_pos
  have hr_ne : r ≠ 0 := by
    intro hr0'
    have hq_dvd_a : qZ ∣ a := Int.dvd_of_emod_eq_zero hr0'
    have hq_dvd_1 : qZ ∣ 1 := by
      have : qZ ∣ a * p + b * qZ := dvd_add (dvd_mul_of_dvd_left hq_dvd_a p) (dvd_mul_left qZ b)
      rwa [hab] at this
    have : qZ ≤ 1 := Int.le_of_dvd zero_lt_one hq_dvd_1
    omega
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 hr_ne.symm
  let v : ℕ+ := ⟨r.toNat, Int.pos_iff_toNat_pos.mp hr_pos⟩
  have hv_cast : ((v : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv_lt : (v : ℕ) < (q : ℕ) := by omega
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((Int.mod_modEq a qZ).mul_right p)
  have hmul_eq : ((v : ℕ) : ℤ) * p = 1 + (-b - k) * qZ := by
    have h1 : a * p = 1 - b * qZ := by linarith
    have hr_def : a % qZ = r := rfl
    rw [hr_def] at hk
    calc ((v : ℕ) : ℤ) * p = r * p := by rw [hv_cast]
      _ = a * p - qZ * k := by linarith [hk]
      _ = (1 - b * qZ) - qZ * k := by rw [h1]
      _ = 1 + (-b - k) * qZ := by ring
  refine ⟨v, Set.mem_univ v, hv_lt, ?_⟩
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hdiv : (v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) =
      1 / ((q : ℕ) : ℝ) + ((-b - k : ℤ) : ℝ) := by
    have hr_mul : ((v : ℕ) : ℝ) * (p : ℝ) = 1 + ((-b - k : ℤ) : ℝ) * ((q : ℕ) : ℝ) := by
      exact_mod_cast hmul_eq
    rw [show (v : ℝ) = ((v : ℕ) : ℝ) from rfl, hr_mul]
    field_simp [hq_pos.ne']
  rw [hdiv, Real.distInt_add_intCast]
  have hdist_le : Real.distInt (1 / ((q : ℕ) : ℝ)) ≤ 1 / ((q : ℕ) : ℝ) := by
    calc Real.distInt (1 / ((q : ℕ) : ℝ))
        ≤ |1 / ((q : ℕ) : ℝ) - ((0 : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ 0
      _ = 1 / ((q : ℕ) : ℝ) := by
          rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
  rw [Real.rpow_neg_one, one_mul, ← one_div]
  exact hdist_le

/-- Every finite subset $\mathcal{A} \subseteq \mathbb{N}^+$ has Diophantine density $0$. -/
theorem diophantineDensity_eq_zero_of_finite {A : Set ℕ+} (hA : A.Finite) :
    diophantineDensity A = 0 := by
  refine le_antisymm ?_ (diophantineDensity_nonneg A)
  by_contra! hpos
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [diophantineDensity_empty] at hpos
    exact lt_irrefl 0 hpos
  · let δ : ℝ := diophantineDensity A / 2
    have hδ0 : 0 < δ := half_pos hpos
    have hδ_lt : δ < diophantineDensity A := half_lt_self hpos
    obtain ⟨C, _, q₀, _, hq₀⟩ :=
      (isDiophantineExp_of_lt_diophantineDensity hAne hδ_lt).exists_pos_const
    let conv : ℕ → ℚ := fun k ↦ Real.convergent √2 k
    have hden_tend : Tendsto (fun k : ℕ ↦ (conv k).den) atTop atTop :=
      Real.tendsto_den_convergent irrational_sqrt_two
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hden_tend.eventually_ge_atTop (q₀ : ℕ))
    have hchoose : ∀ k : {k : ℕ // K ≤ k}, ∃ v ∈ A, (v : ℕ) < (conv k.1).den ∧
        Real.distInt ((v : ℝ) * ((conv k.1).num : ℝ) / ((conv k.1).den : ℝ)) ≤
          C * ((conv k.1).den : ℝ) ^ (-δ) := by
      intro k
      let q : ℕ+ := ⟨(conv k.1).den, (conv k.1).pos⟩
      have hcop : IsCoprime (conv k.1).num (q : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
        exact (conv k.1).reduced
      exact hq₀ (conv k.1).num q hcop (hK k.1 k.2)
    let f : {k : ℕ // K ≤ k} → A := fun k ↦ ⟨(hchoose k).choose, (hchoose k).choose_spec.1⟩
    have hA_fin : Finite A := hA
    have hK_inf : Infinite {k : ℕ // K ≤ k} :=
      (Set.infinite_of_forall_exists_gt (s := Set.Ici K) fun m ↦
        ⟨max m K + 1, (le_max_right m K).trans (Nat.le_succ _),
          Nat.lt_succ_of_le (le_max_left m K)⟩).to_subtype
    obtain ⟨v₀, hv₀_inf⟩ := Finite.exists_infinite_fiber f
    let v : ℕ+ := v₀.1
    have hpow_lim : Tendsto (fun d : ℕ ↦ C * (d : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using hp.const_mul C
    have herr_lim : Tendsto (fun d : ℕ ↦ (v : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (2 : ℕ)) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsq
    have hdist_zero : Real.distInt ((v : ℝ) * √2) = 0 := by
      refine le_antisymm ?_ (Real.distInt_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have h_all : ∀ᶠ d : ℕ in atTop,
          C * (d : ℝ) ^ (-δ) < ε / 2 ∧ (v : ℝ) / (d : ℝ) ^ 2 < ε / 2 :=
        (hpow_lim.eventually (gt_mem_nhds (half_pos hε))).and
          (herr_lim.eventually (gt_mem_nhds (half_pos hε)))
      obtain ⟨M, hM⟩ := eventually_atTop.mp h_all
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hden_tend.eventually_ge_atTop M)
      let T : Set {k : ℕ // K ≤ k} := f ⁻¹' {v₀}
      have hT_inf : T.Infinite := Set.infinite_coe_iff.mp hv₀_inf
      have hfin_lt : {k : {k : ℕ // K ≤ k} | k.1 < N}.Finite :=
        ((Set.finite_lt_nat N).preimage (fun a _ b _ hab ↦ Subtype.ext hab)).subset
          fun _ hk ↦ hk
      obtain ⟨k, hkT, hkN⟩ := (hT_inf.sdiff hfin_lt).nonempty
      have hkN' : N ≤ k.1 := not_lt.mp hkN
      have hden_ge : M ≤ (conv k.1).den := hN k.1 hkN'
      obtain ⟨hC_lt, herr_lt⟩ := hM (conv k.1).den hden_ge
      have hspec := (hchoose k).choose_spec
      have hv_eq : (hchoose k).choose = v := congrArg Subtype.val hkT
      have hdist_r : Real.distInt ((v : ℝ) * (conv k.1 : ℝ)) ≤ C * ((conv k.1).den : ℝ) ^ (-δ) := by
        rw [Rat.cast_def, ← mul_div_assoc]
        simpa only [hv_eq] using hspec.2.2
      have hconv_err : |√2 - (conv k.1 : ℝ)| ≤ 1 / ((conv k.1).den : ℝ) ^ 2 := by
        have hle := Real.abs_sub_convergent_le √2 k.1
        have hmono : ((conv k.1).den : ℝ) ≤ ((conv (k.1 + 1)).den : ℝ) := by
          exact_mod_cast Real.monotone_den_convergent √2 k.1.le_succ
        have hd_pos : (0 : ℝ) < ((conv k.1).den : ℝ) := by exact_mod_cast (conv k.1).pos
        refine hle.trans (one_div_le_one_div_of_le (by positivity) ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_left hmono hd_pos.le
      have hv_nonneg : 0 ≤ (v : ℝ) := Nat.cast_nonneg _
      have htri : Real.distInt ((v : ℝ) * √2) ≤
          Real.distInt ((v : ℝ) * (conv k.1 : ℝ)) +
            |(v : ℝ) * √2 - (v : ℝ) * (conv k.1 : ℝ)| := by
        calc Real.distInt ((v : ℝ) * √2)
            = Real.distInt ((v : ℝ) * (conv k.1 : ℝ) +
                ((v : ℝ) * √2 - (v : ℝ) * (conv k.1 : ℝ))) := by ring_nf
          _ ≤ Real.distInt ((v : ℝ) * (conv k.1 : ℝ)) +
              Real.distInt ((v : ℝ) * √2 - (v : ℝ) * (conv k.1 : ℝ)) := Real.distInt_add_le _ _
          _ ≤ Real.distInt ((v : ℝ) * (conv k.1 : ℝ)) +
              |(v : ℝ) * √2 - (v : ℝ) * (conv k.1 : ℝ)| := by
              gcongr
              simpa using Real.distInt_le_abs_sub_int _ 0
      have hdiff_lt : |(v : ℝ) * √2 - (v : ℝ) * (conv k.1 : ℝ)| < ε / 2 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hv_nonneg]
        calc (v : ℝ) * |√2 - (conv k.1 : ℝ)|
            ≤ (v : ℝ) * (1 / ((conv k.1).den : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hconv_err hv_nonneg
          _ = (v : ℝ) / ((conv k.1).den : ℝ) ^ 2 := by ring
          _ < ε / 2 := herr_lt
      linarith
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hdist_zero
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast v.pos.ne'
    exact irrational_sqrt_two.ne_rat ((m : ℚ) / (v : ℕ)) <| by
      push_cast
      exact (eq_div_iff hvR).mpr (by linarith)

/-- **Theorem 3**: `diophantineDensity` is an abstract density in the sense of Di Nasso and Jin. -/
theorem isAbstractDensity_diophantineDensity : IsAbstractDensity diophantineDensity where
  nonneg := diophantineDensity_nonneg
  le_one := diophantineDensity_le_one
  map_univ := diophantineDensity_univ
  map_of_finite hA := diophantineDensity_eq_zero_of_finite hA
  mono hAB := diophantineDensity_mono hAB

end AbstractDensityProperties

/-! ### Multiples, Non-Homogeneity, Non-Translation-Invariance, and Iyer Sets -/

section MultiplesShiftsAndIyer

/-- For every $m \in \mathbb{N}^+$ (in particular $m \ge 2$), the dilation $m \mathbb{N}^+$ has
full Diophantine density $\delta(m \mathbb{N}^+) = 1$. -/
theorem diophantineDensity_dilate_univ (m : ℕ+) :
    diophantineDensity (dilate m Set.univ) = 1 := by
  refine le_antisymm (diophantineDensity_le_one _) (le_diophantineDensity ?_)
  refine ⟨(m : ℝ), m + 1, fun p q _ hq ↦ ?_⟩
  have hqm : (m : ℕ) + 1 ≤ (q : ℕ) := hq
  let N : ℕ := ((q : ℕ) - 1) / (m : ℕ)
  have hN1 : 1 ≤ N := Nat.div_pos (by omega) m.pos
  obtain ⟨n, hn1, hnN, hdir⟩ :=
    dirichlet_distInt_nat (((m : ℝ) * (p : ℝ)) / ((q : ℕ) : ℝ)) hN1
  let v : ℕ+ := ⟨m.val * n, Nat.mul_pos m.pos hn1⟩
  have hv_mem : v ∈ dilate m Set.univ :=
    ⟨⟨n, hn1⟩, Set.mem_univ _, PNat.coe_injective rfl⟩
  have hv_lt : (v : ℕ) < (q : ℕ) := by
    have hmul : (m : ℕ) * n ≤ (m : ℕ) * N := Nat.mul_le_mul_left (m : ℕ) hnN
    have hdiv : (m : ℕ) * N ≤ (q : ℕ) - 1 := Nat.mul_div_le ((q : ℕ) - 1) (m : ℕ)
    change (m : ℕ) * n < (q : ℕ)
    omega
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hN_ge : ((q : ℕ) : ℝ) / (m : ℝ) ≤ (N : ℝ) + 1 := by
    have hlt_nat : (q : ℕ) - 1 < (m : ℕ) * (N + 1) := by
      have := Nat.lt_mul_div_succ ((q : ℕ) - 1) m.pos
      simpa [N, mul_comm] using this
    have hq_le : (q : ℕ) ≤ (N + 1) * (m : ℕ) := by
      rw [mul_comm] at hlt_nat
      omega
    have hle_real : ((q : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * ((m : ℕ) : ℝ) := by exact_mod_cast hq_le
    exact (div_le_iff₀ hm_pos).mpr hle_real
  have hinv_le : ((N : ℝ) + 1)⁻¹ ≤ (m : ℝ) / ((q : ℕ) : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : ((q : ℕ) : ℝ) / (m : ℝ) * (m : ℝ) = ((q : ℕ) : ℝ) :=
      div_mul_cancel₀ _ hm_pos.ne'
    calc (1 : ℝ) = ((q : ℕ) : ℝ) / ((q : ℕ) : ℝ) := (div_self hq_pos.ne').symm
      _ = (((q : ℕ) : ℝ) / (m : ℝ)) * ((m : ℝ) / ((q : ℕ) : ℝ)) := by
          rw [mul_div_assoc', h1]
      _ ≤ ((N : ℝ) + 1) * ((m : ℝ) / ((q : ℕ) : ℝ)) := by gcongr
      _ = ((m : ℝ) / ((q : ℕ) : ℝ)) * ((N : ℝ) + 1) := mul_comm _ _
  refine ⟨v, hv_mem, hv_lt, ?_⟩
  have hv_eq : ((v : ℕ) : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) =
      (n : ℝ) * (((m : ℝ) * (p : ℝ)) / ((q : ℕ) : ℝ)) := by
    change ((m.val * n : ℕ) : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) = _
    push_cast
    ring
  rw [hv_eq, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact hdir.trans hinv_le

/-- Diophantine density is not $(-1)$-homogeneous: $\delta(2\mathbb{N}^+) = 1 \ne \tfrac{1}{2}
\delta(\mathbb{N}^+)$. -/
theorem not_isNegOneHomogeneous_diophantineDensity :
    ¬ IsNegOneHomogeneous diophantineDensity := by
  intro h
  have h2 := h.dilate_eq 2 Set.univ
  rw [diophantineDensity_dilate_univ 2, diophantineDensity_univ, mul_one] at h2
  norm_num at h2

/-- Diophantine density is not an upper density in the sense of Leonetti and Tringali. -/
theorem not_isUpperDensity_diophantineDensity :
    ¬ IsUpperDensity diophantineDensity :=
  fun h ↦ not_isNegOneHomogeneous_diophantineDensity h.toIsNegOneHomogeneous

/-- For every $m \ge 2$, the right translate $2m\mathbb{N}^+ + m$ has Diophantine density $0$. -/
theorem diophantineDensity_shiftRight_two_mul_dilate {m : ℕ+} (hm : 2 ≤ m) :
    diophantineDensity (shiftRight (dilate (2 * m) Set.univ) m) = 0 := by
  let S : Set ℕ+ := shiftRight (dilate (2 * m) Set.univ) m
  refine le_antisymm ?_ (diophantineDensity_nonneg S)
  by_contra! hpos
  let δ : ℝ := diophantineDensity S / 2
  have hδ0 : 0 < δ := half_pos hpos
  have hδ_lt : δ < diophantineDensity S := half_lt_self hpos
  have hSne : S.Nonempty := ⟨2 * m + m, ⟨2 * m, ⟨1, Set.mem_univ _, mul_one _⟩, rfl⟩⟩
  obtain ⟨C, _, q₀, _, hq₀⟩ :=
    (isDiophantineExp_of_lt_diophantineDensity hSne hδ_lt).exists_pos_const
  have hpow_lim :
      Tendsto (fun n : ℕ ↦ C * ((2 * (m : ℕ) * n + 1 : ℕ) : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have hq_top : Tendsto (fun n : ℕ ↦ (2 * (m : ℕ) * n + 1 : ℕ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
        have hm1 : 1 ≤ (m : ℕ) := m.pos
        nlinarith⟩
    have hr := ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop).comp hq_top
    simpa only [Function.comp_def, mul_zero] using hr.const_mul C
  obtain ⟨n, hn_ge, hn_small⟩ :=
    ((eventually_ge_atTop (q₀ : ℕ)).and
      (hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  let q : ℕ+ := ⟨2 * (m : ℕ) * n + 1, Nat.succ_pos _⟩
  have hq_ge : q₀ ≤ q := by
    change (q₀ : ℕ) ≤ 2 * (m : ℕ) * n + 1
    have hm1 : 1 ≤ (m : ℕ) := m.pos
    nlinarith
  have hcop : IsCoprime (n : ℤ) ((q : ℕ) : ℤ) := by
    refine ⟨-2 * ((m : ℕ) : ℤ), 1, ?_⟩
    change -2 * ((m : ℕ) : ℤ) * (n : ℤ) + 1 * ((2 * (m : ℕ) * n + 1 : ℕ) : ℤ) = 1
    push_cast
    ring
  obtain ⟨v, hvS, hvq, hdist⟩ := hq₀ (n : ℤ) q hcop hq_ge
  rcases mem_shiftRight.mp hvS with ⟨a, ha, hav⟩
  rcases mem_dilate.mp ha with ⟨u, _, hua⟩
  have hv_eq : (v : ℕ) = 2 * (m : ℕ) * (u : ℕ) + (m : ℕ) := by
    rw [← hav, PNat.add_coe, ← hua, PNat.mul_coe, PNat.mul_coe]
    rfl
  have hm2 : (2 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hv_pos : (0 : ℝ) < ((v : ℕ) : ℝ) := by exact_mod_cast v.pos
  have hv_lt_q : ((v : ℕ) : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast hvq
  have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := by positivity
  have hfrac : (v : ℝ) * ((n : ℤ) : ℝ) / ((q : ℕ) : ℝ) =
      ((u : ℕ) : ℝ) + 1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) := by
    have hv_real : (v : ℝ) = 2 * ((m : ℕ) : ℝ) * ((u : ℕ) : ℝ) + ((m : ℕ) : ℝ) := by
      exact_mod_cast hv_eq
    have hq_real : ((q : ℕ) : ℝ) = 2 * ((m : ℕ) : ℝ) * (n : ℝ) + 1 := by
      change ((2 * (m : ℕ) * n + 1 : ℕ) : ℝ) = _
      push_cast
      ring
    rw [Int.cast_natCast, hv_real]
    field_simp [hq_pos.ne', hm_pos.ne']
    rw [hq_real]
    ring
  have herr_pos : 0 < (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) := by positivity
  have herr_lt : (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) < 1 / 4 := by
    have h1 : (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) <
        ((q : ℕ) : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) :=
      div_lt_div_of_pos_right hv_lt_q (by positivity)
    have h2 : ((q : ℕ) : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) =
        1 / (2 * ((m : ℕ) : ℝ)) := by
      field_simp [hq_pos.ne']
    have h3 : 1 / (2 * ((m : ℕ) : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hdist_gt : (1 / 4 : ℝ) < Real.distInt ((v : ℝ) * ((n : ℤ) : ℝ) / ((q : ℕ) : ℝ)) := by
    have hshift :
        ((u : ℕ) : ℝ) + 1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) =
          (1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ))) +
            (((u : ℕ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hfrac, hshift, Real.distInt_add_intCast]
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq
      (1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)))
    rw [hk]
    rcases le_or_gt k 0 with hk0 | hk1
    · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have hsub : 1 / 4 < 1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) - (k : ℝ) := by
        linarith
      exact hsub.trans_le (le_abs_self _)
    · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hsub :
          1 / 4 < (k : ℝ) - (1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ))) := by
        linarith
      calc (1 / 4 : ℝ)
          < (k : ℝ) - (1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ))) := hsub
        _ ≤ |(k : ℝ) - (1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)))| :=
            le_abs_self _
        _ = |1 / 2 - (v : ℝ) / (2 * ((m : ℕ) : ℝ) * ((q : ℕ) : ℝ)) - (k : ℝ)| :=
            abs_sub_comm _ _
  have hq_cast : ((q : ℕ) : ℝ) = ((2 * (m : ℕ) * n + 1 : ℕ) : ℝ) := rfl
  rw [← hq_cast] at hn_small
  linarith

/-- Diophantine density is not translation invariant. -/
theorem not_isTranslationInvariant_diophantineDensity :
    ¬ IsTranslationInvariant diophantineDensity := by
  intro h
  have hshift := h.shiftRight_eq (dilate (2 * 2) Set.univ) 2
  rw [diophantineDensity_shiftRight_two_mul_dilate (m := 2) le_rfl,
    diophantineDensity_dilate_univ] at hshift
  norm_num at hshift

/-- A subset $\mathcal{A} \subseteq \mathbb{N}^+$ is a *Heilbronn set* if for every
$\xi \in \mathbb{R}$ and $\varepsilon > 0$, there exists $v \in \mathcal{A}$ with
$\|v\xi\|_{\mathbb{Z}} < \varepsilon$. -/
@[expose]
def IsHeilbronnSet (A : Set ℕ+) : Prop :=
  ∀ (ξ : ℝ) (ε : ℝ), 0 < ε → ∃ v ∈ A, Real.distInt ((v : ℝ) * ξ) < ε

/-- Definitional unfolding of `IsHeilbronnSet`. -/
theorem isHeilbronnSet_def (A : Set ℕ+) :
    IsHeilbronnSet A =
      (∀ (ξ : ℝ) (ε : ℝ), 0 < ε → ∃ v ∈ A, Real.distInt ((v : ℝ) * ξ) < ε) :=
  rfl

/-- A subset $\mathcal{A} \subseteq \mathbb{N}^+$ is an *$\mathcal{H}$-set* (Iyer 2025) if there
exists an antitone sequence $f(N) \to 0$ such that $\min_{v \in \mathcal{A}, v \le N}
\|v\xi\|_{\mathbb{Z}} \le f(N)$ for all $\xi \in \mathbb{R}$ and $N \in \mathbb{N}^+$. -/
@[expose]
def IsHSet (A : Set ℕ+) : Prop :=
  ∃ f : ℕ → ℝ, Antitone f ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ (ξ : ℝ) (N : ℕ+), ∃ v ∈ A, v ≤ N ∧ Real.distInt ((v : ℝ) * ξ) ≤ f (N : ℕ)

/-- Definitional unfolding of `IsHSet`. -/
theorem isHSet_def (A : Set ℕ+) :
    IsHSet A =
      (∃ f : ℕ → ℝ, Antitone f ∧ Tendsto f atTop (𝓝 0) ∧
        ∀ (ξ : ℝ) (N : ℕ+), ∃ v ∈ A, v ≤ N ∧ Real.distInt ((v : ℝ) * ξ) ≤ f (N : ℕ)) :=
  rfl

/-- A subset $\mathcal{A} \subseteq \mathbb{N}^+$ is a *strong approximating set* (Iyer 2025) if for
every $\theta < 1$, there exists $C_\theta \in \mathbb{R}$ such that for all $\xi \in \mathbb{R}$
and $N \in \mathbb{N}^+$, some $v \in \mathcal{A}$ with $v \le N$ satisfies
$\|v\xi\|_{\mathbb{Z}} \le C_\theta N^{-\theta}$. -/
@[expose]
def IsStrongApproxSet (A : Set ℕ+) : Prop :=
  ∀ θ : ℝ, θ < 1 → ∃ C : ℝ, ∀ (ξ : ℝ) (N : ℕ+),
    ∃ v ∈ A, v ≤ N ∧ Real.distInt ((v : ℝ) * ξ) ≤ C * ((N : ℕ) : ℝ) ^ (-θ)

/-- Definitional unfolding of `IsStrongApproxSet`. -/
theorem isStrongApproxSet_def (A : Set ℕ+) :
    IsStrongApproxSet A =
      (∀ θ : ℝ, θ < 1 → ∃ C : ℝ, ∀ (ξ : ℝ) (N : ℕ+),
        ∃ v ∈ A, v ≤ N ∧ Real.distInt ((v : ℝ) * ξ) ≤ C * ((N : ℕ) : ℝ) ^ (-θ)) :=
  rfl

/-- Every strong approximating set has Diophantine density $1$. -/
theorem IsStrongApproxSet.diophantineDensity_eq_one {A : Set ℕ+} (hA : IsStrongApproxSet A) :
    diophantineDensity A = 1 := by
  refine le_antisymm (diophantineDensity_le_one A) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hε1 : 1 ≤ ε
  · linarith [diophantineDensity_nonneg A]
  · push Not at hε1
    have hθ_lt : 1 - ε < 1 := by linarith
    have hθ_pos : 0 < 1 - ε := by linarith
    obtain ⟨C, hC⟩ := hA (1 - ε) hθ_lt
    let C' : ℝ := max C 1 * (2 : ℝ) ^ (1 - ε)
    have hexp : IsDiophantineExp A (1 - ε) := by
      refine ⟨C', 2, fun p q _ hq ↦ ?_⟩
      have hq2 : 2 ≤ (q : ℕ) := hq
      let N : ℕ+ := ⟨(q : ℕ) - 1, by omega⟩
      obtain ⟨v, hvA, hvN, hdist⟩ := hC ((p : ℝ) / ((q : ℕ) : ℝ)) N
      have hvq : (v : ℕ) < (q : ℕ) := by
        have : (v : ℕ) ≤ (N : ℕ) := hvN
        change (v : ℕ) ≤ (q : ℕ) - 1 at this
        omega
      have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
      have hN_pos : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
      have hhalf : ((q : ℕ) : ℝ) / 2 ≤ ((N : ℕ) : ℝ) := by
        have : (q : ℕ) ≤ 2 * ((q : ℕ) - 1) := by omega
        have hcast : ((q : ℕ) : ℝ) ≤ 2 * ((N : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hrpow_le :
          ((N : ℕ) : ℝ) ^ (-(1 - ε)) ≤ (2 : ℝ) ^ (1 - ε) * ((q : ℕ) : ℝ) ^ (-(1 - ε)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hq_pos zero_lt_two)
          hhalf (neg_nonpos.mpr hθ_pos.le)
        have h2 : (((q : ℕ) : ℝ) / 2) ^ (-(1 - ε)) =
            (2 : ℝ) ^ (1 - ε) * ((q : ℕ) : ℝ) ^ (-(1 - ε)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hq_pos.le (by positivity),
            Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
        exact h1.trans_eq h2
      have hmul : (v : ℝ) * ((p : ℝ) / ((q : ℕ) : ℝ)) = (v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) := by
        ring
      refine ⟨v, hvA, hvq, ?_⟩
      rw [← hmul]
      calc Real.distInt ((v : ℝ) * ((p : ℝ) / ((q : ℕ) : ℝ)))
          ≤ C * ((N : ℕ) : ℝ) ^ (-(1 - ε)) := hdist
        _ ≤ max C 1 * ((N : ℕ) : ℝ) ^ (-(1 - ε)) :=
            mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hN_pos.le _)
        _ ≤ max C 1 * ((2 : ℝ) ^ (1 - ε) * ((q : ℕ) : ℝ) ^ (-(1 - ε))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = C' * ((q : ℕ) : ℝ) ^ (-(1 - ε)) := by dsimp [C']; ring
    linarith [le_diophantineDensity hexp]

end MultiplesShiftsAndIyer

end Papers.arxiv_2610_27497
