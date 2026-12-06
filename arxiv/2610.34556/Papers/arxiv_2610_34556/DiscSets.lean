module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Shiu, "Admissible sets of integers
   in imaginary quadratic fields of class number 1", arXiv:2610.34556,
   https://arxiv.org/abs/2610.34556. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible
public import Papers.arxiv_2610_34556.QuadraticModels

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Admissible Sets in Norm Discs and Bounded Prime-Norm Differences

This module formalizes the two-dimensional admissible sets inside bounded-norm regions and the
resulting prime-gap bounds for Daniel Shiu's *Admissible sets of integers in imaginary quadratic
fields of class number 1* (`arXiv:2610.34556`):
* **Norm-disc diameter bound (`normDiam_lt_four_mul_of_forall_natAbs_norm_lt`,
  `infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible`)**: in any imaginary quadratic
  field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`), the parallelogram identity
  $\mathcal{N}(x + y) + \mathcal{N}(x - y) = 2 \mathcal{N}(x) + 2 \mathcal{N}(y)$ combined with
  nonnegativity $\mathcal{N}(x + y) \ge 0$ implies that any finite subset
  $H \subseteq \mathcal{O}_K$ contained in the open norm disc $\{h : |\mathcal{N}(h)| < B\}$
  ($B > 0$) satisfies $\mathrm{diam}(H) < 4 B$; when $K$ has class number $1$, $|H| \ge 50$, and
  $H$ is ideal-admissible, there are infinitely many pairs of distinct prime elements $\pi_1, \pi_2$
  in $\mathcal{O}_K$ with $|\mathcal{N}(\pi_1 - \pi_2)| < 4 B$;
* **Uniform coordinate-list bridge (`finsetOfCoords`, `isIdealAdmissible_finsetOfCoords`,
  `normDiam_finsetOfCoords_eq_and_exists_maxPair`)**: fast, kernel-decidable integer-coordinate
  criteria over `QuadraticAlgebra ℤ c₀ c₁` establishing cardinality, ideal-admissibility across
  both degree-one and inert prime ideals of $\mathcal{O}_K$, and exact norm diameter together with
  explicit diameter-attaining pairs;
* **Explicit Appendix A admissible sets (`appendixDiscSet`)**: all nine two-dimensional sets from
  Appendix A across $\Delta \in \{3, 4, 7, 8, 11, 19, 43, 67, 163\}$, with verified cardinalities
  ($50$ for $\Delta \neq 67$ and $51$ for $\Delta = 67$), `IsIdealAdmissible`, exact norm diameters
  $147, 218, 452, 454, 441, 397, 341, 400, 503$, and explicit maximizing pairs;
* **Strict-inequality $50$-element sets (`strictDiscSet`)**: explicit $50$-element ideal-admissible
  subsets for all seven fields $\Delta \in \{7, 8, 11, 19, 43, 67, 163\}$ with norm diameters
  $448, 450, 432, 387, 337, 389, 499$ strictly below $452, 454, 441, 397, 341, 400, 503$,
  including the identity `strictDiscSet_sixty_seven_eq_erase` showing that `strictDiscSet 67` is
  obtained by removing $10$ from the $51$-element set `appendixDiscSet 67`;
* **Bounded prime-norm differences (`theorem_two_gaussian`, `theorem_two_gaussianInt`,
  `theorem_two_strict`, `theorem_two_eisenstein_le`)**: infinitude of distinct prime pairs with
  $|\mathcal{N}(\pi_1 - \pi_2)| \le 218$ in $\mathbb{Z}[i]$, strict bounds
  $|\mathcal{N}(\pi_1 - \pi_2)| < 452, 454, 441, 397, 341, 400, 503$ for
  $\Delta \in \{7, 8, 11, 19, 43, 67, 163\}$, and $|\mathcal{N}(\pi_1 - \pi_2)| \le 147$ in the
  Eisenstein integers ($\Delta = 3$), conditional on the external $k(2) \le 50$ sieve hypothesis
  `VatwaniDiscSieveProperty`.

## Main declarations

* `Papers.arxiv_2610_34556.norm_int_parallelogram_of_finrank_eq_two`,
  `Papers.arxiv_2610_34556.normDiam_lt_four_mul_of_forall_natAbs_norm_lt`,
  `Papers.arxiv_2610_34556.infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible`:
  parallelogram norm identity, open-disc diameter bound $< 4 B$, and resulting prime-pair bound.
* `Papers.arxiv_2610_34556.finsetOfCoords`,
  `Papers.arxiv_2610_34556.isIdealAdmissible_finsetOfCoords`,
  `Papers.arxiv_2610_34556.normDiam_finsetOfCoords_le`,
  `Papers.arxiv_2610_34556.normDiam_finsetOfCoords_eq_and_exists_maxPair`:
  uniform `QuadraticAlgebra ℤ c₀ c₁` coordinate-list admissibility and diameter verification API.
* `Papers.arxiv_2610_34556.appendixDiscSet`,
  `Papers.arxiv_2610_34556.card_appendixDiscSet_eq_fifty`,
  `Papers.arxiv_2610_34556.card_appendixDiscSet_sixty_seven`,
  `Papers.arxiv_2610_34556.isIdealAdmissible_appendixDiscSet`,
  `Papers.arxiv_2610_34556.normDiam_appendixDiscSet`,
  `Papers.arxiv_2610_34556.exists_maxPair_appendixDiscSet`,
  `Papers.arxiv_2610_34556.not_normDiam_appendixDiscSet_lt`:
  all nine explicit Appendix A two-dimensional admissible sets and their exact diameters.
* `Papers.arxiv_2610_34556.strictDiscSet`,
  `Papers.arxiv_2610_34556.strictDiscSet_sixty_seven_eq_erase`,
  `Papers.arxiv_2610_34556.card_strictDiscSet`,
  `Papers.arxiv_2610_34556.isIdealAdmissible_strictDiscSet`,
  `Papers.arxiv_2610_34556.normDiam_strictDiscSet_eq`,
  `Papers.arxiv_2610_34556.normDiam_strictDiscSet_lt`:
  strict `< B` $50$-element admissible sets for $\Delta \in \{7, 8, 11, 19, 43, 67, 163\}$.
* `Papers.arxiv_2610_34556.theorem_two_gaussian`,
  `Papers.arxiv_2610_34556.theorem_two_gaussianInt`,
  `Papers.arxiv_2610_34556.theorem_two_strict`,
  `Papers.arxiv_2610_34556.theorem_two_eisenstein_le`:
  main bounded prime-norm difference theorems across all nine class-number-one imaginary quadratic
  fields.

## Source correspondence

* Section 1 (`admissible_gauss.tex`, lines 92--100, Theorem 2 `\label{th:disc}`):
  `theorem_two_gaussian`, `theorem_two_gaussianInt`, `theorem_two_strict`,
  `theorem_two_eisenstein_le`.
* Section 3 (`admissible_gauss.tex`, lines 172--287, Figure 4 `\label{tab:disc}`):
  `normDiam_lt_four_mul_of_forall_natAbs_norm_lt`,
  `infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible`, `appendixDiscSet`,
  `strictDiscSet`.
* Appendix A (`admissible_gauss.tex`, lines 381--717): explicit coordinate sets `appendixDiscSet Δ`
  for $\Delta \in \{3, 4, 7, 8, 11, 19, 43, 67, 163\}$.

## Formalization notes

* **Non-strict versus strict diameter inequalities in Theorem 2 (`admissible_gauss.tex`, lines
  96--99 and 284)**: Theorem 2 writes $\mathcal{N}(\pi_1 - \pi_2) \le 218$ for $\Delta = 4$, and
  strict inequalities $\mathcal{N}(\pi_1 - \pi_2) < 147, 452, 454, 441, 397, 341, 400, 503$ for
  $\Delta = 3, 7, 8, 11, 19, 43, 67, 163$, citing the bolded Table 2 / Appendix A sets in line 284.
  Because a $50$-element admissible set $H$ guarantees infinitely many prime pairs with
  $|\mathcal{N}(\pi_1 - \pi_2)| \le \mathrm{diam}(H)$, sets whose diameter equals $B$ establish
  $\le B$ rather than $< B$. All eight Appendix A sets for
  $\Delta \in \{3, 7, 8, 11, 19, 43, 67, 163\}$ have exact norm diameter equal to $B$
  (`normDiam_appendixDiscSet`, `not_normDiam_appendixDiscSet_lt`, `exists_maxPair_appendixDiscSet`).
  For the seven discriminants $\Delta \in \{7, 8, 11, 19, 43, 67, 163\}$, `strictDiscSet Δ`
  exhibits $50$-element ideal-admissible sets of strictly smaller norm diameters
  $448, 450, 432, 387, 337, 389, 499 < B$, proving the stated strict inequalities $< B$ in
  `theorem_two_strict` (for $\Delta = 67$, Appendix A lists $51$ elements and deleting $10$ drops
  the diameter from $400$ to $389$ via `strictDiscSet_sixty_seven_eq_erase`; for $\Delta = 8$,
  Table 2 line 231 already records an origin-centred set of diameter $450 < 454$). For $\Delta = 3$,
  `appendixDiscSet 3` attains diameter $147$ at $(6 + 5\omega, -7 - 6\omega)$
  (`normDiam_appendixDiscSet_three`), so `theorem_two_eisenstein_le` records the sharp bound
  $|\mathcal{N}(\pi_1 - \pi_2)| \le 147$ proved by the paper's construction.
-/

public section

open NumberField
open scoped NumberField NumberField.RingOfIntegers

namespace Papers.arxiv_2610_34556

/-! ### 1. Open Norm-Disc Diameter Bound `< 4 * B` -/

/-- Parallelogram identity for the integer norm on `𝓞 K` in any quadratic number field `K`
(`[K : ℚ] = 2`): $\mathcal{N}(x + y) + \mathcal{N}(x - y) = 2\mathcal{N}(x) + 2\mathcal{N}(y)$. -/
theorem norm_int_parallelogram_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (x y : 𝓞 K) :
    Algebra.norm ℤ (x + y) + Algebra.norm ℤ (x - y) =
      2 * Algebra.norm ℤ x + 2 * Algebra.norm ℤ y := by
  have hquad : Algebra.IsQuadraticExtension ℤ (𝓞 K) :=
    { toFree := inferInstance
      finrank_eq_two' := (RingOfIntegers.rank K).trans hK }
  obtain ⟨c₀, c₁, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [← Algebra.norm_eq_of_algEquiv e (x + y), ← Algebra.norm_eq_of_algEquiv e (x - y),
    ← Algebra.norm_eq_of_algEquiv e x, ← Algebra.norm_eq_of_algEquiv e y, map_add, map_sub]
  simp only [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  ring

/-- In an imaginary quadratic field `K` (`[K : ℚ] = 2`, `discr K < 0`), every finite subset
`H ⊆ 𝓞 K` whose elements satisfy `|(Algebra.norm ℤ h)| < B` (`0 < B`) has norm diameter strictly
less than `4 * B`. -/
theorem normDiam_lt_four_mul_of_forall_natAbs_norm_lt {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    {H : Finset (𝓞 K)} {B : ℕ} (hB : 0 < B)
    (hH : ∀ h ∈ H, (Algebra.norm ℤ h).natAbs < B) :
    NumberField.RingOfIntegers.normDiam H < 4 * B := by
  have hle : NumberField.RingOfIntegers.normDiam H ≤ 4 * B - 1 := by
    rw [NumberField.RingOfIntegers.normDiam_le_iff]
    intro x hx y hy _
    have hpar := norm_int_parallelogram_of_finrank_eq_two hK x y
    have hnx0 := norm_int_nonneg_of_discr_neg hK hD x
    have hny0 := norm_int_nonneg_of_discr_neg hK hD y
    have hadd0 := norm_int_nonneg_of_discr_neg hK hD (x + y)
    have hsub0 := norm_int_nonneg_of_discr_neg hK hD (x - y)
    have hxB := hH x hx
    have hyB := hH y hy
    omega
  omega

/-- External $k(2) \le 50$ prime-cluster sieve property of Castillo–Hall–Lemke Oliver–Pollack–
Thompson (2015) and Vatwani (2017) for a number field `K`: for every ideal-admissible finite subset
`H ⊆ 𝓞 K` of cardinality at least `50` and every norm threshold `N : ℕ`, there exist `α : 𝓞 K`
and distinct `h₁, h₂ ∈ H` with `N ≤ (Algebra.norm ℤ α).natAbs` such that `α + h₁` and `α + h₂`
are prime elements of `𝓞 K`. -/
def VatwaniDiscSieveProperty (K : Type*) [Field K] : Prop :=
  ∀ {H : Finset (𝓞 K)}, 50 ≤ H.card → NumberField.RingOfIntegers.IsIdealAdmissible H →
    ∀ N : ℕ, ∃ α : 𝓞 K, ∃ h₁ ∈ H, ∃ h₂ ∈ H,
      h₁ ≠ h₂ ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧ Prime (α + h₁) ∧ Prime (α + h₂)

private theorem infinite_prime_pairs_norm_sub_le_normDiam_of_sieve
    {K : Type*} [Field K]
    (hVat : VatwaniDiscSieveProperty K)
    {H : Finset (𝓞 K)} (hcard : 50 ≤ H.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible H) :
    {p : 𝓞 K × 𝓞 K | Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
      (Algebra.norm ℤ (p.1 - p.2)).natAbs ≤
        NumberField.RingOfIntegers.normDiam H}.Infinite := by
  classical
  intro hfin
  let anchors : Finset (𝓞 K) :=
    hfin.toFinset.biUnion fun p => H.image fun y => p.1 - y
  let N : ℕ := anchors.sup (fun x => (Algebra.norm ℤ x).natAbs) + 1
  obtain ⟨α, h₁, hh₁, h₂, hh₂, hne_h, hN, hp₁, hp₂⟩ := hVat hcard hadm N
  let π₁ : 𝓞 K := α + h₁
  let π₂ : 𝓞 K := α + h₂
  have hne : π₁ ≠ π₂ := fun heq => hne_h (add_left_cancel heq)
  have hsub : π₁ - π₂ = h₁ - h₂ := by
    dsimp only [π₁, π₂]
    ring
  have hdiam : (Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ NumberField.RingOfIntegers.normDiam H := by
    rw [hsub]
    exact NumberField.RingOfIntegers.natAbs_norm_sub_le_normDiam hh₁ hh₂ hne_h
  have hmem : (π₁, π₂) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨hp₁, hp₂, hne, hdiam⟩
  have hα_mem : α ∈ anchors :=
    Finset.mem_biUnion.mpr ⟨(π₁, π₂), hmem,
      Finset.mem_image.mpr ⟨h₁, hh₁, add_sub_cancel_right α h₁⟩⟩
  have hα_le : (Algebra.norm ℤ α).natAbs ≤ anchors.sup (fun x => (Algebra.norm ℤ x).natAbs) :=
    Finset.le_sup (f := fun x : 𝓞 K => (Algebra.norm ℤ x).natAbs) hα_mem
  omega

/-- In an imaginary quadratic field `K` of class number `1`, conditional on
`VatwaniDiscSieveProperty K`, any ideal-admissible finite subset `H ⊆ 𝓞 K` of cardinality at least
`50` contained in the open norm disc `{h : (Algebra.norm ℤ h).natAbs < B}` yields infinitely many
pairs of distinct prime elements `π₁, π₂ ∈ 𝓞 K` with `(Algebra.norm ℤ (π₁ - π₂)).natAbs < 4 * B`. -/
theorem infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible
    {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    (_hcls : NumberField.classNumber K = 1)
    (hVat : VatwaniDiscSieveProperty K)
    {H : Finset (𝓞 K)} {B : ℕ} (hcard : 50 ≤ H.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible H)
    (hH : ∀ h ∈ H, (Algebra.norm ℤ h).natAbs < B) :
    {p : 𝓞 K × 𝓞 K | Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
      (Algebra.norm ℤ (p.1 - p.2)).natAbs < 4 * B}.Infinite := by
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hH h₀ hh₀)
  have hdiam := normDiam_lt_four_mul_of_forall_natAbs_norm_lt hK hD hB hH
  refine (infinite_prime_pairs_norm_sub_le_normDiam_of_sieve hVat hcard hadm).mono ?_
  rintro _ ⟨hp1, hp2, hne, hle⟩
  exact ⟨hp1, hp2, hne, lt_of_le_of_lt hle hdiam⟩

/-! ### 2. Uniform `QuadraticAlgebra ℤ` Coordinate Bridge for Admissibility and Diameter -/

/-- Binary quadratic norm form $x^2 + c_1 x y - c_0 y^2$ of `QuadraticAlgebra ℤ c₀ c₁`. -/
def quadNormForm (c₀ c₁ x y : ℤ) : ℤ :=
  x ^ 2 + c₁ * x * y - c₀ * y ^ 2

/-- Defining monic quadratic polynomial $r^2 - c_1 r - c_0$ of the generator $\langle 0, 1 \rangle$
in `QuadraticAlgebra ℤ c₀ c₁`. -/
def quadMinPolyEval (c₀ c₁ r : ℤ) : ℤ :=
  r ^ 2 - c₁ * r - c₀

/-- Maps a list of integer coordinate pairs `(a, b)` into `Finset (𝓞 K)` along a ring isomorphism
`e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁`. -/
noncomputable def finsetOfCoords {K : Type*} [Field K] {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁) (pts : List (ℤ × ℤ)) : Finset (𝓞 K) :=
  pts.toFinset.map
    ⟨fun p => e.symm ⟨p.1, p.2⟩, fun p q hpq => by
      have h := e.symm.injective hpq
      exact Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)⟩

/-- Unfolding definition of `finsetOfCoords`. -/
theorem finsetOfCoords_def {K : Type*} [Field K] {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁) (pts : List (ℤ × ℤ)) :
    finsetOfCoords e pts =
      pts.toFinset.map
        ⟨fun p => e.symm ⟨p.1, p.2⟩, fun p q hpq => by
          have h := e.symm.injective hpq
          exact Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)⟩ := by
  rfl

/-- Membership in `finsetOfCoords e pts`. -/
@[simp, grind =]
theorem mem_finsetOfCoords_iff {K : Type*} [Field K] {c₀ c₁ : ℤ}
    {e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁} {pts : List (ℤ × ℤ)} {x : 𝓞 K} :
    x ∈ finsetOfCoords e pts ↔ ∃ p ∈ pts, e.symm ⟨p.1, p.2⟩ = x := by
  rw [finsetOfCoords_def, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩

/-- Coordinate membership in `finsetOfCoords e pts`. -/
theorem symm_mk_mem_finsetOfCoords_iff {K : Type*} [Field K] {c₀ c₁ : ℤ}
    {e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁} {pts : List (ℤ × ℤ)} {a b : ℤ} :
    e.symm ⟨a, b⟩ ∈ finsetOfCoords e pts ↔ (a, b) ∈ pts := by
  rw [mem_finsetOfCoords_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, heq⟩
    have h := e.symm.injective heq
    have hx : x = a := congrArg QuadraticAlgebra.re h
    have hy : y = b := congrArg QuadraticAlgebra.im h
    subst hx hy
    exact hmem
  · intro hmem
    exact ⟨(a, b), hmem, rfl⟩

/-- When `pts` is duplicate-free, `finsetOfCoords e pts` has cardinality `pts.length`. -/
theorem card_finsetOfCoords {K : Type*} [Field K] {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁) {pts : List (ℤ × ℤ)} (hnodup : pts.Nodup) :
    (finsetOfCoords e pts).card = pts.length := by
  rw [finsetOfCoords_def, Finset.card_map, List.toFinset_card_of_nodup hnodup]

/-- Erasing a coordinate pair from a duplicate-free list erases the corresponding element from
`finsetOfCoords e pts`. -/
theorem finsetOfCoords_erase {K : Type*} [Field K] {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁) {pts : List (ℤ × ℤ)} (hnodup : pts.Nodup)
    (p₀ : ℤ × ℤ) :
    finsetOfCoords e (pts.erase p₀) =
      (finsetOfCoords e pts).erase (e.symm ⟨p₀.1, p₀.2⟩) := by
  ext x
  rw [mem_finsetOfCoords_iff, Finset.mem_erase, mem_finsetOfCoords_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq_ne, hq_mem⟩ := (hnodup.mem_erase_iff).mp hq
    refine ⟨?_, q, hq_mem, rfl⟩
    intro heq
    have h := e.symm.injective heq
    exact hq_ne (Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h))
  · rintro ⟨hne, q, hq_mem, rfl⟩
    refine ⟨q, (hnodup.mem_erase_iff).mpr ⟨?_, hq_mem⟩, rfl⟩
    rintro rfl
    exact hne rfl

/-- Upper-triangular pairwise norm-difference bound checker on integer coordinate lists. -/
def checkNormPairsLe (c₀ c₁ D : ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | p :: ps =>
    ps.all (fun q => decide (quadNormForm c₀ c₁ (p.1 - q.1) (p.2 - q.2) ≤ D)) &&
      checkNormPairsLe c₀ c₁ D ps

private theorem quadNormForm_neg (c₀ c₁ x y : ℤ) :
    quadNormForm c₀ c₁ (-x) (-y) = quadNormForm c₀ c₁ x y := by
  simp only [quadNormForm]
  ring

private theorem quadNormForm_sub_le_of_checkNormPairsLe {c₀ c₁ : ℤ} {D : ℕ}
    {pts : List (ℤ × ℤ)} (h : checkNormPairsLe c₀ c₁ (D : ℤ) pts = true) :
    ∀ p ∈ pts, ∀ q ∈ pts, quadNormForm c₀ c₁ (p.1 - q.1) (p.2 - q.2) ≤ (D : ℤ) := by
  induction pts with
  | nil =>
    intro _ hp
    cases hp
  | cons r ps ih =>
    simp only [checkNormPairsLe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr, hps⟩ := h
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp_ps <;> rcases List.mem_cons.mp hq with rfl | hq_ps
    · simp only [sub_self, quadNormForm, sq, mul_zero, add_zero]
      exact Nat.cast_nonneg D
    · exact hr q hq_ps
    · have hsym : quadNormForm c₀ c₁ (p.1 - q.1) (p.2 - q.2) =
          quadNormForm c₀ c₁ (q.1 - p.1) (q.2 - p.2) := by
        rw [← quadNormForm_neg]
        congr 1 <;> ring
      rw [hsym]
      exact hr p hp_ps
    · exact ih hps p hp_ps q hq_ps

/-- Upper bound on `normDiam (finsetOfCoords e pts)` from `checkNormPairsLe`. -/
theorem normDiam_finsetOfCoords_le {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁)
    (hnorm : ∀ z : QuadraticAlgebra ℤ c₀ c₁,
      Algebra.norm ℤ (e.symm z) = quadNormForm c₀ c₁ z.re z.im)
    {pts : List (ℤ × ℤ)} {D : ℕ}
    (hcheck : checkNormPairsLe c₀ c₁ (D : ℤ) pts = true) :
    NumberField.RingOfIntegers.normDiam (finsetOfCoords e pts) ≤ D := by
  rw [NumberField.RingOfIntegers.normDiam_le_iff]
  intro x hx y hy _
  obtain ⟨p, hp, rfl⟩ := mem_finsetOfCoords_iff.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_finsetOfCoords_iff.mp hy
  have hsub : e.symm ⟨p.1, p.2⟩ - e.symm ⟨q.1, q.2⟩ = e.symm ⟨p.1 - q.1, p.2 - q.2⟩ := by
    rw [← map_sub]
    rfl
  have hnn := norm_int_nonneg_of_discr_neg hK hD (e.symm ⟨p.1 - q.1, p.2 - q.2⟩)
  rw [hsub, hnorm]
  rw [hnorm] at hnn
  have hle := quadNormForm_sub_le_of_checkNormPairsLe hcheck p hp q hq
  dsimp only at hnn ⊢
  omega

/-- Exact `normDiam` and explicit maximizing-pair witness for `finsetOfCoords e pts`. -/
theorem normDiam_finsetOfCoords_eq_and_exists_maxPair {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁)
    (hnorm : ∀ z : QuadraticAlgebra ℤ c₀ c₁,
      Algebra.norm ℤ (e.symm z) = quadNormForm c₀ c₁ z.re z.im)
    {pts : List (ℤ × ℤ)} {D : ℕ} {p₁ p₂ : ℤ × ℤ}
    (hcheck : checkNormPairsLe c₀ c₁ (D : ℤ) pts = true)
    (hp₁ : p₁ ∈ pts) (hp₂ : p₂ ∈ pts) (hne : p₁ ≠ p₂)
    (hpair : (quadNormForm c₀ c₁ (p₁.1 - p₂.1) (p₁.2 - p₂.2)).natAbs = D) :
    NumberField.RingOfIntegers.normDiam (finsetOfCoords e pts) = D ∧
      e.symm ⟨p₁.1, p₁.2⟩ ∈ finsetOfCoords e pts ∧
      e.symm ⟨p₂.1, p₂.2⟩ ∈ finsetOfCoords e pts ∧
      e.symm ⟨p₁.1, p₁.2⟩ ≠ e.symm ⟨p₂.1, p₂.2⟩ ∧
      (Algebra.norm ℤ (e.symm ⟨p₁.1, p₁.2⟩ - e.symm ⟨p₂.1, p₂.2⟩)).natAbs = D := by
  have hle := normDiam_finsetOfCoords_le hK hD e hnorm hcheck
  have hx : e.symm ⟨p₁.1, p₁.2⟩ ∈ finsetOfCoords e pts :=
    symm_mk_mem_finsetOfCoords_iff.mpr hp₁
  have hy : e.symm ⟨p₂.1, p₂.2⟩ ∈ finsetOfCoords e pts :=
    symm_mk_mem_finsetOfCoords_iff.mpr hp₂
  have hxy : e.symm ⟨p₁.1, p₁.2⟩ ≠ e.symm ⟨p₂.1, p₂.2⟩ := by
    intro heq
    have h := e.symm.injective heq
    exact hne (Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h))
  have hval : (Algebra.norm ℤ (e.symm ⟨p₁.1, p₁.2⟩ - e.symm ⟨p₂.1, p₂.2⟩)).natAbs = D := by
    have hsub : e.symm ⟨p₁.1, p₁.2⟩ - e.symm ⟨p₂.1, p₂.2⟩ =
        e.symm ⟨p₁.1 - p₂.1, p₁.2 - p₂.2⟩ := by
      rw [← map_sub]
      rfl
    rw [hsub, hnorm]
    exact hpair
  have hge : D ≤ NumberField.RingOfIntegers.normDiam (finsetOfCoords e pts) := by
    rw [← hval]
    exact NumberField.RingOfIntegers.natAbs_norm_sub_le_normDiam hx hy hxy
  exact ⟨le_antisymm hle hge, hx, hy, hxy, hval⟩

/-- Decidable local admissibility check at a rational prime `p` on integer coordinate pairs in
`QuadraticAlgebra ℤ c₀ c₁`, covering both degree-one factors (`quadMinPolyEval c₀ c₁ r ≡ 0 (mod p)`)
and inert primes (`p^2 ≤ pts.length` with no roots mod `p`). -/
def checkAdmissibleAtPrime (c₀ c₁ : ℤ) (pts : List (ℤ × ℤ)) (p : ℕ) : Bool :=
  let pz : ℤ := p
  let roots : List ℕ := (List.range p).filter fun (r : ℕ) =>
    decide (pz ∣ quadMinPolyEval c₀ c₁ (r : ℤ))
  roots.all (fun (r : ℕ) =>
    (List.range p).any fun (m : ℕ) =>
      pts.all fun pt => decide (¬ (pz ∣ (pt.1 + pt.2 * (r : ℤ) - (m : ℤ))))) &&
  (if decide (roots = [] ∧ p ^ 2 ≤ pts.length) then
    (List.range p).any fun (m₁ : ℕ) =>
      (List.range p).any fun (m₂ : ℕ) =>
        pts.all fun pt =>
          decide (¬ (pz ∣ (pt.1 - (m₁ : ℤ)) ∧ pz ∣ (pt.2 - (m₂ : ℤ))))
  else true)

/-- Full decidable ideal-admissibility checker on integer coordinate pairs for
`QuadraticAlgebra ℤ c₀ c₁`. -/
def checkCoordsAdmissible (c₀ c₁ : ℤ) (pts : List (ℤ × ℤ)) : Bool :=
  (List.range (pts.length + 1)).all fun p =>
    if decide p.Prime then checkAdmissibleAtPrime c₀ c₁ pts p else true

private theorem int_dvd_of_intCast_mem_of_prime {R : Type*} [CommRing R] {Q : Ideal R}
    (hQ : Q ≠ ⊤) {p : ℕ} (hp : p.Prime) (hpQ : (p : R) ∈ Q) {n : ℤ} (hnQ : (n : R) ∈ Q) :
    (p : ℤ) ∣ n := by
  by_contra hndvd
  have hcop : IsCoprime (p : ℤ) n :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  apply hQ
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : R) = (u : R) * (p : R) + (v : R) * (n : R) := by
    calc (1 : R) = ((1 : ℤ) : R) := Int.cast_one.symm
      _ = ((u * (p : ℤ) + v * n : ℤ) : R) := by rw [huv]
      _ = (u : R) * (p : R) + (v : R) * (n : R) := by push_cast; rfl
  rw [h1]
  exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hnQ)

private theorem quadAlgebra_factor_neg_minPoly (c₀ c₁ r : ℤ) :
    (⟨-r, 1⟩ : QuadraticAlgebra ℤ c₀ c₁) * ⟨r - c₁, 1⟩ =
      (-(quadMinPolyEval c₀ c₁ r : QuadraticAlgebra ℤ c₀ c₁)) := by
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_intCast,
      Int.cast_id, quadMinPolyEval]
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_intCast]
    ring

private theorem exists_root_of_natCard_quotient_eq_prime {c₀ c₁ : ℤ}
    {Q : Ideal (QuadraticAlgebra ℤ c₀ c₁)} (hQ : Q.IsPrime)
    [Finite (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q)] {p : ℕ} (hp : p.Prime)
    (hpQ : (p : QuadraticAlgebra ℤ c₀ c₁) ∈ Q)
    (hcard : Nat.card (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q) = p) :
    ∃ r : ℕ, r < p ∧
      (⟨-(r : ℤ), 1⟩ : QuadraticAlgebra ℤ c₀ c₁) ∈ Q ∧
      (p : ℤ) ∣ quadMinPolyEval c₀ c₁ (r : ℤ) := by
  let _ : Fintype (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q) :=
    Fintype.ofFinite (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q)
  let f : Fin p → QuadraticAlgebra ℤ c₀ c₁ ⧸ Q :=
    fun i => Ideal.Quotient.mk Q (i.1 : QuadraticAlgebra ℤ c₀ c₁)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hdiff : (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : QuadraticAlgebra ℤ c₀ c₁) ∈ Q := by
      have hsub : (i.1 : QuadraticAlgebra ℤ c₀ c₁) - (j.1 : QuadraticAlgebra ℤ c₀ c₁) ∈ Q :=
        Ideal.Quotient.eq.mp hij
      simpa using hsub
    obtain ⟨k, hk⟩ := int_dvd_of_intCast_mem_of_prime hQ.ne_top hp hpQ hdiff
    have hi := i.2
    have hj := j.2
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hlt | h0 | hgt
      · exfalso
        have hk1 : k ≤ -1 := by omega
        nlinarith
      · exact h0
      · exfalso
        have hk1 : 1 ≤ k := by omega
        nlinarith
    rw [hk0, mul_zero] at hk
    exact Fin.ext (by omega)
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard]
  obtain ⟨⟨r, hr⟩, hrf⟩ := hf_bij.2 (Ideal.Quotient.mk Q (⟨0, 1⟩ : QuadraticAlgebra ℤ c₀ c₁))
  have hmem : (⟨-(r : ℤ), 1⟩ : QuadraticAlgebra ℤ c₀ c₁) ∈ Q := by
    have hsub :
        (⟨0, 1⟩ : QuadraticAlgebra ℤ c₀ c₁) - (r : QuadraticAlgebra ℤ c₀ c₁) ∈ Q :=
      Ideal.Quotient.eq.mp hrf.symm
    have heq :
        (⟨0, 1⟩ : QuadraticAlgebra ℤ c₀ c₁) - (r : QuadraticAlgebra ℤ c₀ c₁) = ⟨-(r : ℤ), 1⟩ := by
      ext <;> simp
    rwa [heq] at hsub
  have hpolyQ : ((quadMinPolyEval c₀ c₁ (r : ℤ)) : QuadraticAlgebra ℤ c₀ c₁) ∈ Q := by
    have hmul :
        (⟨-(r : ℤ), 1⟩ : QuadraticAlgebra ℤ c₀ c₁) * ⟨(r : ℤ) - c₁, 1⟩ ∈ Q :=
      Q.mul_mem_right _ hmem
    rw [quadAlgebra_factor_neg_minPoly] at hmul
    simpa using Q.neg_mem hmul
  exact ⟨r, hr, hmem, int_dvd_of_intCast_mem_of_prime hQ.ne_top hp hpQ hpolyQ⟩

private theorem not_dvd_quadMinPolyEval_of_prime_natCast {c₀ c₁ : ℤ} {p : ℕ} (hp : p.Prime)
    (hpr : Prime (p : QuadraticAlgebra ℤ c₀ c₁)) (r : ℕ) :
    ¬ ((p : ℤ) ∣ quadMinPolyEval c₀ c₁ (r : ℤ)) := by
  rintro ⟨k, hk⟩
  have hdvd :
      (p : QuadraticAlgebra ℤ c₀ c₁) ∣
        (⟨-(r : ℤ), 1⟩ : QuadraticAlgebra ℤ c₀ c₁) * ⟨(r : ℤ) - c₁, 1⟩ := by
    refine ⟨((-k : ℤ) : QuadraticAlgebra ℤ c₀ c₁), ?_⟩
    rw [quadAlgebra_factor_neg_minPoly]
    ext <;>
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
        Int.cast_id, hk] <;>
      ring
  have him_one : ∀ t : ℤ, ¬ ((p : QuadraticAlgebra ℤ c₀ c₁) ∣ ⟨t, 1⟩) := by
    rintro t ⟨w, hw⟩
    have him : (1 : ℤ) = ((p : QuadraticAlgebra ℤ c₀ c₁) * w).im :=
      congrArg QuadraticAlgebra.im hw
    have hpw : ((p : QuadraticAlgebra ℤ c₀ c₁) * w).im = (p : ℤ) * w.im := by simp
    rw [hpw] at him
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    rcases lt_trichotomy w.im 0 with hlt | h0 | hgt
    · have hw1 : w.im ≤ -1 := by omega
      nlinarith
    · rw [h0, mul_zero] at him
      omega
    · have hw1 : 1 ≤ w.im := by omega
      nlinarith
  rcases hpr.dvd_or_dvd hdvd with h1 | h2
  · exact him_one (-(r : ℤ)) h1
  · exact him_one ((r : ℤ) - c₁) h2

/-- Uniform ideal-admissibility theorem for coordinate lists in imaginary quadratic fields of
class number `1`: if `pts` is duplicate-free and `checkCoordsAdmissible c₀ c₁ pts = true`, then
`finsetOfCoords e pts` is ideal-admissible in `𝓞 K`. -/
theorem isIdealAdmissible_finsetOfCoords {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    (hPID : IsPrincipalIdealRing (𝓞 K)) {c₀ c₁ : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ c₀ c₁) {pts : List (ℤ × ℤ)}
    (hnodup : pts.Nodup) (hadm : checkCoordsAdmissible c₀ c₁ pts = true) :
    NumberField.RingOfIntegers.IsIdealAdmissible (finsetOfCoords e pts) := by
  refine NumberField.RingOfIntegers.isIdealAdmissible_of_ringEquiv_forall_finite_quotient e ?_
  intro Q hQ hfin hcard_le
  rw [card_finsetOfCoords e hnodup] at hcard_le
  let P : Ideal (𝓞 K) := Q.comap (e : 𝓞 K →+* QuadraticAlgebra ℤ c₀ c₁)
  have hPprime : P.IsPrime := hQ.comap (e : 𝓞 K →+* QuadraticAlgebra ℤ c₀ c₁)
  have hmap : Q = P.map (e : 𝓞 K →+* QuadraticAlgebra ℤ c₀ c₁) :=
    (Ideal.map_comap_of_surjective (e : 𝓞 K →+* QuadraticAlgebra ℤ c₀ c₁) e.surjective Q).symm
  let φ : 𝓞 K ⧸ P ≃+* QuadraticAlgebra ℤ c₀ c₁ ⧸ Q := Ideal.quotientEquiv P Q e hmap
  have hPne : P ≠ ⊥ := by
    intro hPbot
    let ψ : 𝓞 K ⧸ (⊥ : Ideal (𝓞 K)) ≃+* QuadraticAlgebra ℤ c₀ c₁ ⧸ Q :=
      Ideal.quotientEquiv ⊥ Q e (hPbot ▸ hmap)
    have hinf_bot : Infinite (𝓞 K ⧸ (⊥ : Ideal (𝓞 K))) :=
      Infinite.of_injective (RingEquiv.quotientBot (𝓞 K)).symm
        (RingEquiv.quotientBot (𝓞 K)).symm.injective
    have hinf_Q : Infinite (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q) :=
      Infinite.of_injective ψ ψ.injective
    exact not_finite (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q)
  have hcard_eq : Ideal.absNorm P = Nat.card (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr φ.toEquiv]
  have _ : P.IsMaximal := hPprime.isMaximal hPne
  obtain ⟨p, n, hn_pos, hp_mem, hp, habs⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  obtain ⟨π, hπ⟩ := hPID.principal P
  rw [Ideal.submodule_span_eq] at hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hPne (by simpa using hπ)
  have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hπ ▸ hPprime)
  have hπ_dvd : π ∣ (p : 𝓞 K) := Ideal.mem_span_singleton.mp (hπ ▸ hp_mem)
  obtain ⟨c, hc⟩ := hπ_dvd
  have hnorm_p : (Algebra.norm ℤ (p : 𝓞 K)).natAbs = p ^ 2 := by
    rw [Algebra.norm_natCast, RingOfIntegers.rank, hK, Int.natAbs_pow, Int.natAbs_natCast]
  have hnorm_π : (Algebra.norm ℤ π).natAbs = p ^ n := by
    rw [← Ideal.absNorm_span_singleton, ← hπ, habs]
  have hmul_norm := congrArg (fun w : 𝓞 K => (Algebra.norm ℤ w).natAbs) hc
  rw [hnorm_p, map_mul, Int.natAbs_mul, hnorm_π] at hmul_norm
  have hn_le : n ≤ 2 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ⟨(Algebra.norm ℤ c).natAbs, hmul_norm⟩
  have habs_le : p ^ n ≤ pts.length := habs ▸ (hcard_eq.trans_le hcard_le)
  have hp_le_len : p ≤ pts.length := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn_pos
      _ ≤ pts.length := habs_le
  simp only [checkCoordsAdmissible, List.all_eq_true, List.mem_range] at hadm
  have hp_adm : checkAdmissibleAtPrime c₀ c₁ pts p = true := by
    have h := hadm p (Nat.lt_succ_of_le hp_le_len)
    simpa [hp] using h
  simp only [checkAdmissibleAtPrime, Bool.and_eq_true] at hp_adm
  obtain ⟨hdeg1, hinert⟩ := hp_adm
  have hpQ : (p : QuadraticAlgebra ℤ c₀ c₁) ∈ Q := by
    rw [hmap]
    simpa using Ideal.mem_map_of_mem (e : 𝓞 K →+* QuadraticAlgebra ℤ c₀ c₁) hp_mem
  interval_cases n
  · rw [pow_one] at habs
    have hcard_Q : Nat.card (QuadraticAlgebra ℤ c₀ c₁ ⧸ Q) = p := hcard_eq.symm.trans habs
    obtain ⟨r, hr, hrQ, hdvd_poly⟩ :=
      exists_root_of_natCard_quotient_eq_prime hQ hp hpQ hcard_Q
    simp only [List.all_eq_true, List.any_eq_true, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hdeg1
    obtain ⟨m, _, hm_pts⟩ := hdeg1 r ⟨hr, hdvd_poly⟩
    refine ⟨((m : ℤ) : QuadraticAlgebra ℤ c₀ c₁), ?_⟩
    intro x hx hmemQ
    obtain ⟨pt, hpt_mem, rfl⟩ := mem_finsetOfCoords_iff.mp hx
    rw [e.apply_symm_apply] at hmemQ
    have hlin :
        (((pt.1 + pt.2 * (r : ℤ) - (m : ℤ) : ℤ)) : QuadraticAlgebra ℤ c₀ c₁) =
          (⟨pt.1, pt.2⟩ : QuadraticAlgebra ℤ c₀ c₁) - ((m : ℤ) : QuadraticAlgebra ℤ c₀ c₁) -
            ((pt.2 : QuadraticAlgebra ℤ c₀ c₁) * ⟨-(r : ℤ), 1⟩) := by
      ext <;>
        simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          Int.cast_id] <;>
        ring
    have hlinQ : (((pt.1 + pt.2 * (r : ℤ) - (m : ℤ) : ℤ)) : QuadraticAlgebra ℤ c₀ c₁) ∈ Q := by
      rw [hlin]
      exact Q.sub_mem hmemQ (Q.mul_mem_left _ hrQ)
    exact hm_pts pt hpt_mem (int_dvd_of_intCast_mem_of_prime hQ.ne_top hp hpQ hlinQ)
  · have hc_unit : IsUnit c := by
      rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
      have hp_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have hP_span : P = Ideal.span {(p : 𝓞 K)} := by
      rw [hπ, hc, Ideal.span_singleton_mul_right_unit hc_unit]
    have hassoc : Associated π (p : 𝓞 K) := ⟨hc_unit.unit, hc.symm⟩
    have hpK_prime : Prime (p : 𝓞 K) := hassoc.prime_iff.mp hπ_prime
    have hpR_prime : Prime (p : QuadraticAlgebra ℤ c₀ c₁) := by
      simpa using (MulEquiv.prime_iff e).mpr hpK_prime
    have hQ_span : Q = Ideal.span {(p : QuadraticAlgebra ℤ c₀ c₁)} := by
      rw [hmap, hP_span, Ideal.map_span, Set.image_singleton, map_natCast]
    have hroots_empty :
        ((List.range p).filter fun (r : ℕ) =>
          decide ((p : ℤ) ∣ quadMinPolyEval c₀ c₁ (r : ℤ))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r _
      simp [not_dvd_quadMinPolyEval_of_prime_natCast hp hpR_prime r]
    have hcond :
        decide (((List.range p).filter fun (r : ℕ) =>
          decide ((p : ℤ) ∣ quadMinPolyEval c₀ c₁ (r : ℤ))) = [] ∧ p ^ 2 ≤ pts.length) = true :=
      decide_eq_true ⟨hroots_empty, habs_le⟩
    rw [hcond] at hinert
    simp only [↓reduceIte, List.any_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hinert
    obtain ⟨m₁, _, m₂, _, hm_pts⟩ := hinert
    refine ⟨(⟨(m₁ : ℤ), (m₂ : ℤ)⟩ : QuadraticAlgebra ℤ c₀ c₁), ?_⟩
    intro x hx hmemQ
    obtain ⟨pt, hpt_mem, rfl⟩ := mem_finsetOfCoords_iff.mp hx
    rw [e.apply_symm_apply, hQ_span, Ideal.mem_span_singleton] at hmemQ
    obtain ⟨w, hw⟩ := hmemQ
    have hre : pt.1 - (m₁ : ℤ) = (p : ℤ) * w.re := by
      simpa using congrArg QuadraticAlgebra.re hw
    have him : pt.2 - (m₂ : ℤ) = (p : ℤ) * w.im := by
      simpa using congrArg QuadraticAlgebra.im hw
    exact hm_pts pt hpt_mem ⟨⟨w.re, hre⟩, ⟨w.im, him⟩⟩

/-! ### 3. Specialization to `heegnerField Δ` -/

/-- Canonical ring equivalence `𝓞 (heegnerField 4) ≃+* QuadraticAlgebra ℤ (-1) 0` preserving
coordinates with `ringOfIntegersFourEquivGaussianInt`. -/
noncomputable def ringOfIntegersFourQuadEquiv :
    𝓞 (heegnerField 4) ≃+* QuadraticAlgebra ℤ (-1) 0 :=
  ringOfIntegersFourEquivGaussianInt.trans quadraticAlgebraNegOneEquivGaussianInt.symm

private theorem norm_ringOfIntegersFourQuadEquiv_symm (z : QuadraticAlgebra ℤ (-1) 0) :
    Algebra.norm ℤ (ringOfIntegersFourQuadEquiv.symm z) = quadNormForm (-1) 0 z.re z.im := by
  change Algebra.norm ℤ (ringOfIntegersFourEquivGaussianInt.symm
    (quadraticAlgebraNegOneEquivGaussianInt z)) = _
  rw [norm_ringOfIntegersFourEquivGaussianInt_symm]
  simp only [quadraticAlgebraNegOneEquivGaussianInt_re, quadraticAlgebraNegOneEquivGaussianInt_im,
    quadNormForm]
  ring

private theorem norm_ringOfIntegersEightQuadEquiv_symm (z : orderEight) :
    Algebra.norm ℤ (ringOfIntegersEightEquiv.toRingEquiv.symm z) =
      quadNormForm (-2) 0 z.re z.im := by
  change Algebra.norm ℤ (ringOfIntegersEightEquiv.symm z) = _
  rw [norm_ringOfIntegersEightEquiv_symm]
  simp only [quadNormForm]
  ring

private theorem norm_ringOfIntegersShiuQuadEquiv_symm {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    Algebra.norm ℤ ((ringOfIntegersShiuOrderEquiv hsf hΔ4).toRingEquiv.symm z) =
      quadNormForm (-shiuParam Δ) (-1) z.re z.im := by
  change Algebra.norm ℤ ((ringOfIntegersShiuOrderEquiv hsf hΔ4).symm z) = _
  rw [norm_ringOfIntegersShiuOrderEquiv_symm hsf hΔ4]
  simp only [quadNormForm]
  ring

/-- Uniform coordinate-to-`Finset (𝓞 (heegnerField Δ))` constructor matching the basis generators
$i$ ($\Delta = 4$), $\sqrt{-2}$ ($\Delta = 8$), and $\alpha_\Delta = (-1 + \sqrt{-\Delta})/2$
($\Delta \in \{3, 7, 11, 19, 43, 67, 163\}$). -/
noncomputable def heegnerFinsetOfCoords :
    (Δ : ℕ) → [NeZero Δ] → List (ℤ × ℤ) → Finset (𝓞 (heegnerField Δ))
  | 4, _, pts => finsetOfCoords ringOfIntegersFourQuadEquiv pts
  | 8, _, pts => finsetOfCoords ringOfIntegersEightEquiv.toRingEquiv pts
  | Δ, _, pts =>
    if hodd : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163 then
      let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd
      finsetOfCoords (ringOfIntegersShiuOrderEquiv h.1 h.2).toRingEquiv pts
    else
      ∅

/-- Evaluation of `heegnerFinsetOfCoords 4` via `ringOfIntegersFourQuadEquiv`. -/
theorem heegnerFinsetOfCoords_four (pts : List (ℤ × ℤ)) :
    heegnerFinsetOfCoords 4 pts = finsetOfCoords ringOfIntegersFourQuadEquiv pts := by
  simp [heegnerFinsetOfCoords]

/-- Evaluation of `heegnerFinsetOfCoords 8` via `ringOfIntegersEightEquiv`. -/
theorem heegnerFinsetOfCoords_eight (pts : List (ℤ × ℤ)) :
    heegnerFinsetOfCoords 8 pts = finsetOfCoords ringOfIntegersEightEquiv.toRingEquiv pts := by
  simp [heegnerFinsetOfCoords]

/-- Evaluation of `heegnerFinsetOfCoords Δ` via `ringOfIntegersShiuOrderEquiv` for odd Heegner
discriminants `Δ ∈ {3, 7, 11, 19, 43, 67, 163}`. -/
theorem heegnerFinsetOfCoords_odd {Δ : ℕ} [NeZero Δ]
    (hodd : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) (pts : List (ℤ × ℤ)) :
    heegnerFinsetOfCoords Δ pts =
      finsetOfCoords
        (ringOfIntegersShiuOrderEquiv
          (squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd).1
          (squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd).2).toRingEquiv pts := by
  rcases hodd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [heegnerFinsetOfCoords]

/-! ### 4. Explicit Appendix A Two-Dimensional Admissible Sets (`appendixDiscSet`) -/

/-- Explicit integer coordinate lists for all nine two-dimensional sets in $\mathcal{O}_K$ across
$\Delta \in \{3, 4, 7, 8, 11, 19, 43, 67, 163\}$. -/
def appendixDiscCoords : ℕ → List (ℤ × ℤ)
  | 3 =>
    [(0, -1), (0, 0), (-1, -2), (-1, 0), (-2, -1), (3, 0), (2, 3), (2, -2), (0, 3), (0, -4),
     (4, 2), (4, 1), (-2, 2), (-2, -5), (2, 4), (1, 4), (-4, 0), (2, -3), (-4, -5), (-5, -2),
     (-5, -4), (1, -4), (4, 4), (-3, 2), (-4, 1), (-4, -6), (5, 4), (-6, -3), (-6, -4), (4, 5),
     (-1, -6), (4, -2), (0, 5), (6, 3), (6, 2), (-6, -1), (-6, -6), (0, -6), (3, 6), (2, 6),
     (-2, -7), (3, -4), (6, 5), (2, -5), (5, 6), (6, 0), (-6, 0), (-6, -7), (5, -2), (-7, -6)]
  | 4 =>
    [(0, 0), (-1, -1), (-1, 1), (-2, 0), (2, -2), (2, 2), (1, -3), (3, -1), (3, 1), (0, -4),
     (0, 4), (-3, -3), (-3, 3), (-2, -4), (4, 2), (-2, 4), (-4, 2), (-5, -1), (5, -1), (5, 1),
     (1, 5), (-5, 1), (4, -4), (4, 4), (-3, -5), (3, -5), (-3, 5), (0, -6), (6, 0), (0, 6),
     (-6, -2), (-2, -6), (6, -2), (6, 2), (-6, 2), (-7, -1), (-5, -5), (-1, -7), (1, -7),
     (5, -5), (5, 5), (1, 7), (-1, 7), (-5, 5), (4, -6), (4, 6), (-6, 4), (-3, -7), (7, -3),
     (7, 3)]
  | 7 =>
    [(2, 0), (-2, 0), (-2, -2), (0, -2), (2, 2), (0, 2), (2, -2), (4, 2), (-4, 0), (-2, -4),
     (2, 4), (-6, -2), (-4, -4), (4, -2), (6, 2), (0, 4), (-4, 2), (-6, -4), (-2, 4), (6, -2),
     (8, 2), (-8, -4), (-4, -6), (4, -4), (8, 0), (8, 4), (2, 6), (-4, 4), (-8, 0), (-10, -2),
     (-8, -6), (2, -6), (8, -2), (10, 2), (8, 6), (-2, 6), (-8, 2), (-10, -4), (6, -4), (10, 4),
     (-6, 4), (10, 0), (-10, -6), (-4, -8), (4, -6), (10, 6), (4, 8), (-4, 6), (-2, -8), (6, 8)]
  | 8 =>
    [(-1, -2), (-1, 1), (-3, -1), (1, -2), (1, 1), (-3, -3), (-5, -2), (3, -3), (-5, 1),
     (-3, 3), (5, -2), (5, 1), (-1, -5), (-1, 4), (1, -5), (1, 4), (-7, -2), (-7, 1), (-5, -5),
     (7, -2), (7, 1), (-5, 4), (-3, -6), (-3, 5), (5, -5), (5, 4), (-9, -1), (3, -6), (3, 5),
     (-9, 0), (-7, 4), (-9, -3), (-9, 2), (-3, -7), (9, -1), (9, 0), (-3, 6), (-9, -4), (3, -7),
     (7, 4), (3, 6), (-9, 3), (9, -3), (9, 2), (-1, -8), (-1, 7), (-11, -2), (1, -8), (9, -4),
     (9, 3)]
  | 11 =>
    [(1, 1), (0, 1), (-3, 0), (3, 1), (1, 2), (-3, -3), (0, -3), (-5, -1), (4, -1), (-5, -2),
     (3, -2), (3, 3), (0, 3), (6, 1), (-5, 1), (-5, -4), (7, 2), (-5, 2), (-3, -5), (-2, -5),
     (-8, -1), (7, -1), (-6, -5), (1, -5), (-9, -3), (6, -3), (7, 4), (-3, 4), (9, 0), (-9, 0),
     (-3, -6), (-8, -5), (4, 5), (1, 5), (3, -5), (9, 3), (-6, 3), (10, 1), (-9, 1), (-9, -5),
     (4, -5), (7, 5), (-2, 5), (9, 4), (-5, 4), (-11, -2), (9, -2), (-11, -1), (10, -1), (3, 6)]
  | 19 =>
    [(-2, -1), (1, -1), (3, 0), (-3, 0), (-4, -1), (3, -1), (-3, -2), (1, -2), (3, 1), (-2, 1),
     (5, 0), (-5, 0), (1, 2), (-4, -3), (1, -3), (6, 1), (-5, 1), (-5, -3), (2, -3), (5, 2),
     (-3, 2), (7, 0), (-7, 0), (-8, -1), (7, -1), (2, 3), (3, 3), (0, 3), (7, 2), (-5, 2),
     (-5, -4), (1, -4), (-8, -3), (5, -3), (-9, -1), (8, -1), (-9, -2), (6, 3), (-3, 3),
     (-7, -4), (3, -4), (6, -3), (-2, -5), (3, 4), (1, 4), (8, 3), (-5, 3), (10, 1), (-9, 1),
     (0, -5)]
  | 43 =>
    [(-1, -1), (1, 0), (-2, -1), (2, -1), (-3, 0), (3, -1), (-5, -1), (4, -1), (-1, -2), (1, 1),
     (2, 1), (-3, -2), (1, -2), (-5, 0), (-2, 1), (-6, -1), (5, -1), (-3, 1), (-5, -2), (3, -2),
     (-7, -1), (5, 1), (-4, 1), (6, -1), (7, 0), (6, 1), (-5, 1), (-8, -1), (7, -1), (-7, -2),
     (5, -2), (7, 1), (-6, 1), (-2, -3), (1, 2), (-3, -3), (3, 2), (-1, 2), (1, -3), (-9, -1),
     (8, -1), (-5, -3), (8, 1), (-7, 1), (5, 2), (-3, 2), (9, 0), (-6, -3), (-9, -2), (7, -2)]
  | 67 =>
    [(0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0), (3, 0), (-3, 0), (4, 0), (-4, 0), (-1, -1),
     (1, 1), (-1, 1), (-3, -1), (-5, 0), (3, -1), (-3, 1), (6, 0), (5, 1), (5, -1), (-5, 1),
     (7, 0), (-7, 0), (-7, -1), (7, 1), (8, 0), (-8, 0), (-1, -2), (-2, -2), (0, -2), (2, 2),
     (0, 2), (-3, -2), (1, -2), (-1, 2), (-7, 1), (-4, -2), (2, -2), (9, 0), (-9, 0), (-5, -2),
     (5, 2), (-3, 2), (-9, -1), (9, 1), (4, -2), (6, 2), (-4, 2), (10, 0), (-10, 0), (-7, -2),
     (5, -2)]
  | 163 =>
    [(0, 0), (1, 0), (-1, 0), (1, -1), (2, 0), (-2, 0), (-3, -1), (3, 0), (-3, 0), (3, -1),
     (4, 0), (-4, 0), (-5, -1), (5, 0), (-5, 0), (6, 0), (-6, 0), (7, 0), (-7, 0), (7, -1),
     (8, 0), (-8, 0), (-9, -1), (9, 0), (-1, -2), (-9, 0), (1, 1), (-2, -2), (0, -2), (-1, 1),
     (-3, -2), (1, -2), (3, 1), (-4, -2), (9, -1), (2, -2), (-3, 1), (-5, -2), (3, -2), (10, 0),
     (-10, 0), (5, 1), (-6, -2), (4, -2), (-11, -1), (-5, 1), (-7, -2), (5, -2), (11, 0),
     (-11, 0)]
  | _ => []

/-- The nine explicit two-dimensional sets in `𝓞 (heegnerField Δ)` for
`Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}`. -/
noncomputable def appendixDiscSet (Δ : ℕ) [NeZero Δ] : Finset (𝓞 (heegnerField Δ)) :=
  heegnerFinsetOfCoords Δ (appendixDiscCoords Δ)

/-- Unfolding definition of `appendixDiscSet`. -/
theorem appendixDiscSet_def (Δ : ℕ) [NeZero Δ] :
    appendixDiscSet Δ = heegnerFinsetOfCoords Δ (appendixDiscCoords Δ) := by
  rfl

/-- For every `Δ ∈ {3, 4, 7, 8, 11, 19, 43, 163}`, `appendixDiscSet Δ` has cardinality `50`. -/
theorem card_appendixDiscSet_eq_fifty {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ ([3, 4, 7, 8, 11, 19, 43, 163] : List ℕ)) :
    (appendixDiscSet Δ).card = 50 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_odd (.inl rfl),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_four, card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inl rfl)),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_eight, card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inr (.inl rfl))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inl rfl)))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inr (.inl rfl))))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [appendixDiscSet_def,
      heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))),
      card_finsetOfCoords _ (by decide)]
    decide

/-- For `Δ = 67`, `appendixDiscSet 67` has cardinality `51`. -/
theorem card_appendixDiscSet_sixty_seven :
    (appendixDiscSet 67).card = 51 := by
  rw [appendixDiscSet_def,
    heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
    card_finsetOfCoords _ (by decide)]
  decide

/-- Every `appendixDiscSet Δ` for `Δ ∈ TauCeti.heegnerDiscriminants` has cardinality at least
`50`. -/
theorem fifty_le_card_appendixDiscSet {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    50 ≤ (appendixDiscSet Δ).card := by
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge
  · exact card_appendixDiscSet_sixty_seven ▸ (by decide)
  · exact (card_appendixDiscSet_eq_fifty (by simp)).ge

private theorem isIdealAdmissible_heegner_odd {Δ : ℕ} [NeZero Δ]
    (hodd : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163)
    {pts : List (ℤ × ℤ)} (hnodup : pts.Nodup)
    (hadm : checkCoordsAdmissible (-shiuParam Δ) (-1) pts = true) :
    NumberField.RingOfIntegers.IsIdealAdmissible (heegnerFinsetOfCoords Δ pts) := by
  have hmem : Δ ∈ TauCeti.heegnerDiscriminants := by
    rw [TauCeti.mem_heegnerDiscriminants]
    rcases hodd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [heegnerFinsetOfCoords_odd hodd]
  exact isIdealAdmissible_finsetOfCoords (finrank_heegnerField Δ) (discr_heegnerField_neg hmem)
    (isPrincipalIdealRing_ringOfIntegers_heegnerField hmem) _ hnodup hadm

/-- Every `appendixDiscSet Δ` for `Δ ∈ TauCeti.heegnerDiscriminants` is ideal-admissible in
`𝓞 (heegnerField Δ)`. -/
theorem isIdealAdmissible_appendixDiscSet {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    NumberField.RingOfIntegers.IsIdealAdmissible (appendixDiscSet Δ) := by
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isIdealAdmissible_heegner_odd (.inl rfl) (by decide) (by decide)
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_four]
    exact isIdealAdmissible_finsetOfCoords (finrank_heegnerField 4)
      (discr_heegnerField_neg (by simp))
      (isPrincipalIdealRing_ringOfIntegers_heegnerField (by simp))
      ringOfIntegersFourQuadEquiv (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd (.inr (.inl rfl)) (by decide) (by decide)
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_eight]
    exact isIdealAdmissible_finsetOfCoords (finrank_heegnerField 8)
      (discr_heegnerField_neg (by simp))
      (isPrincipalIdealRing_ringOfIntegers_heegnerField (by simp))
      ringOfIntegersEightEquiv.toRingEquiv (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd (.inr (.inr (.inl rfl))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd (.inr (.inr (.inr (.inl rfl)))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd
      (.inr (.inr (.inr (.inr (.inl rfl))))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd
      (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd
      (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (by decide) (by decide)

private theorem normDiam_heegner_odd_eq_and_maxPair {Δ D : ℕ} [NeZero Δ]
    (hodd : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163)
    {pts : List (ℤ × ℤ)} {p₁ p₂ : ℤ × ℤ}
    (hcheck : checkNormPairsLe (-shiuParam Δ) (-1) (D : ℤ) pts = true)
    (hp₁ : p₁ ∈ pts) (hp₂ : p₂ ∈ pts) (hne : p₁ ≠ p₂)
    (hpair : (quadNormForm (-shiuParam Δ) (-1) (p₁.1 - p₂.1) (p₁.2 - p₂.2)).natAbs = D) :
    NumberField.RingOfIntegers.normDiam (heegnerFinsetOfCoords Δ pts) = D ∧
      ∃ x ∈ heegnerFinsetOfCoords Δ pts, ∃ y ∈ heegnerFinsetOfCoords Δ pts,
        x ≠ y ∧ (Algebra.norm ℤ (x - y)).natAbs = D := by
  have hmem : Δ ∈ TauCeti.heegnerDiscriminants := by
    rw [TauCeti.mem_heegnerDiscriminants]
    rcases hodd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd
  rw [heegnerFinsetOfCoords_odd hodd]
  obtain ⟨hdiam, hx, hy, hxy, hval⟩ :=
    normDiam_finsetOfCoords_eq_and_exists_maxPair (finrank_heegnerField Δ)
      (discr_heegnerField_neg hmem) (ringOfIntegersShiuOrderEquiv h.1 h.2).toRingEquiv
      (norm_ringOfIntegersShiuQuadEquiv_symm h.1 h.2) hcheck hp₁ hp₂ hne hpair
  exact ⟨hdiam, _, hx, _, hy, hxy, hval⟩

/-- Exact norm diameter and explicit diameter-attaining pair in `appendixDiscSet Δ` for all nine
pairs `(Δ, B)` among `(3, 147), (4, 218), (7, 452), (8, 454), (11, 441), (19, 397), (43, 341),
(67, 400), (163, 503)`. -/
theorem normDiam_appendixDiscSet_and_exists_maxPair {Δ B : ℕ} [NeZero Δ]
    (hΔB : (Δ, B) ∈
      ([(3, 147), (4, 218), (7, 452), (8, 454), (11, 441),
        (19, 397), (43, 341), (67, 400), (163, 503)] : List (ℕ × ℕ))) :
    NumberField.RingOfIntegers.normDiam (appendixDiscSet Δ) = B ∧
      ∃ x ∈ appendixDiscSet Δ, ∃ y ∈ appendixDiscSet Δ,
        x ≠ y ∧ (Algebra.norm ℤ (x - y)).natAbs = B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hΔB
  rcases hΔB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact normDiam_heegner_odd_eq_and_maxPair (.inl rfl)
      (p₁ := (6, 5)) (p₂ := (-7, -6)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_four]
    obtain ⟨hdiam, hx, hy, hxy, hval⟩ :=
      normDiam_finsetOfCoords_eq_and_exists_maxPair (finrank_heegnerField 4)
        (discr_heegnerField_neg (by simp)) ringOfIntegersFourQuadEquiv
        norm_ringOfIntegersFourQuadEquiv_symm (pts := appendixDiscCoords 4) (D := 218)
        (p₁ := (4, 6)) (p₂ := (-3, -7))
        (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨hdiam, _, hx, _, hy, hxy, hval⟩
  · exact normDiam_heegner_odd_eq_and_maxPair (.inr (.inl rfl))
      (p₁ := (-4, -8)) (p₂ := (6, 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [appendixDiscSet_def, heegnerFinsetOfCoords_eight]
    obtain ⟨hdiam, hx, hy, hxy, hval⟩ :=
      normDiam_finsetOfCoords_eq_and_exists_maxPair (finrank_heegnerField 8)
        (discr_heegnerField_neg (by simp)) ringOfIntegersEightEquiv.toRingEquiv
        norm_ringOfIntegersEightQuadEquiv_symm (pts := appendixDiscCoords 8) (D := 454)
        (p₁ := (-1, 7)) (p₂ := (1, -8))
        (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨hdiam, _, hx, _, hy, hxy, hval⟩
  · exact normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inl rfl)))
      (p₁ := (-11, -1)) (p₂ := (10, -1))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inl rfl))))
      (p₁ := (1, 4)) (p₂ := (0, -5)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inr (.inl rfl)))))
      (p₁ := (5, 2)) (p₂ := (-6, -3)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      (p₁ := (10, 0)) (p₂ := (-10, 0)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      (p₁ := (-11, -1)) (p₂ := (11, 0)) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact norm diameter `normDiam (appendixDiscSet Δ) = B` for all nine discriminants. -/
theorem normDiam_appendixDiscSet {Δ B : ℕ} [NeZero Δ]
    (hΔB : (Δ, B) ∈
      ([(3, 147), (4, 218), (7, 452), (8, 454), (11, 441),
        (19, 397), (43, 341), (67, 400), (163, 503)] : List (ℕ × ℕ))) :
    NumberField.RingOfIntegers.normDiam (appendixDiscSet Δ) = B :=
  (normDiam_appendixDiscSet_and_exists_maxPair hΔB).1

/-- Explicit maximizing pair `(x, y)` in `appendixDiscSet Δ` achieving
`(Algebra.norm ℤ (x - y)).natAbs = B`. -/
theorem exists_maxPair_appendixDiscSet {Δ B : ℕ} [NeZero Δ]
    (hΔB : (Δ, B) ∈
      ([(3, 147), (4, 218), (7, 452), (8, 454), (11, 441),
        (19, 397), (43, 341), (67, 400), (163, 503)] : List (ℕ × ℕ))) :
    ∃ x ∈ appendixDiscSet Δ, ∃ y ∈ appendixDiscSet Δ,
      x ≠ y ∧ (Algebra.norm ℤ (x - y)).natAbs = B :=
  (normDiam_appendixDiscSet_and_exists_maxPair hΔB).2

/-- In the Eisenstein integers (`Δ = 3`), `appendixDiscSet 3` has exact norm diameter `147`,
attained at `(6 + 5 ω, -7 - 6 ω)`. -/
theorem normDiam_appendixDiscSet_three :
    NumberField.RingOfIntegers.normDiam (appendixDiscSet 3) = 147 :=
  normDiam_appendixDiscSet (by simp)

/-- Explicit Eisenstein witness pair `(6 + 5 α_3, -7 - 6 α_3)` in `appendixDiscSet 3` achieving
norm difference `147`. -/
theorem maxPair_appendixDiscSet_three :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (Δ := 3) (.inl rfl)
    let e := ringOfIntegersShiuOrderEquiv h.1 h.2
    e.symm ⟨6, 5⟩ ∈ appendixDiscSet 3 ∧
      e.symm ⟨-7, -6⟩ ∈ appendixDiscSet 3 ∧
      e.symm ⟨6, 5⟩ ≠ e.symm ⟨-7, -6⟩ ∧
      (Algebra.norm ℤ (e.symm ⟨6, 5⟩ - e.symm ⟨-7, -6⟩)).natAbs = 147 := by
  intro h e
  rw [appendixDiscSet_def, heegnerFinsetOfCoords_odd (.inl rfl)]
  exact (normDiam_finsetOfCoords_eq_and_exists_maxPair (finrank_heegnerField 3)
    (discr_heegnerField_neg (by simp)) e.toRingEquiv
    (norm_ringOfIntegersShiuQuadEquiv_symm h.1 h.2)
    (D := 147) (p₁ := (6, 5)) (p₂ := (-7, -6))
    (by decide) (by decide) (by decide) (by decide) (by decide)).2

/-- For all eight fields `Δ ∈ {3, 7, 8, 11, 19, 43, 67, 163}`, `appendixDiscSet Δ` has norm
diameter equal to `B` and therefore does not satisfy the strict inequality `normDiam < B`. -/
theorem not_normDiam_appendixDiscSet_lt {Δ B : ℕ} [NeZero Δ]
    (hΔB : (Δ, B) ∈
      ([(3, 147), (7, 452), (8, 454), (11, 441),
        (19, 397), (43, 341), (67, 400), (163, 503)] : List (ℕ × ℕ))) :
    ¬ NumberField.RingOfIntegers.normDiam (appendixDiscSet Δ) < B := by
  have heq : NumberField.RingOfIntegers.normDiam (appendixDiscSet Δ) = B := by
    apply normDiam_appendixDiscSet
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔB ⊢
    tauto
  omega

/-! ### 5. Explicit Strict `< B` 50-Element Admissible Sets (`strictDiscSet`) -/

/-- Explicit `50`-element integer coordinate lists achieving strictly smaller norm diameters
`448, 450, 432, 387, 337, 389, 499` for `Δ ∈ {7, 8, 11, 19, 43, 67, 163}`. -/
def strictDiscCoords : ℕ → List (ℤ × ℤ)
  | 7 =>
    [(-1, 0), (3, 0), (-1, -2), (1, 2), (1, -2), (3, 2), (-3, 0), (3, -2), (5, 2), (-5, -2),
     (-3, 2), (-1, -4), (3, 4), (-3, -4), (1, 4), (5, -2), (7, 2), (-5, -4), (-1, 4), (-7, 0),
     (-7, -4), (-3, 4), (-3, -6), (3, 6), (7, -2), (9, 2), (5, -4), (9, 4), (9, 0), (-9, -2),
     (-7, 2), (-7, -6), (-1, 6), (-9, -4), (-5, 4), (3, -6), (9, 6), (9, -2), (11, 2), (7, -4),
     (11, 4), (-9, -6), (-3, 6), (11, 0), (-3, -8), (5, 8), (-11, -2), (-9, 2), (5, -6),
     (11, 6)]
  | 8 =>
    [(2, 0), (-4, 0), (0, -3), (0, 3), (2, -3), (2, 3), (-4, -3), (-4, 3), (-6, 0), (-2, -4),
     (-2, 4), (6, 0), (4, -4), (4, 4), (-6, -3), (-6, 3), (-2, -5), (-2, 5), (6, -3), (6, 3),
     (8, 0), (-8, -1), (-8, 1), (4, -5), (4, 5), (-8, -2), (-8, 2), (0, -6), (0, 6), (2, -6),
     (2, 6), (8, -3), (8, 3), (-4, -6), (-4, 6), (-8, -4), (-8, 4), (-2, -7), (-2, 7), (10, -1),
     (10, 1), (6, -6), (6, 6), (10, -2), (10, 2), (-8, -5), (-8, 5), (4, -7), (4, 7), (-10, -3)]
  | 11 =>
    [(-1, 0), (3, 1), (0, 2), (-3, -1), (-1, -2), (-3, 1), (0, -2), (3, -1), (-4, 0), (5, 1),
     (-4, -2), (-3, 2), (-1, 3), (-1, -3), (5, 3), (2, 4), (3, 4), (-6, -2), (-1, 4), (5, -2),
     (-7, 0), (-3, -4), (0, -4), (-6, 2), (-7, 1), (6, -2), (3, 5), (8, 0), (-3, 4), (5, -3),
     (9, 2), (8, 4), (-1, -5), (-9, -2), (9, 4), (2, 6), (9, -1), (-9, 1), (5, 6), (-10, -2),
     (-7, -5), (-9, -4), (-6, 4), (3, -5), (11, 3), (-1, -6), (9, -2), (11, 0), (-9, -5),
     (-7, -6)]
  | 19 =>
    [(-10, -2), (-8, -4), (-7, -3), (-7, -1), (-7, 0), (-7, 1), (-6, -4), (-6, -2), (-5, -2),
     (-5, -1), (-5, 1), (-5, 2), (-3, -5), (-3, -4), (-3, -2), (-3, -1), (-3, 0), (-3, 3),
     (-2, -4), (-1, -4), (-1, -3), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -4), (0, 4), (2, -2),
     (2, 0), (2, 4), (3, -4), (3, -3), (3, 1), (3, 4), (4, -2), (4, 2), (5, -4), (5, -3),
     (5, -2), (5, -1), (5, 2), (5, 3), (7, -1), (7, 1), (8, 0), (8, 2), (9, -2), (9, 0), (9, 1),
     (9, 2)]
  | 43 =>
    [(2, 0), (0, 1), (-1, 1), (3, 1), (-1, -1), (4, 1), (-4, 0), (-2, -1), (2, -1), (5, 1),
     (-4, 1), (3, -1), (2, 2), (0, 2), (6, 1), (6, 0), (4, -1), (-5, 1), (-6, 0), (-5, -1),
     (4, 2), (-2, 2), (5, -1), (7, 1), (-6, -1), (-6, 1), (0, -2), (-2, -2), (6, 2), (6, -1),
     (-4, 2), (8, 1), (-7, -1), (2, -2), (8, 0), (-7, 1), (-4, -2), (7, -1), (-8, -1), (9, 1),
     (4, -2), (8, 2), (-8, 1), (-6, -2), (2, 3), (3, 3), (-6, 2), (0, 3), (8, -1), (-1, 3)]
  | 67 =>
    [(0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0), (3, 0), (-3, 0), (4, 0), (-4, 0), (-1, -1),
     (1, 1), (-1, 1), (-3, -1), (-5, 0), (3, -1), (-3, 1), (6, 0), (5, 1), (5, -1), (-5, 1),
     (7, 0), (-7, 0), (-7, -1), (7, 1), (8, 0), (-8, 0), (-1, -2), (-2, -2), (0, -2), (2, 2),
     (0, 2), (-3, -2), (1, -2), (-1, 2), (-7, 1), (-4, -2), (2, -2), (9, 0), (-9, 0), (-5, -2),
     (5, 2), (-3, 2), (-9, -1), (9, 1), (4, -2), (6, 2), (-4, 2), (-10, 0), (-7, -2), (5, -2)]
  | 163 =>
    [(0, 0), (1, 0), (-1, 0), (1, -1), (2, 0), (-2, 0), (-3, -1), (3, 0), (-3, 0), (3, -1),
     (4, 0), (-4, 0), (-5, -1), (5, 0), (-5, 0), (6, 0), (-6, 0), (7, 0), (-7, 0), (7, -1),
     (8, 0), (-8, 0), (-9, -1), (9, 0), (-1, -2), (-9, 0), (1, 1), (-2, -2), (0, -2), (-1, 1),
     (-3, -2), (1, -2), (3, 1), (-4, -2), (9, -1), (2, -2), (-3, 1), (-5, -2), (3, -2), (10, 0),
     (-10, 0), (5, 1), (-6, -2), (4, -2), (-11, -1), (-5, 1), (-7, -2), (5, -2), (-11, 0),
     (-8, -2)]
  | _ => []

/-- The seven `50`-element ideal-admissible sets in `𝓞 (heegnerField Δ)` for
`Δ ∈ {7, 8, 11, 19, 43, 67, 163}` achieving strictly smaller norm diameters than `B`. -/
noncomputable def strictDiscSet (Δ : ℕ) [NeZero Δ] : Finset (𝓞 (heegnerField Δ)) :=
  heegnerFinsetOfCoords Δ (strictDiscCoords Δ)

/-- Unfolding definition of `strictDiscSet`. -/
theorem strictDiscSet_def (Δ : ℕ) [NeZero Δ] :
    strictDiscSet Δ = heegnerFinsetOfCoords Δ (strictDiscCoords Δ) := by
  rfl

/-- `strictDiscSet 67` is obtained by deleting `10` from the `51`-element set
`appendixDiscSet 67`. -/
theorem strictDiscSet_sixty_seven_eq_erase :
    strictDiscSet 67 = (appendixDiscSet 67).erase (10 : 𝓞 (heegnerField 67)) := by
  have hodd : (67 : ℕ) = 3 ∨ 67 = 7 ∨ 67 = 11 ∨ 67 = 19 ∨ 67 = 43 ∨ 67 = 67 ∨ 67 = 163 :=
    .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd
  let e := (ringOfIntegersShiuOrderEquiv h.1 h.2).toRingEquiv
  have hcoords : strictDiscCoords 67 = (appendixDiscCoords 67).erase (10, 0) := by decide
  rw [strictDiscSet_def, appendixDiscSet_def, heegnerFinsetOfCoords_odd hodd,
    heegnerFinsetOfCoords_odd hodd, hcoords, finsetOfCoords_erase e (by decide) (10, 0)]
  have h10 : e.symm ⟨10, 0⟩ = (10 : 𝓞 (heegnerField 67)) := by
    have hmk : (⟨10, 0⟩ : shiuOrder 67) = ((10 : ℤ) : shiuOrder 67) := rfl
    rw [hmk]
    exact map_intCast e.symm 10
  rw [h10]

/-- Every `strictDiscSet Δ` for `Δ ∈ {7, 8, 11, 19, 43, 67, 163}` has cardinality `50`. -/
theorem card_strictDiscSet {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ ([7, 8, 11, 19, 43, 67, 163] : List ℕ)) :
    (strictDiscSet Δ).card = 50 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inl rfl)),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_eight, card_finsetOfCoords _ (by decide)]
    decide
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inr (.inl rfl))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inl rfl)))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inr (.inl rfl))))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [strictDiscSet_def,
      heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      card_finsetOfCoords _ (by decide)]
    decide
  · rw [strictDiscSet_def,
      heegnerFinsetOfCoords_odd (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))),
      card_finsetOfCoords _ (by decide)]
    decide

/-- Every `strictDiscSet Δ` for `Δ ∈ {7, 8, 11, 19, 43, 67, 163}` is ideal-admissible in
`𝓞 (heegnerField Δ)`. -/
theorem isIdealAdmissible_strictDiscSet {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ ([7, 8, 11, 19, 43, 67, 163] : List ℕ)) :
    NumberField.RingOfIntegers.IsIdealAdmissible (strictDiscSet Δ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isIdealAdmissible_heegner_odd (.inr (.inl rfl)) (by decide) (by decide)
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_eight]
    exact isIdealAdmissible_finsetOfCoords (finrank_heegnerField 8)
      (discr_heegnerField_neg (by simp))
      (isPrincipalIdealRing_ringOfIntegers_heegnerField (by simp))
      ringOfIntegersEightEquiv.toRingEquiv (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd (.inr (.inr (.inl rfl))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd (.inr (.inr (.inr (.inl rfl)))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd
      (.inr (.inr (.inr (.inr (.inl rfl))))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd
      (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) (by decide)
  · exact isIdealAdmissible_heegner_odd
      (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (by decide) (by decide)

/-- Exact norm diameter `normDiam (strictDiscSet Δ) = D` (`448, 450, 432, 387, 337, 389, 499`)
for all seven discriminants `Δ ∈ {7, 8, 11, 19, 43, 67, 163}`. -/
theorem normDiam_strictDiscSet_eq {Δ D : ℕ} [NeZero Δ]
    (hΔD : (Δ, D) ∈
      ([(7, 448), (8, 450), (11, 432), (19, 387),
        (43, 337), (67, 389), (163, 499)] : List (ℕ × ℕ))) :
    NumberField.RingOfIntegers.normDiam (strictDiscSet Δ) = D := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hΔD
  rcases hΔD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (normDiam_heegner_odd_eq_and_maxPair (.inr (.inl rfl))
      (p₁ := (-9, -6)) (p₂ := (11, 6)) (by decide) (by decide) (by decide) (by decide)
      (by decide)).1
  · rw [strictDiscSet_def, heegnerFinsetOfCoords_eight]
    exact (normDiam_finsetOfCoords_eq_and_exists_maxPair (finrank_heegnerField 8)
      (discr_heegnerField_neg (by simp)) ringOfIntegersEightEquiv.toRingEquiv
      norm_ringOfIntegersEightQuadEquiv_symm (pts := strictDiscCoords 8) (D := 450)
      (p₁ := (10, 2)) (p₂ := (-10, -3))
      (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inl rfl)))
      (p₁ := (5, 6)) (p₂ := (-7, -6)) (by decide) (by decide) (by decide) (by decide)
      (by decide)).1
  · exact (normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inl rfl))))
      (p₁ := (-3, -5)) (p₂ := (0, 4)) (by decide) (by decide) (by decide) (by decide)
      (by decide)).1
  · exact (normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inr (.inl rfl)))))
      (p₁ := (-6, 2)) (p₂ := (8, -1)) (by decide) (by decide) (by decide) (by decide)
      (by decide)).1
  · exact (normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      (p₁ := (6, 2)) (p₂ := (-7, -2)) (by decide) (by decide) (by decide) (by decide)
      (by decide)).1
  · exact (normDiam_heegner_odd_eq_and_maxPair (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      (p₁ := (5, 1)) (p₂ := (-8, -2)) (by decide) (by decide) (by decide) (by decide)
      (by decide)).1

/-- Strict norm-diameter bound `normDiam (strictDiscSet Δ) < B` across all seven pairs
`(7, 452), (8, 454), (11, 441), (19, 397), (43, 341), (67, 400), (163, 503)`. -/
theorem normDiam_strictDiscSet_lt {Δ B : ℕ} [NeZero Δ]
    (hΔB : (Δ, B) ∈
      ([(7, 452), (8, 454), (11, 441), (19, 397),
        (43, 341), (67, 400), (163, 503)] : List (ℕ × ℕ))) :
    NumberField.RingOfIntegers.normDiam (strictDiscSet Δ) < B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hΔB
  rcases hΔB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [normDiam_strictDiscSet_eq (D := 448) (by simp)]; decide
  · rw [normDiam_strictDiscSet_eq (D := 450) (by simp)]; decide
  · rw [normDiam_strictDiscSet_eq (D := 432) (by simp)]; decide
  · rw [normDiam_strictDiscSet_eq (D := 387) (by simp)]; decide
  · rw [normDiam_strictDiscSet_eq (D := 337) (by simp)]; decide
  · rw [normDiam_strictDiscSet_eq (D := 389) (by simp)]; decide
  · rw [normDiam_strictDiscSet_eq (D := 499) (by simp)]; decide

/-! ### 6. Main Bounded Prime-Norm Difference Theorems -/

/-- Conditional on `VatwaniDiscSieveProperty (heegnerField 4)`, infinitely many ordered pairs
`(π₁, π₂)` of distinct prime elements in the Gaussian ring of integers `𝓞 (heegnerField 4)`
satisfy `(Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ 218`. -/
theorem theorem_two_gaussian (hVat : VatwaniDiscSieveProperty (heegnerField 4)) :
    {p : 𝓞 (heegnerField 4) × 𝓞 (heegnerField 4) |
      Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
        (Algebra.norm ℤ (p.1 - p.2)).natAbs ≤ 218}.Infinite := by
  have h4 : (4 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
  have hinf := infinite_prime_pairs_norm_sub_le_normDiam_of_sieve hVat
    (fifty_le_card_appendixDiscSet h4) (isIdealAdmissible_appendixDiscSet h4)
  rwa [normDiam_appendixDiscSet (B := 218) (by simp)] at hinf

/-- Conditional on `VatwaniDiscSieveProperty (heegnerField 4)`, infinitely many ordered pairs
`(π₁, π₂)` of distinct prime elements in `GaussianInt` (`ℤ[i]`) satisfy
`(π₁ - π₂).norm.natAbs ≤ 218`. -/
theorem theorem_two_gaussianInt (hVat : VatwaniDiscSieveProperty (heegnerField 4)) :
    {p : GaussianInt × GaussianInt |
      Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧ (p.1 - p.2).norm.natAbs ≤ 218}.Infinite := by
  let f : 𝓞 (heegnerField 4) × 𝓞 (heegnerField 4) → GaussianInt × GaussianInt :=
    fun p => (ringOfIntegersFourEquivGaussianInt p.1, ringOfIntegersFourEquivGaussianInt p.2)
  have hf_inj : Function.Injective f := fun p q hpq =>
    Prod.ext (ringOfIntegersFourEquivGaussianInt.injective (congrArg Prod.fst hpq))
      (ringOfIntegersFourEquivGaussianInt.injective (congrArg Prod.snd hpq))
  refine ((theorem_two_gaussian hVat).image hf_inj.injOn).mono ?_
  rintro ⟨z₁, z₂⟩ ⟨⟨π₁, π₂⟩, ⟨hp₁, hp₂, hne, hle⟩, hfeq⟩
  simp only [f, Prod.mk.injEq] at hfeq
  rcases hfeq with ⟨rfl, rfl⟩
  refine ⟨(MulEquiv.prime_iff ringOfIntegersFourEquivGaussianInt).mpr hp₁,
    (MulEquiv.prime_iff ringOfIntegersFourEquivGaussianInt).mpr hp₂,
    fun heq => hne (ringOfIntegersFourEquivGaussianInt.injective heq), ?_⟩
  have hnorm : (ringOfIntegersFourEquivGaussianInt π₁ -
      ringOfIntegersFourEquivGaussianInt π₂).norm = Algebra.norm ℤ (π₁ - π₂) := by
    rw [← map_sub, ← norm_ringOfIntegersFourEquivGaussianInt_symm_eq_zsqrtd_norm,
      ringOfIntegersFourEquivGaussianInt.symm_apply_apply]
  rwa [hnorm]

/-- Conditional on `VatwaniDiscSieveProperty (heegnerField Δ)`, for each `(Δ, B)` among
`(7, 452), (8, 454), (11, 441), (19, 397), (43, 341), (67, 400), (163, 503)`, there are
infinitely many ordered pairs `(π₁, π₂)` of distinct prime elements in `𝓞 (heegnerField Δ)`
satisfying the strict norm inequality `(Algebra.norm ℤ (π₁ - π₂)).natAbs < B`. -/
theorem theorem_two_strict {Δ B : ℕ} [NeZero Δ]
    (hΔB : (Δ, B) ∈
      ([(7, 452), (8, 454), (11, 441), (19, 397),
        (43, 341), (67, 400), (163, 503)] : List (ℕ × ℕ)))
    (hVat : VatwaniDiscSieveProperty (heegnerField Δ)) :
    {p : 𝓞 (heegnerField Δ) × 𝓞 (heegnerField Δ) |
      Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
        (Algebra.norm ℤ (p.1 - p.2)).natAbs < B}.Infinite := by
  have hΔ_list : Δ ∈ ([7, 8, 11, 19, 43, 67, 163] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hΔB ⊢
    rcases hΔB with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  have hcard : 50 ≤ (strictDiscSet Δ).card := (card_strictDiscSet hΔ_list).ge
  have hadm := isIdealAdmissible_strictDiscSet hΔ_list
  have hlt := normDiam_strictDiscSet_lt hΔB
  refine (infinite_prime_pairs_norm_sub_le_normDiam_of_sieve hVat hcard hadm).mono ?_
  rintro _ ⟨hp1, hp2, hne, hle⟩
  exact ⟨hp1, hp2, hne, lt_of_le_of_lt hle hlt⟩

/-- Conditional on `VatwaniDiscSieveProperty (heegnerField 3)`, infinitely many ordered pairs
`(π₁, π₂)` of distinct Eisenstein prime elements in `𝓞 (heegnerField 3)` satisfy
`(Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ 147`. -/
theorem theorem_two_eisenstein_le (hVat : VatwaniDiscSieveProperty (heegnerField 3)) :
    {p : 𝓞 (heegnerField 3) × 𝓞 (heegnerField 3) |
      Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
        (Algebra.norm ℤ (p.1 - p.2)).natAbs ≤ 147}.Infinite := by
  have h3 : (3 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
  have hinf := infinite_prime_pairs_norm_sub_le_normDiam_of_sieve hVat
    (fifty_le_card_appendixDiscSet h3) (isIdealAdmissible_appendixDiscSet h3)
  rwa [normDiam_appendixDiscSet_three] at hinf

end Papers.arxiv_2610_34556
