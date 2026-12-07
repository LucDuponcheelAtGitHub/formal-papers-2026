module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.InformationTheory.Hamming
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.OrderOfElement

/-!
# Phase Fourier Analysis, Uniform $L^r$ Norms, and Hamming Level Projections on $F^d$

This module develops under standard Lean axioms the Fourier-analytic infrastructure on $F^d$ over
an arbitrary finite field $F$: Hamming weights via Mathlib's `hammingNorm`, phase characters, the
normalized phase Fourier transform with inversion and Parseval, normalized uniform $L^r$ norms
with Minkowski, Hölder, and monotonicity inequalities, and the degree-$s$ Hamming level subspaces
$H_s$ and orthogonal projections $P_s$.

## Main declarations

* `Papers.arxiv_2608_18818.norm_addChar_eq_one`: complex additive characters on finite groups
  take values on the unit circle.
* `Papers.arxiv_2608_18818.hammingNorm_single_of_ne_zero`,
  `Papers.arxiv_2608_18818.hammingNorm_cons`: helper lemmas on `hammingNorm` for `Pi.single`
  and `Fin.cons`.
* `Papers.arxiv_2608_18818.dotProd`, `Papers.arxiv_2608_18818.phaseChar`,
  `Papers.arxiv_2608_18818.phaseFourier`: coordinate dot product, phase characters, and
  normalized Fourier transform on $F^d$ with inversion and Parseval.
* `Papers.arxiv_2608_18818.uniformL2NormSq`, `Papers.arxiv_2608_18818.uniformLpNorm`:
  uniform $L^2$ energy and $L^r$ norms with Minkowski, Hölder, and monotonicity.
* `Papers.arxiv_2608_18818.hammingLevelSubspace`, `Papers.arxiv_2608_18818.hammingLevelProj`:
  degree-$s$ Hamming level subspaces $H_s$ and orthogonal projections $P_s$.

## Source correspondence

* `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex` (`arXiv:2608.18818v2`), Section 4:
  - Eq. : `hammingNorm` (`Mathlib.InformationTheory.Hamming`).
  - Eq. : `dotProd`, `phaseChar`, `phaseFourier`.
  - Subsection 4.2: `hammingLevelSubspace`, `hammingLevelProj`, and `uniformLpNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18818

/-! ### Unit-circle properties of additive characters on finite groups -/

/-- Any complex-valued additive character on a finite additive group takes values of norm `1`. -/
theorem norm_addChar_eq_one {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (u : A) : ‖ψ u‖ = 1 := by
  let _ := Fintype.ofFinite A
  have hpow : ψ u ^ Fintype.card A = 1 := by
    rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]
  have hnorm : ‖ψ u‖ ^ Fintype.card A = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm

/-- Values of a complex-valued additive character on a finite additive group are nonzero. -/
theorem addChar_ne_zero {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (u : A) : ψ u ≠ 0 := by
  intro h; simpa [h] using norm_addChar_eq_one ψ u

private lemma mul_conj_addChar {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (u : A) : ψ u * starRingEnd ℂ (ψ u) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar_eq_one, one_pow, Complex.ofReal_one]

/-- On a finite additive group, conjugation of a complex additive character agrees with negation
in the argument. -/
theorem conj_addChar_eq_map_neg {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (u : A) : starRingEnd ℂ (ψ u) = ψ (-u) := by
  apply mul_left_cancel₀ (addChar_ne_zero ψ u)
  rw [mul_conj_addChar, ← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]

/-! ### Hamming weight helpers and coordinate dot product -/

private lemma hammingNorm_eq_card_filter {α : Type*} [Zero α] [DecidableEq α] {d : ℕ}
    (a : Fin d → α) :
    hammingNorm a = (Finset.univ.filter fun i ↦ a i ≠ 0).card := rfl

/-- A single nonzero coordinate vector has Hamming norm `1`. -/
theorem hammingNorm_single_of_ne_zero {α : Type*} [Zero α] [DecidableEq α] {d : ℕ}
    (i : Fin d) {c : α} (hc : c ≠ 0) :
    hammingNorm (Pi.single (M := fun _ : Fin d ↦ α) i c) = 1 := by
  rw [hammingNorm_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun j : Fin d ↦ Pi.single (M := fun _ ↦ α) i c j ≠ 0) = {i} := by
    ext j; by_cases hij : j = i
    · subst hij; simp [hc]
    · simp [hij]
  rw [hfilter, Finset.card_singleton]

/-- Decomposition of `hammingNorm` along `Fin.cons`. -/
theorem hammingNorm_cons {α : Type*} [Zero α] [DecidableEq α] {d : ℕ}
    (x : α) (y : Fin d → α) :
    hammingNorm (Fin.cons x y : Fin (d + 1) → α) =
      (if x = 0 then 0 else 1) + hammingNorm y := by
  rw [hammingNorm_eq_card_filter, hammingNorm_eq_card_filter]
  have hind : ∑ i : Fin (d + 1),
      (if (Fin.cons (α := fun _ ↦ α) x y i) ≠ 0 then (1 : ℕ) else 0) =
      (if x = 0 then 0 else 1) + ∑ j : Fin d, (if y j ≠ 0 then (1 : ℕ) else 0) := by
    rw [Fin.sum_univ_succ]; simp
  simpa [Finset.card_filter] using hind

/-- Coordinate dot product $a \cdot b = \sum_{i=1}^d a_i b_i$ on $\mathrm{Fin}\, d \to R$. -/
def dotProd {R : Type*} [Semiring R] {d : ℕ} (a b : Fin d → R) : R := ∑ i, a i * b i

/-- Unfolding identity for `dotProd`. -/
theorem dotProd_def {R : Type*} [Semiring R] {d : ℕ} (a b : Fin d → R) :
    dotProd a b = ∑ i, a i * b i := by rfl

/-- `dotProd` with zero on the left vanishes. -/
@[simp, grind =]
theorem dotProd_zero_left {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) :
    dotProd 0 b = 0 := by simp [dotProd]

/-- `dotProd` with zero on the right vanishes. -/
@[simp, grind =]
theorem dotProd_zero_right {R : Type*} [Semiring R] {d : ℕ} (a : Fin d → R) :
    dotProd a 0 = 0 := by simp [dotProd]

/-- Left additivity of `dotProd`. -/
theorem dotProd_add_left {R : Type*} [Semiring R] {d : ℕ} (a₁ a₂ b : Fin d → R) :
    dotProd (a₁ + a₂) b = dotProd a₁ b + dotProd a₂ b := by
  simp [dotProd, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `dotProd`. -/
theorem dotProd_add_right {R : Type*} [Semiring R] {d : ℕ} (a b₁ b₂ : Fin d → R) :
    dotProd a (b₁ + b₂) = dotProd a b₁ + dotProd a b₂ := by
  simp [dotProd, mul_add, Finset.sum_add_distrib]

/-- Left negation for `dotProd`. -/
@[simp, grind =]
theorem dotProd_neg_left {R : Type*} [Ring R] {d : ℕ} (a b : Fin d → R) :
    dotProd (-a) b = -dotProd a b := by simp [dotProd, Finset.sum_neg_distrib]

/-- Commutativity of `dotProd` over a commutative semiring. -/
theorem dotProd_comm {R : Type*} [CommSemiring R] {d : ℕ} (a b : Fin d → R) :
    dotProd a b = dotProd b a := by simp [dotProd, mul_comm]

/-- Evaluation of `dotProd` on a single-coordinate vector on the right. -/
@[simp, grind =]
theorem dotProd_single_right {R : Type*} [Semiring R] {d : ℕ}
    (a : Fin d → R) (i : Fin d) (c : R) :
    dotProd a (Pi.single i c) = a i * c := by
  unfold dotProd; rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]

/-- Decomposition of `dotProd` along `Fin.cons`. -/
theorem dotProd_cons {R : Type*} [Semiring R] {d : ℕ}
    (x u : R) (y v : Fin d → R) :
    dotProd (Fin.cons x y) (Fin.cons u v) = x * u + dotProd y v := by
  unfold dotProd; rw [Fin.sum_univ_succ]; rfl

/-! ### Phase characters, Fourier transform, inversion, and Parseval -/

/-- Phase character $(a, b) \mapsto \psi(a \cdot b)$ on $F^d$. -/
def phaseChar {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ} (a b : Fin d → F) : ℂ :=
  ψ (dotProd a b)

/-- Unfolding identity for `phaseChar`. -/
theorem phaseChar_def {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ} (a b : Fin d → F) :
    phaseChar ψ a b = ψ (dotProd a b) := by rfl

/-- The zero frequency gives the trivial constant-`1` phase character. -/
@[simp, grind =]
theorem phaseChar_zero_left {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ}
    (b : Fin d → F) : phaseChar ψ 0 b = 1 := by simp [phaseChar]

/-- Evaluating any phase character at `0` gives `1`. -/
@[simp, grind =]
theorem phaseChar_zero_right {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ}
    (a : Fin d → F) : phaseChar ψ a 0 = 1 := by simp [phaseChar]

/-- Addition in the frequency argument of `phaseChar` becomes multiplication. -/
theorem phaseChar_add_left {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ}
    (a₁ a₂ b : Fin d → F) :
    phaseChar ψ (a₁ + a₂) b = phaseChar ψ a₁ b * phaseChar ψ a₂ b := by
  rw [phaseChar, dotProd_add_left, ψ.map_add_eq_mul, ← phaseChar, ← phaseChar]

/-- Addition in the spatial argument of `phaseChar` becomes multiplication. -/
theorem phaseChar_add_right {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ}
    (a b₁ b₂ : Fin d → F) :
    phaseChar ψ a (b₁ + b₂) = phaseChar ψ a b₁ * phaseChar ψ a b₂ := by
  rw [phaseChar, dotProd_add_right, ψ.map_add_eq_mul, ← phaseChar, ← phaseChar]

/-- Decomposition of `phaseChar` along `Fin.cons`. -/
theorem phaseChar_cons {F : Type*} [CommRing F] (ψ : AddChar F ℂ) {d : ℕ}
    (x u : F) (y v : Fin d → F) :
    phaseChar ψ (Fin.cons x y) (Fin.cons u v) = ψ (x * u) * phaseChar ψ y v := by
  rw [phaseChar, dotProd_cons, ψ.map_add_eq_mul, ← phaseChar]

/-- Every phase character over a finite commutative ring has pointwise norm `1`. -/
@[simp, grind =]
theorem norm_phaseChar {F : Type*} [CommRing F] [Finite F] (ψ : AddChar F ℂ) {d : ℕ}
    (a b : Fin d → F) : ‖phaseChar ψ a b‖ = 1 :=
  norm_addChar_eq_one ψ (dotProd a b)

/-- Conjugating `phaseChar` negates the frequency vector. -/
theorem conj_phaseChar {F : Type*} [CommRing F] [Finite F] (ψ : AddChar F ℂ) {d : ℕ}
    (a b : Fin d → F) : starRingEnd ℂ (phaseChar ψ a b) = phaseChar ψ (-a) b := by
  rw [phaseChar, conj_addChar_eq_map_neg, ← dotProd_neg_left, ← phaseChar]

/-- Pointwise unit-modulus identity for `phaseChar`. -/
@[simp, grind =]
theorem mul_conj_phaseChar {F : Type*} [CommRing F] [Finite F] (ψ : AddChar F ℂ) {d : ℕ}
    (a b : Fin d → F) : phaseChar ψ a b * starRingEnd ℂ (phaseChar ψ a b) = 1 :=
  mul_conj_addChar ψ (dotProd a b)

/-- Character sum of a nonzero frequency over a finite field vanishes. -/
theorem sum_phaseChar_eq_zero_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} {a : Fin d → F} (ha : a ≠ 0) :
    ∑ b : Fin d → F, phaseChar ψ a b = 0 := by
  let χ : AddChar (Fin d → F) ℂ :=
    { toFun := phaseChar ψ a
      map_zero_eq_one' := phaseChar_zero_right ψ a
      map_add_eq_mul' := fun x y ↦ phaseChar_add_right ψ a x y }
  have hχ : χ ≠ 1 := by
    rw [AddChar.ne_one_iff]
    have hex : ∃ i : Fin d, a i ≠ 0 := by by_contra! h; exact ha (funext h)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp (AddChar.IsPrimitive.of_ne_one hψ hi)
    refine ⟨Pi.single i c, ?_⟩
    change phaseChar ψ a (Pi.single i c) ≠ 1
    rw [phaseChar, dotProd_single_right]; simpa [AddChar.mulShift_apply] using hc
  exact AddChar.sum_eq_zero_of_ne_one hχ

/-- Orthogonality sum of distinct phase characters over a finite field. -/
theorem sum_phaseChar_mul_conj_of_ne {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} {a₁ a₂ : Fin d → F} (hne : a₁ ≠ a₂) :
    ∑ b : Fin d → F, phaseChar ψ a₁ b * starRingEnd ℂ (phaseChar ψ a₂ b) = 0 := by
  have hcongr : ∀ b : Fin d → F,
      phaseChar ψ a₁ b * starRingEnd ℂ (phaseChar ψ a₂ b) = phaseChar ψ (a₁ - a₂) b := by
    intro b; rw [conj_phaseChar, ← phaseChar_add_left, sub_eq_add_neg]
  simp_rw [hcongr]
  exact sum_phaseChar_eq_zero_of_ne_zero hψ (sub_ne_zero.mpr hne)

/-- Normalized character orthogonality on $F^d$ written with `((Fintype.card F : ℂ) ^ d)⁻¹`. -/
theorem avg_phaseChar_mul_conj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (a₁ a₂ : Fin d → F) :
    ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ∑ b : Fin d → F, phaseChar ψ a₁ b * starRingEnd ℂ (phaseChar ψ a₂ b) =
      if a₁ = a₂ then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [mul_conj_phaseChar, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    exact inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · rw [sum_phaseChar_mul_conj_of_ne hψ h, mul_zero]

/-- Normalized character orthogonality on $F^d$ written with `(Fintype.card F : ℂ) ^ (-(d : ℤ))`. -/
theorem zpow_avg_phaseChar_mul_conj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (a₁ a₂ : Fin d → F) :
    (Fintype.card F : ℂ) ^ (-(d : ℤ)) *
        ∑ b : Fin d → F, phaseChar ψ a₁ b * starRingEnd ℂ (phaseChar ψ a₂ b) =
      if a₁ = a₂ then 1 else 0 := by
  rw [zpow_neg, zpow_natCast]; exact avg_phaseChar_mul_conj hψ a₁ a₂

/-- Normalized uniform Fourier transform $\widehat{G}(a) = \mathbb{E}_{b \in F^d} G(b)
\overline{\psi(a \cdot b)}$ on $F^d$. -/
noncomputable def phaseFourier {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) {d : ℕ}
    (G : (Fin d → F) → ℂ) (a : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ b, G b * starRingEnd ℂ (phaseChar ψ a b)

/-- Unfolding identity for `phaseFourier`. -/
theorem phaseFourier_def {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) {d : ℕ}
    (G : (Fin d → F) → ℂ) (a : Fin d → F) :
    phaseFourier ψ G a =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ b, G b * starRingEnd ℂ (phaseChar ψ a b) := by rfl

/-- Fourier transform of the zero function is zero. -/
@[simp, grind =]
theorem phaseFourier_zero {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) {d : ℕ}
    (a : Fin d → F) : phaseFourier ψ (0 : (Fin d → F) → ℂ) a = 0 := by simp [phaseFourier]

/-- Additivity of `phaseFourier`. -/
theorem phaseFourier_add {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) {d : ℕ}
    (G₁ G₂ : (Fin d → F) → ℂ) (a : Fin d → F) :
    phaseFourier ψ (G₁ + G₂) a = phaseFourier ψ G₁ a + phaseFourier ψ G₂ a := by
  simp [phaseFourier, add_mul, Finset.sum_add_distrib, mul_add]

/-- Scalar-multiplication linearity of `phaseFourier`. -/
theorem phaseFourier_smul {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) {d : ℕ}
    (c : ℂ) (G : (Fin d → F) → ℂ) (a : Fin d → F) :
    phaseFourier ψ (c • G) a = c * phaseFourier ψ G a := by
  unfold phaseFourier; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Zero-frequency Fourier coefficient equals the uniform expectation on $F^d$. -/
theorem phaseFourier_zero_freq {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) {d : ℕ}
    (G : (Fin d → F) → ℂ) :
    phaseFourier ψ G 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ b, G b := by simp [phaseFourier]

/-- Nonzero-frequency Fourier coefficient of a constant function vanishes. -/
theorem phaseFourier_const_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (c : ℂ) {a : Fin d → F} (ha : a ≠ 0) :
    phaseFourier ψ (fun _ : Fin d → F ↦ c) a = 0 := by
  unfold phaseFourier; simp_rw [conj_phaseChar, ← Finset.mul_sum]
  rw [sum_phaseChar_eq_zero_of_ne_zero hψ (neg_ne_zero.mpr ha), mul_zero, mul_zero]

/-- Off-diagonal Fourier coefficient of a phase character vanishes. -/
theorem phaseFourier_phaseChar_of_ne {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} {a₁ a₂ : Fin d → F} (hne : a₁ ≠ a₂) :
    phaseFourier ψ (phaseChar ψ a₁) a₂ = 0 := by
  unfold phaseFourier; rw [sum_phaseChar_mul_conj_of_ne hψ hne, mul_zero]

/-- Fourier transform of a phase character is a Kronecker delta. -/
theorem phaseFourier_phaseChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (a₁ a₂ : Fin d → F) :
    phaseFourier ψ (phaseChar ψ a₁) a₂ = if a₁ = a₂ then 1 else 0 :=
  avg_phaseChar_mul_conj hψ a₁ a₂

/-- Fourier inversion on $F^d$: $\sum_a \widehat{G}(a) \psi(a \cdot b) = G(b)$. -/
theorem sum_phaseFourier_mul_phaseChar {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (G : (Fin d → F) → ℂ) (b : Fin d → F) :
    ∑ a : Fin d → F, phaseFourier ψ G a * phaseChar ψ a b = G b := by
  classical
  unfold phaseFourier; simp_rw [mul_assoc, ← Finset.mul_sum]
  calc
    ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ∑ a : Fin d → F, (∑ b' : Fin d → F, G b' * starRingEnd ℂ (phaseChar ψ a b')) *
          phaseChar ψ a b
      = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ b' : Fin d → F, G b' *
            ∑ a : Fin d → F, phaseChar ψ b a * starRingEnd ℂ (phaseChar ψ b' a) := by
          congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [phaseChar_def ψ a b, dotProd_comm a b, ← phaseChar_def,
            phaseChar_def ψ a b', dotProd_comm a b', ← phaseChar_def]; ring
    _ = ∑ b' : Fin d → F, G b' * (((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ a : Fin d → F, phaseChar ψ b a * starRingEnd ℂ (phaseChar ψ b' a)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ ↦ by ring
    _ = ∑ b' : Fin d → F, if b = b' then G b' else 0 := by
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [avg_phaseChar_mul_conj hψ b b']; split_ifs <;> ring
    _ = G b := by simp

/-- Pointwise Fourier inversion formula on $F^d$. -/
theorem phaseFourier_inversion {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (G : (Fin d → F) → ℂ) (b : Fin d → F) :
    G b = ∑ a : Fin d → F, phaseFourier ψ G a * phaseChar ψ a b :=
  (sum_phaseFourier_mul_phaseChar hψ G b).symm

/-- Plancherel's identity for the normalized Fourier transform on $F^d$. -/
theorem sum_phaseFourier_mul_conj {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (G₁ G₂ : (Fin d → F) → ℂ) :
    ∑ a : Fin d → F, phaseFourier ψ G₁ a * starRingEnd ℂ (phaseFourier ψ G₂ a) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ b : Fin d → F, G₁ b * starRingEnd ℂ (G₂ b) := by
  calc
    ∑ a : Fin d → F, phaseFourier ψ G₁ a * starRingEnd ℂ (phaseFourier ψ G₂ a)
      = ∑ a : Fin d → F, phaseFourier ψ G₁ a *
          (((Fintype.card F : ℂ) ^ d)⁻¹ *
            ∑ b : Fin d → F, starRingEnd ℂ (G₂ b) * phaseChar ψ a b) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1; unfold phaseFourier
          rw [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
          congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ b : Fin d → F, (∑ a : Fin d → F, phaseFourier ψ G₁ a * phaseChar ψ a b) *
            starRingEnd ℂ (G₂ b) := by
          simp_rw [← mul_assoc, mul_comm (phaseFourier ψ G₁ _) (((Fintype.card F : ℂ) ^ d)⁻¹),
            mul_assoc, ← Finset.mul_sum]
          congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ b : Fin d → F, G₁ b * starRingEnd ℂ (G₂ b) := by
          simp_rw [sum_phaseFourier_mul_phaseChar hψ G₁]

/-- Parseval's identity on $F^d$: $\mathbb{E}_b \|G(b)\|^2 = \sum_a \|\widehat{G}(a)\|^2$. -/
theorem phaseFourier_parseval {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (G : (Fin d → F) → ℂ) :
    ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ b : Fin d → F, ‖G b‖ ^ 2 =
      ∑ a : Fin d → F, ‖phaseFourier ψ G a‖ ^ 2 := by
  have hplan := congrArg Complex.re (sum_phaseFourier_mul_conj hψ G G)
  have hterm : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.re_sum, hterm] at hplan
  have hsum : (∑ b : Fin d → F, G b * starRingEnd ℂ (G b)) =
      ((∑ b : Fin d → F, ‖G b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq : ((Fintype.card F : ℂ) ^ d)⁻¹ = (((Fintype.card F : ℝ) ^ d)⁻¹ : ℝ) := by
    push_cast; rfl
  rw [hsum, hq, ← Complex.ofReal_mul, Complex.ofReal_re] at hplan
  exact hplan.symm

/-! ### Uniform $L^r$ norms, Minkowski, Hölder, and monotonicity -/

/-- Normalized uniform $L^2$ squared norm $\mathbb{E}_x \|g(x)\|^2$ on a finite space. -/
noncomputable def uniformL2NormSq {Ω : Type*} [Fintype Ω] (g : Ω → ℂ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ 2

/-- Unfolding identity for `uniformL2NormSq`. -/
theorem uniformL2NormSq_def {Ω : Type*} [Fintype Ω] (g : Ω → ℂ) :
    uniformL2NormSq g = (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ 2 := by rfl

/-- Normalized uniform $L^r$ norm $(\mathbb{E}_{x \in \Omega} \|g(x)\|^r)^{1/r}$ on a finite
space. -/
noncomputable def uniformLpNorm {Ω : Type*} [Fintype Ω]
    (r : ℝ) (g : Ω → ℂ) : ℝ :=
  ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r)

/-- Unfolding identity for `uniformLpNorm`. -/
theorem uniformLpNorm_def {Ω : Type*} [Fintype Ω] (r : ℝ) (g : Ω → ℂ) :
    uniformLpNorm r g = ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r) := by rfl

/-- `uniformLpNorm` is always nonnegative. -/
theorem uniformLpNorm_nonneg {Ω : Type*} [Fintype Ω] (r : ℝ) (g : Ω → ℂ) :
    0 ≤ uniformLpNorm r g :=
  Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) _

/-- `uniformLpNorm r 0 = 0` for `0 < r`. -/
@[simp, grind =]
theorem uniformLpNorm_zero {Ω : Type*} [Fintype Ω] {r : ℝ} (hr : 0 < r) :
    uniformLpNorm r (0 : Ω → ℂ) = 0 := by
  unfold uniformLpNorm
  simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hr.ne', Finset.sum_const_zero, mul_zero]
  exact Real.zero_rpow (one_div_ne_zero hr.ne')

/-- `uniformLpNorm` of a constant function equals the norm of that constant for `0 < r`. -/
@[simp]
theorem uniformLpNorm_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r : ℝ} (hr : 0 < r) (c : ℂ) :
    uniformLpNorm r (fun _ : Ω ↦ c) = ‖c‖ := by
  unfold uniformLpNorm
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Positive homogeneity of `uniformLpNorm` for `0 < r`. -/
theorem uniformLpNorm_smul {Ω : Type*} [Fintype Ω] {r : ℝ} (hr : 0 < r)
    (c : ℂ) (g : Ω → ℂ) :
    uniformLpNorm r (c • g) = ‖c‖ * uniformLpNorm r g := by
  unfold uniformLpNorm
  have hsum : (∑ x : Ω, ‖c * g x‖ ^ r) = ‖c‖ ^ r * ∑ x : Ω, ‖g x‖ ^ r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (g x))]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum, show (Fintype.card Ω : ℝ)⁻¹ * (‖c‖ ^ r * ∑ x : Ω, ‖g x‖ ^ r) =
      ‖c‖ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r) by ring]
  rw [Real.mul_rpow (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Raising `uniformLpNorm r g` to the `r`-th power recovers the normalized $r$-th moment. -/
theorem uniformLpNorm_rpow {Ω : Type*} [Fintype Ω] {r : ℝ} (hr : 0 < r)
    (g : Ω → ℂ) :
    uniformLpNorm r g ^ r = (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r := by
  unfold uniformLpNorm
  rw [← Real.rpow_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)),
    one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Compatibility between `uniformLpNorm 2 g ^ 2` and `uniformL2NormSq g`. -/
theorem uniformLpNorm_two_sq {Ω : Type*} [Fintype Ω] (g : Ω → ℂ) :
    uniformLpNorm 2 g ^ 2 = uniformL2NormSq g := by
  rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, uniformLpNorm_rpow two_pos]
  exact congrArg ((Fintype.card Ω : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ Real.rpow_two ‖g x‖)

/-- Minkowski's triangle inequality for `uniformLpNorm r` when `1 ≤ r`. -/
theorem uniformLpNorm_add_le {Ω : Type*} [Fintype Ω] {r : ℝ} (hr : 1 ≤ r)
    (f g : Ω → ℂ) :
    uniformLpNorm r (f + g) ≤ uniformLpNorm r f + uniformLpNorm r g := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  unfold uniformLpNorm
  have hpoint : ∑ x : Ω, ‖f x + g x‖ ^ r ≤ ∑ x : Ω, |‖f x‖ + ‖g x‖| ^ r := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le
  have hmink := Real.Lp_add_le Finset.univ (fun x : Ω ↦ ‖f x‖) (fun x : Ω ↦ ‖g x‖) hr
  simp only [abs_norm] at hmink
  have hc_nonneg : 0 ≤ (Fintype.card Ω : ℝ)⁻¹ := by positivity
  calc
    ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖(f + g) x‖ ^ r) ^ (1 / r)
      = ((Fintype.card Ω : ℝ)⁻¹) ^ (1 / r) * (∑ x : Ω, ‖f x + g x‖ ^ r) ^ (1 / r) := by
          simp only [Pi.add_apply]
          exact Real.mul_rpow hc_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ (1 / r) * (∑ x : Ω, |‖f x‖ + ‖g x‖| ^ r) ^ (1 / r) := by
          gcongr
    _ ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ (1 / r) *
          ((∑ x : Ω, ‖f x‖ ^ r) ^ (1 / r) + (∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r)) := by gcongr
    _ = ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖f x‖ ^ r) ^ (1 / r) +
          ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r) := by
          rw [mul_add, ← Real.mul_rpow hc_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Real.mul_rpow hc_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Finite-sum triangle inequality for `uniformLpNorm r` when `1 ≤ r`. -/
theorem uniformLpNorm_sum_le {ι Ω : Type*} [Fintype Ω] (s : Finset ι)
    {r : ℝ} (hr : 1 ≤ r) (f : ι → Ω → ℂ) :
    uniformLpNorm r (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, uniformLpNorm r (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun x : Ω ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : Ω → ℂ) := by ext x; simp
    rw [h0, Finset.sum_empty, uniformLpNorm_zero (zero_lt_one.trans_le hr)]
  | insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    linarith [uniformLpNorm_add_le hr (f i) (fun x ↦ ∑ j ∈ s, f j x)]

/-- Hölder's inequality for the uniform inner product on a finite nonempty space. -/
theorem uniformLpNorm_holder {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p r : ℝ}
    (hpr : p.HolderConjugate r) (F₀ g : Ω → ℂ) :
    (Fintype.card Ω : ℝ)⁻¹ * ‖∑ x : Ω, F₀ x * starRingEnd ℂ (g x)‖ ≤
      uniformLpNorm p F₀ * uniformLpNorm r g := by
  set w := (Fintype.card Ω : ℝ)⁻¹
  have hw_pos : 0 < w := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum : ‖∑ x : Ω, F₀ x * starRingEnd ℂ (g x)‖ ≤
      (∑ x : Ω, ‖F₀ x‖ ^ p) ^ (1 / p) * (∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r) :=
    (norm_sum_le _ _).trans <| (le_of_eq (by simp)).trans <|
      Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpr
        (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
  have hsplit : w = w ^ (1 / p) * w ^ (1 / r) := by
    rw [← Real.rpow_add hw_pos, one_div, one_div, hpr.inv_add_inv_eq_one, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left hsum hw_pos.le).trans_eq ?_
  calc
    w * ((∑ x : Ω, ‖F₀ x‖ ^ p) ^ (1 / p) * (∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r))
      = (w ^ (1 / p) * w ^ (1 / r)) *
          ((∑ x : Ω, ‖F₀ x‖ ^ p) ^ (1 / p) * (∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r)) :=
        congrArg (· * _) hsplit
    _ = (w ^ (1 / p) * (∑ x : Ω, ‖F₀ x‖ ^ p) ^ (1 / p)) *
          (w ^ (1 / r) * (∑ x : Ω, ‖g x‖ ^ r) ^ (1 / r)) := by ring
    _ = uniformLpNorm p F₀ * uniformLpNorm r g := by
        unfold uniformLpNorm
        rw [Real.mul_rpow hw_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity),
          Real.mul_rpow hw_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Hölder's inequality for `uniformLpNorm` stated directly via `1 < r` and `1 / p + 1 / r = 1`. -/
theorem uniformLpNorm_holder_of_inv_add_inv {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p r : ℝ}
    (hr : 1 < r) (hpr : 1 / p + 1 / r = 1) (F₀ g : Ω → ℂ) :
    (Fintype.card Ω : ℝ)⁻¹ * ‖∑ x : Ω, F₀ x * starRingEnd ℂ (g x)‖ ≤
      uniformLpNorm p F₀ * uniformLpNorm r g :=
  uniformLpNorm_holder
    (Real.holderConjugate_iff.mpr ⟨hr, by simpa [one_div, add_comm] using hpr⟩).symm F₀ g

/-- Monotonicity of uniform probability-space $L^p$ norms: for $1 \le p \le r$,
$\|g\|_p \le \|g\|_r$. -/
theorem uniformLpNorm_mono {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p r : ℝ}
    (hp : 1 ≤ p) (hpr : p ≤ r) (g : Ω → ℂ) :
    uniformLpNorm p g ≤ uniformLpNorm r g := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hr_pos : 0 < r := hp_pos.trans_le hpr
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ
    (fun x : Ω ↦ ‖g x‖ ^ p) ((one_le_div hp_pos).mpr hpr)
  have hsimp_lhs : (∑ x : Ω, |‖g x‖ ^ p|) = ∑ x : Ω, ‖g x‖ ^ p :=
    Finset.sum_congr rfl fun _ _ ↦ abs_of_nonneg (by positivity)
  have hsimp_rhs : (∑ x : Ω, |‖g x‖ ^ p| ^ (r / p)) = ∑ x : Ω, ‖g x‖ ^ r :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ _ hp_pos.ne']
  rw [hsimp_lhs, hsimp_rhs, Finset.card_univ] at hjensen
  have havg : ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ p) ^ (r / p) ≤
      (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r := by
    calc
      ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ p) ^ (r / p)
        = ((Fintype.card Ω : ℝ)⁻¹) ^ (r / p) * (∑ x : Ω, ‖g x‖ ^ p) ^ (r / p) :=
            Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ (r / p) *
            ((Fintype.card Ω : ℝ) ^ (r / p - 1) * ∑ x : Ω, ‖g x‖ ^ r) := by gcongr
      _ = (((Fintype.card Ω : ℝ)⁻¹) ^ (r / p) * (Fintype.card Ω : ℝ) ^ (r / p - 1)) *
            ∑ x : Ω, ‖g x‖ ^ r := by ring
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖g x‖ ^ r := by
            congr 1
            rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le,
              ← Real.rpow_add hcard_pos, show -(r / p) + (r / p - 1) = -1 by ring,
              Real.rpow_neg_one]
  have hrpow := Real.rpow_le_rpow (by positivity) havg (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)),
    show r / p * (1 / r) = 1 / p by field_simp] at hrpow
  exact hrpow

/-! ### Hamming level subspaces $H_s$ and orthogonal projections $P_s$ -/

/-- The degree-$s$ Hamming level subspace $H_s \le (F^d \to \mathbb{C})$, spanned by the phase
characters $b \mapsto \psi(a \cdot b)$ with $|a|_0 = s$. -/
noncomputable def hammingLevelSubspace {F : Type*} [Field F] (ψ : AddChar F ℂ) (d s : ℕ) :
    Submodule ℂ ((Fin d → F) → ℂ) :=
  let _ := Classical.decEq F
  Submodule.span ℂ {g | ∃ a : Fin d → F, hammingNorm a = s ∧ g = phaseChar ψ a}

/-- Unfolding identity for `hammingLevelSubspace`. -/
theorem hammingLevelSubspace_def {F : Type*} [Field F] (ψ : AddChar F ℂ) (d s : ℕ) :
    hammingLevelSubspace ψ d s =
      let _ := Classical.decEq F
      Submodule.span ℂ {g | ∃ a : Fin d → F, hammingNorm a = s ∧ g = phaseChar ψ a} := by rfl

/-- Every phase character of Hamming weight $s$ lies in `hammingLevelSubspace ψ d s`. -/
theorem phaseChar_mem_hammingLevelSubspace {F : Type*} [Field F] [DecidableEq F]
    (ψ : AddChar F ℂ) {d s : ℕ} {a : Fin d → F} (ha : hammingNorm a = s) :
    phaseChar ψ a ∈ hammingLevelSubspace ψ d s := by
  rw [hammingLevelSubspace_def]
  exact Submodule.subset_span ⟨a, by convert ha, rfl⟩

/-- Elements of `hammingLevelSubspace ψ d 0` are constant functions. -/
theorem exists_const_of_mem_hammingLevelSubspace_zero {F : Type*} [Field F]
    (ψ : AddChar F ℂ) {d : ℕ} {g : (Fin d → F) → ℂ} (hg : g ∈ hammingLevelSubspace ψ d 0) :
    ∃ c : ℂ, g = fun _ ↦ c := by
  classical
  rw [hammingLevelSubspace_def] at hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : hammingNorm a = 0 := by convert ha
    rw [hammingNorm_eq_zero] at ha'; subst ha'
    exact ⟨1, funext fun b ↦ phaseChar_zero_left ψ b⟩
  · exact ⟨0, rfl⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, rfl⟩
  · rintro c _ _ ⟨c₀, rfl⟩; exact ⟨c * c₀, rfl⟩

/-- Fourier support characterization of `hammingLevelSubspace ψ d s`. -/
theorem mem_hammingLevelSubspace_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d s : ℕ} {g : (Fin d → F) → ℂ} :
    g ∈ hammingLevelSubspace ψ d s ↔
      ∀ a : Fin d → F, hammingNorm a ≠ s → phaseFourier ψ g a = 0 := by
  constructor
  · intro hg
    rw [hammingLevelSubspace_def] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a₀, ha₀, rfl⟩ a hne
      have ha₀' : hammingNorm a₀ = s := by convert ha₀
      exact phaseFourier_phaseChar_of_ne hψ (fun h ↦ hne (h ▸ ha₀'))
    · intro a _; exact phaseFourier_zero ψ a
    · intro f₁ f₂ _ _ ih₁ ih₂ a ha; rw [phaseFourier_add, ih₁ a ha, ih₂ a ha, add_zero]
    · intro c f _ ih a ha; rw [phaseFourier_smul, ih a ha, mul_zero]
  · intro hsupp
    have hrepr : g = ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        phaseFourier ψ g a • phaseChar ψ a := by
      ext b; rw [phaseFourier_inversion hψ g b, Finset.sum_apply]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [hsupp a ha]
    rw [hrepr]
    refine Submodule.sum_mem _ fun a ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Submodule.smul_mem _ _ (phaseChar_mem_hammingLevelSubspace ψ ha)

/-- Orthogonal projection $P_s$ onto the degree-$s$ Hamming level subspace $H_s$. -/
noncomputable def hammingLevelProj {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (d s : ℕ) (G : (Fin d → F) → ℂ) : (Fin d → F) → ℂ :=
  let _ := Classical.decEq F
  fun b ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ hammingNorm a = s),
    phaseFourier ψ G a * phaseChar ψ a b

/-- Unfolding identity for `hammingLevelProj`. -/
theorem hammingLevelProj_def {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (d s : ℕ) (G : (Fin d → F) → ℂ) :
    hammingLevelProj ψ d s G =
      let _ := Classical.decEq F
      fun b ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ hammingNorm a = s),
        phaseFourier ψ G a * phaseChar ψ a b := by rfl

/-- Pointwise evaluation formula for `hammingLevelProj`. -/
@[simp, grind =]
theorem hammingLevelProj_apply {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (d s : ℕ) (G : (Fin d → F) → ℂ) (b : Fin d → F) :
    hammingLevelProj ψ d s G b =
      let _ := Classical.decEq F
      ∑ a ∈ Finset.univ.filter (fun a ↦ hammingNorm a = s),
        phaseFourier ψ G a * phaseChar ψ a b := by rfl

/-- `hammingLevelProj` sends `0` to `0`. -/
@[simp, grind =]
theorem hammingLevelProj_zero {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (d s : ℕ) :
    hammingLevelProj ψ d s 0 = 0 := by ext; simp [hammingLevelProj]

/-- The image of `hammingLevelProj ψ d s` lies in `hammingLevelSubspace ψ d s`. -/
theorem hammingLevelProj_mem {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (d s : ℕ) (G : (Fin d → F) → ℂ) :
    hammingLevelProj ψ d s G ∈ hammingLevelSubspace ψ d s := by
  classical
  have hsum : hammingLevelProj ψ d s G =
      ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        phaseFourier ψ G a • phaseChar ψ a := by
    ext b; rw [hammingLevelProj_apply]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact Submodule.smul_mem _ _ (phaseChar_mem_hammingLevelSubspace ψ ha)

/-- Fourier coefficients of `hammingLevelProj ψ d s G` restrict `phaseFourier ψ G` to Hamming
weight $s$. -/
theorem phaseFourier_hammingLevelProj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d s : ℕ) (G : (Fin d → F) → ℂ) (a : Fin d → F) :
    phaseFourier ψ (hammingLevelProj ψ d s G) a =
      if hammingNorm a = s then phaseFourier ψ G a else 0 := by
  have hsum : hammingLevelProj ψ d s G =
      ∑ a' ∈ Finset.univ.filter (fun a' : Fin d → F ↦ hammingNorm a' = s),
        phaseFourier ψ G a' • phaseChar ψ a' := by
    ext b; rw [hammingLevelProj_apply]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; ext a'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    congr! 2
  rw [hsum]
  have hlin : ∀ S : Finset (Fin d → F),
      phaseFourier ψ (∑ a' ∈ S, phaseFourier ψ G a' • phaseChar ψ a') a =
        ∑ a' ∈ S, phaseFourier ψ G a' * phaseFourier ψ (phaseChar ψ a') a := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, phaseFourier_add, phaseFourier_smul, ih, Finset.sum_insert hx]
  rw [hlin]; simp_rw [phaseFourier_phaseChar hψ]
  split_ifs with ha
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne]
    · intro hmem; simp [ha] at hmem
  · refine Finset.sum_eq_zero fun a' ha' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    simp [show a' ≠ a from fun h ↦ ha (h ▸ ha')]

/-- `hammingLevelProj ψ d s` fixes every element of `hammingLevelSubspace ψ d s`. -/
theorem hammingLevelProj_eq_self_of_mem {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d s : ℕ} {g : (Fin d → F) → ℂ}
    (hg : g ∈ hammingLevelSubspace ψ d s) :
    hammingLevelProj ψ d s g = g := by
  classical
  have hsupp := (mem_hammingLevelSubspace_iff hψ).mp hg
  ext b; rw [hammingLevelProj_apply, phaseFourier_inversion hψ g b]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have ha' : hammingNorm a ≠ s := by convert ha
  simp [hsupp a ha']

/-- Idempotence of `hammingLevelProj`. -/
@[simp, grind =]
theorem hammingLevelProj_idem {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d s : ℕ) (G : (Fin d → F) → ℂ) :
    hammingLevelProj ψ d s (hammingLevelProj ψ d s G) = hammingLevelProj ψ d s G :=
  hammingLevelProj_eq_self_of_mem hψ (hammingLevelProj_mem ψ d s G)

/-- Self-adjointness of `hammingLevelProj` with respect to the uniform inner product on $F^d$. -/
theorem inner_hammingLevelProj_left {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d s : ℕ) (G H : (Fin d → F) → ℂ) :
    ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ∑ b : Fin d → F, hammingLevelProj ψ d s G b * starRingEnd ℂ (H b) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ∑ b : Fin d → F, G b * starRingEnd ℂ (hammingLevelProj ψ d s H b) := by
  classical
  rw [← sum_phaseFourier_mul_conj hψ, ← sum_phaseFourier_mul_conj hψ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [phaseFourier_hammingLevelProj hψ, phaseFourier_hammingLevelProj hψ]; split_ifs <;> simp

/-- Orthogonal-projection identity $\langle P_s G, g \rangle = \langle G, g \rangle$ for
$g \in H_s$. -/
theorem inner_hammingLevelProj_eq_inner_of_mem {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d s : ℕ) (G : (Fin d → F) → ℂ)
    {g : (Fin d → F) → ℂ} (hg : g ∈ hammingLevelSubspace ψ d s) :
    ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ∑ b : Fin d → F, hammingLevelProj ψ d s G b * starRingEnd ℂ (g b) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ b : Fin d → F, G b * starRingEnd ℂ (g b) := by
  rw [inner_hammingLevelProj_left hψ, hammingLevelProj_eq_self_of_mem hψ hg]

/-- Level Parseval identity for `uniformL2NormSq`: $\|P_s G\|_2^2 = \sum_{|a|_0 = s}
\|\widehat{G}(a)\|^2$. -/
theorem uniformL2NormSq_hammingLevelProj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d s : ℕ) (G : (Fin d → F) → ℂ) :
    uniformL2NormSq (hammingLevelProj ψ d s G) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ hammingNorm a = s), ‖phaseFourier ψ G a‖ ^ 2 := by
  unfold uniformL2NormSq
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    phaseFourier_parseval hψ]
  have hrew : ∑ a : Fin d → F, ‖phaseFourier ψ (hammingLevelProj ψ d s G) a‖ ^ 2 =
      ∑ a : Fin d → F, if hammingNorm a = s then ‖phaseFourier ψ G a‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [phaseFourier_hammingLevelProj hψ]; split_ifs <;> simp
  rw [hrew, ← Finset.sum_filter]

/-- Level Parseval identity for `uniformLpNorm 2`: $\|P_s G\|_2^2 = \sum_{|a|_0 = s}
\|\widehat{G}(a)\|^2$. -/
theorem uniformLpNorm_two_hammingLevelProj_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d s : ℕ) (G : (Fin d → F) → ℂ) :
    uniformLpNorm 2 (hammingLevelProj ψ d s G) ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a ↦ hammingNorm a = s), ‖phaseFourier ψ G a‖ ^ 2 := by
  rw [uniformLpNorm_two_sq, uniformL2NormSq_hammingLevelProj hψ]


end Papers.arxiv_2608_18818
