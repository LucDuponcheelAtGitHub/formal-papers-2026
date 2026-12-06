module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Powered
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2609_14471.CoprimeHarmonic
public import Papers.arxiv_2609_14471.Defs

/-!
# Short-Interval Exponential Sums and Coefficient Untangling for `arXiv:2609.14471v4`

This module formalizes the exponential-sum decomposition of the short-interval main terms
$H^{(1)}(q, a)$ and $H^{(2)}(q, a)$, their reduction to squarefree-powerful divisor factorizations
$q = q_{\mathrm{free}} q_{\mathrm{full}}$ using canonical `PaperLib.Nat.squarefreePart` and
`PaperLib.Nat.powerfulPart`, and the Möbius-untangled representations of the coefficients
$S^{(1)}(q_1, q_2, q_3)$ and $S^{(2)}(q_1, q_2, q_3)$ from Section 6 of Qijun Gu and Minh Quang
Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted primes
(`arXiv:2609.14471v4`, `conditional_paper_v4.tex`).

## Main declarations

- `Papers.arxiv_2609_14471.crtTripleSetOne`,
  `Papers.arxiv_2609_14471.crtTripleSetTwo`,
  `Papers.arxiv_2609_14471.crtTripleSetTwoPrime`:
  The coprime-triple subsets $\mathcal{G}_1$, $\mathcal{G}_2$, and $\mathcal{G}_2'$, their
  disjoint partition $\mathcal{G} = \mathcal{G}_1 \cup \mathcal{G}_2$, and the doubling bijection
  $(d_1, d_2, d_3) \mapsto (2d_1, 2d_2, d_3)$ from $\mathcal{G}_2'$ onto $\mathcal{G}_2$.
- `Papers.arxiv_2609_14471.shortIntervalMainHOne`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwo`,
  `Papers.arxiv_2609_14471.shortIntervalMainHOne_add_two`:
  The split short-interval sums $H^{(1)}(q, a)$ and $H^{(2)}(q, a)$ and their sum identity.
- `Papers.arxiv_2609_14471.natTripleMulSet`:
  The ordered triple factorization finset $\{(q_1, q_2, q_3) : q_1 q_2 q_3 = q\}$.
- `Papers.arxiv_2609_14471.coeffSOne`,
  `Papers.arxiv_2609_14471.coeffSTwo`,
  `Papers.arxiv_2609_14471.shortIntervalMainHOne_eq_sum`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwo_eq_sum_of_odd`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwo_eq_sum_of_two_mul_odd`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwo_eq_zero_of_four_dvd`:
  The coefficients $S^{(1)}(q_1, q_2, q_3)$ and $S^{(2)}(q_1, q_2, q_3)$ and the Chinese remainder
  exponential-sum formulas for $H^{(1)}(q, a)$ and $H^{(2)}(q, a)$ using canonical
  `Nat.modInvNat`.
- `Papers.arxiv_2609_14471.powerfulPart_two_mul_of_odd`,
  `Papers.arxiv_2609_14471.natReducedTripleSet`,
  `Papers.arxiv_2609_14471.shortIntervalMainHOne_eq_reduced_sum`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwo_eq_reduced_sum_of_odd`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwo_eq_reduced_sum_of_two_mul_odd`:
  The support-reduced exponential sums over pairwise coprime triples with
  `PaperLib.Nat.powerfulPart q ∣ q₃`.
- `Papers.arxiv_2609_14471.natLcm3`,
  `Papers.arxiv_2609_14471.coeffSOne_eq_alt`,
  `Papers.arxiv_2609_14471.coeffSTwo_eq_alt`:
  Möbius-untangled representations of $S^{(1)}(q_1, q_2, q_3)$ and $S^{(2)}(q_1, q_2, q_3)$ in
  terms of $\mu$, $\varphi$, and $\gamma$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6 (lines 846–960):
  Definitions of $\mathcal{G}_1$, $\mathcal{G}_2$, $\mathcal{G}_2'$, $H^{(1)}(q, a)$,
  $H^{(2)}(q, a)$, `\label{lem:H as a sum of exponentials}` (\eqref{eq:H1 exponential sum},
  \eqref{eq:H2 exponential sum q odd}, \eqref{eq:H2 exponential sum q even}), $q_{\mathrm{full}}$
  and $q_{\mathrm{free}}$ (\eqref{eq:notation for q' and q''}), and reduced sums
  (\eqref{eq:H1 as a sum of exponentials with coeffs S},
  \eqref{eq:H2 as a sum of exponentials with coeffs S}).
- `conditional_paper_v4.tex`, Section 6 (lines 1073–1115):
  Proposition 6.2 alternative form for $S^{(i)}(q_1, q_2, q_3)$.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Subsets $\mathcal{G}_1$, $\mathcal{G}_2$, $\mathcal{G}_2'$ and $H^{(1)}, H^{(2)}$ -/

/-- The pairwise-coprime subset $\mathcal{G}_1 = \{(d_1, d_2, d_3) \in \mathcal{G} :
\gcd(d_1, d_2) = 1\}$. -/
noncomputable def crtTripleSetOne (R Q T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (crtTripleSet R Q T).filter (fun d ↦ Nat.gcd d.1 d.2.1 = 1)

/-- Definitional expansion of `crtTripleSetOne`. -/
theorem crtTripleSetOne_def (R Q T : ℝ) :
    crtTripleSetOne R Q T = (crtTripleSet R Q T).filter (fun d ↦ Nat.gcd d.1 d.2.1 = 1) :=
  rfl

/-- Membership characterization for `crtTripleSetOne`. -/
@[simp, grind =]
theorem mem_crtTripleSetOne_iff {R Q T : ℝ} {d₁ d₂ d₃ : ℕ} :
    (d₁, d₂, d₃) ∈ crtTripleSetOne R Q T ↔
      1 ≤ d₁ ∧ d₁ ≤ ⌊R⌋₊ ∧ 1 ≤ d₂ ∧ d₂ ≤ ⌊Q⌋₊ ∧ 1 ≤ d₃ ∧ d₃ ≤ ⌊8 * T ^ 3⌋₊ ∧
        d₁.Coprime d₃ ∧ d₂.Coprime d₃ ∧ d₁.Coprime d₂ := by
  rw [crtTripleSetOne_def, Finset.mem_filter, mem_crtTripleSet_iff, Nat.Coprime]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9 ▸ one_dvd 2⟩, h9⟩

/-- The even-gcd subset $\mathcal{G}_2 = \{(d_1, d_2, d_3) \in \mathcal{G} :
\gcd(d_1, d_2) = 2\}$. -/
noncomputable def crtTripleSetTwo (R Q T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (crtTripleSet R Q T).filter (fun d ↦ Nat.gcd d.1 d.2.1 = 2)

/-- Definitional expansion of `crtTripleSetTwo`. -/
theorem crtTripleSetTwo_def (R Q T : ℝ) :
    crtTripleSetTwo R Q T = (crtTripleSet R Q T).filter (fun d ↦ Nat.gcd d.1 d.2.1 = 2) :=
  rfl

/-- Membership characterization for `crtTripleSetTwo`. -/
@[simp, grind =]
theorem mem_crtTripleSetTwo_iff {R Q T : ℝ} {d₁ d₂ d₃ : ℕ} :
    (d₁, d₂, d₃) ∈ crtTripleSetTwo R Q T ↔
      1 ≤ d₁ ∧ d₁ ≤ ⌊R⌋₊ ∧ 1 ≤ d₂ ∧ d₂ ≤ ⌊Q⌋₊ ∧ 1 ≤ d₃ ∧ d₃ ≤ ⌊8 * T ^ 3⌋₊ ∧
        d₁.Coprime d₃ ∧ d₂.Coprime d₃ ∧ Nat.gcd d₁ d₂ = 2 := by
  rw [crtTripleSetTwo_def, Finset.mem_filter, mem_crtTripleSet_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, dvd_of_eq h9⟩, h9⟩

/-- Disjointness of $\mathcal{G}_1$ and $\mathcal{G}_2$. -/
theorem disjoint_crtTripleSetOne_crtTripleSetTwo (R Q T : ℝ) :
    Disjoint (crtTripleSetOne R Q T) (crtTripleSetTwo R Q T) := by
  rw [crtTripleSetOne_def, crtTripleSetTwo_def, Finset.disjoint_filter]
  intro _ _ h1 h2
  omega

/-- Partition identity $\mathcal{G} = \mathcal{G}_1 \cup \mathcal{G}_2$ together with disjointness
of the two pieces. -/
theorem crtTripleSet_eq_union (R Q T : ℝ) :
    Disjoint (crtTripleSetOne R Q T) (crtTripleSetTwo R Q T) ∧
      crtTripleSet R Q T = crtTripleSetOne R Q T ∪ crtTripleSetTwo R Q T := by
  refine ⟨disjoint_crtTripleSetOne_crtTripleSetTwo R Q T, ?_⟩
  ext ⟨d₁, d₂, d₃⟩
  simp only [Finset.mem_union, crtTripleSetOne_def, crtTripleSetTwo_def, Finset.mem_filter,
    mem_crtTripleSet_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdvd⟩
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1
    have hg_le : Nat.gcd d₁ d₂ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : Nat.gcd d₁ d₂ = 1 ∨ Nat.gcd d₁ d₂ = 2) with hg1 | hg2
    · exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hdvd⟩, hg1⟩
    · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hdvd⟩, hg2⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- The halved coprime-triple set
$\mathcal{G}_2' = \{(d_1, d_2, d_3) \in [\lfloor R/2 \rfloor] \times [\lfloor Q/2 \rfloor] \times
[\lfloor 8T^3 \rfloor] : (d_1, d_2) = (d_2, d_3) = (d_3, d_1) = (d_3, 2) = 1\}$. -/
noncomputable def crtTripleSetTwoPrime (R Q T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 ⌊R / 2⌋₊ ×ˢ (Finset.Icc 1 ⌊Q / 2⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)).filter
    (fun d ↦ d.1.Coprime d.2.1 ∧ d.2.1.Coprime d.2.2 ∧ d.2.2.Coprime d.1 ∧ d.2.2.Coprime 2)

/-- Definitional expansion of `crtTripleSetTwoPrime`. -/
theorem crtTripleSetTwoPrime_def (R Q T : ℝ) :
    crtTripleSetTwoPrime R Q T =
      (Finset.Icc 1 ⌊R / 2⌋₊ ×ˢ (Finset.Icc 1 ⌊Q / 2⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)).filter
        (fun d ↦ d.1.Coprime d.2.1 ∧ d.2.1.Coprime d.2.2 ∧ d.2.2.Coprime d.1 ∧
          d.2.2.Coprime 2) :=
  rfl

/-- Membership characterization for `crtTripleSetTwoPrime`. -/
@[simp, grind =]
theorem mem_crtTripleSetTwoPrime_iff {R Q T : ℝ} {d₁ d₂ d₃ : ℕ} :
    (d₁, d₂, d₃) ∈ crtTripleSetTwoPrime R Q T ↔
      1 ≤ d₁ ∧ d₁ ≤ ⌊R / 2⌋₊ ∧ 1 ≤ d₂ ∧ d₂ ≤ ⌊Q / 2⌋₊ ∧ 1 ≤ d₃ ∧ d₃ ≤ ⌊8 * T ^ 3⌋₊ ∧
        d₁.Coprime d₂ ∧ d₂.Coprime d₃ ∧ d₃.Coprime d₁ ∧ d₃.Coprime 2 := by
  simp only [crtTripleSetTwoPrime_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

private lemma two_mul_le_floor_iff {d : ℕ} (hd : 1 ≤ d) (X : ℝ) :
    2 * d ≤ ⌊X⌋₊ ↔ d ≤ ⌊X / 2⌋₊ := by
  by_cases hX : 0 ≤ X
  · rw [Nat.le_floor_iff hX, Nat.le_floor_iff (by linarith : 0 ≤ X / 2)]
    push_cast
    constructor <;> intro h <;> linarith
  · push Not at hX
    rw [Nat.floor_of_nonpos hX.le, Nat.floor_of_nonpos (by linarith)]
    omega

/-- Injectivity of the doubling map $(d_1, d_2, d_3) \mapsto (2d_1, 2d_2, d_3)$. -/
theorem doubleFirstTwo_injective :
    Function.Injective (fun d : ℕ × ℕ × ℕ ↦ (2 * d.1, 2 * d.2.1, d.2.2)) := by
  rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨by omega, by omega, h.2.2⟩

/-- Bijection between $\mathcal{G}_2'$ and $\mathcal{G}_2$ via
$(d_1, d_2, d_3) \mapsto (2d_1, 2d_2, d_3)$: $\mathcal{G}_2$ is the injective image of
$\mathcal{G}_2'$. -/
theorem crtTripleSetTwo_eq_image_crtTripleSetTwoPrime (R Q T : ℝ) :
    crtTripleSetTwo R Q T =
      (crtTripleSetTwoPrime R Q T).image (fun d ↦ (2 * d.1, 2 * d.2.1, d.2.2)) := by
  ext ⟨e₁, e₂, e₃⟩
  simp only [Finset.mem_image, Prod.exists]
  rw [mem_crtTripleSetTwo_iff]
  constructor
  · rintro ⟨he₁_1, he₁_R, he₂_1, he₂_Q, he₃_1, he₃_T, h13, h23, hgcd⟩
    have h2e1 : 2 ∣ e₁ := hgcd ▸ Nat.gcd_dvd_left e₁ e₂
    have h2e2 : 2 ∣ e₂ := hgcd ▸ Nat.gcd_dvd_right e₁ e₂
    obtain ⟨d₁, rfl⟩ := h2e1
    obtain ⟨d₂, rfl⟩ := h2e2
    have hd₁_1 : 1 ≤ d₁ := by omega
    have hd₂_1 : 1 ≤ d₂ := by omega
    have hcop12 : d₁.Coprime d₂ := by
      have h := Nat.gcd_mul_left 2 d₁ d₂
      rw [hgcd] at h
      exact (by omega : Nat.gcd d₁ d₂ = 1)
    refine ⟨d₁, d₂, e₃, mem_crtTripleSetTwoPrime_iff.mpr ?_, rfl⟩
    refine ⟨hd₁_1, (two_mul_le_floor_iff hd₁_1 R).mp he₁_R,
      hd₂_1, (two_mul_le_floor_iff hd₂_1 Q).mp he₂_Q, he₃_1, he₃_T,
      hcop12, h23.coprime_dvd_left (dvd_mul_left d₂ 2),
      (h13.coprime_dvd_left (dvd_mul_left d₁ 2)).symm,
      (h13.coprime_dvd_left (dvd_mul_right 2 d₁)).symm⟩
  · rintro ⟨d₁, d₂, d₃, hd, hprod⟩
    simp only [Prod.mk.injEq] at hprod
    rcases hprod with ⟨rfl, rfl, rfl⟩
    rcases mem_crtTripleSetTwoPrime_iff.mp hd with
      ⟨hd₁_1, hd₁_R, hd₂_1, hd₂_Q, hd₃_1, hd₃_T, h12, h23, h31, h32⟩
    refine ⟨by omega, (two_mul_le_floor_iff hd₁_1 R).mpr hd₁_R,
      by omega, (two_mul_le_floor_iff hd₂_1 Q).mpr hd₂_Q, hd₃_1, hd₃_T,
      h32.symm.mul_left h31.symm, h32.symm.mul_left h23, ?_⟩
    rw [Nat.gcd_mul_left, h12, mul_one]

/-- The first short-interval exponential sum $H^{(1)}(q, a)$ restricted to $\mathcal{G}_1$. -/
noncomputable def shortIntervalMainHOne (R Q T : ℝ) (q : ℕ) (a : ℤ) : ℂ :=
  ∑ d ∈ (crtTripleSetOne R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
    ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
      (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
      CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ))

/-- Definitional expansion of `shortIntervalMainHOne`. -/
theorem shortIntervalMainHOne_def (R Q T : ℝ) (q : ℕ) (a : ℤ) :
    shortIntervalMainHOne R Q T q a =
      ∑ d ∈ (crtTripleSetOne R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
          (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ)) :=
  rfl

/-- The second short-interval exponential sum $H^{(2)}(q, a)$ restricted to $\mathcal{G}_2$. -/
noncomputable def shortIntervalMainHTwo (R Q T : ℝ) (q : ℕ) (a : ℤ) : ℂ :=
  ∑ d ∈ (crtTripleSetTwo R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
    ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
      (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
      CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ))

/-- Definitional expansion of `shortIntervalMainHTwo`. -/
theorem shortIntervalMainHTwo_def (R Q T : ℝ) (q : ℕ) (a : ℤ) :
    shortIntervalMainHTwo R Q T q a =
      ∑ d ∈ (crtTripleSetTwo R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
          (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ)) :=
  rfl

/-- Decomposition $H^{(1)}(q, a) + H^{(2)}(q, a) = H(q, a)$ summing over $\mathcal{G}$. -/
theorem shortIntervalMainHOne_add_two (R Q T : ℝ) (q : ℕ) (a : ℤ) :
    shortIntervalMainHOne R Q T q a + shortIntervalMainHTwo R Q T q a =
      ∑ d ∈ (crtTripleSet R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
          (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ)) := by
  rcases crtTripleSet_eq_union R Q T with ⟨hdisj, hunion⟩
  rw [hunion, Finset.filter_union,
    Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    ← shortIntervalMainHOne_def, ← shortIntervalMainHTwo_def]

/-! ### Triple factorizations $q_1 q_2 q_3 = q$ -/

private lemma int_mul_modInvNat_modEq_one {s l : ℕ} (hcop : s.Coprime l) :
    (s : ℤ) * (Nat.modInvNat s l : ℤ) ≡ 1 [ZMOD (l : ℤ)] :=
  Int.natCast_modEq_iff.mpr (Nat.mul_modInvNat_modEq_one hcop)

/-- The finset of ordered divisor triples $(q_1, q_2, q_3)$ satisfying $q_1 q_2 q_3 = q$. -/
def natTripleMulSet (q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (q.divisors ×ˢ (q.divisors ×ˢ q.divisors)).filter (fun t ↦ t.1 * t.2.1 * t.2.2 = q)

/-- Definitional expansion of `natTripleMulSet`. -/
theorem natTripleMulSet_def (q : ℕ) :
    natTripleMulSet q =
      (q.divisors ×ˢ (q.divisors ×ˢ q.divisors)).filter (fun t ↦ t.1 * t.2.1 * t.2.2 = q) :=
  rfl

/-- Characterization of `natTripleMulSet q` for $q \ge 1$: membership is equivalent to
$t_1 t_2 t_3 = q$, and forces $t_1, t_2, t_3 \ge 1$. -/
theorem mem_natTripleMulSet_iff {q : ℕ} (hq : 1 ≤ q) {t : ℕ × ℕ × ℕ} :
    t ∈ natTripleMulSet q ↔ t.1 * t.2.1 * t.2.2 = q := by
  rw [natTripleMulSet_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hprod ↦ ⟨?_, hprod⟩⟩
  have hq0 : q ≠ 0 := by omega
  simp only [Finset.mem_product, Nat.mem_divisors]
  refine ⟨⟨⟨t.2.1 * t.2.2, by rw [← hprod, mul_assoc]⟩, hq0⟩,
    ⟨⟨t.1 * t.2.2, by rw [← hprod]; ring⟩, hq0⟩,
    ⟨⟨t.1 * t.2.1, by rw [← hprod]; ring⟩, hq0⟩⟩

/-- Positivity of factors for any triple in `natTripleMulSet q` when $q \ge 1$. -/
theorem pos_of_mem_natTripleMulSet {q : ℕ} (hq : 1 ≤ q) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ natTripleMulSet q) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 := by
  have hprod := (mem_natTripleMulSet_iff hq).mp ht
  have hpos : 0 < t.1 * t.2.1 * t.2.2 := by omega
  exact ⟨Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos),
    Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos),
    Nat.pos_of_mul_pos_left hpos⟩

/-! ### Coefficients $S^{(1)}, S^{(2)}$ and exponential-sum decompositions -/

/-- The first untangled coefficient
$S^{(1)}(q_1, q_2, q_3) = \sum_{(d_1, d_2, d_3) \in \mathcal{G}_1,\, q_i \mid d_i}
\frac{\lambda_R(d_1) \lambda_Q(d_2) \rho_T(d_3)}{d_1 d_2 d_3}$. -/
noncomputable def coeffSOne (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  ∑ d ∈ (crtTripleSetOne R Q T).filter (fun d ↦ q₁ ∣ d.1 ∧ q₂ ∣ d.2.1 ∧ q₃ ∣ d.2.2),
    sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
      ((d.1 : ℝ) * d.2.1 * d.2.2)

/-- Definitional expansion of `coeffSOne`. -/
theorem coeffSOne_def (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSOne R Q T q₁ q₂ q₃ =
      ∑ d ∈ (crtTripleSetOne R Q T).filter (fun d ↦ q₁ ∣ d.1 ∧ q₂ ∣ d.2.1 ∧ q₃ ∣ d.2.2),
        sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
          ((d.1 : ℝ) * d.2.1 * d.2.2) :=
  rfl

/-- The second untangled coefficient
$S^{(2)}(q_1, q_2, q_3) = \sum_{(d_1, d_2, d_3) \in \mathcal{G}_2',\, q_i \mid d_i}
\frac{\lambda_R(2 d_1) \lambda_Q(2 d_2) \rho_T(d_3)}{2 d_1 d_2 d_3}$. -/
noncomputable def coeffSTwo (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  ∑ d ∈ (crtTripleSetTwoPrime R Q T).filter (fun d ↦ q₁ ∣ d.1 ∧ q₂ ∣ d.2.1 ∧ q₃ ∣ d.2.2),
    sieveLambda R (2 * d.1) * sieveLambda Q (2 * d.2.1) * (tripleDivisorRho T d.2.2 : ℝ) /
      (2 * (d.1 : ℝ) * d.2.1 * d.2.2)

/-- Definitional expansion of `coeffSTwo`. -/
theorem coeffSTwo_def (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSTwo R Q T q₁ q₂ q₃ =
      ∑ d ∈ (crtTripleSetTwoPrime R Q T).filter (fun d ↦ q₁ ∣ d.1 ∧ q₂ ∣ d.2.1 ∧ q₃ ∣ d.2.2),
        sieveLambda R (2 * d.1) * sieveLambda Q (2 * d.2.1) * (tripleDivisorRho T d.2.2 : ℝ) /
          (2 * (d.1 : ℝ) * d.2.1 * d.2.2) :=
  rfl

private lemma gcd_eq_of_mul_dvd {q₁ q₂ d₁ d₂ : ℕ} (hcop : d₁.Coprime d₂)
    (hd₁ : q₁ ∣ d₁) (hd₂ : q₂ ∣ d₂) :
    Nat.gcd (q₁ * q₂) d₁ = q₁ := by
  have hcop' : d₁.Coprime q₂ := hcop.coprime_dvd_right hd₂
  calc
    Nat.gcd (q₁ * q₂) d₁ = Nat.gcd d₁ (q₁ * q₂) := Nat.gcd_comm _ _
    _ = Nat.gcd d₁ (q₂ * q₁) := by rw [mul_comm]
    _ = Nat.gcd d₁ q₁ := hcop'.symm.gcd_mul_left_cancel_right q₁
    _ = Nat.gcd q₁ d₁ := Nat.gcd_comm _ _
    _ = q₁ := Nat.gcd_eq_left hd₁

private lemma filter_dvd_mul_eq_biUnion {S : Finset (ℕ × ℕ × ℕ)}
    (hcop : ∀ d ∈ S, d.1.Coprime d.2.1 ∧ d.2.1.Coprime d.2.2 ∧ d.1.Coprime d.2.2)
    {m : ℕ} (hm : 1 ≤ m) :
    S.filter (fun d ↦ m ∣ d.1 * d.2.1 * d.2.2) =
      (natTripleMulSet m).biUnion
        (fun t ↦ S.filter (fun d ↦ t.1 ∣ d.1 ∧ t.2.1 ∣ d.2.1 ∧ t.2.2 ∣ d.2.2)) ∧
    (natTripleMulSet m : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint
      (fun t ↦ S.filter (fun d ↦ t.1 ∣ d.1 ∧ t.2.1 ∣ d.2.1 ∧ t.2.2 ∣ d.2.2)) := by
  have huniq : ∀ {t : ℕ × ℕ × ℕ} {d : ℕ × ℕ × ℕ},
      t ∈ natTripleMulSet m → d ∈ S → t.1 ∣ d.1 → t.2.1 ∣ d.2.1 → t.2.2 ∣ d.2.2 →
      t = (Nat.gcd m d.1, Nat.gcd m d.2.1, Nat.gcd m d.2.2) := by
    intro ⟨q₁, q₂, q₃⟩ ⟨d₁, d₂, d₃⟩ ht hd h1 h2 h3
    have hprod := (mem_natTripleMulSet_iff hm).mp ht
    rcases hcop (d₁, d₂, d₃) hd with ⟨hc12, hc23, hc13⟩
    dsimp only at hprod h1 h2 h3 hc12 hc23 hc13 ⊢
    have hg1 : Nat.gcd m d₁ = q₁ := by
      rw [← hprod, mul_assoc]
      exact gcd_eq_of_mul_dvd (hc12.mul_right hc13) h1 (mul_dvd_mul h2 h3)
    have hg2 : Nat.gcd m d₂ = q₂ := by
      rw [← hprod, show q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) by ring]
      exact gcd_eq_of_mul_dvd (hc12.symm.mul_right hc23) h2 (mul_dvd_mul h1 h3)
    have hg3 : Nat.gcd m d₃ = q₃ := by
      rw [← hprod, show q₁ * q₂ * q₃ = q₃ * (q₁ * q₂) by ring]
      exact gcd_eq_of_mul_dvd (hc13.symm.mul_right hc23.symm) h3 (mul_dvd_mul h1 h2)
    rw [hg1, hg2, hg3]
  refine ⟨?_, ?_⟩
  · ext ⟨d₁, d₂, d₃⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hd, hdvd⟩
      rcases hcop (d₁, d₂, d₃) hd with ⟨hc12, hc23, hc13⟩
      dsimp only at hdvd hc12 hc23 hc13
      refine ⟨(Nat.gcd m d₁, Nat.gcd m d₂, Nat.gcd m d₃), ?_, hd,
        Nat.gcd_dvd_right m d₁, Nat.gcd_dvd_right m d₂, Nat.gcd_dvd_right m d₃⟩
      rw [mem_natTripleMulSet_iff hm]
      dsimp only
      rw [← Nat.Coprime.gcd_mul m hc12, ← Nat.Coprime.gcd_mul m (hc13.mul_left hc23),
        Nat.gcd_eq_left hdvd]
    · rintro ⟨⟨q₁, q₂, q₃⟩, ht, hd, h1, h2, h3⟩
      have hprod := (mem_natTripleMulSet_iff hm).mp ht
      dsimp only at hprod h1 h2 h3 ⊢
      exact ⟨hd, hprod ▸ mul_dvd_mul (mul_dvd_mul h1 h2) h3⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_filter] at hd₁ hd₂
    have heq₁ := huniq ht₁ hd₁.1 hd₁.2.1 hd₁.2.2.1 hd₁.2.2.2
    have heq₂ := huniq ht₂ hd₂.1 hd₂.2.1 hd₂.2.2.1 hd₂.2.2.2
    exact hne (heq₁.trans heq₂.symm)

private lemma lcm_crtTripleSetTwoPrime {d₁ d₂ d₃ : ℕ}
    (hc12 : d₁.Coprime d₂) (hc23 : d₂.Coprime d₃) (hc31 : d₃.Coprime d₁)
    (hc32 : d₃.Coprime 2) :
    Nat.lcm (2 * d₁) (Nat.lcm (2 * d₂) d₃) = 2 * d₁ * d₂ * d₃ := by
  rw [Nat.Coprime.lcm_eq_mul (hc32.symm.mul_left hc23)]
  have hgcd : Nat.gcd (2 * d₁) (2 * d₂ * d₃) = 2 := by
    rw [mul_assoc, Nat.gcd_mul_left, hc12.mul_right hc31.symm, mul_one]
  rw [Nat.lcm, hgcd, show (2 * d₁) * (2 * d₂ * d₃) = 2 * (2 * d₁ * d₂ * d₃) by ring,
    Nat.mul_div_cancel_left _ (by decide)]

private lemma stdExp_eq_of_int_modEq {q : ℕ} (hq : 1 ≤ q) (a x y : ℤ)
    (hmod : x ≡ y [ZMOD (q : ℤ)]) :
    CircleMethod.stdExp ((a : ℝ) * (x : ℝ) / (q : ℝ)) =
      CircleMethod.stdExp ((a : ℝ) * (y : ℝ) / (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd : (q : ℤ) ∣ a * x - a * y := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmod.symm) a
  obtain ⟨k, hk⟩ := hdvd
  have hreal : (a : ℝ) * (x : ℝ) / (q : ℝ) = (a : ℝ) * (y : ℝ) / (q : ℝ) + (k : ℤ) := by
    have hk_r : (a : ℝ) * (x : ℝ) - (a : ℝ) * (y : ℝ) = (q : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    field_simp [hq_ne]
    linarith
  rw [hreal, CircleMethod.stdExp_add_intCast]

private lemma stdExp_crt_phase_unit {q q₁ q₂ q₃ : ℕ} (hq : 1 ≤ q)
    (hprod : q₁ * q₂ * q₃ = q)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    {n₀ : ℕ} (hn1 : (n₀ : ℤ) ≡ 1 [ZMOD (q₁ : ℤ)]) (hn2 : (n₀ : ℤ) ≡ -1 [ZMOD (q₂ : ℤ)])
    (hn3 : (n₀ : ℤ) ≡ 0 [ZMOD (q₃ : ℤ)]) (a : ℤ) :
    CircleMethod.stdExp ((a : ℝ) * (n₀ : ℝ) / (q : ℝ)) =
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (q₂ * q₃) q₁ : ℝ) / (q₁ : ℝ)) *
        CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (q₁ * q₃) q₂ : ℝ) / (q₂ : ℝ)) := by
  have ht_mem : (q₁, q₂, q₃) ∈ natTripleMulSet q := (mem_natTripleMulSet_iff hq).mpr hprod
  rcases pos_of_mem_natTripleMulSet hq ht_mem with ⟨hq₁, hq₂, hq₃⟩
  dsimp only at hq₁ hq₂ hq₃
  set u₁ : ℤ := (q₂ : ℤ) * q₃ * (Nat.modInvNat (q₂ * q₃) q₁ : ℤ)
  set u₂ : ℤ := (q₁ : ℤ) * q₃ * (Nat.modInvNat (q₁ * q₃) q₂ : ℤ)
  have hm1 : (n₀ : ℤ) ≡ u₁ - u₂ [ZMOD (q₁ : ℤ)] := by
    have hu1 : u₁ ≡ 1 [ZMOD (q₁ : ℤ)] := by
      simpa [u₁, mul_assoc] using
        int_mul_modInvNat_modEq_one (hc12.symm.mul_left hc13.symm)
    have hu2 : u₂ ≡ 0 [ZMOD (q₁ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr ⟨q₃ * Nat.modInvNat (q₁ * q₃) q₂, by dsimp [u₂]; ring⟩
    simpa using hn1.trans (hu1.sub hu2).symm
  have hm2 : (n₀ : ℤ) ≡ u₁ - u₂ [ZMOD (q₂ : ℤ)] := by
    have hu1 : u₁ ≡ 0 [ZMOD (q₂ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr ⟨q₃ * Nat.modInvNat (q₂ * q₃) q₁, by dsimp [u₁]; ring⟩
    have hu2 : u₂ ≡ 1 [ZMOD (q₂ : ℤ)] := by
      simpa [u₂, mul_assoc] using
        int_mul_modInvNat_modEq_one (hc12.mul_left hc23.symm)
    simpa using hn2.trans (hu1.sub hu2).symm
  have hm3 : (n₀ : ℤ) ≡ u₁ - u₂ [ZMOD (q₃ : ℤ)] := by
    have hu : u₁ - u₂ ≡ 0 [ZMOD (q₃ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr
        ⟨q₂ * Nat.modInvNat (q₂ * q₃) q₁ - q₁ * Nat.modInvNat (q₁ * q₃) q₂, by
          dsimp [u₁, u₂]; ring⟩
    exact hn3.trans hu.symm
  have hm12 : (n₀ : ℤ) ≡ u₁ - u₂ [ZMOD ((q₁ : ℤ) * q₂)] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hc12)).mp ⟨hm1, hm2⟩
  have hmq : (n₀ : ℤ) ≡ u₁ - u₂ [ZMOD (q : ℤ)] := by
    rw [← hprod, Nat.cast_mul, Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hc13.mul_left hc23)).mp
      ⟨hm12, hm3⟩
  have hcast : (n₀ : ℝ) = ((n₀ : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, stdExp_eq_of_int_modEq hq a (n₀ : ℤ) (u₁ - u₂) hmq]
  have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₃_ne : (q₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (a : ℝ) * ((u₁ - u₂ : ℤ) : ℝ) / (q : ℝ) =
      (a : ℝ) * (Nat.modInvNat (q₂ * q₃) q₁ : ℝ) / (q₁ : ℝ) +
        (-(a : ℝ) * (Nat.modInvNat (q₁ * q₃) q₂ : ℝ) / (q₂ : ℝ)) := by
    rw [← hprod]
    dsimp [u₁, u₂]
    push_cast
    field_simp [hq₁_ne, hq₂_ne, hq₃_ne]
    ring
  rw [hsplit, CircleMethod.stdExp_add]

private lemma stdExp_crt_phase_two_mul_odd {m q₁ q₂ q₃ : ℕ} (hm : Odd m)
    (hprod : q₁ * q₂ * q₃ = m)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    {n₀ : ℕ} (hn2_mod : (n₀ : ℤ) ≡ 1 [ZMOD (2 : ℤ)])
    (hn1 : (n₀ : ℤ) ≡ 1 [ZMOD (q₁ : ℤ)]) (hn2 : (n₀ : ℤ) ≡ -1 [ZMOD (q₂ : ℤ)])
    (hn3 : (n₀ : ℤ) ≡ 0 [ZMOD (q₃ : ℤ)]) (a : ℤ) :
    CircleMethod.stdExp ((a : ℝ) * (n₀ : ℝ) / ((2 * m : ℕ) : ℝ)) =
      CircleMethod.stdExp ((a : ℝ) / 2) *
        (CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (2 * q₂ * q₃) q₁ : ℝ) / (q₁ : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (2 * q₁ * q₃) q₂ : ℝ) / (q₂ : ℝ))) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have ht_mem : (q₁, q₂, q₃) ∈ natTripleMulSet m := (mem_natTripleMulSet_iff hm1).mpr hprod
  rcases pos_of_mem_natTripleMulSet hm1 ht_mem with ⟨hq₁, hq₂, hq₃⟩
  dsimp only at hq₁ hq₂ hq₃
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have hcop2_q1 : Nat.Coprime 2 q₁ :=
    hcop2m.coprime_dvd_right (hprod ▸ dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) q₃)
  have hcop2_q2 : Nat.Coprime 2 q₂ :=
    hcop2m.coprime_dvd_right (hprod ▸ dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) q₃)
  set v₁ : ℤ := (2 * q₂ * q₃ : ℕ) * (Nat.modInvNat (2 * q₂ * q₃) q₁ : ℤ)
  set v₂ : ℤ := (2 * q₁ * q₃ : ℕ) * (Nat.modInvNat (2 * q₁ * q₃) q₂ : ℤ)
  set w : ℤ := v₁ - v₂ + (m : ℤ)
  have hw2 : (n₀ : ℤ) ≡ w [ZMOD (2 : ℤ)] := by
    rcases hm with ⟨k, hk⟩
    have hw_mod : w ≡ 1 [ZMOD (2 : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(q₂ * q₃ * Nat.modInvNat (2 * q₂ * q₃) q₁ -
        q₁ * q₃ * Nat.modInvNat (2 * q₁ * q₃) q₂ + k), ?_⟩
      dsimp [w, v₁, v₂]
      rw [hk]
      push_cast
      ring
    exact hn2_mod.trans hw_mod.symm
  have hw_q1 : (n₀ : ℤ) ≡ w [ZMOD (q₁ : ℤ)] := by
    have hv1 : v₁ ≡ 1 [ZMOD (q₁ : ℤ)] := by
      have hc : (2 * q₂ * q₃).Coprime q₁ :=
        (hcop2_q1.mul_left hc12.symm).mul_left hc13.symm
      exact int_mul_modInvNat_modEq_one hc
    have hv2 : -v₂ + (m : ℤ) ≡ 0 [ZMOD (q₁ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr
        ⟨-(2 * q₃ * Nat.modInvNat (2 * q₁ * q₃) q₂) + q₂ * q₃, by
          dsimp [v₂]; rw [← hprod]; push_cast; ring⟩
    have hw_1 : w ≡ 1 [ZMOD (q₁ : ℤ)] := by
      rw [show w = v₁ + (-v₂ + (m : ℤ)) by dsimp [w]; ring]
      simpa using hv1.add hv2
    exact hn1.trans hw_1.symm
  have hw_q2 : (n₀ : ℤ) ≡ w [ZMOD (q₂ : ℤ)] := by
    have hv2 : v₂ ≡ 1 [ZMOD (q₂ : ℤ)] := by
      have hc : (2 * q₁ * q₃).Coprime q₂ :=
        (hcop2_q2.mul_left hc12).mul_left hc23.symm
      exact int_mul_modInvNat_modEq_one hc
    have hv1 : v₁ + (m : ℤ) ≡ 0 [ZMOD (q₂ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr
        ⟨2 * q₃ * Nat.modInvNat (2 * q₂ * q₃) q₁ + q₁ * q₃, by
          dsimp [v₁]; rw [← hprod]; push_cast; ring⟩
    have hw_2 : w ≡ -1 [ZMOD (q₂ : ℤ)] := by
      rw [show w = (v₁ + (m : ℤ)) - v₂ by dsimp [w]; ring]
      simpa using hv1.sub hv2
    exact hn2.trans hw_2.symm
  have hw_q3 : (n₀ : ℤ) ≡ w [ZMOD (q₃ : ℤ)] := by
    have hw_3 : w ≡ 0 [ZMOD (q₃ : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr
        ⟨2 * q₂ * Nat.modInvNat (2 * q₂ * q₃) q₁ -
            2 * q₁ * Nat.modInvNat (2 * q₁ * q₃) q₂ + q₁ * q₂, by
          dsimp [w, v₁, v₂]; rw [← hprod]; push_cast; ring⟩
    exact hn3.trans hw_3.symm
  have hwm : (n₀ : ℤ) ≡ w [ZMOD (m : ℤ)] := by
    rw [← hprod, Nat.cast_mul, Nat.cast_mul]
    have h12 : (n₀ : ℤ) ≡ w [ZMOD ((q₁ : ℤ) * q₂)] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hc12)).mp ⟨hw_q1, hw_q2⟩
    exact (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hc13.mul_left hc23)).mp
      ⟨h12, hw_q3⟩
  have hw2m : (n₀ : ℤ) ≡ w [ZMOD ((2 * m : ℕ) : ℤ)] := by
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hcop2m)).mp ⟨hw2, hwm⟩
  have hcast : (n₀ : ℝ) = ((n₀ : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, stdExp_eq_of_int_modEq (by omega : 1 ≤ 2 * m) a (n₀ : ℤ) w hw2m]
  have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₃_ne : (q₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (a : ℝ) * (w : ℝ) / ((2 * m : ℕ) : ℝ) =
      (a : ℝ) / 2 +
        ((a : ℝ) * (Nat.modInvNat (2 * q₂ * q₃) q₁ : ℝ) / (q₁ : ℝ) +
          (-(a : ℝ) * (Nat.modInvNat (2 * q₁ * q₃) q₂ : ℝ) / (q₂ : ℝ))) := by
    dsimp [w, v₁, v₂]
    rw [← hprod]
    push_cast
    field_simp [hq₁_ne, hq₂_ne, hq₃_ne]
    ring
  rw [hsplit, CircleMethod.stdExp_add, CircleMethod.stdExp_add]

/-- Exponential-sum representation of $H^{(1)}(q, a)$ in terms of $S^{(1)}(q_1, q_2, q_3)$ for
$q \ge 1$ and $a \in \mathbb{Z}$. -/
theorem shortIntervalMainHOne_eq_sum (R Q T : ℝ) {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    shortIntervalMainHOne R Q T q a =
      ∑ t ∈ natTripleMulSet q,
        CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
          (coeffSOne R Q T t.1 t.2.1 t.2.2 : ℂ) := by
  have hcop_G1 : ∀ d ∈ crtTripleSetOne R Q T,
      d.1.Coprime d.2.1 ∧ d.2.1.Coprime d.2.2 ∧ d.1.Coprime d.2.2 := by
    rintro ⟨d₁, d₂, d₃⟩ hd
    rcases mem_crtTripleSetOne_iff.mp hd with ⟨_, _, _, _, _, _, h13, h23, h12⟩
    exact ⟨h12, h23, h13⟩
  have hflt : (crtTripleSetOne R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)) =
      (crtTripleSetOne R Q T).filter (fun d ↦ q ∣ d.1 * d.2.1 * d.2.2) := by
    refine Finset.filter_congr fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
    rcases hcop_G1 (d₁, d₂, d₃) hd with ⟨h12, h23, h13⟩
    dsimp only at h12 h23 h13 ⊢
    rw [Nat.Coprime.lcm_eq_mul h23, Nat.Coprime.lcm_eq_mul (h12.mul_right h13), mul_assoc]
  rcases filter_dvd_mul_eq_biUnion hcop_G1 hq with ⟨hbiU, hdisj⟩
  rw [shortIntervalMainHOne_def, hflt, hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨q₁, q₂, q₃⟩ ht ↦ ?_
  have hprod := (mem_natTripleMulSet_iff hq).mp ht
  dsimp only at hprod ⊢
  rw [coeffSOne_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rcases hd with ⟨hd_G1, hd1, hd2, hd3⟩
  rcases mem_crtTripleSetOne_iff.mp hd_G1 with ⟨hd₁_1, _, hd₂_1, _, hd₃_1, _, h13, h23, h12⟩
  dsimp only at hd1 hd2 hd3 ⊢
  have hlcm : Nat.lcm d₁ (Nat.lcm d₂ d₃) = d₁ * d₂ * d₃ := by
    rw [Nat.Coprime.lcm_eq_mul h23, Nat.Coprime.lcm_eq_mul (h12.mul_right h13), mul_assoc]
  have hc_q12 : q₁.Coprime q₂ := h12.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
  have hc_q23 : q₂.Coprime q₃ := h23.coprime_dvd_left hd2 |>.coprime_dvd_right hd3
  have hc_q13 : q₁.Coprime q₃ := h13.coprime_dvd_left hd1 |>.coprime_dvd_right hd3
  have hspec := (crtLcmSol_spec hd₁_1 hd₂_1 hd₃_1 h13 h23 (h12 ▸ one_dvd 2)).2
    (crtLcmSol d₁ d₂ d₃ : ℤ)
  rcases hspec.mpr (Int.ModEq.refl _) with ⟨hn_d1, hn_d2, hn_d3⟩
  have hphase := stdExp_crt_phase_unit hq hprod hc_q12 hc_q23 hc_q13
    (hn_d1.of_dvd (by exact_mod_cast hd1))
    (hn_d2.of_dvd (by exact_mod_cast hd2))
    (hn_d3.of_dvd (by exact_mod_cast hd3)) a
  rw [hlcm, Nat.cast_mul, Nat.cast_mul, hphase]
  ring

/-- Exponential-sum representation of $H^{(2)}(q, a)$ in terms of $S^{(2)}(q_1, q_2, q_3)$ when
$q$ is odd. -/
theorem shortIntervalMainHTwo_eq_sum_of_odd (R Q T : ℝ) {q : ℕ} (hq : Odd q) (a : ℤ) :
    shortIntervalMainHTwo R Q T q a =
      ∑ t ∈ natTripleMulSet q,
        CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
          (coeffSTwo R Q T t.1 t.2.1 t.2.2 : ℂ) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨k, rfl⟩; omega
  have hcop2 : q.Coprime 2 := Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat |>.symm
  have hcop_G2' : ∀ d ∈ crtTripleSetTwoPrime R Q T,
      d.1.Coprime d.2.1 ∧ d.2.1.Coprime d.2.2 ∧ d.1.Coprime d.2.2 := by
    rintro ⟨d₁, d₂, d₃⟩ hd
    rcases mem_crtTripleSetTwoPrime_iff.mp hd with ⟨_, _, _, _, _, _, h12, h23, h31, _⟩
    exact ⟨h12, h23, h31.symm⟩
  rw [shortIntervalMainHTwo_def, crtTripleSetTwo_eq_image_crtTripleSetTwoPrime,
    Finset.filter_image,
    Finset.sum_image (fun _ _ _ _ h ↦ doubleFirstTwo_injective h)]
  have hflt : (crtTripleSetTwoPrime R Q T).filter
        (fun d ↦ q ∣ Nat.lcm (2 * d.1) (Nat.lcm (2 * d.2.1) d.2.2)) =
      (crtTripleSetTwoPrime R Q T).filter (fun d ↦ q ∣ d.1 * d.2.1 * d.2.2) := by
    refine Finset.filter_congr fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
    rcases mem_crtTripleSetTwoPrime_iff.mp hd with ⟨_, _, _, _, _, _, h12, h23, h31, h32⟩
    dsimp only
    rw [lcm_crtTripleSetTwoPrime h12 h23 h31 h32,
      show 2 * d₁ * d₂ * d₃ = 2 * (d₁ * d₂ * d₃) by ring]
    exact ⟨fun h ↦ hcop2.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 2⟩
  rcases filter_dvd_mul_eq_biUnion hcop_G2' hq1 with ⟨hbiU, hdisj⟩
  rw [hflt, hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨q₁, q₂, q₃⟩ ht ↦ ?_
  have hprod := (mem_natTripleMulSet_iff hq1).mp ht
  dsimp only at hprod ⊢
  rw [coeffSTwo_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rcases hd with ⟨hd_G2', hd1, hd2, hd3⟩
  rcases mem_crtTripleSetTwoPrime_iff.mp hd_G2' with
    ⟨hd₁_1, _, hd₂_1, _, hd₃_1, _, h12, h23, h31, h32⟩
  dsimp only at hd1 hd2 hd3 ⊢
  have hlcm := lcm_crtTripleSetTwoPrime h12 h23 h31 h32
  have hc_q12 : q₁.Coprime q₂ := h12.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
  have hc_q23 : q₂.Coprime q₃ := h23.coprime_dvd_left hd2 |>.coprime_dvd_right hd3
  have hc_q13 : q₁.Coprime q₃ := h31.symm.coprime_dvd_left hd1 |>.coprime_dvd_right hd3
  have hgcd2 : Nat.gcd (2 * d₁) (2 * d₂) ∣ 2 := by
    rw [Nat.gcd_mul_left, h12, mul_one]
  have hspec := (crtLcmSol_spec (by omega) (by omega) hd₃_1
    (h32.symm.mul_left h31.symm) (h32.symm.mul_left h23) hgcd2).2
    (crtLcmSol (2 * d₁) (2 * d₂) d₃ : ℤ)
  rcases hspec.mpr (Int.ModEq.refl _) with ⟨hn_d1, hn_d2, hn_d3⟩
  have hphase := stdExp_crt_phase_unit hq1 hprod hc_q12 hc_q23 hc_q13
    (hn_d1.of_dvd (by exact_mod_cast hd1.trans (dvd_mul_left d₁ 2)))
    (hn_d2.of_dvd (by exact_mod_cast hd2.trans (dvd_mul_left d₂ 2)))
    (hn_d3.of_dvd (by exact_mod_cast hd3)) a
  rw [hlcm, show ((2 * d₁ * d₂ * d₃ : ℕ) : ℝ) = 2 * (d₁ : ℝ) * d₂ * d₃ by push_cast; ring, hphase]
  ring

/-- Exponential-sum representation of $H^{(2)}(2m, a)$ in terms of $S^{(2)}(q_1, q_2, q_3)$ when
$m$ is odd. -/
theorem shortIntervalMainHTwo_eq_sum_of_two_mul_odd (R Q T : ℝ) {m : ℕ} (hm : Odd m) (a : ℤ) :
    shortIntervalMainHTwo R Q T (2 * m) a =
      CircleMethod.stdExp ((a : ℝ) / 2) *
        ∑ t ∈ natTripleMulSet m,
          CircleMethod.stdExp
              ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
            CircleMethod.stdExp
              (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
            (coeffSTwo R Q T t.1 t.2.1 t.2.2 : ℂ) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hcop_G2' : ∀ d ∈ crtTripleSetTwoPrime R Q T,
      d.1.Coprime d.2.1 ∧ d.2.1.Coprime d.2.2 ∧ d.1.Coprime d.2.2 := by
    rintro ⟨d₁, d₂, d₃⟩ hd
    rcases mem_crtTripleSetTwoPrime_iff.mp hd with ⟨_, _, _, _, _, _, h12, h23, h31, _⟩
    exact ⟨h12, h23, h31.symm⟩
  rw [shortIntervalMainHTwo_def, crtTripleSetTwo_eq_image_crtTripleSetTwoPrime,
    Finset.filter_image,
    Finset.sum_image (fun _ _ _ _ h ↦ doubleFirstTwo_injective h)]
  have hflt : (crtTripleSetTwoPrime R Q T).filter
        (fun d ↦ 2 * m ∣ Nat.lcm (2 * d.1) (Nat.lcm (2 * d.2.1) d.2.2)) =
      (crtTripleSetTwoPrime R Q T).filter (fun d ↦ m ∣ d.1 * d.2.1 * d.2.2) := by
    refine Finset.filter_congr fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
    rcases mem_crtTripleSetTwoPrime_iff.mp hd with ⟨_, _, _, _, _, _, h12, h23, h31, h32⟩
    dsimp only
    rw [lcm_crtTripleSetTwoPrime h12 h23 h31 h32,
      show 2 * d₁ * d₂ * d₃ = 2 * (d₁ * d₂ * d₃) by ring]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)
  rcases filter_dvd_mul_eq_biUnion hcop_G2' hm1 with ⟨hbiU, hdisj⟩
  rw [hflt, hbiU, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨q₁, q₂, q₃⟩ ht ↦ ?_
  have hprod := (mem_natTripleMulSet_iff hm1).mp ht
  dsimp only at hprod ⊢
  rw [coeffSTwo_def, Complex.ofReal_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rcases hd with ⟨hd_G2', hd1, hd2, hd3⟩
  rcases mem_crtTripleSetTwoPrime_iff.mp hd_G2' with
    ⟨hd₁_1, _, hd₂_1, _, hd₃_1, _, h12, h23, h31, h32⟩
  dsimp only at hd1 hd2 hd3 ⊢
  have hlcm := lcm_crtTripleSetTwoPrime h12 h23 h31 h32
  have hc_q12 : q₁.Coprime q₂ := h12.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
  have hc_q23 : q₂.Coprime q₃ := h23.coprime_dvd_left hd2 |>.coprime_dvd_right hd3
  have hc_q13 : q₁.Coprime q₃ := h31.symm.coprime_dvd_left hd1 |>.coprime_dvd_right hd3
  have hgcd2 : Nat.gcd (2 * d₁) (2 * d₂) ∣ 2 := by
    rw [Nat.gcd_mul_left, h12, mul_one]
  have hspec := (crtLcmSol_spec (by omega) (by omega) hd₃_1
    (h32.symm.mul_left h31.symm) (h32.symm.mul_left h23) hgcd2).2
    (crtLcmSol (2 * d₁) (2 * d₂) d₃ : ℤ)
  rcases hspec.mpr (Int.ModEq.refl _) with ⟨hn_d1, hn_d2, hn_d3⟩
  have hphase := stdExp_crt_phase_two_mul_odd hm hprod hc_q12 hc_q23 hc_q13
    (hn_d1.of_dvd (by exact_mod_cast dvd_mul_right 2 d₁))
    (hn_d1.of_dvd (by exact_mod_cast hd1.trans (dvd_mul_left d₁ 2)))
    (hn_d2.of_dvd (by exact_mod_cast hd2.trans (dvd_mul_left d₂ 2)))
    (hn_d3.of_dvd (by exact_mod_cast hd3)) a
  rw [hlcm, show ((2 * d₁ * d₂ * d₃ : ℕ) : ℝ) = 2 * (d₁ : ℝ) * d₂ * d₃ by push_cast; ring, hphase]
  ring

/-- Vanishing $H^{(2)}(q, a) = 0$ whenever $4 \mid q$. -/
theorem shortIntervalMainHTwo_eq_zero_of_four_dvd (R Q T : ℝ) {q : ℕ} (hq : 4 ∣ q) (a : ℤ) :
    shortIntervalMainHTwo R Q T q a = 0 := by
  rw [shortIntervalMainHTwo_def, crtTripleSetTwo_eq_image_crtTripleSetTwoPrime,
    Finset.filter_image,
    Finset.sum_image (fun _ _ _ _ h ↦ doubleFirstTwo_injective h)]
  refine Finset.sum_eq_zero fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rcases hd with ⟨hd_G2', hdvd⟩
  rcases mem_crtTripleSetTwoPrime_iff.mp hd_G2' with ⟨_, _, _, _, _, _, h12, h23, h31, h32⟩
  dsimp only at hdvd ⊢
  rw [lcm_crtTripleSetTwoPrime h12 h23 h31 h32] at hdvd
  have h4dvd : 2 * 2 ∣ 2 * (d₁ * d₂ * d₃) := by
    simpa [mul_assoc] using dvd_trans hq hdvd
  have h2dvd : 2 ∣ d₁ * d₂ * d₃ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h4dvd
  have h2not3 : ¬(2 ∣ d₃) := Nat.prime_two.coprime_iff_not_dvd.mp h32.symm
  have h2d12 : 2 ∣ d₁ * d₂ :=
    (Nat.prime_two.dvd_mul.mp h2dvd).resolve_right h2not3
  rcases Nat.prime_two.dvd_mul.mp h2d12 with h2d1 | h2d2
  · have hnsq : ¬Squarefree (2 * d₁) := by
      intro hsq
      obtain ⟨k, rfl⟩ := h2d1
      have hu := Nat.isUnit_iff.mp (hsq 2 ⟨k, by ring⟩)
      omega
    have hl0 : sieveLambda R (2 * d₁) = 0 := by
      by_contra hne
      exact hnsq (sieveLambda_support hne).2.2
    simp [hl0]
  · have hnsq : ¬Squarefree (2 * d₂) := by
      intro hsq
      obtain ⟨k, rfl⟩ := h2d2
      have hu := Nat.isUnit_iff.mp (hsq 2 ⟨k, by ring⟩)
      omega
    have hl0 : sieveLambda Q (2 * d₂) = 0 := by
      by_contra hne
      exact hnsq (sieveLambda_support hne).2.2
    simp [hl0]

/-! ### Squarefull/squarefree decomposition and reduced sums -/

/-- Doubling an odd integer $m$ leaves `PaperLib.Nat.powerfulPart` unchanged:
$\mathrm{powerfulPart}(2m) = \mathrm{powerfulPart}(m)$. -/
theorem powerfulPart_two_mul_of_odd {m : ℕ} (hm : Odd m) :
    PaperLib.Nat.powerfulPart (2 * m) = PaperLib.Nat.powerfulPart m := by
  have hm_pos : 0 < m := hm.pos
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have h2sf : Squarefree (2 * PaperLib.Nat.squarefreePart m) :=
    (Nat.squarefree_mul (hcop2m.coprime_dvd_right (PaperLib.Nat.squarefreePart_dvd m))).mpr
      ⟨Nat.prime_two.squarefree, PaperLib.Nat.squarefree_squarefreePart m⟩
  have h2cop : (2 * PaperLib.Nat.squarefreePart m).Coprime (PaperLib.Nat.powerfulPart m) :=
    (hcop2m.coprime_dvd_right (PaperLib.Nat.powerfulPart_dvd m)).mul_left
      (PaperLib.Nat.coprime_squarefreePart_powerfulPart m)
  have hmul : (2 * PaperLib.Nat.squarefreePart m) * PaperLib.Nat.powerfulPart m = 2 * m := by
    rw [mul_assoc, PaperLib.Nat.squarefreePart_mul_powerfulPart m]
  exact (PaperLib.Nat.eq_squarefreePart_and_powerfulPart_of_mul_eq h2sf
    (PaperLib.Nat.isRFull_two_powerfulPart m) h2cop hmul).2.symm

/-- The support-reduced triple factorization set
$\{(q_1, q_2, q_3) : q_1 q_2 q_3 = q,\; q_{\mathrm{full}} \mid q_3,\;
q_1, q_2, q_3 \text{ pairwise coprime}\}$. -/
def natReducedTripleSet (q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (natTripleMulSet q).filter
    (fun t ↦ PaperLib.Nat.powerfulPart q ∣ t.2.2 ∧
      t.1.Coprime t.2.1 ∧ t.2.1.Coprime t.2.2 ∧ t.1.Coprime t.2.2)

/-- Definitional expansion of `natReducedTripleSet`. -/
theorem natReducedTripleSet_def (q : ℕ) :
    natReducedTripleSet q =
      (natTripleMulSet q).filter
        (fun t ↦ PaperLib.Nat.powerfulPart q ∣ t.2.2 ∧ t.1.Coprime t.2.1 ∧ t.2.1.Coprime t.2.2 ∧
          t.1.Coprime t.2.2) :=
  rfl

/-- Positivity and squarefreeness of $q_1, q_2$ for every reduced triple
$(q_1, q_2, q_3) \in \mathrm{natReducedTripleSet}(q)$ when $q \ge 1$. -/
theorem mem_natReducedTripleSet_props {q : ℕ} (hq : 1 ≤ q) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ natReducedTripleSet q) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ Squarefree t.1 ∧ Squarefree t.2.1 := by
  rw [natReducedTripleSet_def, Finset.mem_filter] at ht
  rcases ht with ⟨ht_mul, hfull, _, hc23, hc13⟩
  rcases pos_of_mem_natTripleMulSet hq ht_mul with ⟨h1, h2, h3⟩
  have hprod := (mem_natTripleMulSet_iff hq).mp ht_mul
  have hc12_full : (t.1 * t.2.1).Coprime (PaperLib.Nat.powerfulPart q) :=
    (hc13.mul_left hc23).coprime_dvd_right hfull
  have hdvd_q : t.1 * t.2.1 ∣ PaperLib.Nat.squarefreePart q * PaperLib.Nat.powerfulPart q := by
    rw [PaperLib.Nat.squarefreePart_mul_powerfulPart q, ← hprod]
    exact dvd_mul_right (t.1 * t.2.1) t.2.2
  have hdvd_free : t.1 * t.2.1 ∣ PaperLib.Nat.squarefreePart q :=
    hc12_full.dvd_of_dvd_mul_right hdvd_q
  have hsq12 : Squarefree (t.1 * t.2.1) :=
    (PaperLib.Nat.squarefree_squarefreePart q).squarefree_of_dvd hdvd_free
  exact ⟨h1, h2, h3, hsq12.squarefree_of_dvd (dvd_mul_right t.1 t.2.1),
    hsq12.squarefree_of_dvd (dvd_mul_left t.2.1 t.1)⟩

private lemma not_squarefree_left_or_right_of_not_powerfulPart_dvd {m q₁ q₂ q₃ : ℕ} (_ : 1 ≤ m)
    (hprod : q₁ * q₂ * q₃ = m)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    (hnot_full : ¬(PaperLib.Nat.powerfulPart m ∣ q₃)) :
    ¬Squarefree q₁ ∨ ¬Squarefree q₂ := by
  have hfull_m : PaperLib.Nat.powerfulPart m ∣ (q₁ * q₂) * q₃ := by
    rw [hprod]
    exact PaperLib.Nat.powerfulPart_dvd m
  have hnot_cop : ¬(PaperLib.Nat.powerfulPart m).Coprime (q₁ * q₂) := fun hc ↦
    hnot_full (hc.dvd_of_dvd_mul_left hfull_m)
  set g := Nat.gcd (PaperLib.Nat.powerfulPart m) (q₁ * q₂)
  have hg1 : g ≠ 1 := hnot_cop
  set p := g.minFac
  have hp_pr : p.Prime := Nat.minFac_prime hg1
  have hp_full : p ∣ PaperLib.Nat.powerfulPart m := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hp_12 : p ∣ q₁ * q₂ := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hp2_full : p ^ 2 ∣ PaperLib.Nat.powerfulPart m :=
    (PaperLib.Nat.isRFull_iff.mp (PaperLib.Nat.isRFull_two_powerfulPart m)) p hp_pr hp_full
  have hp2_m : p * p ∣ m := by
    simpa [sq] using hp2_full.trans (PaperLib.Nat.powerfulPart_dvd m)
  rcases hp_pr.dvd_mul.mp hp_12 with hp1 | hp2
  · left
    have hcop_p : (p * p).Coprime (q₂ * q₃) := by
      have hp_c : p.Coprime (q₂ * q₃) := (hc12.mul_right hc13).coprime_dvd_left hp1
      exact hp_c.mul_left hp_c
    have hp2_q1 : p * p ∣ q₁ :=
      hcop_p.dvd_of_dvd_mul_right (by simpa [mul_assoc, ← hprod] using hp2_m)
    intro hsq
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsq p hp2_q1))
  · right
    have hcop_p : (p * p).Coprime (q₁ * q₃) := by
      have hp_c : p.Coprime (q₁ * q₃) := (hc12.symm.mul_right hc23).coprime_dvd_left hp2
      exact hp_c.mul_left hp_c
    have hp2_q2 : p * p ∣ q₂ :=
      hcop_p.dvd_of_dvd_mul_right
        (by simpa [show q₂ * (q₁ * q₃) = q₁ * q₂ * q₃ by ring, ← hprod] using hp2_m)
    intro hsq
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsq p hp2_q2))

/-- Vanishing of $S^{(1)}(q_1, q_2, q_3)$ outside `natReducedTripleSet m` for $m \ge 1$. -/
theorem coeffSOne_eq_zero_of_notMem_reduced {m : ℕ} (hm : 1 ≤ m) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ natTripleMulSet m) (hnot : t ∉ natReducedTripleSet m) (R Q T : ℝ) :
    coeffSOne R Q T t.1 t.2.1 t.2.2 = 0 := by
  rcases t with ⟨q₁, q₂, q₃⟩
  rw [natReducedTripleSet_def, Finset.mem_filter] at hnot
  dsimp only at hnot ⊢
  rw [coeffSOne_def]
  refine Finset.sum_eq_zero fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rcases hd with ⟨hd_G1, hd1, hd2, hd3⟩
  rcases mem_crtTripleSetOne_iff.mp hd_G1 with ⟨_, _, _, _, _, _, h13, h23, h12⟩
  dsimp only at hd1 hd2 hd3 ⊢
  have hc12 : q₁.Coprime q₂ := h12.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
  have hc23 : q₂.Coprime q₃ := h23.coprime_dvd_left hd2 |>.coprime_dvd_right hd3
  have hc13 : q₁.Coprime q₃ := h13.coprime_dvd_left hd1 |>.coprime_dvd_right hd3
  have hnot_full : ¬(PaperLib.Nat.powerfulPart m ∣ q₃) := fun hf ↦ hnot ⟨ht, hf, hc12, hc23, hc13⟩
  have hprod := (mem_natTripleMulSet_iff hm).mp ht
  rcases not_squarefree_left_or_right_of_not_powerfulPart_dvd hm hprod hc12 hc23 hc13 hnot_full with
      hnsq1 | hnsq2
  · have hl0 : sieveLambda R d₁ = 0 := by
      by_contra hne
      exact hnsq1 ((sieveLambda_support hne).2.2.squarefree_of_dvd hd1)
    simp [hl0]
  · have hl0 : sieveLambda Q d₂ = 0 := by
      by_contra hne
      exact hnsq2 ((sieveLambda_support hne).2.2.squarefree_of_dvd hd2)
    simp [hl0]

/-- Vanishing of $S^{(2)}(q_1, q_2, q_3)$ outside `natReducedTripleSet m` for $m \ge 1$. -/
theorem coeffSTwo_eq_zero_of_notMem_reduced {m : ℕ} (hm : 1 ≤ m) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ natTripleMulSet m) (hnot : t ∉ natReducedTripleSet m) (R Q T : ℝ) :
    coeffSTwo R Q T t.1 t.2.1 t.2.2 = 0 := by
  rcases t with ⟨q₁, q₂, q₃⟩
  rw [natReducedTripleSet_def, Finset.mem_filter] at hnot
  dsimp only at hnot ⊢
  rw [coeffSTwo_def]
  refine Finset.sum_eq_zero fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rcases hd with ⟨hd_G2', hd1, hd2, hd3⟩
  rcases mem_crtTripleSetTwoPrime_iff.mp hd_G2' with ⟨_, _, _, _, _, _, h12, h23, h31, _⟩
  dsimp only at hd1 hd2 hd3 ⊢
  have hc12 : q₁.Coprime q₂ := h12.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
  have hc23 : q₂.Coprime q₃ := h23.coprime_dvd_left hd2 |>.coprime_dvd_right hd3
  have hc13 : q₁.Coprime q₃ := h31.symm.coprime_dvd_left hd1 |>.coprime_dvd_right hd3
  have hnot_full : ¬(PaperLib.Nat.powerfulPart m ∣ q₃) := fun hf ↦ hnot ⟨ht, hf, hc12, hc23, hc13⟩
  have hprod := (mem_natTripleMulSet_iff hm).mp ht
  rcases not_squarefree_left_or_right_of_not_powerfulPart_dvd hm hprod hc12 hc23 hc13 hnot_full with
      hnsq1 | hnsq2
  · have hl0 : sieveLambda R (2 * d₁) = 0 := by
      by_contra hne
      exact hnsq1
        ((sieveLambda_support hne).2.2.squarefree_of_dvd (hd1.trans (dvd_mul_left d₁ 2)))
    simp [hl0]
  · have hl0 : sieveLambda Q (2 * d₂) = 0 := by
      by_contra hne
      exact hnsq2
        ((sieveLambda_support hne).2.2.squarefree_of_dvd (hd2.trans (dvd_mul_left d₂ 2)))
    simp [hl0]

/-- Support-reduced exponential-sum formula for $H^{(1)}(q, a)$ summing over pairwise coprime
factorizations $q_1 q_2 q_3 = q$ with $q_{\mathrm{full}} \mid q_3$. -/
theorem shortIntervalMainHOne_eq_reduced_sum (R Q T : ℝ) {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    shortIntervalMainHOne R Q T q a =
      ∑ t ∈ natReducedTripleSet q,
        (coeffSOne R Q T t.1 t.2.1 t.2.2 : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) := by
  rw [shortIntervalMainHOne_eq_sum R Q T hq a]
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_).trans ?_
  · simp [coeffSOne_eq_zero_of_notMem_reduced hq ht hnot R Q T]
  · refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Support-reduced exponential-sum formula for $H^{(2)}(q, a)$ when $q$ is odd, summing over
pairwise coprime factorizations $q_1 q_2 q_3 = q$ with $q_{\mathrm{full}} \mid q_3$. -/
theorem shortIntervalMainHTwo_eq_reduced_sum_of_odd (R Q T : ℝ) {q : ℕ} (hq : Odd q) (a : ℤ) :
    shortIntervalMainHTwo R Q T q a =
      ∑ t ∈ natReducedTripleSet q,
        (coeffSTwo R Q T t.1 t.2.1 t.2.2 : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨k, rfl⟩; omega
  rw [shortIntervalMainHTwo_eq_sum_of_odd R Q T hq a]
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_).trans ?_
  · simp [coeffSTwo_eq_zero_of_notMem_reduced hq1 ht hnot R Q T]
  · refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Support-reduced exponential-sum formula for $H^{(2)}(2m, a)$ when $m$ is odd, summing over
pairwise coprime factorizations $q_1 q_2 q_3 = m$ with $(2m)_{\mathrm{full}} = m_{\mathrm{full}}
\mid q_3$. -/
theorem shortIntervalMainHTwo_eq_reduced_sum_of_two_mul_odd (R Q T : ℝ) {m : ℕ} (hm : Odd m)
    (a : ℤ) :
    shortIntervalMainHTwo R Q T (2 * m) a =
      CircleMethod.stdExp ((a : ℝ) / 2) *
        ∑ t ∈ natReducedTripleSet m,
          (coeffSTwo R Q T t.1 t.2.1 t.2.2 : ℂ) *
            CircleMethod.stdExp
              ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
            CircleMethod.stdExp
              (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rw [shortIntervalMainHTwo_eq_sum_of_two_mul_odd R Q T hm a]
  congr 1
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_).trans ?_
  · simp [coeffSTwo_eq_zero_of_notMem_reduced hm1 ht hnot R Q T]
  · refine Finset.sum_congr rfl fun t _ ↦ by ring

/-! ### Möbius-untangled representations of $S^{(1)}$ and $S^{(2)}$ -/

/-- Three-argument natural least common multiple $[a, b, c] = \mathrm{lcm}(a, \mathrm{lcm}(b, c))$.
-/
def natLcm3 (a b c : ℕ) : ℕ :=
  Nat.lcm a (Nat.lcm b c)

/-- Definitional expansion of `natLcm3`. -/
theorem natLcm3_def (a b c : ℕ) : natLcm3 a b c = Nat.lcm a (Nat.lcm b c) :=
  rfl

/-- Symmetry of `natLcm3` in its last two arguments: $[a, b, c] = [a, c, b]$. -/
theorem natLcm3_comm_right (a b c : ℕ) : natLcm3 a b c = natLcm3 a c b := by
  rw [natLcm3_def, natLcm3_def, Nat.lcm_comm b c]

/-- Universal divisibility property of `natLcm3`. -/
@[simp]
theorem natLcm3_dvd_iff {a b c d : ℕ} :
    natLcm3 a b c ∣ d ↔ a ∣ d ∧ b ∣ d ∧ c ∣ d := by
  rw [natLcm3_def, Nat.lcm_dvd_iff, Nat.lcm_dvd_iff]

/-- Positivity of `natLcm3` when all three inputs are positive. -/
theorem one_le_natLcm3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    1 ≤ natLcm3 a b c :=
  Nat.lcm_pos ha (Nat.lcm_pos hb hc)

private lemma odd_natLcm3_iff {a b c : ℕ} :
    Odd (natLcm3 a b c) ↔ Odd a ∧ Odd b ∧ Odd c := by
  simp only [← Nat.not_even_iff_odd, even_iff_two_dvd]
  constructor
  · intro hnot
    refine ⟨fun h2a ↦ hnot (h2a.trans ?_), fun h2b ↦ hnot (h2b.trans ?_),
      fun h2c ↦ hnot (h2c.trans ?_)⟩
    · exact natLcm3_def a b c ▸ Nat.dvd_lcm_left a _
    · exact natLcm3_def a b c ▸ (Nat.dvd_lcm_left b c).trans (Nat.dvd_lcm_right a _)
    · exact natLcm3_def a b c ▸ (Nat.dvd_lcm_right b c).trans (Nat.dvd_lcm_right a _)
  · rintro ⟨ha2, hb2, hc2⟩ h2lcm
    have hdvd_mul : natLcm3 a b c ∣ a * (b * c) := by
      rw [natLcm3_def]
      exact (Nat.lcm_dvd_mul a (Nat.lcm b c)).trans
        (mul_dvd_mul_left a (Nat.lcm_dvd_mul b c))
    have h2prod : 2 ∣ a * (b * c) := h2lcm.trans hdvd_mul
    rcases Nat.prime_two.dvd_mul.mp h2prod with h2a | h2bc
    · exact ha2 h2a
    · rcases Nat.prime_two.dvd_mul.mp h2bc with h2b | h2c
      · exact hb2 h2b
      · exact hc2 h2c

private lemma moebius_coprime_indicator {d₁ d₂ M : ℕ} (hd₁ : 1 ≤ d₁) (hd₁M : d₁ ≤ M) :
    (if d₁.Coprime d₂ then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.Icc 1 M, if u ∣ d₁ ∧ u ∣ d₂ then (ArithmeticFunction.moebius u : ℝ) else 0 := by
  have hg_pos : 1 ≤ Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁
  rw [← Finset.sum_filter]
  have hflt : (Finset.Icc 1 M).filter (fun u ↦ u ∣ d₁ ∧ u ∣ d₂) =
      (Nat.gcd d₁ d₂).divisors := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hd₁, (Nat.le_of_dvd hd₁ h1).trans hd₁M⟩, h1, h2⟩
  have hcast : (∑ u ∈ (Nat.gcd d₁ d₂).divisors, (ArithmeticFunction.moebius u : ℝ)) =
      ((∑ u ∈ (Nat.gcd d₁ d₂).divisors, ArithmeticFunction.moebius u : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hflt, hcast, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  change (if d₁.Coprime d₂ then (1 : ℝ) else 0) = _
  split_ifs <;> simp_all [Nat.Coprime]

private lemma sum_rho_odd_dvd_eq_sub (T : ℝ) {κ : ℕ} (hκ : Odd κ) :
    (∑ d₃ ∈ (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (fun d₃ ↦ κ ∣ d₃ ∧ d₃.Coprime 2),
        (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ)) =
      gammaSum T κ - gammaSum T (2 * κ) := by
  set I := Finset.Icc 1 ⌊8 * T ^ 3⌋₊
  have hcop2 : κ.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hκ.not_two_dvd_nat).symm
  have hdisj : Disjoint (I.filter (fun d₃ ↦ κ ∣ d₃ ∧ d₃.Coprime 2))
      (I.filter (2 * κ ∣ ·)) := by
    rw [Finset.disjoint_filter]
    intro d₃ _ h1 h2
    have h2d : 2 ∣ d₃ := (dvd_mul_right 2 κ).trans h2
    exact (Nat.prime_two.coprime_iff_not_dvd.mp h1.2.symm) h2d
  have hunion : I.filter (fun d₃ ↦ κ ∣ d₃ ∧ d₃.Coprime 2) ∪ I.filter (2 * κ ∣ ·) =
      I.filter (κ ∣ ·) := by
    ext d₃
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hI, hκd, _⟩ | ⟨hI, h2κd⟩)
      · exact ⟨hI, hκd⟩
      · exact ⟨hI, (dvd_mul_left κ 2).trans h2κd⟩
    · rintro ⟨hI, hκd⟩
      by_cases h2d : 2 ∣ d₃
      · exact Or.inr ⟨hI, Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2.symm h2d hκd⟩
      · exact Or.inl ⟨hI, hκd, (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm⟩
  have hsum := Finset.sum_union (f := fun d₃ ↦ (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ)) hdisj
  rw [hunion] at hsum
  rw [gammaSum_def, gammaSum_def]
  change _ = (∑ d₃ ∈ I.filter (κ ∣ ·), (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ)) -
    (∑ d₃ ∈ I.filter (2 * κ ∣ ·), (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ))
  linarith

private lemma untangle_triple_coprime_sum (J₁ J₂ J₃ U V W : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℝ)
    (hc12 : ∀ d₁ ∈ J₁, ∀ d₂ ∈ J₂,
      (if d₁.Coprime d₂ then (1 : ℝ) else 0) =
        ∑ u ∈ U, if u ∣ d₁ ∧ u ∣ d₂ then (ArithmeticFunction.moebius u : ℝ) else 0)
    (hc13 : ∀ d₁ ∈ J₁, ∀ d₃ ∈ J₃,
      (if d₁.Coprime d₃ then (1 : ℝ) else 0) =
        ∑ v ∈ V, if v ∣ d₁ ∧ v ∣ d₃ then (ArithmeticFunction.moebius v : ℝ) else 0)
    (hc23 : ∀ d₂ ∈ J₂, ∀ d₃ ∈ J₃,
      (if d₂.Coprime d₃ then (1 : ℝ) else 0) =
        ∑ r ∈ W, if r ∣ d₂ ∧ r ∣ d₃ then (ArithmeticFunction.moebius r : ℝ) else 0) :
    (∑ d ∈ (J₁ ×ˢ (J₂ ×ˢ J₃)).filter
        (fun d ↦ d.1.Coprime d.2.1 ∧ d.1.Coprime d.2.2 ∧ d.2.1.Coprime d.2.2),
        f₁ d.1 * f₂ d.2.1 * f₃ d.2.2) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ r ∈ W,
        (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
          (ArithmeticFunction.moebius r : ℝ) *
          (∑ d₁ ∈ J₁.filter (fun d₁ ↦ u ∣ d₁ ∧ v ∣ d₁), f₁ d₁) *
          (∑ d₂ ∈ J₂.filter (fun d₂ ↦ u ∣ d₂ ∧ r ∣ d₂), f₂ d₂) *
          (∑ d₃ ∈ J₃.filter (fun d₃ ↦ r ∣ d₃ ∧ v ∣ d₃), f₃ d₃) := by
  let D := J₁ ×ˢ (J₂ ×ˢ J₃)
  let M := U ×ˢ (V ×ˢ W)
  have hL :
      (∑ d ∈ D.filter (fun d ↦ d.1.Coprime d.2.1 ∧ d.1.Coprime d.2.2 ∧ d.2.1.Coprime d.2.2),
          f₁ d.1 * f₂ d.2.1 * f₃ d.2.2) =
        ∑ d ∈ D, ∑ m ∈ M,
          (if m.1 ∣ d.1 ∧ m.1 ∣ d.2.1 ∧ m.2.1 ∣ d.1 ∧ m.2.1 ∣ d.2.2 ∧
              m.2.2 ∣ d.2.1 ∧ m.2.2 ∣ d.2.2 then
            (ArithmeticFunction.moebius m.1 : ℝ) * (ArithmeticFunction.moebius m.2.1 : ℝ) *
              (ArithmeticFunction.moebius m.2.2 : ℝ) * (f₁ d.1 * f₂ d.2.1 * f₃ d.2.2)
          else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_
    simp only [D, Finset.mem_product] at hd
    rcases hd with ⟨hd₁, hd₂, hd₃⟩
    have hprod_ind :
        (if d₁.Coprime d₂ ∧ d₁.Coprime d₃ ∧ d₂.Coprime d₃ then
            f₁ d₁ * f₂ d₂ * f₃ d₃ else 0) =
          (f₁ d₁ * f₂ d₂ * f₃ d₃) *
            ((if d₁.Coprime d₂ then (1 : ℝ) else 0) *
              ((if d₁.Coprime d₃ then (1 : ℝ) else 0) *
                (if d₂.Coprime d₃ then (1 : ℝ) else 0))) := by
      split_ifs <;> simp_all
    dsimp only
    rw [hprod_ind, hc12 d₁ hd₁ d₂ hd₂, hc13 d₁ hd₁ d₃ hd₃, hc23 d₂ hd₂ d₃ hd₃]
    simp only [M, Finset.sum_product]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hu1 : u ∣ d₁ <;> by_cases hu2 : u ∣ d₂ <;>
      by_cases hv1 : v ∣ d₁ <;> by_cases hv3 : v ∣ d₃ <;>
      by_cases hr2 : r ∣ d₂ <;> by_cases hr3 : r ∣ d₃ <;>
      simp only [hu1, hu2, hv1, hv3, hr2, hr3, and_self, and_true, and_false,
        ↓reduceIte, mul_zero, zero_mul]
    ring
  rw [hL, Finset.sum_comm]
  simp only [M, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [D, Finset.sum_product, Finset.sum_filter]
  symm
  rw [show (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
        (ArithmeticFunction.moebius r : ℝ) *
        (∑ d₁ ∈ J₁, if u ∣ d₁ ∧ v ∣ d₁ then f₁ d₁ else 0) *
        (∑ d₂ ∈ J₂, if u ∣ d₂ ∧ r ∣ d₂ then f₂ d₂ else 0) *
        (∑ d₃ ∈ J₃, if r ∣ d₃ ∧ v ∣ d₃ then f₃ d₃ else 0) =
      ((ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
        (ArithmeticFunction.moebius r : ℝ)) *
      ((∑ d₁ ∈ J₁, if u ∣ d₁ ∧ v ∣ d₁ then f₁ d₁ else 0) *
        ((∑ d₂ ∈ J₂, if u ∣ d₂ ∧ r ∣ d₂ then f₂ d₂ else 0) *
          (∑ d₃ ∈ J₃, if r ∣ d₃ ∧ v ∣ d₃ then f₃ d₃ else 0))) by ring]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦
    Finset.sum_congr rfl fun d₃ _ ↦ ?_
  by_cases hu1 : u ∣ d₁ <;> by_cases hu2 : u ∣ d₂ <;>
    by_cases hv1 : v ∣ d₁ <;> by_cases hv3 : v ∣ d₃ <;>
    by_cases hr2 : r ∣ d₂ <;> by_cases hr3 : r ∣ d₃ <;>
    simp only [hu1, hu2, hv1, hv3, hr2, hr3, and_self, and_true, and_false,
      ↓reduceIte, mul_zero, zero_mul]
  ring

/-- Möbius-untangled representation of $S^{(1)}(q_1, q_2, q_3)$ for $R, Q \ge 1$ and
$q_1, q_2 \ge 1$. -/
theorem coeffSOne_eq_alt {R Q : ℝ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) (T : ℝ)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (q₃ : ℕ) :
    coeffSOne R Q T q₁ q₂ q₃ =
      ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
        if (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q then
          (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
            (ArithmeticFunction.moebius r : ℝ) *
            ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
              ((natLcm3 q₁ u v).totient : ℝ)) *
            ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
              ((natLcm3 q₂ u r).totient : ℝ)) *
            gammaSum T (natLcm3 q₃ r v)
        else 0 := by
  let I₁ := Finset.Icc 1 ⌊R⌋₊
  let I₂ := Finset.Icc 1 ⌊Q⌋₊
  let I₃ := Finset.Icc 1 ⌊8 * T ^ 3⌋₊
  let J₁ := I₁.filter (q₁ ∣ ·)
  let J₂ := I₂.filter (q₂ ∣ ·)
  let J₃ := I₃.filter (q₃ ∣ ·)
  have hset : (crtTripleSetOne R Q T).filter (fun d ↦ q₁ ∣ d.1 ∧ q₂ ∣ d.2.1 ∧ q₃ ∣ d.2.2) =
      (J₁ ×ˢ (J₂ ×ˢ J₃)).filter
        (fun d ↦ d.1.Coprime d.2.1 ∧ d.1.Coprime d.2.2 ∧ d.2.1.Coprime d.2.2) := by
    ext ⟨d₁, d₂, d₃⟩
    simp only [J₁, J₂, J₃, I₁, I₂, I₃, Finset.mem_filter, mem_crtTripleSetOne_iff,
      Finset.mem_product, Finset.mem_Icc]
    tauto
  have hdiv : coeffSOne R Q T q₁ q₂ q₃ =
      ∑ d ∈ (J₁ ×ˢ (J₂ ×ˢ J₃)).filter
          (fun d ↦ d.1.Coprime d.2.1 ∧ d.1.Coprime d.2.2 ∧ d.2.1.Coprime d.2.2),
        (sieveLambda R d.1 / (d.1 : ℝ)) * (sieveLambda Q d.2.1 / (d.2.1 : ℝ)) *
          ((tripleDivisorRho T d.2.2 : ℝ) / (d.2.2 : ℝ)) := by
    rw [coeffSOne_def, hset]
    refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ _ ↦ by dsimp only; ring
  rw [hdiv, untangle_triple_coprime_sum J₁ J₂ J₃ I₁ I₁ I₂
    (fun d₁ ↦ sieveLambda R d₁ / (d₁ : ℝ))
    (fun d₂ ↦ sieveLambda Q d₂ / (d₂ : ℝ))
    (fun d₃ ↦ (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ))
    (fun d₁ hd₁ d₂ _ ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1 with ⟨h1, h2⟩
      exact moebius_coprime_indicator h1 h2)
    (fun d₁ hd₁ d₃ _ ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1 with ⟨h1, h2⟩
      exact moebius_coprime_indicator h1 h2)
    (fun d₂ hd₂ d₃ _ ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1 with ⟨h1, h2⟩
      exact moebius_coprime_indicator h1 h2)]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
    Finset.sum_congr rfl fun r hr ↦ ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hflt1 : J₁.filter (fun d₁ ↦ u ∣ d₁ ∧ v ∣ d₁) = I₁.filter (natLcm3 q₁ u v ∣ ·) := by
    ext d₁; simp [J₁, natLcm3_dvd_iff, and_assoc]
  have hflt2 : J₂.filter (fun d₂ ↦ u ∣ d₂ ∧ r ∣ d₂) = I₂.filter (natLcm3 q₂ u r ∣ ·) := by
    ext d₂; simp [J₂, natLcm3_dvd_iff, and_assoc]
  have hflt3 : J₃.filter (fun d₃ ↦ r ∣ d₃ ∧ v ∣ d₃) = I₃.filter (natLcm3 q₃ r v ∣ ·) := by
    ext d₃; simp [J₃, natLcm3_dvd_iff, and_assoc]
  rw [hflt1, hflt2, hflt3, sum_sieveLambda_div_eq (one_le_natLcm3 hq₁ hu1 hv1) hR,
    sum_sieveLambda_div_eq (one_le_natLcm3 hq₂ hu1 hr1) hQ, ← gammaSum_def]
  by_cases hc1 : (natLcm3 q₁ u v : ℝ) ≤ R <;> by_cases hc2 : (natLcm3 q₂ u r : ℝ) ≤ Q <;>
    simp [hc1, hc2]

/-- Möbius-untangled representation of $S^{(2)}(q_1, q_2, q_3)$ for $R, Q \ge 1$ and odd
$q_1, q_2, q_3$. -/
theorem coeffSTwo_eq_alt {R Q : ℝ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) (T : ℝ)
    {q₁ q₂ q₃ : ℕ} (hq₁ : Odd q₁) (hq₂ : Odd q₂) (hq₃ : Odd q₃) :
    coeffSTwo R Q T q₁ q₂ q₃ =
      2 * ∑ u ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
        ∑ v ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
        ∑ r ∈ (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd,
          if (natLcm3 q₁ u v : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ u r : ℝ) ≤ Q / 2 then
            (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) *
              ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
                ((natLcm3 q₁ u v).totient : ℝ)) *
              ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
                ((natLcm3 q₂ u r).totient : ℝ)) *
              (gammaSum T (natLcm3 q₃ r v) - gammaSum T (2 * natLcm3 q₃ r v))
          else 0 := by
  have hq₁_1 : 1 ≤ q₁ := by rcases hq₁ with ⟨k, rfl⟩; omega
  have hq₂_1 : 1 ≤ q₂ := by rcases hq₂ with ⟨k, rfl⟩; omega
  have hq₃_1 : 1 ≤ q₃ := by rcases hq₃ with ⟨k, rfl⟩; omega
  let I₁ := Finset.Icc 1 ⌊R / 2⌋₊
  let I₂ := Finset.Icc 1 ⌊Q / 2⌋₊
  let I₃ := Finset.Icc 1 ⌊8 * T ^ 3⌋₊
  let J₁ := I₁.filter (q₁ ∣ ·)
  let J₂ := I₂.filter (q₂ ∣ ·)
  let J₃ := I₃.filter (fun d₃ ↦ q₃ ∣ d₃ ∧ d₃.Coprime 2)
  have hset : (crtTripleSetTwoPrime R Q T).filter
        (fun d ↦ q₁ ∣ d.1 ∧ q₂ ∣ d.2.1 ∧ q₃ ∣ d.2.2) =
      (J₁ ×ˢ (J₂ ×ˢ J₃)).filter
        (fun d ↦ d.1.Coprime d.2.1 ∧ d.1.Coprime d.2.2 ∧ d.2.1.Coprime d.2.2) := by
    ext ⟨d₁, d₂, d₃⟩
    simp only [J₁, J₂, J₃, I₁, I₂, I₃, Finset.mem_filter, mem_crtTripleSetTwoPrime_iff,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5, h6, hc12, hc23, hc31, hc32⟩, hq1d, hq2d, hq3d⟩
      exact ⟨⟨⟨⟨h1, h2⟩, hq1d⟩, ⟨⟨h3, h4⟩, hq2d⟩, ⟨h5, h6⟩, hq3d, hc32⟩, hc12, hc31.symm, hc23⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, hq1d⟩, ⟨⟨h3, h4⟩, hq2d⟩, ⟨h5, h6⟩, hq3d, hc32⟩, hc12, hc13, hc23⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h6, hc12, hc23, hc13.symm, hc32⟩, hq1d, hq2d, hq3d⟩
  have hdiv : coeffSTwo R Q T q₁ q₂ q₃ =
      2 * ∑ d ∈ (J₁ ×ˢ (J₂ ×ˢ J₃)).filter
          (fun d ↦ d.1.Coprime d.2.1 ∧ d.1.Coprime d.2.2 ∧ d.2.1.Coprime d.2.2),
        (sieveLambda R (2 * d.1) / ((2 * d.1 : ℕ) : ℝ)) *
          (sieveLambda Q (2 * d.2.1) / ((2 * d.2.1 : ℕ) : ℝ)) *
          ((tripleDivisorRho T d.2.2 : ℝ) / (d.2.2 : ℝ)) := by
    rw [coeffSTwo_def, hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ _ ↦ ?_
    dsimp only; push_cast; ring
  rw [hdiv, untangle_triple_coprime_sum J₁ J₂ J₃ I₁ I₁ I₂
    (fun d₁ ↦ sieveLambda R (2 * d₁) / ((2 * d₁ : ℕ) : ℝ))
    (fun d₂ ↦ sieveLambda Q (2 * d₂) / ((2 * d₂ : ℕ) : ℝ))
    (fun d₃ ↦ (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ))
    (fun d₁ hd₁ d₂ _ ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1 with ⟨h1, h2⟩
      exact moebius_coprime_indicator h1 h2)
    (fun d₁ hd₁ d₃ _ ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1 with ⟨h1, h2⟩
      exact moebius_coprime_indicator h1 h2)
    (fun d₂ hd₂ d₃ _ ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1 with ⟨h1, h2⟩
      exact moebius_coprime_indicator h1 h2)]
  congr 1
  rw [Finset.sum_filter (p := Odd)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  by_cases hu_odd : Odd u
  · simp only [hu_odd, ↓reduceIte]
    rw [Finset.sum_filter (p := Odd)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hflt1 : J₁.filter (fun d₁ ↦ u ∣ d₁ ∧ v ∣ d₁) = I₁.filter (natLcm3 q₁ u v ∣ ·) := by
      ext d₁; simp [J₁, natLcm3_dvd_iff, and_assoc]
    by_cases hv_odd : Odd v
    · simp only [hv_odd, ↓reduceIte]
      rw [Finset.sum_filter (p := Odd)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hflt2 : J₂.filter (fun d₂ ↦ u ∣ d₂ ∧ r ∣ d₂) = I₂.filter (natLcm3 q₂ u r ∣ ·) := by
        ext d₂; simp [J₂, natLcm3_dvd_iff, and_assoc]
      rw [hflt1, hflt2, sum_sieveLambda_two_mul_div_eq (one_le_natLcm3 hq₁_1 hu1 hv1) hR,
        sum_sieveLambda_two_mul_div_eq (one_le_natLcm3 hq₂_1 hu1 hr1) hQ]
      by_cases hr_odd : Odd r
      · simp only [hr_odd, ↓reduceIte]
        have hodd_κ1 : Odd (natLcm3 q₁ u v) :=
          odd_natLcm3_iff.mpr ⟨hq₁, hu_odd, hv_odd⟩
        have hodd_κ2 : Odd (natLcm3 q₂ u r) :=
          odd_natLcm3_iff.mpr ⟨hq₂, hu_odd, hr_odd⟩
        have hodd_κ3 : Odd (natLcm3 q₃ r v) :=
          odd_natLcm3_iff.mpr ⟨hq₃, hr_odd, hv_odd⟩
        have hflt3 : J₃.filter (fun d₃ ↦ r ∣ d₃ ∧ v ∣ d₃) =
            I₃.filter (fun d₃ ↦ natLcm3 q₃ r v ∣ d₃ ∧ d₃.Coprime 2) := by
          ext d₃; simp only [J₃, Finset.mem_filter, natLcm3_dvd_iff]; tauto
        rw [hflt3, sum_rho_odd_dvd_eq_sub T hodd_κ3]
        have hc1_iff : 2 * (natLcm3 q₁ u v : ℝ) ≤ R ↔ (natLcm3 q₁ u v : ℝ) ≤ R / 2 := by
          constructor <;> intro h <;> linarith
        have hc2_iff : 2 * (natLcm3 q₂ u r : ℝ) ≤ Q ↔ (natLcm3 q₂ u r : ℝ) ≤ Q / 2 := by
          constructor <;> intro h <;> linarith
        simp only [hodd_κ1, hodd_κ2, and_true, hc1_iff, hc2_iff]
        by_cases hc1 : (natLcm3 q₁ u v : ℝ) ≤ R / 2 <;>
          by_cases hc2 : (natLcm3 q₂ u r : ℝ) ≤ Q / 2 <;> simp [hc1, hc2]
      · have hnot_κ2 : ¬Odd (natLcm3 q₂ u r) := fun h ↦
          hr_odd (odd_natLcm3_iff.mp h).2.2
        simp [hr_odd, hnot_κ2]
    · simp only [hv_odd, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot_κ1 : ¬Odd (natLcm3 q₁ u v) := fun h ↦
        hv_odd (odd_natLcm3_iff.mp h).2.2
      rw [hflt1, sum_sieveLambda_two_mul_div_eq (one_le_natLcm3 hq₁_1 hu1 hv1) hR]
      simp [hnot_κ1]
  · simp only [hu_odd, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hflt1 : J₁.filter (fun d₁ ↦ u ∣ d₁ ∧ v ∣ d₁) = I₁.filter (natLcm3 q₁ u v ∣ ·) := by
      ext d₁; simp [J₁, natLcm3_dvd_iff, and_assoc]
    have hnot_κ1 : ¬Odd (natLcm3 q₁ u v) := fun h ↦
      hu_odd (odd_natLcm3_iff.mp h).2.1
    rw [hflt1, sum_sieveLambda_two_mul_div_eq (one_le_natLcm3 hq₁_1 hu1 hv1) hR]
    simp [hnot_κ1]

end Papers.arxiv_2609_14471

end
