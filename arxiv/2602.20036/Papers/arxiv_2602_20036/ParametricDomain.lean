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

public import Papers.arxiv_2602_20036.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Discriminant and Admissible Domain for Three-Term Egyptian Fractions

Formalizes Sections 1–2 (`lines 54–360`) of Philemon Urbain Mballa's preprint
(`arXiv:2602.20036v2`, dated 2026-03-22, `main.tex`) on top of
`Papers.arxiv_2602_20036.Defs`: unit-fraction and discriminant characterizations, Propositions 1–2
(`strictAntiOn_parametricDiscriminant_admissibleDomain`,
`convergence_and_boundedness_on_admissibleDomain`), the `(2) ⇒ (1)` Quadratic Equivalence
results, counterexamples and formal disproofs for integer-$t$ `(1) ⇒ (2)`, repaired integer- and
rational-$t$ equivalences, conjecture reductions, and the Zero Lemma.

## Formalization notes

- In `main.tex` (`lines 199–227`, `324–335`), `(2) ⇒ (1)` holds unconditionally, whereas
  `(1) ⇒ (2)` with integer $t \in \mathbb{N}^*$ fails at $k = 4, n = 3, x = 2$ via $(2, 3)$
  (`quadraticEquivalence_small_counterexample`), at $k = 5, N_1 = 11, n = 47, x = 47$ via
  $(12, 564)$ (`quadraticEquivalence_sierpinski_counterexample`), and for every $k \ge 4$ and
  $N_1 \ge 2$ via $n = (k-1)N_1 + (k-2), x = n, y = N_1 + 1, z = n(N_1 + 1)$
  (`quadraticEquivalence_forall_counterexample`, `not_quadraticEquivalence_of_ge_four`,
  `not_exists_threshold_quadraticEquivalence`).
- Repaired equivalences hold over $t \in \mathbb{N}^*$ with $2(kx - n) \mid (y + z)$
  (`exists_t_isSquare_parametricDiscriminant_iff`) and over $t \in \mathbb{Q}_{>0}$
  (`exists_rat_t_quadraticEquivalence`), yielding `erdosStrausConjecture_of_parametric_rat`,
  `sierpinskiConjecture_of_parametric_rat`, and `schinzelEgyptianConjecture_of_parametric_rat`.
-/

public section

namespace Papers.arxiv_2602_20036

/-! ### Rational unit-fraction equivalence and zero locus of `parametricDiscriminant` -/

/-- Rational unit-fraction characterization for `IsEgyptianThreeSol`. -/
theorem isEgyptianThreeSol_iff_rat {k n x y z : ℕ} :
    IsEgyptianThreeSol k n x y z ↔
      0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (k : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  rw [isEgyptianThreeSol_def]
  refine and_congr_right fun hn ↦ and_congr_right fun hx ↦
    and_congr_right fun hy ↦ and_congr_right fun hz ↦ ?_
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  refine ⟨fun heq ↦ ?_, fun heq ↦ Nat.cast_injective (by
    have : ((k * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      push_cast; field_simp at heq; linarith
    exact this)⟩
  have hq : (k : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by exact_mod_cast heq
  field_simp; linarith

/-- Characterization of `parametricDiscriminant k x t n = 0` when `n ≤ k * x` and `1 ≤ t`. -/
theorem parametricDiscriminant_eq_zero_iff {k x t n : ℕ} (hn : n ≤ k * x) (ht : 1 ≤ t) :
    parametricDiscriminant k x t n = 0 ↔ t * (k * x - n) ^ 2 = 2 * n * x := by
  rw [parametricDiscriminant_def, show ((k : ℤ) * x - n) = ((k * x - n : ℕ) : ℤ) by omega]
  have ht0 : (t : ℤ) ≠ 0 := by omega
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have : (t : ℤ) * ((k * x - n : ℕ) : ℤ) ^ 2 = 2 * n * x := by exact_mod_cast h
    nlinarith⟩
  rcases mul_eq_zero.mp (by linarith :
      (t : ℤ) * ((t : ℤ) * ((k * x - n : ℕ) : ℤ) ^ 2 - 2 * n * x) = 0) with htz | hsub
  · exact (ht0 htz).elim
  · exact_mod_cast (by push_cast; omega : (t : ℤ) * ((k * x - n : ℕ) : ℤ) ^ 2 = (2 * n * x : ℕ))

/-! ### Admissible domain and monotonicity / boundedness (Propositions 1 and 2) -/

/-- Natural-number characterization of membership in `admissibleDomain`. -/
theorem mem_admissibleDomain_iff_nat {k N₁ x t n : ℕ} :
    n ∈ admissibleDomain k N₁ x t ↔
      N₁ ≤ n ∧ n < k * x ∧ 2 * n * x ≤ t * (k * x - n) ^ 2 := by
  rw [mem_admissibleDomain_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hlt ↦ ?_
  have hsubR : (0 : ℝ) < (k : ℝ) * x - n := by
    have : (n : ℝ) < (k : ℝ) * x := by exact_mod_cast hlt
    linarith
  rw [div_le_iff₀ (by positivity)]
  have hsubZ : ((k : ℤ) * x - n) = ((k * x - n : ℕ) : ℤ) := by omega
  rw [show (k : ℝ) * x - n = ((k * x - n : ℕ) : ℝ) by
    simpa using (by exact_mod_cast hsubZ : ((k : ℤ) * x - n : ℝ) = (((k * x - n : ℕ) : ℤ) : ℝ))]
  refine ⟨fun h ↦ by exact_mod_cast (by push_cast; linarith :
      ((2 * n * x : ℕ) : ℝ) ≤ ((t * (k * x - n) ^ 2 : ℕ) : ℝ)),
    fun h ↦ by
      have : ((2 * n * x : ℕ) : ℝ) ≤ ((t * (k * x - n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith⟩

/-- For $N_1 = 2$, $k \ge 4$, $x \ge 1$, and $t \ge 1$, $2 \in \mathcal{D}_{x,t}^{(k)}$. -/
theorem two_mem_admissibleDomain_of_two {k x t : ℕ} (hk : 4 ≤ k) (hx : 1 ≤ x) (ht : 1 ≤ t) :
    2 ∈ admissibleDomain k 2 x t := by
  rw [mem_admissibleDomain_iff_nat]
  refine ⟨le_rfl, by nlinarith, ?_⟩
  have hkZ : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have hkxZ : (4 : ℤ) * x ≤ (k : ℤ) * x := by nlinarith
  have hsqZ : (4 * x : ℤ) ≤ ((k : ℤ) * x - 2) ^ 2 := by nlinarith
  rw [show ((k : ℤ) * x - 2) = ((k * x - 2 : ℕ) : ℤ) by
    have : 4 ≤ k * x := by nlinarith
    omega] at hsqZ
  have hle4 : 2 * 2 * x ≤ (k * x - 2) ^ 2 := by exact_mod_cast hsqZ
  nlinarith

/-- Nonemptiness of $\mathcal{D}_{x,t}^{(k)}$ when $N_1 = 2$, $k \ge 4$, $x \ge 1$, and
$t \ge 1$. -/
theorem admissibleDomain_nonempty_of_two {k x t : ℕ} (hk : 4 ≤ k) (hx : 1 ≤ x) (ht : 1 ≤ t) :
    (admissibleDomain k 2 x t).Nonempty :=
  ⟨2, two_mem_admissibleDomain_of_two hk hx ht⟩

/-- Characterization of nonemptiness of $\mathcal{D}_{x,t}^{(k)}$. -/
theorem admissibleDomain_nonempty_iff {k N₁ x t : ℕ} :
    (admissibleDomain k N₁ x t).Nonempty ↔
      N₁ < k * x ∧ 2 * N₁ * x ≤ t * (k * x - N₁) ^ 2 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨hlt, hle⟩ ↦
    ⟨N₁, mem_admissibleDomain_iff_nat.mpr ⟨le_rfl, hlt, hle⟩⟩⟩
  rw [mem_admissibleDomain_iff_nat] at hn
  have hmul : 2 * N₁ * x ≤ 2 * n * x := Nat.mul_le_mul_right x (Nat.mul_le_mul_left 2 hn.1)
  have hpow : (k * x - n) ^ 2 ≤ (k * x - N₁) ^ 2 :=
    Nat.pow_le_pow_left (Nat.sub_le_sub_left hn.1 (k * x)) 2
  exact ⟨lt_of_le_of_lt hn.1 hn.2.1, hmul.trans (hn.2.2.trans (Nat.mul_le_mul_left t hpow))⟩

/-- **Proposition 1 (Positivity)**: $F_{x,t}^{(k)}(n) \ge 0$ for every
$n \in \mathcal{D}_{x,t}^{(k)}$. -/
theorem parametricDiscriminant_nonneg_of_mem_admissibleDomain {k N₁ x t n : ℕ}
    (hn : n ∈ admissibleDomain k N₁ x t) :
    0 ≤ parametricDiscriminant k x t n := by
  rw [mem_admissibleDomain_iff_nat] at hn
  rw [parametricDiscriminant_def, show ((k : ℤ) * x - n) = ((k * x - n : ℕ) : ℤ) by omega]
  have hmul : (2 * n * x : ℤ) ≤ (t : ℤ) * ((k * x - n : ℕ) : ℤ) ^ 2 := by exact_mod_cast hn.2.2
  nlinarith

/-- **Proposition 1 (Strict decrease, pointwise form)**: for $x, t \ge 1$ and
$n_1, n_2 \in \mathcal{D}_{x,t}^{(k)}$ with $n_2 < n_1$,
  $F_{x,t}^{(k)}(n_1) < F_{x,t}^{(k)}(n_2)$. -/
theorem parametricDiscriminant_lt_of_mem_admissibleDomain {k N₁ x t n₁ n₂ : ℕ}
    (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hn₁ : n₁ ∈ admissibleDomain k N₁ x t) (hn₂ : n₂ ∈ admissibleDomain k N₁ x t)
    (hlt : n₂ < n₁) :
    parametricDiscriminant k x t n₁ < parametricDiscriminant k x t n₂ := by
  rw [mem_admissibleDomain_iff_nat] at hn₁ hn₂
  rw [parametricDiscriminant_def, parametricDiscriminant_def]
  have hkx₁ : (0 : ℤ) < (k : ℤ) * x - n₁ := by omega
  have hkx₂ : (k : ℤ) * x - n₁ < (k : ℤ) * x - n₂ := by omega
  have hsq : ((k : ℤ) * x - n₁) ^ 2 < ((k : ℤ) * x - n₂) ^ 2 := by nlinarith
  have hterm1 : (t : ℤ) ^ 2 * ((k : ℤ) * x - n₁) ^ 2 <
      (t : ℤ) ^ 2 * ((k : ℤ) * x - n₂) ^ 2 := mul_lt_mul_of_pos_left hsq (by positivity)
  have hxt : (0 : ℤ) < (x : ℤ) * t := mul_pos (by omega) (by omega)
  have hterm2 : (n₂ : ℤ) * ((x : ℤ) * t) < (n₁ : ℤ) * ((x : ℤ) * t) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hxt
  linarith

/-- **Proposition 1 (Strict antitone)**: for $x, t \ge 1$, $n \mapsto F_{x,t}^{(k)}(n)$
is strictly decreasing on $\mathcal{D}_{x,t}^{(k)}$. -/
theorem strictAntiOn_parametricDiscriminant_admissibleDomain {k N₁ x t : ℕ}
    (hx : 1 ≤ x) (ht : 1 ≤ t) :
    StrictAntiOn (parametricDiscriminant k x t) (admissibleDomain k N₁ x t) :=
  fun _ hn₂ _ hn₁ hlt ↦ parametricDiscriminant_lt_of_mem_admissibleDomain hx ht hn₁ hn₂ hlt

/-- The minimum element $m_{x,t}$ belongs to $\mathcal{D}_{x,t}^{(k)}$. -/
theorem admissibleDomainMin_mem {k N₁ x t : ℕ} (hD : (admissibleDomain k N₁ x t).Nonempty) :
    admissibleDomainMin k N₁ x t hD ∈ admissibleDomain k N₁ x t :=
  mem_admissibleDomainFinset_iff.mp (Finset.min'_mem _ _)

/-- The minimum element $m_{x,t}$ is a lower bound of $\mathcal{D}_{x,t}^{(k)}$. -/
theorem admissibleDomainMin_le {k N₁ x t n : ℕ} (hD : (admissibleDomain k N₁ x t).Nonempty)
    (hn : n ∈ admissibleDomain k N₁ x t) :
    admissibleDomainMin k N₁ x t hD ≤ n :=
  Finset.min'_le _ _ (mem_admissibleDomainFinset_iff.mpr hn)

/-- The maximum element $N_{x,t}$ belongs to $\mathcal{D}_{x,t}^{(k)}$. -/
theorem admissibleDomainMax_mem {k N₁ x t : ℕ} (hD : (admissibleDomain k N₁ x t).Nonempty) :
    admissibleDomainMax k N₁ x t hD ∈ admissibleDomain k N₁ x t :=
  mem_admissibleDomainFinset_iff.mp (Finset.max'_mem _ _)

/-- The maximum element $N_{x,t}$ is an upper bound of $\mathcal{D}_{x,t}^{(k)}$. -/
theorem le_admissibleDomainMax {k N₁ x t n : ℕ} (hD : (admissibleDomain k N₁ x t).Nonempty)
    (hn : n ∈ admissibleDomain k N₁ x t) :
    n ≤ admissibleDomainMax k N₁ x t hD :=
  Finset.le_max' _ _ (mem_admissibleDomainFinset_iff.mpr hn)

/-- Attainment of $L_{x,t} = \min_{n \in \mathcal{D}_{x,t}^{(k)}} F_{x,t}^{(k)}(n)$
at $N_{x,t} = \max \mathcal{D}_{x,t}^{(k)}$. -/
theorem admissibleDomainInf_eq_parametricDiscriminant_max {k N₁ x t : ℕ}
    (hD : (admissibleDomain k N₁ x t).Nonempty) :
    admissibleDomainInf k N₁ x t hD =
      parametricDiscriminant k x t (admissibleDomainMax k N₁ x t hD) := by
  have hmin : ((admissibleDomainFinset k N₁ x t).image (parametricDiscriminant k x t)).min'
      ((admissibleDomainFinset_nonempty_iff.mpr hD).image _) =
      parametricDiscriminant k x t (admissibleDomainMax k N₁ x t hD) := by
    rw [Finset.min'_eq_iff]
    refine ⟨Finset.mem_image.mpr ⟨admissibleDomainMax k N₁ x t hD,
      mem_admissibleDomainFinset_iff.mpr (admissibleDomainMax_mem hD), rfl⟩, ?_⟩
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    rw [mem_admissibleDomainFinset_iff] at hn
    obtain ⟨n₀, hn₀⟩ := id hD
    have hx : 1 ≤ x := by
      rw [mem_admissibleDomain_iff_nat] at hn₀
      exact Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le n₀) hn₀.2.1)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hn_zero : n = 0 := by
        rw [mem_admissibleDomain_iff_nat] at hn
        have : 2 * n * x ≤ 0 := by simpa using hn.2.2
        nlinarith
      have hmax_zero : admissibleDomainMax k N₁ x 0 hD = 0 := by
        have hmax := admissibleDomainMax_mem hD
        rw [mem_admissibleDomain_iff_nat] at hmax
        have : 2 * admissibleDomainMax k N₁ x 0 hD * x ≤ 0 := by simpa using hmax.2.2
        nlinarith
      rw [hn_zero, hmax_zero]
    · exact (strictAntiOn_parametricDiscriminant_admissibleDomain (k := k) (N₁ := N₁)
        hx ht).antitoneOn hn (admissibleDomainMax_mem hD) (le_admissibleDomainMax hD hn)
  exact hmin

/-- **Proposition 2 (Convergence and boundedness on the domain)**:
for $x, t \ge 1$ and nonempty $\mathcal{D}_{x,t}^{(k)}$, $F_{x,t}^{(k)}$ is strictly decreasing,
bounded below by $0$, attains its minimum $L_{x,t} \ge 0$ at $N_{x,t}$ and its maximum $C(x, t)$
at $m_{x,t}$, and satisfies $0 \le L_{x,t} \le F_{x,t}^{(k)}(n) \le C(x, t)$ and
$|F_{x,t}^{(k)}(n)| \le C(x, t)$ on $\mathcal{D}_{x,t}^{(k)}$. -/
theorem convergence_and_boundedness_on_admissibleDomain {k N₁ x t : ℕ}
    (hx : 1 ≤ x) (ht : 1 ≤ t) (hD : (admissibleDomain k N₁ x t).Nonempty) :
    StrictAntiOn (parametricDiscriminant k x t) (admissibleDomain k N₁ x t) ∧
    (∀ n ∈ admissibleDomain k N₁ x t, 0 ≤ parametricDiscriminant k x t n) ∧
    (IsLeast (parametricDiscriminant k x t '' admissibleDomain k N₁ x t)
        (admissibleDomainInf k N₁ x t hD) ∧
      0 ≤ admissibleDomainInf k N₁ x t hD) ∧
    IsGreatest (parametricDiscriminant k x t '' admissibleDomain k N₁ x t)
      (admissibleDomainBound k N₁ x t hD) ∧
    (∀ n ∈ admissibleDomain k N₁ x t,
      0 ≤ admissibleDomainInf k N₁ x t hD ∧
      admissibleDomainInf k N₁ x t hD ≤ parametricDiscriminant k x t n ∧
      parametricDiscriminant k x t n ≤ admissibleDomainBound k N₁ x t hD) ∧
    (∀ n ∈ admissibleDomain k N₁ x t,
      |parametricDiscriminant k x t n| ≤ admissibleDomainBound k N₁ x t hD) := by
  have hanti := strictAntiOn_parametricDiscriminant_admissibleDomain (k := k) (N₁ := N₁) hx ht
  have hnonneg : ∀ n ∈ admissibleDomain k N₁ x t, 0 ≤ parametricDiscriminant k x t n :=
    fun _ hn ↦ parametricDiscriminant_nonneg_of_mem_admissibleDomain hn
  have hinf_eq := admissibleDomainInf_eq_parametricDiscriminant_max hD
  have hL_nonneg : 0 ≤ admissibleDomainInf k N₁ x t hD := by
    rw [hinf_eq]; exact hnonneg _ (admissibleDomainMax_mem hD)
  have hL_le : ∀ n ∈ admissibleDomain k N₁ x t,
      admissibleDomainInf k N₁ x t hD ≤ parametricDiscriminant k x t n := fun n hn ↦ by
    rw [hinf_eq]
    exact hanti.antitoneOn hn (admissibleDomainMax_mem hD) (le_admissibleDomainMax hD hn)
  have hle_C : ∀ n ∈ admissibleDomain k N₁ x t,
      parametricDiscriminant k x t n ≤ admissibleDomainBound k N₁ x t hD := fun _ hn ↦
    hanti.antitoneOn (admissibleDomainMin_mem hD) hn (admissibleDomainMin_le hD hn)
  refine ⟨hanti, hnonneg, ⟨⟨⟨admissibleDomainMax k N₁ x t hD, admissibleDomainMax_mem hD,
      hinf_eq.symm⟩, by rintro _ ⟨n, hn, rfl⟩; exact hL_le n hn⟩, hL_nonneg⟩,
    ⟨⟨admissibleDomainMin k N₁ x t hD, admissibleDomainMin_mem hD, rfl⟩,
      by rintro _ ⟨n, hn, rfl⟩; exact hle_C n hn⟩,
    fun n hn ↦ ⟨hL_nonneg, hL_le n hn, hle_C n hn⟩,
    fun n hn ↦ abs_le.mpr ⟨by linarith [hnonneg n hn, hle_C n hn], hle_C n hn⟩⟩

/-- **Proposition 2 (Specialization to $N_1 = 2$)**: convergence and explicit boundedness on
$\mathcal{D}_{x,t}^{(k)}$ for $N_1 = 2$, $k \ge 4$, $x \ge 1$, and $t \ge 1$. -/
theorem convergence_and_boundedness_on_admissibleDomain_of_two {k x t : ℕ}
    (hk : 4 ≤ k) (hx : 1 ≤ x) (ht : 1 ≤ t) :
    let hD := admissibleDomain_nonempty_of_two hk hx ht
    StrictAntiOn (parametricDiscriminant k x t) (admissibleDomain k 2 x t) ∧
    (∀ n ∈ admissibleDomain k 2 x t, 0 ≤ parametricDiscriminant k x t n) ∧
    (IsLeast (parametricDiscriminant k x t '' admissibleDomain k 2 x t)
        (admissibleDomainInf k 2 x t hD) ∧
      0 ≤ admissibleDomainInf k 2 x t hD) ∧
    IsGreatest (parametricDiscriminant k x t '' admissibleDomain k 2 x t)
      (admissibleDomainBound k 2 x t hD) ∧
    (∀ n ∈ admissibleDomain k 2 x t,
      0 ≤ admissibleDomainInf k 2 x t hD ∧
      admissibleDomainInf k 2 x t hD ≤ parametricDiscriminant k x t n ∧
      parametricDiscriminant k x t n ≤ admissibleDomainBound k 2 x t hD) ∧
    (∀ n ∈ admissibleDomain k 2 x t,
      |parametricDiscriminant k x t n| ≤ admissibleDomainBound k 2 x t hD) :=
  convergence_and_boundedness_on_admissibleDomain hx ht
    (admissibleDomain_nonempty_of_two hk hx ht)

/-! ### Quadratic equivalence theorem, counterexamples, and repaired statements -/

/-- Explicit solution formula for direction `(2) ⇒ (1)` of the Quadratic Equivalence Theorem. -/
theorem isEgyptianThreeSol_of_eq_sq_parametricDiscriminant {k n x t m : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hx_bound : n / k + 1 ≤ x) (ht : 1 ≤ t)
    (hm : (m : ℤ) ^ 2 = parametricDiscriminant k x t n) :
    0 < t * (k * x - n) + m ∧ 0 < t * (k * x - n) - m ∧
      IsEgyptianThreeSol k n x (t * (k * x - n) + m) (t * (k * x - n) - m) := by
  have hk0 : 0 < k := hk
  have hkx_gt : n < k * x := by
    have := Nat.div_add_mod n k; have := Nat.mod_lt n hk0; nlinarith
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hsq_lt : (m : ℤ) ^ 2 < ((t : ℤ) * ((k : ℤ) * x - n)) ^ 2 := by
    rw [hm, parametricDiscriminant_def]
    have : (0 : ℤ) < 2 * n * x * t := by positivity
    linarith [mul_pow (t : ℤ) ((k : ℤ) * x - n) 2]
  have hm_lt : m < t * (k * x - n) := by
    have hpos_rhs : (0 : ℤ) ≤ (t : ℤ) * ((k : ℤ) * x - n) :=
      mul_nonneg (by positivity) (by omega)
    have hlt_int : (m : ℤ) < (t : ℤ) * ((k : ℤ) * x - n) := by nlinarith
    rw [show ((k : ℤ) * x - n) = ((k * x - n : ℕ) : ℤ) by omega] at hlt_int
    exact_mod_cast hlt_int
  let y := t * (k * x - n) + m
  let z := t * (k * x - n) - m
  have hy_pos : 0 < y := by dsimp [y]; omega
  have hz_pos : 0 < z := by dsimp [z]; omega
  refine ⟨hy_pos, hz_pos, ?_⟩
  rw [isEgyptianThreeSol_def]
  refine ⟨hn, hx1, hy_pos, hz_pos, ?_⟩
  have hsubZ : ((k * x - n : ℕ) : ℤ) = (k : ℤ) * x - n := by omega
  have hyZ : (y : ℤ) = (t : ℤ) * ((k : ℤ) * x - n) + m := by
    dsimp only [y]; rw [Nat.cast_add, Nat.cast_mul, hsubZ]
  have hzZ : (z : ℤ) = (t : ℤ) * ((k : ℤ) * x - n) - m := by
    dsimp [z]
    rw [show ((t * (k * x - n) - m : ℕ) : ℤ) = ((t * (k * x - n) : ℕ) : ℤ) - m by omega]
    push_cast; rw [hsubZ]
  have hprodZ : (y : ℤ) * z = 2 * n * x * t := by
    calc (y : ℤ) * z = ((t : ℤ) * ((k : ℤ) * x - n)) ^ 2 - (m : ℤ) ^ 2 := by
          rw [hyZ, hzZ]; ring
      _ = 2 * n * x * t := by rw [hm, parametricDiscriminant_def]; ring
  have hsumZ : (y : ℤ) + z = 2 * t * ((k : ℤ) * x - n) := by rw [hyZ, hzZ]; ring
  exact_mod_cast (calc (k : ℤ) * x * y * z
      = (k : ℤ) * x * (2 * n * x * t) := by rw [← hprodZ]; ring
    _ = n * ((y : ℤ) * z + x * ((y : ℤ) + z)) := by rw [hprodZ, hsumZ]; ring
    _ = n * (y * z + x * z + x * y) := by ring)

/-- Direction `(2) ⇒ (1)` of the Quadratic Equivalence Theorem using `IsSquare` in `ℤ`. -/
theorem isEgyptianThreeSol_of_isSquare_parametricDiscriminant {k n x t : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hx_bound : n / k + 1 ≤ x) (ht : 1 ≤ t)
    (hsq : IsSquare (parametricDiscriminant k x t n)) :
    ∃ m : ℕ, (m : ℤ) ^ 2 = parametricDiscriminant k x t n ∧
      IsEgyptianThreeSol k n x (t * (k * x - n) + m) (t * (k * x - n) - m) := by
  rcases hsq with ⟨r, hr⟩
  have hm : (r.natAbs : ℤ) ^ 2 = parametricDiscriminant k x t n := by
    rw [Int.natCast_natAbs, sq_abs, hr]; ring
  exact ⟨r.natAbs, hm,
    (isEgyptianThreeSol_of_eq_sq_parametricDiscriminant hk hn hx_bound ht hm).2.2⟩

/-- Explicit `Nat.sqrt` witness form of `(2) ⇒ (1)` of the Quadratic Equivalence Theorem,
setting $m = \sqrt{F_{x,t}^{(k)}(n)} \in \mathbb{N}$. -/
theorem isEgyptianThreeSol_of_isSquare_parametricDiscriminant_natSqrt {k n x t : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hx_bound : n / k + 1 ≤ x) (ht : 1 ≤ t)
    (hsq : IsSquare (parametricDiscriminant k x t n)) :
    let m := Nat.sqrt (parametricDiscriminant k x t n).toNat
    (m : ℤ) ^ 2 = parametricDiscriminant k x t n ∧
      0 < t * (k * x - n) + m ∧ 0 < t * (k * x - n) - m ∧
      IsEgyptianThreeSol k n x (t * (k * x - n) + m) (t * (k * x - n) - m) := by
  intro m
  obtain ⟨m₀, hm₀, _⟩ :=
    isEgyptianThreeSol_of_isSquare_parametricDiscriminant hk hn hx_bound ht hsq
  have htoNat : (parametricDiscriminant k x t n).toNat = m₀ * m₀ := by
    rw [← hm₀, sq, ← Nat.cast_mul, Int.toNat_natCast]
  have hm : (m : ℤ) ^ 2 = parametricDiscriminant k x t n := by
    rw [show m = m₀ by dsimp [m]; rw [htoNat, Nat.sqrt_eq], hm₀]
  obtain ⟨hy, hz, hsol⟩ := isEgyptianThreeSol_of_eq_sq_parametricDiscriminant hk hn hx_bound ht hm
  exact ⟨hm, hy, hz, hsol⟩

/-- Canonical `Nat.HasThreeTermEgyptianRep` conclusion from
`IsSquare (parametricDiscriminant k x t n)`. -/
theorem hasThreeTermEgyptianRep_of_isSquare_parametricDiscriminant {k n x t : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hx_bound : n / k + 1 ≤ x) (ht : 1 ≤ t)
    (hsq : IsSquare (parametricDiscriminant k x t n)) :
    PaperLib.Nat.HasThreeTermEgyptianRep k n :=
  (isEgyptianThreeSol_of_isSquare_parametricDiscriminant
    hk hn hx_bound ht hsq).choose_spec.2.hasThreeTermEgyptianRep

/-- Minimal counterexample to `(1) ⇒ (2)` for integer $t$: at $k = 4, n = 3, x = 2$,
$(y, z) = (2, 3)$ solves $\frac{4}{3} = \frac{1}{2} + \frac{1}{2} + \frac{1}{3}$, yet
$F_{2,t}^{(4)}(3) = 25t^2 - 12t$ is never a square for $t \ge 1$. -/
theorem quadraticEquivalence_small_counterexample :
    3 / 4 + 1 ≤ 2 ∧ IsEgyptianThreeSol 4 3 2 2 3 ∧
      ∀ t : ℕ, 1 ≤ t → ¬ IsSquare (parametricDiscriminant 4 2 t 3) := by
  refine ⟨by norm_num, by rw [isEgyptianThreeSol_def]; norm_num, ?_⟩
  intro t ht ⟨r, hr⟩
  rw [parametricDiscriminant_def, ← sq] at hr
  have hr2 : r ^ 2 = 25 * (t : ℤ) ^ 2 - 12 * t := by norm_num at hr; linarith
  have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hlo : (5 * (t : ℤ) - 2) ^ 2 < |r| ^ 2 := by rw [sq_abs]; nlinarith
  have hhi : |r| ^ 2 < (5 * (t : ℤ) - 1) ^ 2 := by rw [sq_abs]; nlinarith
  have hlt1 : 5 * (t : ℤ) - 2 < |r| := by by_contra! hle; nlinarith [abs_nonneg r]
  have hlt2 : |r| < 5 * (t : ℤ) - 1 := by by_contra! hle; nlinarith [abs_nonneg r]
  omega

private lemma isSquare_of_mul_sq_pos {a n r : ℤ} (hn : n ≠ 0) (h : n ^ 2 * a = r ^ 2) :
    IsSquare a := by
  let q : ℚ := (r : ℚ) / n
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hq_sq : q ^ 2 = (a : ℚ) := by
    have hQ : (n : ℚ) ^ 2 * a = r ^ 2 := by exact_mod_cast h
    dsimp [q]; field_simp; linarith
  have hnum_eq : q.num ^ 2 = a * (q.den : ℤ) ^ 2 := by
    exact_mod_cast (calc (q.num : ℚ) ^ 2 = (q * q.den) ^ 2 := by rw [Rat.mul_den_eq_num]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = (a : ℚ) * (q.den : ℚ) ^ 2 := by rw [hq_sq])
  have hdivZ : (q.den : ℤ) ^ 2 ∣ q.num ^ 2 := ⟨a, by linarith⟩
  have hdvd : (q.den : ℕ) ^ 2 ∣ q.num.natAbs ^ 2 :=
    Int.ofNat_dvd.mp (by simpa [Int.natCast_natAbs, sq_abs] using hdivZ)
  have hden1 : q.den = 1 := by
    have : q.den ^ 2 = 1 :=
      Nat.dvd_one.mp ((q.reduced.pow 2 2).symm.dvd_of_dvd_mul_left (by simpa using hdvd))
    nlinarith
  rw [hden1] at hnum_eq
  simp only [Nat.cast_one, one_pow, mul_one] at hnum_eq
  exact ⟨q.num, by rw [← sq]; exact hnum_eq.symm⟩

private lemma quadraticEquivalence_explicit_counterexample {k N₁ : ℕ} (hk : 4 ≤ k) :
    let n := (k - 1) * N₁ + (k - 2)
    N₁ ≤ n ∧ n / k + 1 ≤ n ∧ IsEgyptianThreeSol k n n (N₁ + 1) (n * (N₁ + 1)) ∧
      ∀ t : ℕ, 1 ≤ t → ¬ IsSquare (parametricDiscriminant k n t n) := by
  intro n
  have hn_ge : N₁ ≤ n := by
    have : 3 * N₁ ≤ (k - 1) * N₁ := Nat.mul_le_mul_right N₁ (by omega)
    dsimp [n]; omega
  refine ⟨hn_ge, by have : n / k < n := Nat.div_lt_self (by omega) (by omega); omega, ?_, ?_⟩
  · rw [isEgyptianThreeSol_def]
    have hn1 : 0 < n := by omega
    refine ⟨hn1, hn1, Nat.succ_pos _, Nat.mul_pos hn1 (Nat.succ_pos _), ?_⟩
    have hnZ : (n : ℤ) = ((k : ℤ) - 1) * N₁ + (k - 2) := by
      dsimp [n]; push_cast [show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
    exact_mod_cast (show (k : ℤ) * n * (N₁ + 1) * (n * (N₁ + 1)) =
        n * ((N₁ + 1) * (n * (N₁ + 1)) + n * (n * (N₁ + 1)) + n * (N₁ + 1)) by
      rw [hnZ]; ring)
  · intro t ht ⟨r, hr⟩
    rw [parametricDiscriminant_def] at hr
    obtain ⟨u, hu⟩ := isSquare_of_mul_sq_pos (by omega : (n : ℤ) ≠ 0)
      (by nlinarith [hr] : (n : ℤ) ^ 2 * (((k : ℤ) - 1) ^ 2 * (t : ℤ) ^ 2 - 2 * t) = r ^ 2)
    have hk3 : (3 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
    have hu2 : u ^ 2 = ((k : ℤ) - 1) ^ 2 * (t : ℤ) ^ 2 - 2 * t := by nlinarith [hu]
    have hlo : (((k : ℤ) - 1) * t - 1) ^ 2 < |u| ^ 2 := by rw [sq_abs, hu2]; nlinarith
    have hhi : |u| ^ 2 < (((k : ℤ) - 1) * t) ^ 2 := by rw [sq_abs, hu2]; nlinarith
    have hlt1 : ((k : ℤ) - 1) * t - 1 < |u| := by by_contra! hle; nlinarith [abs_nonneg u]
    have hlt2 : |u| < ((k : ℤ) - 1) * t := by by_contra! hle; nlinarith [abs_nonneg u]
    omega

/-- Sierpiński-case ($k = 5, N_1 = 11$) counterexample to `(1) ⇒ (2)` for integer $t$:
at $n = 47, x = 47$, $(y, z) = (12, 564)$ solves $\frac{5}{47} = \frac{1}{47} + \frac{1}{12} +
\frac{1}{564}$, yet $F_{47,t}^{(5)}(47)$ is never a square for $t \ge 1$. -/
theorem quadraticEquivalence_sierpinski_counterexample :
    11 ≤ 47 ∧ 47 / 5 + 1 ≤ 47 ∧ IsEgyptianThreeSol 5 47 47 12 564 ∧
      ∀ t : ℕ, 1 ≤ t → ¬ IsSquare (parametricDiscriminant 5 47 t 47) := by
  simpa using quadraticEquivalence_explicit_counterexample (k := 5) (N₁ := 11) (by decide)

/-- General counterexample family to `(1) ⇒ (2)` for **every** $k \ge 4$ and **every**
$N_1 \in \mathbb{N}$: $n = (k-1)N_1 + (k-2) \ge N_1$, $x = n$, $y = N_1 + 1$,
$z = n(N_1 + 1)$. -/
theorem quadraticEquivalence_forall_counterexample {k N₁ : ℕ} (hk : 4 ≤ k) :
    ∃ n x y z : ℕ, N₁ ≤ n ∧ n / k + 1 ≤ x ∧ IsEgyptianThreeSol k n x y z ∧
      ∀ t : ℕ, 1 ≤ t → ¬ IsSquare (parametricDiscriminant k x t n) := by
  obtain ⟨h1, h2, h3, h4⟩ := quadraticEquivalence_explicit_counterexample hk (N₁ := N₁)
  exact ⟨(k - 1) * N₁ + (k - 2), (k - 1) * N₁ + (k - 2), N₁ + 1,
    ((k - 1) * N₁ + (k - 2)) * (N₁ + 1), h1, h2, h3, h4⟩

/-- Formal disproof of the unqualified `(1) ⇒ (2)` equivalence for any $k \ge 4$ and
$N_1 \in \mathbb{N}$. -/
theorem not_quadraticEquivalence_of_ge_four {k N₁ : ℕ} (hk : 4 ≤ k) :
    ¬ (∀ n x : ℕ, N₁ ≤ n → 1 ≤ x → n / k + 1 ≤ x →
      ((∃ y z : ℕ, IsEgyptianThreeSol k n x y z) ↔
        (∃ t : ℕ, 1 ≤ t ∧ IsSquare (parametricDiscriminant k x t n)))) := by
  intro h
  obtain ⟨n, x, y, z, hnN₁, hxb, hsol, hno⟩ :=
    quadraticEquivalence_forall_counterexample hk (N₁ := N₁)
  obtain ⟨t, ht, hsq⟩ := (h n x hnN₁ hsol.2.1 hxb).mp ⟨y, z, hsol⟩
  exact hno t ht hsq

/-- Formal disproof showing that for every $k \ge 4$, no threshold $N_1 \ge 2$ makes the
unqualified integer-$t$ quadratic equivalence hold for all $n \ge N_1$ and
$x \ge \lfloor n/k \rfloor + 1$. -/
theorem not_exists_threshold_quadraticEquivalence {k : ℕ} (hk : 4 ≤ k) :
    ¬ (∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n x : ℕ, N₁ ≤ n → 1 ≤ x → n / k + 1 ≤ x →
      ((∃ y z : ℕ, IsEgyptianThreeSol k n x y z) ↔
        (∃ t : ℕ, 1 ≤ t ∧ IsSquare (parametricDiscriminant k x t n)))) :=
  fun ⟨N₁, _, h⟩ ↦ not_quadraticEquivalence_of_ge_four (N₁ := N₁) hk h

/-- Non-vacuity witness showing that the standing hypotheses of the Quadratic Equivalence Theorem
are jointly satisfiable ($k = 4, N_1 = 2, n = 2, x = 1, y = 2, z = 2, t = 1$). -/
theorem quadraticEquivalence_standing_hypotheses_nonvacuous :
    ∃ k N₁ n x y z t : ℕ, 4 ≤ k ∧ 2 ≤ N₁ ∧ N₁ ≤ n ∧ 1 ≤ x ∧ n / k + 1 ≤ x ∧
      IsEgyptianThreeSol k n x y z ∧ 1 ≤ t ∧ IsSquare (parametricDiscriminant k x t n) :=
  ⟨4, 2, 2, 1, 2, 2, 1, by decide, by decide, by decide, by decide, by decide,
    by rw [isEgyptianThreeSol_def]; norm_num, by decide,
    ⟨0, by rw [parametricDiscriminant_def]; norm_num⟩⟩

/-- Repaired Quadratic Equivalence Theorem over $t \in \mathbb{N}^*$ with divisibility condition
$2(kx - n) \mid (y + z)$. -/
theorem exists_t_isSquare_parametricDiscriminant_iff {k n x : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hx_bound : n / k + 1 ≤ x) :
    (∃ t : ℕ, 1 ≤ t ∧ IsSquare (parametricDiscriminant k x t n)) ↔
      (∃ y z : ℕ, IsEgyptianThreeSol k n x y z ∧ 2 * (k * x - n) ∣ (y + z)) := by
  have hk0 : 0 < k := hk
  have hkx_gt : n < k * x := by
    have := Nat.div_add_mod n k; have := Nat.mod_lt n hk0; nlinarith
  constructor
  · rintro ⟨t, ht, hsq⟩
    obtain ⟨m, hm, hsol⟩ :=
      isEgyptianThreeSol_of_isSquare_parametricDiscriminant hk hn hx_bound ht hsq
    refine ⟨t * (k * x - n) + m, t * (k * x - n) - m, hsol, ⟨t, ?_⟩⟩
    have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hsq_lt : (m : ℤ) ^ 2 < ((t : ℤ) * ((k : ℤ) * x - n)) ^ 2 := by
      rw [hm, parametricDiscriminant_def]
      have : (0 : ℤ) < 2 * n * x * t := by positivity
      linarith [mul_pow (t : ℤ) ((k : ℤ) * x - n) 2]
    have hpos : (0 : ℤ) ≤ (t : ℤ) * ((k : ℤ) * x - n) := mul_nonneg (by positivity) (by omega)
    have hltZ : (m : ℤ) < (t : ℤ) * ((k : ℤ) * x - n) := by nlinarith
    rw [show ((k : ℤ) * x - n) = ((k * x - n : ℕ) : ℤ) by omega] at hltZ
    have hm_le : m ≤ t * (k * x - n) := by exact_mod_cast hltZ.le
    have htwice : 2 * (k * x - n) * t = t * (k * x - n) + t * (k * x - n) := by ring
    omega
  · rintro ⟨y, z, hsol, t, hdiv⟩
    have hkx0 : 0 < k * x - n := by omega
    have ht1 : 1 ≤ t := by
      by_contra! ht0; rw [show t = 0 by omega, mul_zero] at hdiv
      have := hsol.2.2.1; omega
    refine ⟨t, ht1, ?_⟩
    rw [isEgyptianThreeSol_def] at hsol
    have hclearedZ : (k : ℤ) * x * y * z = n * (y * z + x * z + x * y) := by
      exact_mod_cast hsol.2.2.2.2
    have hdivZ : (y : ℤ) + z = 2 * ((k : ℤ) * x - n) * t := by
      have : (y : ℤ) + z = 2 * ((k * x - n : ℕ) : ℤ) * t := by exact_mod_cast hdiv
      rwa [show ((k * x - n : ℕ) : ℤ) = (k : ℤ) * x - n by omega] at this
    have hprodZ : (y : ℤ) * z = 2 * n * x * t := by
      have h0 : ((k : ℤ) * x - n) * ((y : ℤ) * z - 2 * n * x * t) = 0 := by
        calc ((k : ℤ) * x - n) * ((y : ℤ) * z - 2 * n * x * t)
            = ((k : ℤ) * x * y * z - n * (y * z + x * z + x * y)) +
                n * x * ((y : ℤ) + z - 2 * ((k : ℤ) * x - n) * t) := by ring
          _ = 0 := by rw [hclearedZ, hdivZ]; ring
      rcases mul_eq_zero.mp h0 with _ | hdiff
      · exfalso; omega
      · linarith
    refine ⟨(y : ℤ) - (t : ℤ) * ((k : ℤ) * x - n), ?_⟩
    rw [parametricDiscriminant_def]
    calc (t : ℤ) ^ 2 * ((k : ℤ) * x - n) ^ 2 - 2 * n * x * t
        = (t : ℤ) ^ 2 * ((k : ℤ) * x - n) ^ 2 - y * z := by rw [hprodZ]
      _ = ((y : ℤ) - (t : ℤ) * ((k : ℤ) * x - n)) ^ 2 -
          y * ((y : ℤ) + z - 2 * ((k : ℤ) * x - n) * t) := by ring
      _ = ((y : ℤ) - (t : ℤ) * ((k : ℤ) * x - n)) *
            ((y : ℤ) - (t : ℤ) * ((k : ℤ) * x - n)) := by rw [hdivZ]; ring

/-- Rational-$t$ parametrization (`main.tex`, Remark at `lines 331–335`): for any
solution $(x, y, z)$ with $n < kx$, $t = \frac{y + z}{2(kx - n)} \in \mathbb{Q}_{>0}$ satisfies
$t^2(kx - n)^2 - 2nxt = m^2$ with $m = |y - z|/2$. -/
theorem exists_rat_t_quadraticEquivalence {k n x y z : ℕ}
    (hsol : IsEgyptianThreeSol k n x y z) (hkx : n < k * x) :
    let t : ℚ := ((y : ℚ) + z) / (2 * ((k : ℚ) * x - n))
    let m : ℚ := |(y : ℚ) - z| / 2
    0 < t ∧ t ^ 2 * ((k : ℚ) * x - n) ^ 2 - 2 * n * x * t = m ^ 2 ∧
      (y : ℚ) = t * ((k : ℚ) * x - n) + ((y : ℚ) - z) / 2 ∧
      (z : ℚ) = t * ((k : ℚ) * x - n) - ((y : ℚ) - z) / 2 := by
  intro t m
  have hy0 : (0 : ℚ) < y := Nat.cast_pos.mpr hsol.2.2.1
  have hz0 : (0 : ℚ) < z := Nat.cast_pos.mpr hsol.2.2.2.1
  have hkx0 : (0 : ℚ) < (k : ℚ) * x - n := by
    have : (n : ℚ) < (k : ℚ) * x := by exact_mod_cast hkx
    linarith
  have ht_pos : 0 < t := div_pos (add_pos hy0 hz0) (by positivity)
  have hcleQ : (k : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by
    exact_mod_cast ((isEgyptianThreeSol_def k n x y z).mp hsol).2.2.2.2
  have hyz_t : t * ((k : ℚ) * x - n) = ((y : ℚ) + z) / 2 := by dsimp [t]; field_simp
  have hprod : (y : ℚ) * z = 2 * n * x * t := by
    have h1 : ((k : ℚ) * x - n) * ((y : ℚ) * z) = n * x * (y + z) := by linarith
    have h2 : ((k : ℚ) * x - n) * (2 * n * x * t) = n * x * (y + z) := by
      calc ((k : ℚ) * x - n) * (2 * n * x * t)
          = 2 * n * x * (t * ((k : ℚ) * x - n)) := by ring
        _ = n * x * (y + z) := by rw [hyz_t]; ring
    exact mul_left_cancel₀ hkx0.ne' (h1.trans h2.symm)
  refine ⟨ht_pos, ?_, by rw [hyz_t]; ring, by rw [hyz_t]; ring⟩
  have hm_sq : m ^ 2 = ((y : ℚ) - z) ^ 2 / 4 := by dsimp [m]; rw [div_pow, sq_abs]; norm_num
  rw [hm_sq]
  calc t ^ 2 * ((k : ℚ) * x - n) ^ 2 - 2 * n * x * t
      = (t * ((k : ℚ) * x - n)) ^ 2 - (y : ℚ) * z := by rw [← hprod]; ring
    _ = ((y : ℚ) - z) ^ 2 / 4 := by rw [hyz_t]; ring

/-- Lower threshold bound (`main.tex`, Remark at `line 335`): for $n < k/3$, no three-term
Egyptian fraction decomposition exists. -/
theorem not_hasThreeTermEgyptianRep_of_lt_div_three {k n : ℕ}
    (hlt : (n : ℚ) < (k : ℚ) / 3) : ¬ ∃ x y z : ℕ, IsEgyptianThreeSol k n x y z := by
  rw [← hasThreeTermEgyptianRep_iff_exists_isEgyptianThreeSol]
  have h3 : 3 * n < k := by
    have hq : (3 : ℚ) * n < k := by linarith
    exact_mod_cast hq
  exact PaperLib.Nat.not_hasThreeTermEgyptianRep_of_three_mul_lt h3

private lemma hasThreeTermEgyptianRep_of_parametric_rat {k n x y z : ℕ} {t m : ℚ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hxb : n / k + 1 ≤ x) (ht : 0 < t)
    (hdisc : t ^ 2 * ((k : ℚ) * x - n) ^ 2 - 2 * n * x * t = m ^ 2)
    (hy : (y : ℚ) = t * ((k : ℚ) * x - n) + m)
    (hz : (z : ℚ) = t * ((k : ℚ) * x - n) - m) :
    PaperLib.Nat.HasThreeTermEgyptianRep k n := by
  have hkx : n < k * x := by
    have := Nat.div_add_mod n k; have := Nat.mod_lt n hk; nlinarith
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hyzQ : (y : ℚ) * z = 2 * n * x * t := by
    calc (y : ℚ) * z = (t * ((k : ℚ) * x - n)) ^ 2 - m ^ 2 := by rw [hy, hz]; ring
      _ = 2 * n * x * t := by rw [← hdisc]; ring
  have hyz_posQ : (0 : ℚ) < (y : ℚ) * z := by
    rw [hyzQ]
    have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hxQ : (0 : ℚ) < x := Nat.cast_pos.mpr hx0
    positivity
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hyz_posQ)
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; simp at hyz_posQ)
  have hsumQ : (y : ℚ) + z = 2 * t * ((k : ℚ) * x - n) := by rw [hy, hz]; ring
  exact PaperLib.Nat.hasThreeTermEgyptianRep_of_eq x y z hn hx0 hy0 hz0 (Nat.cast_injective (by
    push_cast
    calc (k : ℚ) * x * y * z = (k : ℚ) * x * (2 * n * x * t) := by rw [← hyzQ]; ring
      _ = n * ((y : ℚ) * z + x * ((y : ℚ) + z)) := by rw [hyzQ, hsumQ]; ring
      _ = n * (y * z + x * z + x * y) := by ring :
    ((k * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ)))

/-- Reduction of `Nat.ErdosStrausConjecture` ($k = 4$) to the rational-$t$ parametric
discriminant representation (`main.tex`, `lines 331–342`). -/
theorem erdosStrausConjecture_of_parametric_rat
    (h : ∀ n : ℕ, 2 ≤ n →
      ∃ x y z : ℕ, ∃ t m : ℚ, n / 4 + 1 ≤ x ∧ 0 < t ∧
        t ^ 2 * ((4 : ℚ) * x - n) ^ 2 - 2 * n * x * t = m ^ 2 ∧
        (y : ℚ) = t * ((4 : ℚ) * x - n) + m ∧
        (z : ℚ) = t * ((4 : ℚ) * x - n) - m) :
    PaperLib.Nat.ErdosStrausConjecture := by
  rw [PaperLib.Nat.erdosStrausConjecture_iff_hasThreeTermEgyptianRep]
  intro n hn
  obtain ⟨x, y, z, t, m, hxb, ht, hdisc, hy, hz⟩ := h n hn
  exact hasThreeTermEgyptianRep_of_parametric_rat (by decide) (by omega) hxb ht hdisc hy hz

/-- Reduction of `Nat.SierpinskiConjecture` ($k = 5$) to the rational-$t$ parametric
discriminant representation (`main.tex`, `lines 331–342`). -/
theorem sierpinskiConjecture_of_parametric_rat
    (h : ∀ n : ℕ, 2 ≤ n →
      ∃ x y z : ℕ, ∃ t m : ℚ, n / 5 + 1 ≤ x ∧ 0 < t ∧
        t ^ 2 * ((5 : ℚ) * x - n) ^ 2 - 2 * n * x * t = m ^ 2 ∧
        (y : ℚ) = t * ((5 : ℚ) * x - n) + m ∧
        (z : ℚ) = t * ((5 : ℚ) * x - n) - m) :
    PaperLib.Nat.SierpinskiConjecture := by
  rw [PaperLib.Nat.sierpinskiConjecture_iff]
  intro n hn
  obtain ⟨x, y, z, t, m, hxb, ht, hdisc, hy, hz⟩ := h n hn
  exact hasThreeTermEgyptianRep_of_parametric_rat (by decide) (by omega) hxb ht hdisc hy hz

/-- Reduction of `Nat.SchinzelEgyptianConjecture` ($k \ge 4$) to the rational-$t$ parametric
discriminant representation (`main.tex`, `lines 331–342`). -/
theorem schinzelEgyptianConjecture_of_parametric_rat
    (h : ∀ k : ℕ, 4 ≤ k → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ x y z : ℕ, ∃ t m : ℚ, n / k + 1 ≤ x ∧ 0 < t ∧
        t ^ 2 * ((k : ℚ) * x - n) ^ 2 - 2 * n * x * t = m ^ 2 ∧
        (y : ℚ) = t * ((k : ℚ) * x - n) + m ∧
        (z : ℚ) = t * ((k : ℚ) * x - n) - m) :
    PaperLib.Nat.SchinzelEgyptianConjecture := by
  rw [PaperLib.Nat.schinzelEgyptianConjecture_iff]
  intro k hk
  obtain ⟨N₀, _, hn_prop⟩ := h k hk
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨x, y, z, t, m, hxb, ht, hdisc, hy, hz⟩ := hn_prop n hn
  exact hasThreeTermEgyptianRep_of_parametric_rat (by omega) (by omega) hxb ht hdisc hy hz

/-! ### Zero Lemma -/

/-- **Zero Lemma** (`main.tex`, `lines 344–360`): if $x, t \ge 1$ and
$n_0 \in \mathcal{D}_{x,t}^{(k)}$ satisfies $F_{x,t}^{(k)}(n_0) = 0$, then $n_0$ is the greatest
element of $\mathcal{D}_{x,t}^{(k)}$. -/
theorem isGreatest_of_parametricDiscriminant_eq_zero {k N₁ x t n₀ : ℕ}
    (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hn₀ : n₀ ∈ admissibleDomain k N₁ x t) (hzero : parametricDiscriminant k x t n₀ = 0) :
    IsGreatest (admissibleDomain k N₁ x t) n₀ := by
  refine ⟨hn₀, fun n hn ↦ ?_⟩
  by_contra! hgt
  have hlt := parametricDiscriminant_lt_of_mem_admissibleDomain hx ht hn hn₀ hgt
  have hge := parametricDiscriminant_nonneg_of_mem_admissibleDomain hn
  linarith

/-- Corollary of the Zero Lemma: if $x, t \ge 1$ and $F_{x,t}^{(k)}(n_0) = 0$ for some
$n_0 \in \mathcal{D}_{x,t}^{(k)}$, then $\max \mathcal{D}_{x,t}^{(k)} = n_0$. -/
theorem admissibleDomainMax_eq_of_parametricDiscriminant_eq_zero {k N₁ x t n₀ : ℕ}
    (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hn₀ : n₀ ∈ admissibleDomain k N₁ x t) (hzero : parametricDiscriminant k x t n₀ = 0) :
    admissibleDomainMax k N₁ x t ⟨n₀, hn₀⟩ = n₀ := by
  have hgr := isGreatest_of_parametricDiscriminant_eq_zero hx ht hn₀ hzero
  exact le_antisymm (hgr.2 (admissibleDomainMax_mem ⟨n₀, hn₀⟩))
    (le_admissibleDomainMax ⟨n₀, hn₀⟩ hn₀)

/-- Corollary of the Zero Lemma: if $x, t \ge 1$ and $F_{x,t}^{(k)}(n_0) = 0$ for some
$n_0 \in \mathcal{D}_{x,t}^{(k)}$, then $L_{x,t} = 0$. -/
theorem admissibleDomainInf_eq_zero_of_parametricDiscriminant_eq_zero {k N₁ x t n₀ : ℕ}
    (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hn₀ : n₀ ∈ admissibleDomain k N₁ x t) (hzero : parametricDiscriminant k x t n₀ = 0) :
    admissibleDomainInf k N₁ x t ⟨n₀, hn₀⟩ = 0 := by
  have hD : (admissibleDomain k N₁ x t).Nonempty := ⟨n₀, hn₀⟩
  rw [admissibleDomainInf_eq_parametricDiscriminant_max hD,
    admissibleDomainMax_eq_of_parametricDiscriminant_eq_zero hx ht hn₀ hzero, hzero]

/-- Membership criterion for zero-discriminant points: if $N_1 \le n_0 < kx$, $t \ge 1$, and
$F_{x,t}^{(k)}(n_0) = 0$, then $n_0 \in \mathcal{D}_{x,t}^{(k)}$. -/
theorem mem_admissibleDomain_of_parametricDiscriminant_eq_zero {k N₁ x t n₀ : ℕ}
    (hN₁ : N₁ ≤ n₀) (hn₀ : n₀ < k * x) (ht : 1 ≤ t)
    (hzero : parametricDiscriminant k x t n₀ = 0) :
    n₀ ∈ admissibleDomain k N₁ x t := by
  rw [mem_admissibleDomain_iff_nat]
  exact ⟨hN₁, hn₀, (parametricDiscriminant_eq_zero_iff hn₀.le ht).mp hzero |>.ge⟩

/-- Intended-domain witness for Proposition 1, Proposition 2, and the Zero Lemma at
$k = 4, N_1 = 2, x = 2, t = 1$. -/
theorem admissibleDomain_witness_4_2_2_1 :
    2 ∈ admissibleDomain 4 2 2 1 ∧ 4 ∈ admissibleDomain 4 2 2 1 ∧
      parametricDiscriminant 4 2 1 4 = 0 ∧
      IsGreatest (admissibleDomain 4 2 2 1) 4 := by
  have h2 : 2 ∈ admissibleDomain 4 2 2 1 :=
    two_mem_admissibleDomain_of_two (by decide) (by decide) (by decide)
  have h4 : 4 ∈ admissibleDomain 4 2 2 1 :=
    mem_admissibleDomain_of_parametricDiscriminant_eq_zero (by decide) (by decide) (by decide)
      (by rw [parametricDiscriminant_def]; norm_num)
  have hF : parametricDiscriminant 4 2 1 4 = 0 := by rw [parametricDiscriminant_def]; norm_num
  exact ⟨h2, h4, hF, isGreatest_of_parametricDiscriminant_eq_zero (by decide) (by decide) h4 hF⟩

end Papers.arxiv_2602_20036
