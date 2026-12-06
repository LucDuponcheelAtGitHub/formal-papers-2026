module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Finite-Support Constant $\rho(k)$ for the Identically Distributed Efron--Stein Inequality

Formalizes the finite-support constant $\rho(k)$, its spectral trigonometric inequality, its
unconditional upper bound $\rho(k) \le \max_i k_i / 2$, and special-value and concrete non-vacuity
checks from `Efron-Stein.tex` (*The Efron-Stein inequality for
identically distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388`).

## Main declarations

* `Papers.arxiv_2605_05388.rhoRatio`, `Papers.arxiv_2605_05388.rhoRatio_def`,
  `Papers.arxiv_2605_05388.rhoRatio_nonneg`, `Papers.arxiv_2605_05388.rhoRatio_zero_right`,
  `Papers.arxiv_2605_05388.rhoRatio_fin_zero`, `Papers.arxiv_2605_05388.rhoRatio_single`:
  the trigonometric ratio
  $\sin^2(\sum_i \pi u_i / m_i) / \sum_i \sin^2(\pi u_i / m_i)$ and its basic properties.
* `Papers.arxiv_2605_05388.rhoDom`, `Papers.arxiv_2605_05388.rhoDom_def`,
  `Papers.arxiv_2605_05388.mem_rhoDom_iff`,
  `Papers.arxiv_2605_05388.rhoDom_nonempty_of_one_le`,
  `Papers.arxiv_2605_05388.rhoDom_nonempty_iff`, `Papers.arxiv_2605_05388.rhoDom_mono`:
  the finite search domain of pairs $(m, u)$ satisfying $1 \le m_i \le k_i$ and $0 \le u_i < m_i$.
* `Papers.arxiv_2605_05388.rhoConst`, `Papers.arxiv_2605_05388.rhoConst_def`,
  `Papers.arxiv_2605_05388.rhoConst_of_nonempty`,
  `Papers.arxiv_2605_05388.rhoConst_eq_sup'`, `Papers.arxiv_2605_05388.rhoConst_fin_zero`,
  `Papers.arxiv_2605_05388.rhoConst_nonneg`,
  `Papers.arxiv_2605_05388.rhoRatio_le_rhoConst_of_mem`,
  `Papers.arxiv_2605_05388.rhoRatio_le_rhoConst`,
  `Papers.arxiv_2605_05388.rhoConst_eq_sSup`, `Papers.arxiv_2605_05388.rhoConst_mono`:
  the finite-support constant $\rho(k)$, its characterization as a supremum, and monotonicity.
* `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_mul_sum`,
  `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_self_mul_sum`,
  `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_mul_sum_fin`,
  `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_self_mul_sum_fin`:
  $\sin^2(\sum_i \pi u_i / m_i) \le \rho(k) \sum_i \sin^2(\pi u_i / m_i)$
  and its specializations to $k = m$ and `Fin (m i)` coordinates.
* `Papers.arxiv_2605_05388.abs_sin_sum_le_sum_abs_sin`,
  `Papers.arxiv_2605_05388.rhoConst_le_sup_div_two`:
  the triangle inequality for $\sin$ of finite sums and the unconditional upper bound
  $\rho(k) \le \max_i k_i / 2$.
* `Papers.arxiv_2605_05388.rhoConst_eq_zero_of_le_one`,
  `Papers.arxiv_2605_05388.rhoConst_one`,
  `Papers.arxiv_2605_05388.rhoConst_const_two_eq_one`,
  `Papers.arxiv_2605_05388.rhoConst_two_three_bounds`,
  `Papers.arxiv_2605_05388.rhoRatio_six_six_one_one`,
  `Papers.arxiv_2605_05388.rhoConst_six_six_bounds`:
  exact values for $k_i \le 1$ and $k \equiv 2$ together with concrete witnesses.

## Source correspondence

* `Efron-Stein.tex` (`\section*{Finite support case}`,
  lines 135--157 and 188--194):
  - Definition of $\rho(k)$ (lines 137--142): `Papers.arxiv_2605_05388.rhoRatio`,
    `Papers.arxiv_2605_05388.rhoDom`, `Papers.arxiv_2605_05388.rhoConst`,
    `Papers.arxiv_2605_05388.rhoConst_eq_sSup`.
  - Upper bound lemma $\rho(k) \le \max_i k_i / 2$ (lines 144--157):
    `Papers.arxiv_2605_05388.abs_sin_sum_le_sum_abs_sin`,
    `Papers.arxiv_2605_05388.rhoConst_le_sup_div_two`.
  - Trigonometric spectral inequality (lines 188--194):
    `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_mul_sum`,
    `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_self_mul_sum`,
    `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_mul_sum_fin`,
    `Papers.arxiv_2605_05388.sin_sum_sq_le_rhoConst_self_mul_sum_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open scoped BigOperators

/-! ### 1. Trigonometric Ratio, Finite Domain, and Constant $\rho(k)$ -/

section Definition

/-- The trigonometric ratio
$\sin^2(\sum_i \pi u_i / m_i) / \sum_i \sin^2(\pi u_i / m_i)$ appearing in the finite-support
Efron--Stein constant $\rho(k)$. By Lean division totalization, when the denominator vanishes
(e.g., when $u = 0$), the ratio equals $0$. -/
@[nolint defsWithUnderscore]
noncomputable def rhoRatio {n : ℕ} (m u : Fin n → ℕ) : ℝ :=
  Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 /
    ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2

/-- Definitional expansion of `rhoRatio`. -/
theorem rhoRatio_def {n : ℕ} (m u : Fin n → ℕ) :
    rhoRatio m u = Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 /
      ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by rfl

/-- The trigonometric ratio `rhoRatio m u` is always nonnegative. -/
theorem rhoRatio_nonneg {n : ℕ} (m u : Fin n → ℕ) : 0 ≤ rhoRatio m u := by
  rw [rhoRatio_def]
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Evaluating `rhoRatio` at `u = 0` yields `0`. -/
@[simp, grind =]
theorem rhoRatio_zero_right {n : ℕ} (m : Fin n → ℕ) : rhoRatio m 0 = 0 := by
  simp [rhoRatio_def]

/-- Evaluating `rhoRatio` on `Fin 0` yields `0`. -/
@[simp, grind =]
theorem rhoRatio_fin_zero (m u : Fin 0 → ℕ) : rhoRatio m u = 0 := by
  simp [rhoRatio_def]

/-- When `u` is supported at a single coordinate `i₀` with `1 ≤ v < m i₀`, `rhoRatio` equals `1`. -/
theorem rhoRatio_single {n : ℕ} (m : Fin n → ℕ) {i₀ : Fin n} {v : ℕ}
    (hv1 : 1 ≤ v) (hv2 : v < m i₀) : rhoRatio m (Pi.single i₀ v) = 1 := by
  classical
  rw [rhoRatio_def]
  have hterm : ∀ i : Fin n,
      Real.pi * ((Pi.single i₀ v : Fin n → ℕ) i : ℝ) / (m i : ℝ) =
        if i = i₀ then Real.pi * (v : ℝ) / (m i₀ : ℝ) else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  have hsum_arg :
      ∑ i : Fin n, Real.pi * ((Pi.single i₀ v : Fin n → ℕ) i : ℝ) / (m i : ℝ) =
        Real.pi * (v : ℝ) / (m i₀ : ℝ) := by
    simp [hterm]
  have hsum_den :
      ∑ i : Fin n, Real.sin (Real.pi * ((Pi.single i₀ v : Fin n → ℕ) i : ℝ) / (m i : ℝ)) ^ 2 =
        Real.sin (Real.pi * (v : ℝ) / (m i₀ : ℝ)) ^ 2 := by
    simp only [hterm, apply_ite (fun x ↦ Real.sin x ^ 2), Real.sin_zero, zero_pow two_ne_zero]
    simp
  have hm0 : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le v) hv2)
  have harg_pos : 0 < Real.pi * (v : ℝ) / (m i₀ : ℝ) :=
    div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hv1)) hm0
  have harg_lt : Real.pi * (v : ℝ) / (m i₀ : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm0]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hv2) Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi * (v : ℝ) / (m i₀ : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  rw [hsum_arg, hsum_den, div_self (pow_ne_zero 2 hsin_pos.ne')]

private lemma sum_sin_sq_pos_of_ne_zero {n : ℕ} {m u : Fin n → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hu : ∀ i, u i < m i) (hne : u ≠ 0) :
    0 < ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hm0 : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (hm i₀)
  have hu0 : 0 < u i₀ := Nat.pos_of_ne_zero hi₀
  have harg_pos : 0 < Real.pi * (u i₀ : ℝ) / (m i₀ : ℝ) :=
    div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hu0)) hm0
  have harg_lt : Real.pi * (u i₀ : ℝ) / (m i₀ : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm0]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hu i₀)) Real.pi_pos
  have hterm_pos : 0 < Real.sin (Real.pi * (u i₀ : ℝ) / (m i₀ : ℝ)) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun i ↦ Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

/-- The finite domain of valid parameter pairs `(m, u)` for `k : Fin n → ℕ`, consisting of all
pairs with `∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i`. -/
@[nolint defsWithUnderscore]
def rhoDom {n : ℕ} (k : Fin n → ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (Fintype.piFinset (fun i ↦ Finset.Icc 1 (k i)) ×ˢ
    Fintype.piFinset (fun i ↦ Finset.range (k i))).filter
    (fun p ↦ ∀ i, p.2 i < p.1 i)

/-- Definitional expansion of `rhoDom`. -/
theorem rhoDom_def {n : ℕ} (k : Fin n → ℕ) :
    rhoDom k =
      (Fintype.piFinset (fun i ↦ Finset.Icc 1 (k i)) ×ˢ
        Fintype.piFinset (fun i ↦ Finset.range (k i))).filter
        (fun p ↦ ∀ i, p.2 i < p.1 i) := by rfl

/-- Membership characterization for `rhoDom k`. -/
@[simp, grind =]
theorem mem_rhoDom_iff {n : ℕ} {k : Fin n → ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ rhoDom k ↔ ∀ i, 1 ≤ p.1 i ∧ p.1 i ≤ k i ∧ p.2 i < p.1 i := by
  rw [rhoDom_def]
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨hm, _⟩, hlt⟩ i
    exact ⟨(hm i).1, (hm i).2, hlt i⟩
  · intro h
    refine ⟨⟨fun i ↦ ⟨(h i).1, (h i).2.1⟩, fun i ↦ ?_⟩, fun i ↦ (h i).2.2⟩
    exact lt_of_lt_of_le (h i).2.2 (h i).2.1

/-- If `∀ i, 1 ≤ k i`, then `rhoDom k` is nonempty (witnessed by `m = fun _ ↦ 1`, `u = 0`). -/
theorem rhoDom_nonempty_of_one_le {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    (rhoDom k).Nonempty := by
  refine ⟨(fun _ ↦ 1, fun _ ↦ 0), mem_rhoDom_iff.mpr fun i ↦ ?_⟩
  exact ⟨le_rfl, hk i, Nat.zero_lt_one⟩

/-- `rhoDom k` is nonempty if and only if `1 ≤ k i` for all `i`. -/
@[simp, grind =]
theorem rhoDom_nonempty_iff {n : ℕ} {k : Fin n → ℕ} :
    (rhoDom k).Nonempty ↔ ∀ i, 1 ≤ k i := by
  constructor
  · rintro ⟨p, hp⟩ i
    have h := (mem_rhoDom_iff.mp hp) i
    exact h.1.trans h.2.1
  · exact rhoDom_nonempty_of_one_le

/-- `rhoDom` is monotone in `k`. -/
theorem rhoDom_mono {n : ℕ} {m k : Fin n → ℕ} (hmk : ∀ i, m i ≤ k i) :
    rhoDom m ⊆ rhoDom k := by
  intro p hp
  rw [mem_rhoDom_iff] at hp ⊢
  intro i
  exact ⟨(hp i).1, (hp i).2.1.trans (hmk i), (hp i).2.2⟩

/-- The finite-support Efron--Stein constant $\rho(k)$, defined as the maximum of `rhoRatio m u`
over `(m, u) ∈ rhoDom k` (and `0` if `rhoDom k` is empty). -/
@[nolint defsWithUnderscore]
noncomputable def rhoConst {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  if h : (rhoDom k).Nonempty then (rhoDom k).sup' h (fun p ↦ rhoRatio p.1 p.2) else 0

/-- Definitional expansion of `rhoConst`. -/
theorem rhoConst_def {n : ℕ} (k : Fin n → ℕ) :
    rhoConst k =
      if h : (rhoDom k).Nonempty then (rhoDom k).sup' h (fun p ↦ rhoRatio p.1 p.2) else 0 := by
  rfl

/-- When `(rhoDom k).Nonempty`, `rhoConst k` equals the `Finset.sup'` over `rhoDom k`. -/
theorem rhoConst_of_nonempty {n : ℕ} {k : Fin n → ℕ} (h : (rhoDom k).Nonempty) :
    rhoConst k = (rhoDom k).sup' h (fun p ↦ rhoRatio p.1 p.2) := by
  rw [rhoConst_def, dite_eq_left h]

/-- When `∀ i, 1 ≤ k i`, `rhoConst k` equals `Finset.sup'` over `rhoDom k`. -/
theorem rhoConst_eq_sup' {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    rhoConst k = (rhoDom k).sup' (rhoDom_nonempty_of_one_le hk) (fun p ↦ rhoRatio p.1 p.2) :=
  rhoConst_of_nonempty (rhoDom_nonempty_of_one_le hk)

/-- On `Fin 0`, `rhoConst k` equals `0`. -/
@[simp, grind =]
theorem rhoConst_fin_zero (k : Fin 0 → ℕ) : rhoConst k = 0 := by
  have hne : (rhoDom k).Nonempty := rhoDom_nonempty_of_one_le fun i ↦ Fin.elim0 i
  rw [rhoConst_of_nonempty hne]
  exact Finset.sup'_eq_of_forall hne _ fun p _ ↦ rhoRatio_fin_zero p.1 p.2

/-- The constant `rhoConst k` is always nonnegative. -/
theorem rhoConst_nonneg {n : ℕ} (k : Fin n → ℕ) : 0 ≤ rhoConst k := by
  by_cases h : (rhoDom k).Nonempty
  · rw [rhoConst_of_nonempty h, Finset.le_sup'_iff]
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp, rhoRatio_nonneg p.1 p.2⟩
  · rw [rhoConst_def, dite_eq_right h]

/-- For every `(m, u) ∈ rhoDom k`, `rhoRatio m u ≤ rhoConst k`. -/
theorem rhoRatio_le_rhoConst_of_mem {n : ℕ} {k : Fin n → ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (hp : p ∈ rhoDom k) : rhoRatio p.1 p.2 ≤ rhoConst k := by
  have hne : (rhoDom k).Nonempty := ⟨p, hp⟩
  rw [rhoConst_of_nonempty hne, Finset.le_sup'_iff]
  exact ⟨p, hp, le_rfl⟩

/-- For `m, u, k : Fin n → ℕ` with `∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i`,
`rhoRatio m u ≤ rhoConst k`. -/
theorem rhoRatio_le_rhoConst {n : ℕ} {m u k : Fin n → ℕ}
    (h : ∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i) : rhoRatio m u ≤ rhoConst k :=
  rhoRatio_le_rhoConst_of_mem (p := (m, u)) (mem_rhoDom_iff.mpr h)

/-- Set-theoretic supremum characterization of `rhoConst k` matching the paper's definition. -/
theorem rhoConst_eq_sSup {n : ℕ} (k : Fin n → ℕ) :
    rhoConst k =
      sSup { r : ℝ | ∃ m u, (∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i) ∧ r = rhoRatio m u } := by
  have hset :
      { r : ℝ | ∃ m u, (∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i) ∧ r = rhoRatio m u } =
        (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ rhoRatio p.1 p.2) '' (rhoDom k) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_rhoDom_iff, Prod.exists]
    constructor
    · rintro ⟨m, u, hmu, rfl⟩
      exact ⟨m, u, hmu, rfl⟩
    · rintro ⟨m, u, hmu, rfl⟩
      exact ⟨m, u, hmu, rfl⟩
  rw [hset]
  by_cases hne : (rhoDom k).Nonempty
  · rw [rhoConst_of_nonempty hne, Finset.sup'_eq_csSup_image]
  · rw [rhoConst_def, dite_eq_right hne]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Monotonicity of `rhoConst`: if `1 ≤ m i ≤ k i` for all `i`, then `rhoConst m ≤ rhoConst k`. -/
theorem rhoConst_mono {n : ℕ} {m k : Fin n → ℕ} (hm : ∀ i, 1 ≤ m i) (hmk : ∀ i, m i ≤ k i) :
    rhoConst m ≤ rhoConst k := by
  have hm_ne : (rhoDom m).Nonempty := rhoDom_nonempty_of_one_le hm
  rw [rhoConst_of_nonempty hm_ne]
  exact Finset.sup'_le hm_ne _ fun p hp ↦ rhoRatio_le_rhoConst_of_mem (rhoDom_mono hmk hp)

end Definition

/-! ### 2. Spectral Trigonometric Inequality -/

section SpectralInequality

/-- For `m, u, k : Fin n → ℕ` with `∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i`,
$\sin^2(\sum_i \pi u_i / m_i) \le \rho(k) \sum_i \sin^2(\pi u_i / m_i)$. -/
theorem sin_sum_sq_le_rhoConst_mul_sum {n : ℕ} {m u k : Fin n → ℕ}
    (h : ∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i) :
    Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 ≤
      rhoConst k * ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hden : 0 < ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 :=
      sum_sin_sq_pos_of_ne_zero (fun i ↦ (h i).1) (fun i ↦ (h i).2.2) hu
    have hle : rhoRatio m u ≤ rhoConst k := rhoRatio_le_rhoConst h
    rw [rhoRatio_def, div_le_iff₀ hden] at hle
    exact hle

/-- Specialization of `sin_sum_sq_le_rhoConst_mul_sum` to `k = m`. -/
theorem sin_sum_sq_le_rhoConst_self_mul_sum {n : ℕ} {m u : Fin n → ℕ}
    (h : ∀ i, 1 ≤ m i ∧ u i < m i) :
    Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 ≤
      rhoConst m * ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 :=
  sin_sum_sq_le_rhoConst_mul_sum fun i ↦ ⟨(h i).1, le_rfl, (h i).2⟩

/-- Specialization of `sin_sum_sq_le_rhoConst_mul_sum` for dependent tuples `u : ∀ i, Fin (m i)`
with `∀ i, m i ≤ k i`. -/
theorem sin_sum_sq_le_rhoConst_mul_sum_fin {n : ℕ} {m k : Fin n → ℕ}
    (hmk : ∀ i, m i ≤ k i) (u : ∀ i, Fin (m i)) :
    Real.sin (∑ i : Fin n, Real.pi * ((u i : ℕ) : ℝ) / (m i : ℝ)) ^ 2 ≤
      rhoConst k * ∑ i : Fin n, Real.sin (Real.pi * ((u i : ℕ) : ℝ) / (m i : ℝ)) ^ 2 :=
  sin_sum_sq_le_rhoConst_mul_sum fun i ↦ ⟨Nat.succ_le_of_lt (Fin.pos (u i)), hmk i, (u i).isLt⟩

/-- Specialization of `sin_sum_sq_le_rhoConst_mul_sum` for `u : ∀ i, Fin (m i)` and `k = m`. -/
theorem sin_sum_sq_le_rhoConst_self_mul_sum_fin {n : ℕ} {m : Fin n → ℕ}
    (u : ∀ i, Fin (m i)) :
    Real.sin (∑ i : Fin n, Real.pi * ((u i : ℕ) : ℝ) / (m i : ℝ)) ^ 2 ≤
      rhoConst m * ∑ i : Fin n, Real.sin (Real.pi * ((u i : ℕ) : ℝ) / (m i : ℝ)) ^ 2 :=
  sin_sum_sq_le_rhoConst_mul_sum_fin (fun _ ↦ le_rfl) u

end SpectralInequality

/-! ### 3. Upper Bound $\rho(k) \le \max_i k_i / 2$ -/

section UpperBound

/-- Subadditivity of `|Real.sin ·|` over finite sums:
`|\sin(\sum_{i \in s} x_i)| \le \sum_{i \in s} |\sin(x_i)|`. -/
theorem abs_sin_sum_le_sum_abs_sin {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    |Real.sin (∑ i ∈ s, x i)| ≤ ∑ i ∈ s, |Real.sin (x i)| :=
  Real.abs_sin_sum_le s x

private lemma sum_sin_sq_filter_ne_zero {n : ℕ} (m u : Fin n → ℕ) :
    ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≠ 0),
        Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hui : u i = 0 := by simpa using hi
  simp [hui]

private lemma sum_arg_filter_ne_zero {n : ℕ} (m u : Fin n → ℕ) :
    ∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≠ 0), Real.pi * (u i : ℝ) / (m i : ℝ) := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hui : u i = 0 := by simpa using hi
  simp [hui]

private lemma rhoRatio_le_card_support {n : ℕ} {m u : Fin n → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hu : ∀ i, u i < m i) (hne : u ≠ 0) :
    rhoRatio m u ≤ ((Finset.univ.filter (fun i ↦ u i ≠ 0)).card : ℝ) := by
  let S := Finset.univ.filter (fun i ↦ u i ≠ 0)
  have hden : 0 < ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 :=
    sum_sin_sq_pos_of_ne_zero hm hu hne
  rw [rhoRatio_def, div_le_iff₀ hden]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun i ↦ |Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ))|)
  have habs := abs_sin_sum_le_sum_abs_sin S (fun i ↦ Real.pi * (u i : ℝ) / (m i : ℝ))
  have hsq :
      Real.sin (∑ i ∈ S, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 ≤
        (∑ i ∈ S, |Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ))|) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc
    Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2
      = Real.sin (∑ i ∈ S, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
          rw [sum_arg_filter_ne_zero]
    _ ≤ (∑ i ∈ S, |Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ))|) ^ 2 := hsq
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, |Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ))| ^ 2 := hcs
    _ = (S.card : ℝ) * ∑ i ∈ S, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
          simp_rw [sq_abs]
    _ = (S.card : ℝ) * ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
          rw [← sum_sin_sq_filter_ne_zero]

private lemma two_div_le_sin_pi_mul_div {u m κ : ℕ} (hu1 : 1 ≤ u) (hum : u < m) (hmκ : m ≤ κ) :
    (2 : ℝ) / (κ : ℝ) ≤ Real.sin (Real.pi * (u : ℝ) / (m : ℝ)) := by
  have hm2 : 2 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt hu1 hum)
  have hκ2 : 2 ≤ κ := hm2.trans hmκ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by positivity
  have hpi_κ_nonneg : 0 ≤ Real.pi / (κ : ℝ) := by positivity
  have hpi_κ_le_half : Real.pi / (κ : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hκ2)
  have hpi_κ_le_m : Real.pi / (κ : ℝ) ≤ Real.pi / (m : ℝ) :=
    div_le_div_of_nonneg_left Real.pi_pos.le hm_pos (by exact_mod_cast hmκ)
  have hstep1 : (2 : ℝ) / (κ : ℝ) ≤ Real.sin (Real.pi / (κ : ℝ)) := by
    have hj := Real.mul_le_sin hpi_κ_nonneg hpi_κ_le_half
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      (2 : ℝ) / (κ : ℝ) = 2 / Real.pi * (Real.pi / (κ : ℝ)) := by field_simp
      _ ≤ Real.sin (Real.pi / (κ : ℝ)) := hj
  have hpi_m_le_half : Real.pi / (m : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm2)
  have hstep2 : Real.sin (Real.pi / (κ : ℝ)) ≤ Real.sin (Real.pi / (m : ℝ)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hpi_m_le_half hpi_κ_le_m
  have hstep3 : Real.sin (Real.pi / (m : ℝ)) ≤ Real.sin (Real.pi * (u : ℝ) / (m : ℝ)) := by
    rcases le_or_gt (Real.pi * (u : ℝ) / (m : ℝ)) (Real.pi / 2) with hle | hgt
    · have hle_arg : Real.pi / (m : ℝ) ≤ Real.pi * (u : ℝ) / (m : ℝ) := by
        have hu_ge : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        calc
          Real.pi / (m : ℝ) = Real.pi * 1 / (m : ℝ) := by ring
          _ ≤ Real.pi * (u : ℝ) / (m : ℝ) := by gcongr
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, hpi_κ_nonneg, hpi_κ_le_m]) hle hle_arg
    · rw [← Real.sin_pi_sub (Real.pi * (u : ℝ) / (m : ℝ))]
      have hsub_le_half : Real.pi - Real.pi * (u : ℝ) / (m : ℝ) ≤ Real.pi / 2 := by linarith
      have hm_sub_u : (1 : ℝ) ≤ (m : ℝ) - (u : ℝ) := by
        have hum' : u + 1 ≤ m := hum
        have hcast : (u : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hum'
        linarith
      have hle_arg : Real.pi / (m : ℝ) ≤ Real.pi - Real.pi * (u : ℝ) / (m : ℝ) := by
        calc
          Real.pi / (m : ℝ) = Real.pi * 1 / (m : ℝ) := by ring
          _ ≤ Real.pi * ((m : ℝ) - (u : ℝ)) / (m : ℝ) := by gcongr
          _ = Real.pi - Real.pi * (u : ℝ) / (m : ℝ) := by
                field_simp
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, hpi_κ_nonneg, hpi_κ_le_m]) hsub_le_half hle_arg
  exact hstep1.trans (hstep2.trans hstep3)

private lemma rhoRatio_le_sq_div_four_mul_card {n : ℕ} {m u k : Fin n → ℕ}
    (h : ∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i) (hne : u ≠ 0) :
    rhoRatio m u ≤
      ((↑(Finset.univ.sup k) : ℝ) ^ 2) /
        (4 * ((Finset.univ.filter (fun i ↦ u i ≠ 0)).card : ℝ)) := by
  let S := Finset.univ.filter (fun i ↦ u i ≠ 0)
  let κ := Finset.univ.sup k
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  obtain ⟨i₀, hi₀⟩ := hex
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hκ2 : 2 ≤ κ := by
    have h1 : 1 ≤ u i₀ := Nat.pos_of_ne_zero hi₀
    have h2 : 2 ≤ m i₀ := Nat.succ_le_of_lt (lt_of_le_of_lt h1 (h i₀).2.2)
    have h3 : m i₀ ≤ k i₀ := (h i₀).2.1
    have h4 : k i₀ ≤ κ := Finset.le_sup (Finset.mem_univ i₀)
    exact h2.trans (h3.trans h4)
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by positivity
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hterm : ∀ i ∈ S, (4 : ℝ) / (κ : ℝ) ^ 2 ≤
      Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
    intro i hi
    have hui : 1 ≤ u i := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
    have hle := two_div_le_sin_pi_mul_div hui (h i).2.2
      ((h i).2.1.trans (Finset.le_sup (Finset.mem_univ i)))
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    calc
      (4 : ℝ) / (κ : ℝ) ^ 2 = ((2 : ℝ) / (κ : ℝ)) ^ 2 := by ring
      _ ≤ Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := hsq
  have hden_lb : (S.card : ℝ) * (4 / (κ : ℝ) ^ 2) ≤
      ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
    calc
      (S.card : ℝ) * (4 / (κ : ℝ) ^ 2)
        = ∑ _i ∈ S, ((4 : ℝ) / (κ : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 := by
            rw [← sum_sin_sq_filter_ne_zero]
  have hden_lb_pos : 0 < (S.card : ℝ) * (4 / (κ : ℝ) ^ 2) := by positivity
  have hnum_le : Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 ≤ 1 :=
    Real.sin_sq_le_one _
  rw [rhoRatio_def]
  calc
    Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 /
        ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2
      ≤ 1 / ((S.card : ℝ) * (4 / (κ : ℝ) ^ 2)) :=
          div_le_div₀ zero_le_one hnum_le hden_lb_pos hden_lb
    _ = (κ : ℝ) ^ 2 / (4 * (S.card : ℝ)) := by field_simp

private lemma min_le_half_of_pos {l κ : ℝ} (hl : 0 < l) (hκ : 0 ≤ κ) :
    min l (κ ^ 2 / (4 * l)) ≤ κ / 2 := by
  rw [min_le_iff]
  rcases le_total l (κ / 2) with h | h
  · exact Or.inl h
  · right
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith

private lemma rhoRatio_le_sup_div_two {n : ℕ} {m u k : Fin n → ℕ}
    (h : ∀ i, 1 ≤ m i ∧ m i ≤ k i ∧ u i < m i) :
    rhoRatio m u ≤ (↑(Finset.univ.sup k) : ℝ) / 2 := by
  by_cases hu : u = 0
  · subst hu; simp only [rhoRatio_zero_right]; positivity
  · have h1 := rhoRatio_le_card_support (fun i ↦ (h i).1) (fun i ↦ (h i).2.2) hu
    have h2 := rhoRatio_le_sq_div_four_mul_card h hu
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu (funext hc)
    obtain ⟨i₀, hi₀⟩ := hex
    have hl : (0 : ℝ) < ((Finset.univ.filter (fun i ↦ u i ≠ 0)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
    exact (le_min h1 h2).trans (min_le_half_of_pos hl (Nat.cast_nonneg _))

/-- Unconditional upper bound on the finite-support Efron--Stein constant:
for every `k : Fin n → ℕ`, $\rho(k) \le \max_i k_i / 2$. -/
theorem rhoConst_le_sup_div_two {n : ℕ} (k : Fin n → ℕ) :
    rhoConst k ≤ (↑(Finset.univ.sup k) : ℝ) / 2 := by
  by_cases hne : (rhoDom k).Nonempty
  · rw [rhoConst_of_nonempty hne]
    refine Finset.sup'_le hne _ fun p hp ↦ ?_
    exact rhoRatio_le_sup_div_two (mem_rhoDom_iff.mp hp)
  · rw [rhoConst_def, dite_eq_right hne]
    positivity

end UpperBound

/-! ### 4. Special Values and Concrete Non-Vacuity Witnesses -/

section SpecialValues

/-- If `k i ≤ 1` for all `i`, then `rhoConst k = 0`. -/
theorem rhoConst_eq_zero_of_le_one {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, k i ≤ 1) :
    rhoConst k = 0 := by
  by_cases h : (rhoDom k).Nonempty
  · rw [rhoConst_of_nonempty h]
    refine Finset.sup'_eq_of_forall h _ fun p hp ↦ ?_
    have hmem := mem_rhoDom_iff.mp hp
    have hp2 : p.2 = 0 := funext fun i ↦ by
      have h1 : 1 ≤ p.1 i := (hmem i).1
      have h2 : p.1 i ≤ 1 := (hmem i).2.1.trans (hk i)
      have h3 : p.2 i < p.1 i := (hmem i).2.2
      simp only [Pi.zero_apply]
      omega
    rw [hp2, rhoRatio_zero_right]
  · rw [rhoConst_def, dite_eq_right h]

/-- For constant `k ≡ 1`, `rhoConst (fun _ ↦ 1) = 0`. -/
@[simp, grind =]
theorem rhoConst_one (n : ℕ) : rhoConst (fun _ : Fin n ↦ 1) = 0 :=
  rhoConst_eq_zero_of_le_one fun _ ↦ le_rfl

/-- For `n ≥ 1` and constant `k ≡ 2`, `rhoConst (fun _ ↦ 2) = 1`. -/
@[simp, grind =]
theorem rhoConst_const_two_eq_one {n : ℕ} [NeZero n] :
    rhoConst (fun _ : Fin n ↦ 2) = 1 := by
  have h_le : rhoConst (fun _ : Fin n ↦ 2) ≤ 1 := by
    have hsup : Finset.univ.sup (fun _ : Fin n ↦ 2) = 2 := by
      refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
      exact Finset.le_sup (f := fun _ : Fin n ↦ 2) (Finset.mem_univ (0 : Fin n))
    have hbd := rhoConst_le_sup_div_two (fun _ : Fin n ↦ 2)
    rw [hsup] at hbd
    norm_num at hbd
    exact hbd
  have h_ge : 1 ≤ rhoConst (fun _ : Fin n ↦ 2) := by
    have hmem : ∀ i : Fin n,
        1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ (2 : ℕ) ∧ (Pi.single (0 : Fin n) (1 : ℕ) : Fin n → ℕ) i < 2 :=
      fun i ↦ by
        refine ⟨by omega, le_rfl, ?_⟩
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
    have hr := rhoRatio_le_rhoConst hmem
    rwa [rhoRatio_single (fun _ ↦ 2) le_rfl (by omega)] at hr
  exact le_antisymm h_le h_ge

/-- Non-vacuity witness for `k = ![2, 3]`: `1 ≤ rhoConst ![2, 3] ≤ 3 / 2`. -/
theorem rhoConst_two_three_bounds :
    1 ≤ rhoConst (![2, 3] : Fin 2 → ℕ) ∧ rhoConst (![2, 3] : Fin 2 → ℕ) ≤ (3 : ℝ) / 2 := by
  have h2le : ∀ i : Fin 2, (2 : ℕ) ≤ (![2, 3] : Fin 2 → ℕ) i :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hle3 : ∀ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i ≤ 3 :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have h_ge : 1 ≤ rhoConst (![2, 3] : Fin 2 → ℕ) := by
    have hmono := rhoConst_mono (m := fun _ : Fin 2 ↦ 2) (k := ![2, 3]) (fun _ ↦ by omega) h2le
    rwa [rhoConst_const_two_eq_one] at hmono
  have h_le : rhoConst (![2, 3] : Fin 2 → ℕ) ≤ (3 : ℝ) / 2 := by
    have hsup : Finset.univ.sup (![2, 3] : Fin 2 → ℕ) ≤ 3 :=
      Finset.sup_le fun i _ ↦ hle3 i
    calc
      rhoConst (![2, 3] : Fin 2 → ℕ)
        ≤ (↑(Finset.univ.sup (![2, 3] : Fin 2 → ℕ)) : ℝ) / 2 :=
          rhoConst_le_sup_div_two (![2, 3] : Fin 2 → ℕ)
      _ ≤ (3 : ℝ) / 2 := by gcongr; exact_mod_cast hsup
  exact ⟨h_ge, h_le⟩

/-- Explicit evaluation `rhoRatio ![6, 6] ![1, 1] = 3 / 2`, showing `rhoConst` can exceed `1`. -/
theorem rhoRatio_six_six_one_one : rhoRatio (![6, 6] : Fin 2 → ℕ) ![1, 1] = (3 : ℝ) / 2 := by
  rw [rhoRatio_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one,
    Nat.cast_ofNat, mul_one]
  have hsum : Real.pi / 6 + Real.pi / 6 = Real.pi / 3 := by ring
  rw [hsum, Real.sq_sin_pi_div_three, Real.sin_pi_div_six]
  norm_num

/-- Non-vacuity witness for `k = ![6, 6]`: `3 / 2 ≤ rhoConst ![6, 6] ≤ 3`. -/
theorem rhoConst_six_six_bounds :
    (3 : ℝ) / 2 ≤ rhoConst (![6, 6] : Fin 2 → ℕ) ∧ rhoConst (![6, 6] : Fin 2 → ℕ) ≤ 3 := by
  have hle6 : ∀ i : Fin 2, (![6, 6] : Fin 2 → ℕ) i ≤ 6 :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hmem : ∀ i : Fin 2,
      1 ≤ (![6, 6] : Fin 2 → ℕ) i ∧ (![6, 6] : Fin 2 → ℕ) i ≤ (![6, 6] : Fin 2 → ℕ) i ∧
        (![1, 1] : Fin 2 → ℕ) i < (![6, 6] : Fin 2 → ℕ) i :=
    Fin.forall_fin_two.mpr ⟨⟨by decide, le_rfl, by decide⟩, ⟨by decide, le_rfl, by decide⟩⟩
  have h_ge : (3 : ℝ) / 2 ≤ rhoConst (![6, 6] : Fin 2 → ℕ) := by
    have hr := rhoRatio_le_rhoConst hmem
    rwa [rhoRatio_six_six_one_one] at hr
  have h_le : rhoConst (![6, 6] : Fin 2 → ℕ) ≤ 3 := by
    have hsup : Finset.univ.sup (![6, 6] : Fin 2 → ℕ) ≤ 6 :=
      Finset.sup_le fun i _ ↦ hle6 i
    calc
      rhoConst (![6, 6] : Fin 2 → ℕ)
        ≤ (↑(Finset.univ.sup (![6, 6] : Fin 2 → ℕ)) : ℝ) / 2 :=
          rhoConst_le_sup_div_two (![6, 6] : Fin 2 → ℕ)
      _ ≤ (6 : ℝ) / 2 := by gcongr; exact_mod_cast hsup
      _ = 3 := by norm_num
  exact ⟨h_ge, h_le⟩

end SpecialValues

end Papers.arxiv_2605_05388
