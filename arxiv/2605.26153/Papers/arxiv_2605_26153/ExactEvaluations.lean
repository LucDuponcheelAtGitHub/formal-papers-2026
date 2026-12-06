module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26153.Basic
public import Papers.arxiv_2605_26153.MonotonicityAndBounds
public import Papers.arxiv_2605_26153.TrigExpansions
public import Papers.arxiv_2605_26153.AbelAndParityQ1
public import Papers.arxiv_2605_26153.DivergenceQ1

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Closed-Form Evaluations of Convergent Cosine-Difference Frullani Integrals

This module formalizes Section 4 of `arXiv:2605.26153v2`:

- **Partial sums `Ξ_n`** (`xiPartialSum`): cumulative weighted frequency sums
  `Ξ_n = ∑_{j=1}^n Λ_{r_j} (χ_{r_j}(1))^{q - 1}` along any enumeration `r₁, …, r_N` of
  `Ω̃ = {r ∈ Ω : χ_r(1) ≠ 0}`.
- **Theorem 4.2 (`compuq=1`)**: For odd `p ≥ 1`, `|α| ≠ |β|`, and `|α / β|, |β / α| ∉ 𝓕_p`,
  `𝓘_{p, 1}(α, β) = ∑_{n=1}^{N-1} Ξ_n log |χ_{r_{n+1}}(1) / χ_{r_n}(1)|`.
- **Theorem 4.3 (`mainthmcompute`)**: For `2 ≤ q ≤ 2p` and `|α| ≠ |β|`:
  - `(a)` if `q` is even,
    `𝓘_{p, q}(α, β) = (π (-1)^{q/2} / (2 (q - 1)!)) ∑_{n=1}^N Λ_{r_n} |χ_{r_n}(1)|^{q - 1}`;
  - `(b)` if `q` is odd,
    `𝓘_{p, q}(α, β) = ((-1)^{(q - 1)/2} / (q - 1)!)`
    `∑_{n=1}^{N-1} Ξ_n log |χ_{r_{n+1}}(1) / χ_{r_n}(1)|`.
- **Example 4.5**: Explicit evaluations `𝓘_{3, 2}(5, 2) = -3π / 4` and
  `𝓘_{3, 5}(3, 1) = (1 / 32)(2401 log 7 - 4590 log 3)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2605_26153

/-! ### Section 1: Cumulative sums `Ξ_n` and Theorem 4.2 (`q = 1`, odd `p`) -/

/-- Cumulative weighted frequency sum `Ξ_n = ∑_{j=0}^{n-1} Λ_{r_j} (χ_{r_j}(1))^{q - 1}`
along an enumeration `r : Fin N → ℕ × ℕ × ℕ` of `Ω̃` (Section 4.1). -/
noncomputable def xiPartialSum (α β : ℝ) (p q N : ℕ) (r : Fin N → ℕ × ℕ × ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < n),
    lambdaCoeff p (r j) * (chiFreq α β p (r j) 1) ^ (q - 1)

private lemma xiPartialSum_eq_abelPartialSum (α β : ℝ) (p q N : ℕ) (r : Fin N → ℕ × ℕ × ℕ) :
    xiPartialSum α β p q N r =
      abelPartialSum 0 (fun j : Fin N ↦
        lambdaCoeff p (r j) * (chiFreq α β p (r j) 1) ^ (q - 1)) := by
  ext n
  rw [xiPartialSum, abelPartialSum_eq_sum_filter, zero_add]

/-- **Theorem 4.2 (`compuq=1`), integral relation**: Let `α, β ∈ ℝ` with `|α| ≠ |β|`, and let
`p ≥ 1` be odd such that neither `|α / β|` nor `|β / α|` belongs to `𝓕_p`. For any enumeration
`e : Fin N ≃ tildeOmega α β p` with `r j = (e j).1`, `𝓘_{p, 1}(α, β)` converges to
`∑_{n=1}^{N-1} Ξ_n log |χ_{r_{n+1}}(1) / χ_{r_n}(1)|`. -/
theorem hasCosDiffIntegral_one_of_not_mem_fSet {p N : ℕ} (hp1 : 1 ≤ p) (hp : Odd p)
    {α β : ℝ} (hαβ : |α| ≠ |β|)
    (hnot : ¬ ((∃ q ∈ fSet p, |α / β| = (q : ℝ)) ∨ (∃ q ∈ fSet p, |β / α| = (q : ℝ))))
    (e : Fin N ≃ tildeOmega α β p) :
    HasCosDiffIntegral p 1 α β
      (∑ n : Fin (N - 1),
        xiPartialSum α β p 1 N (fun j ↦ (e j).1) (n.val + 1) *
          Real.log (|chiFreq α β p (e ⟨n.val + 1, by omega⟩).1 1| /
            |chiFreq α β p (e ⟨n.val, by omega⟩).1 1|)) := by
  let r : Fin N → ℕ × ℕ × ℕ := fun j ↦ (e j).1
  let b : Fin N → ℝ := fun j ↦ lambdaCoeff p (r j)
  let d : Fin N → ℝ := fun j ↦ chiFreq α β p (r j) 1
  have hd : ∀ j : Fin N, d j ≠ 0 := fun j ↦ by
    have hmem : (e j).1 ∈ {s ∈ omegaSet p | chiFreq α β p s 1 ≠ 0} := by
      simpa only [tildeOmega_def] using (e j).2
    exact (Finset.mem_filter.mp hmem).2
  have htilde_eq : tildeOmega α β p = omegaSet p := by
    rw [tildeOmega_def]; ext s; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hs h0; exact hnot ((exists_chiFreq_eq_zero_iff hp hp1 hαβ).mp ⟨s, hs, h0⟩)
  have hf : ∀ x : ℝ, (Real.cos (α * x) - Real.cos (β * x)) ^ p =
      0 + ∑ j : Fin N, b j * Real.cos (d j * x) := by
    intro x
    rw [zero_add, cosDiff_pow_eq_sum_omega hp1 α β x, ← htilde_eq,
      ← Finset.sum_coe_sort (tildeOmega α β p), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b, d, r]; rw [chiFreq_eq_mul_one]
  have hf0 : (Real.cos (α * 0) - Real.cos (β * 0)) ^ p = 0 := by simp [zero_pow (by omega : p ≠ 0)]
  have habel := hasImproperIntegralIoi_cosPoly_div_of_zero hd hf hf0 rfl
  have hxi : xiPartialSum α β p 1 N r = abelPartialSum 0 b := by
    simpa [b] using xiPartialSum_eq_abelPartialSum α β p 1 N r
  rw [← hxi] at habel
  refine habel.congr fun x _ ↦ ?_
  simp [cosDiffIntegrand_def]

/-- **Theorem 4.2 (`compuq=1`), closed-form evaluation**: Under the hypotheses of Theorem 4.2,
`𝓘_{p, 1}(α, β) = ∑_{n=1}^{N-1} Ξ_n log |χ_{r_{n+1}}(1) / χ_{r_n}(1)|`. -/
theorem cosDiffIntegral_one_eq_sum {p N : ℕ} (hp1 : 1 ≤ p) (hp : Odd p)
    {α β : ℝ} (hαβ : |α| ≠ |β|)
    (hnot : ¬ ((∃ q ∈ fSet p, |α / β| = (q : ℝ)) ∨ (∃ q ∈ fSet p, |β / α| = (q : ℝ))))
    (e : Fin N ≃ tildeOmega α β p) :
    cosDiffIntegral p 1 α β =
      ∑ n : Fin (N - 1),
        xiPartialSum α β p 1 N (fun j ↦ (e j).1) (n.val + 1) *
          Real.log (|chiFreq α β p (e ⟨n.val + 1, by omega⟩).1 1| /
            |chiFreq α β p (e ⟨n.val, by omega⟩).1 1|) :=
  (hasCosDiffIntegral_one_of_not_mem_fSet hp1 hp hαβ hnot e).improperIntegralIoi_eq

/-! ### Section 2: Iterated derivatives of `(cos (α x) - cos (β x)) ^ p` -/

private lemma iteratedDeriv_cos_mul_even (c : ℝ) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv (2 * k) (fun t : ℝ ↦ Real.cos (c * t)) x =
        (-1 : ℝ) ^ k * c ^ (2 * k) * Real.cos (c * x)
  | 0, x => by simp
  | k + 1, x => by
    have hstep1 : iteratedDeriv (2 * k + 1) (fun t : ℝ ↦ Real.cos (c * t)) =
        fun t ↦ (-1 : ℝ) ^ (k + 1) * c ^ (2 * k + 1) * Real.sin (c * t) := by
      rw [iteratedDeriv_succ]; ext t
      rw [funext (iteratedDeriv_cos_mul_even c k)]
      have hd : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ k * c ^ (2 * k) * Real.cos (c * u))
          ((-1 : ℝ) ^ (k + 1) * c ^ (2 * k + 1) * Real.sin (c * t)) t := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
          (((Real.hasDerivAt_cos (c * t)).comp t
            ((hasDerivAt_id t).const_mul c)).const_mul ((-1 : ℝ) ^ k * c ^ (2 * k)))
      exact hd.deriv
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iteratedDeriv_succ, hstep1]
    have hd2 : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * c ^ (2 * k + 1) * Real.sin (c * u))
        ((-1 : ℝ) ^ (k + 1) * c ^ (2 * (k + 1)) * Real.cos (c * x)) x := by
      simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_assoc, mul_left_comm,
        mul_comm] using
        (((Real.hasDerivAt_sin (c * x)).comp x
          ((hasDerivAt_id x).const_mul c)).const_mul ((-1 : ℝ) ^ (k + 1) * c ^ (2 * k + 1)))
    exact hd2.deriv

private lemma iteratedDeriv_cos_mul_odd (c : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv (2 * k + 1) (fun t : ℝ ↦ Real.cos (c * t)) x =
      (-1 : ℝ) ^ (k + 1) * c ^ (2 * k + 1) * Real.sin (c * x) := by
  rw [iteratedDeriv_succ]
  have hd : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ k * c ^ (2 * k) * Real.cos (c * u))
      ((-1 : ℝ) ^ (k + 1) * c ^ (2 * k + 1) * Real.sin (c * x)) x := by
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      (((Real.hasDerivAt_cos (c * x)).comp x
        ((hasDerivAt_id x).const_mul c)).const_mul ((-1 : ℝ) ^ k * c ^ (2 * k)))
  rw [funext (iteratedDeriv_cos_mul_even c k)]; exact hd.deriv

private lemma iteratedDeriv_cos_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (c : ι → ℝ)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ ∑ i ∈ s, w i * Real.cos (c i * t)) x =
      ∑ i ∈ s, w i * iteratedDeriv n (fun t : ℝ ↦ Real.cos (c i * t)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hcd1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ w a * Real.cos (c a * t)) :=
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hcd2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ ∑ i ∈ s, w i * Real.cos (c i * t)) :=
      ContDiff.sum fun i _ ↦ contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    rw [iteratedDeriv_fun_add (hcd1.contDiffAt.of_le le_top) (hcd2.contDiffAt.of_le le_top),
      iteratedDeriv_const_mul_field, ih]

private lemma iteratedDeriv_cosDiff_base_zero (α β : ℝ) {m : ℕ} (hm : m < 2) :
    iteratedDeriv m (fun x : ℝ ↦ Real.cos (α * x) - Real.cos (β * x)) 0 = 0 := by
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · simp [iteratedDeriv_zero]
  · rw [iteratedDeriv_one]
    have hd := ((Real.hasDerivAt_cos (α * 0)).comp 0 ((hasDerivAt_id 0).const_mul α)).sub
      ((Real.hasDerivAt_cos (β * 0)).comp 0 ((hasDerivAt_id 0).const_mul β))
    have hfun_eq : (fun x : ℝ ↦ Real.cos (α * x) - Real.cos (β * x)) =
        Real.cos ∘ HMul.hMul α - Real.cos ∘ HMul.hMul β := rfl
    rw [hfun_eq, hd.deriv]; simp

private lemma iteratedDeriv_cosDiff_pow_zero (α β : ℝ) :
    ∀ (p m : ℕ), m < 2 * p →
      iteratedDeriv m (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ p) 0 = 0
  | 0, m, hm => by omega
  | p + 1, m, hm => by
    let h : ℝ → ℝ := fun x ↦ Real.cos (α * x) - Real.cos (β * x)
    let g : ℝ → ℝ := fun x ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ p
    have hcd_h : ContDiff ℝ ⊤ h :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hcd_g : ContDiff ℝ ⊤ g := hcd_h.pow p
    have hpow_eq : (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ (p + 1)) = h * g := by
      ext x; dsimp [h, g, Pi.mul_apply]; rw [pow_succ']
    rw [hpow_eq, iteratedDeriv_mul (hcd_h.contDiffAt.of_le le_top) (hcd_g.contDiffAt.of_le le_top)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases lt_or_ge i 2 with hi2 | hi2
    · rw [iteratedDeriv_cosDiff_base_zero α β hi2]; ring
    · rw [iteratedDeriv_cosDiff_pow_zero α β p (m - i) (by omega)]; ring

private lemma iteratedDeriv_cosDiff_pow_bound {p : ℕ} (hp : 1 ≤ p) (α β : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ,
      |iteratedDeriv m (fun t : ℝ ↦ (Real.cos (α * t) - Real.cos (β * t)) ^ p) x| ≤ C := by
  have hfun : (fun t : ℝ ↦ (Real.cos (α * t) - Real.cos (β * t)) ^ p) =
      fun t ↦ ∑ s ∈ omegaSet p, lambdaCoeff p s * Real.cos (chiFreq α β p s 1 * t) := by
    ext t; rw [cosDiff_pow_eq_sum_omega hp α β t]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [chiFreq_eq_mul_one]
  refine ⟨∑ s ∈ omegaSet p, |lambdaCoeff p s| * |chiFreq α β p s 1| ^ m, fun x ↦ ?_⟩
  rw [hfun, iteratedDeriv_cos_finset_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega, iteratedDeriv_cos_mul_even _ r x]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)
  · rw [iteratedDeriv_cos_mul_odd _ r x]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_sin_le_one _)

/-! ### Section 3: Theorem 4.3 (`mainthmcompute`, `2 ≤ q ≤ 2p`) -/

/-- **Theorem 4.3 (`mainthmcompute`), Part (a) (`q` even)**: Let `α, β ∈ ℝ` with `|α| ≠ |β|`, and
let `p, q ∈ ℕ` with `2 ≤ q ≤ 2p` and `q` even. For any enumeration `e : Fin N ≃ tildeOmega α β p`
with `r_n = (e n).1`,
`𝓘_{p, q}(α, β) = (π (-1)^{q/2} / (2 (q - 1)!)) ∑_{n=1}^N Λ_{r_n} |χ_{r_n}(1)|^{q - 1}`. -/
theorem cosDiffIntegral_eq_sum_of_even {p q N : ℕ} (hq2 : 2 ≤ q) (hq2p : q ≤ 2 * p)
    (heven : Even q) (α β : ℝ) (e : Fin N ≃ tildeOmega α β p) :
    cosDiffIntegral p q α β =
      (Real.pi * (-1 : ℝ) ^ (q / 2) / (2 * (Nat.factorial (q - 1) : ℝ))) *
        ∑ n : Fin N,
          lambdaCoeff p (e n).1 * |chiFreq α β p (e n).1 1| ^ (q - 1) := by
  have hp : 1 ≤ p := by omega
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k := by rcases heven with ⟨s, rfl⟩; exact ⟨s, by omega⟩
  have hk1 : 1 ≤ k := by omega
  let f : ℝ → ℝ := fun x ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ p
  have hcd_f : ContDiff ℝ ⊤ f :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).pow p
  have hderiv_eq : ∀ x : ℝ, iteratedDeriv (2 * k - 1) f x =
      ∑ s ∈ tildeOmega α β p,
        (-1 : ℝ) ^ k * lambdaCoeff p s * (chiFreq α β p s 1) ^ (2 * k - 1) *
          Real.sin (chiFreq α β p s 1 * x) := by
    intro x
    have hfun : f = fun t ↦ ∑ s ∈ omegaSet p,
        lambdaCoeff p s * Real.cos (chiFreq α β p s 1 * t) := by
      ext t; dsimp [f]; rw [cosDiff_pow_eq_sum_omega hp α β t]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [chiFreq_eq_mul_one]
    rw [hfun, iteratedDeriv_cos_finset_sum]
    rw [tildeOmega_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hne
    · rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, iteratedDeriv_cos_mul_odd _ (k - 1) x,
        show k - 1 + 1 = k by omega]; ring
    · push Not at hne
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, iteratedDeriv_cos_mul_odd _ (k - 1) x]
      simp [hne]
  let I₀ : ℝ := ∑ s ∈ tildeOmega α β p,
      (-1 : ℝ) ^ k * lambdaCoeff p s * (chiFreq α β p s 1) ^ (2 * k - 1) *
        (Real.pi / 2 * Real.sign (chiFreq α β p s 1))
  have hint_deriv : HasImproperIntegralIoi (fun x ↦ iteratedDeriv (2 * k - 1) f x / x) I₀ := by
    have heq : (fun x : ℝ ↦ iteratedDeriv (2 * k - 1) f x / x) =
        fun x ↦ ∑ s ∈ tildeOmega α β p,
          ((-1 : ℝ) ^ k * lambdaCoeff p s * (chiFreq α β p s 1) ^ (2 * k - 1)) *
            (Real.sin (chiFreq α β p s 1 * x) / x) := by
      ext x; rw [hderiv_eq x, Finset.sum_div]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [heq]
    refine hasImproperIntegralIoi_finset_sum (tildeOmega α β p)
      (fun s _ ↦ ContinuousOn.locallyIntegrableOn
        (by fun_prop (disch := intro x hx; exact hx.ne')) measurableSet_Ioi)
      fun s _ ↦ (hasImproperIntegralIoi_sin_div _).const_mul _
  have h1 : HasCosDiffIntegral p (2 * k) α β (I₀ / ((2 * k - 1).factorial : ℝ)) := by
    have hlem := hasImproperIntegralIoi_div_pow_eq_iteratedDeriv (f := f) (k := 2 * p) (l := 2 * k)
      (by omega) hq2p hcd_f
      (fun m hm ↦ iteratedDeriv_cosDiff_pow_zero α β p m hm)
      (fun m _ ↦ iteratedDeriv_cosDiff_pow_bound hp α β m) hint_deriv
    refine hlem.congr fun x _ ↦ ?_
    simp [cosDiffIntegrand_def, f]
  change improperIntegralIoi (cosDiffIntegrand p (2 * k) α β) = _
  rw [h1.improperIntegralIoi_eq, Nat.mul_div_cancel_left k two_pos]
  dsimp only [I₀]
  rw [← Finset.sum_coe_sort (tildeOmega α β p), ← Equiv.sum_comp e, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hodd_pow : (chiFreq α β p (e n).1 1) ^ (2 * k - 1) * Real.sign (chiFreq α β p (e n).1 1) =
      |chiFreq α β p (e n).1 1| ^ (2 * k - 1) := by
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rcases lt_trichotomy (chiFreq α β p (e n).1 1) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg, ← neg_neg (chiFreq α β p (e n).1 1),
        hodd.neg_pow, neg_neg]; ring
    · rw [hzero, Real.sign_zero, abs_zero, zero_pow (by omega), zero_mul]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos, mul_one]
  calc (-1 : ℝ) ^ k * lambdaCoeff p (e n).1 * (chiFreq α β p (e n).1 1) ^ (2 * k - 1) *
        (Real.pi / 2 * Real.sign (chiFreq α β p (e n).1 1)) * (((2 * k - 1).factorial : ℝ))⁻¹
    _ = (Real.pi * (-1 : ℝ) ^ k / (2 * ((2 * k - 1).factorial : ℝ))) *
          (lambdaCoeff p (e n).1 *
            ((chiFreq α β p (e n).1 1) ^ (2 * k - 1) * Real.sign (chiFreq α β p (e n).1 1))) := by
        ring
    _ = (Real.pi * (-1 : ℝ) ^ k / (2 * ((2 * k - 1).factorial : ℝ))) *
          (lambdaCoeff p (e n).1 * |chiFreq α β p (e n).1 1| ^ (2 * k - 1)) := by
        rw [hodd_pow]

/-- **Theorem 4.3 (`mainthmcompute`), Part (b) (`q` odd)**: Let `α, β ∈ ℝ` with `|α| ≠ |β|`, and
let `p, q ∈ ℕ` with `2 ≤ q ≤ 2p` and `q` odd. For any enumeration `e : Fin N ≃ tildeOmega α β p`
with `r_n = (e n).1`,
`𝓘_{p, q}(α, β) = ((-1)^{(q - 1)/2} / (q - 1)!)`
`∑_{n=1}^{N-1} Ξ_n log |χ_{r_{n+1}}(1) / χ_{r_n}(1)|`. -/
theorem cosDiffIntegral_eq_sum_of_odd {p q N : ℕ} (hq2 : 2 ≤ q) (hq2p : q ≤ 2 * p)
    (hodd : Odd q) (α β : ℝ) (e : Fin N ≃ tildeOmega α β p) :
    cosDiffIntegral p q α β =
      ((-1 : ℝ) ^ ((q - 1) / 2) / (Nat.factorial (q - 1) : ℝ)) *
        ∑ n : Fin (N - 1),
          xiPartialSum α β p q N (fun j ↦ (e j).1) (n.val + 1) *
            Real.log (|chiFreq α β p (e ⟨n.val + 1, by omega⟩).1 1| /
              |chiFreq α β p (e ⟨n.val, by omega⟩).1 1|) := by
  have hp : 1 ≤ p := by omega
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := hodd
  have hk1 : 1 ≤ k := by omega
  let r : Fin N → ℕ × ℕ × ℕ := fun j ↦ (e j).1
  let b : Fin N → ℝ := fun j ↦ lambdaCoeff p (r j) * (chiFreq α β p (r j) 1) ^ (2 * k)
  let d : Fin N → ℝ := fun j ↦ chiFreq α β p (r j) 1
  have hd : ∀ j : Fin N, d j ≠ 0 := fun j ↦ by
    have hmem : (e j).1 ∈ {s ∈ omegaSet p | chiFreq α β p s 1 ≠ 0} := by
      simpa only [tildeOmega_def] using (e j).2
    exact (Finset.mem_filter.mp hmem).2
  let f : ℝ → ℝ := fun x ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ p
  have hcd_f : ContDiff ℝ ⊤ f :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).pow p
  have hderiv_eq : ∀ x : ℝ, iteratedDeriv (2 * k) f x =
      (-1 : ℝ) ^ k * ∑ j : Fin N, b j * Real.cos (d j * x) := by
    intro x
    have hfun : f = fun t ↦ ∑ s ∈ omegaSet p,
        lambdaCoeff p s * Real.cos (chiFreq α β p s 1 * t) := by
      ext t; dsimp [f]; rw [cosDiff_pow_eq_sum_omega hp α β t]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [chiFreq_eq_mul_one]
    rw [hfun, iteratedDeriv_cos_finset_sum]
    have hfilt : ∑ s ∈ omegaSet p,
        lambdaCoeff p s * iteratedDeriv (2 * k) (fun t ↦ Real.cos (chiFreq α β p s 1 * t)) x =
        ∑ s ∈ tildeOmega α β p,
          (-1 : ℝ) ^ k * (lambdaCoeff p s * (chiFreq α β p s 1) ^ (2 * k)) *
            Real.cos (chiFreq α β p s 1 * x) := by
      rw [tildeOmega_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hne
      · rw [iteratedDeriv_cos_mul_even _ k x]; ring
      · push Not at hne
        rw [iteratedDeriv_cos_mul_even _ k x, hne, zero_pow (by omega), mul_zero, zero_mul,
          mul_zero]
    rw [hfilt, ← Finset.sum_coe_sort (tildeOmega α β p), ← Equiv.sum_comp e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b, d, r]; ring
  have hsum_b0 : 0 + ∑ j : Fin N, b j = 0 := by
    have h0 := iteratedDeriv_cosDiff_pow_zero α β p (2 * k) (by omega)
    rw [show (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ p) = f from rfl,
      hderiv_eq 0] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    rw [zero_add]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k (by norm_num))
  let I_sum : ℝ := ∑ n : Fin (N - 1),
      xiPartialSum α β p (2 * k + 1) N r (n.val + 1) *
        Real.log (|d ⟨n.val + 1, by omega⟩| / |d ⟨n.val, by omega⟩|)
  have hxi_eq : xiPartialSum α β p (2 * k + 1) N r = abelPartialSum 0 b := by
    simpa [b] using xiPartialSum_eq_abelPartialSum α β p (2 * k + 1) N r
  have hint_deriv : HasImproperIntegralIoi
      (fun x ↦ iteratedDeriv (2 * k) f x / x) ((-1 : ℝ) ^ k * I_sum) := by
    have habel := hasImproperIntegralIoi_cosPoly_div_of_zero
      (f := fun x ↦ 0 + ∑ j : Fin N, b j * Real.cos (d j * x)) hd (fun _ ↦ rfl)
      (by simpa using hsum_b0) rfl
    rw [← hxi_eq] at habel
    refine (habel.const_mul ((-1 : ℝ) ^ k)).congr fun x _ ↦ ?_
    rw [hderiv_eq x, zero_add]; ring
  have h1 : HasCosDiffIntegral p (2 * k + 1) α β
      (((-1 : ℝ) ^ k * I_sum) / ((2 * k).factorial : ℝ)) := by
    have hint_deriv' :
        HasImproperIntegralIoi (fun x ↦ iteratedDeriv (2 * k + 1 - 1) f x / x)
          ((-1 : ℝ) ^ k * I_sum) := by
      simpa only [Nat.add_sub_cancel] using hint_deriv
    have hlem := hasImproperIntegralIoi_div_pow_eq_iteratedDeriv (f := f) (k := 2 * p)
      (l := 2 * k + 1) (by omega) hq2p hcd_f
      (fun m hm ↦ iteratedDeriv_cosDiff_pow_zero α β p m hm)
      (fun m _ ↦ iteratedDeriv_cosDiff_pow_bound hp α β m) hint_deriv'
    refine hlem.congr fun x _ ↦ ?_
    simp [cosDiffIntegrand_def, f]
  change improperIntegralIoi (cosDiffIntegrand p (2 * k + 1) α β) = _
  rw [h1.improperIntegralIoi_eq, show (2 * k + 1 - 1) / 2 = k by omega,
    show 2 * k + 1 - 1 = 2 * k by omega]
  dsimp only [I_sum, d, r]; ring

/-! ### Section 4: Example 4.5 (`𝓘_{3, 2}(5, 2)` and `𝓘_{3, 5}(3, 1)`) -/

private lemma cos_cubed_sub_cos_cubed_5_2 (x : ℝ) :
    (Real.cos (5 * x) - Real.cos (2 * x)) ^ 3 =
      (1 / 4 : ℝ) * Real.cos (15 * x) - (3 / 4 : ℝ) * Real.cos (12 * x) +
        (3 / 4 : ℝ) * Real.cos (9 * x) - (3 / 4 : ℝ) * Real.cos (8 * x) -
        (1 / 4 : ℝ) * Real.cos (6 * x) + (9 / 4 : ℝ) * Real.cos (5 * x) -
        (9 / 4 : ℝ) * Real.cos (2 * x) + (3 / 4 : ℝ) * Real.cos (1 * x) := by
  have hcos2 : ∀ y : ℝ, Real.cos (2 * y) = 2 * Real.cos y ^ 2 - 1 := fun y ↦ by
    rw [two_mul, Real.cos_add, ← sq, ← sq, Real.sin_sq]; ring
  have hsin2 : ∀ y : ℝ, Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := fun y ↦ by
    rw [two_mul, Real.sin_add]; ring
  have hcos3 : ∀ y : ℝ, Real.cos (3 * y) = 4 * Real.cos y ^ 3 - 3 * Real.cos y := fun y ↦ by
    rw [show 3 * y = 2 * y + y by ring, Real.cos_add, hcos2, hsin2]
    have hsq : 2 * Real.sin y * Real.cos y * Real.sin y = 2 * Real.cos y * Real.sin y ^ 2 := by
      ring
    rw [hsq, Real.sin_sq]; ring
  have hc2 := hcos2 x
  have hc3 := hcos3 x
  have hc4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, hcos2]
  have hc5 : Real.cos (5 * x) = Real.cos (3 * x) * Real.cos (2 * x) -
      Real.sin (3 * x) * Real.sin (2 * x) := by
    rw [show 5 * x = 3 * x + 2 * x by ring, Real.cos_add]
  have hs3 : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [show 3 * x = 2 * x + x by ring, Real.sin_add, hc2, hsin2]
    ring_nf; simp only [Real.cos_sq']; ring
  have hs2 := hsin2 x
  have hc5' : Real.cos (5 * x) =
      16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x := by
    rw [hc5, hc3, hc2, hs3, hs2]
    calc (4 * Real.cos x ^ 3 - 3 * Real.cos x) * (2 * Real.cos x ^ 2 - 1) -
          (3 * Real.sin x - 4 * Real.sin x ^ 3) * (2 * Real.sin x * Real.cos x)
      _ = (4 * Real.cos x ^ 3 - 3 * Real.cos x) * (2 * Real.cos x ^ 2 - 1) -
            (3 - 4 * Real.sin x ^ 2) * (2 * Real.sin x ^ 2 * Real.cos x) := by ring
      _ = 16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x := by
          rw [Real.sin_sq]; ring
  have hc6 : Real.cos (6 * x) = 2 * Real.cos (3 * x) ^ 2 - 1 := by
    rw [show 6 * x = 2 * (3 * x) by ring, hcos2]
  have hc8 : Real.cos (8 * x) = 2 * Real.cos (4 * x) ^ 2 - 1 := by
    rw [show 8 * x = 2 * (4 * x) by ring, hcos2]
  have hc9 : Real.cos (9 * x) = 4 * Real.cos (3 * x) ^ 3 - 3 * Real.cos (3 * x) := by
    rw [show 9 * x = 3 * (3 * x) by ring, hcos3]
  have hc12 : Real.cos (12 * x) = 2 * Real.cos (6 * x) ^ 2 - 1 := by
    rw [show 12 * x = 2 * (6 * x) by ring, hcos2]
  have hc15 : Real.cos (15 * x) = 4 * Real.cos (5 * x) ^ 3 - 3 * Real.cos (5 * x) := by
    rw [show 15 * x = 3 * (5 * x) by ring, hcos3]
  rw [hc15, hc12, hc9, hc8, hc6, hc5', hc4, hc3, hc2]; ring

/-- **Example 4.5 (first identity)**: `𝓘_{3, 2}(5, 2) = -3π / 4`. -/
theorem cosDiffIntegral_three_two_five_two :
    cosDiffIntegral 3 2 5 2 = -(3 * Real.pi / 4) := by
  let f : ℝ → ℝ := fun x ↦ (Real.cos (5 * x) - Real.cos (2 * x)) ^ 3
  have hcd_f : ContDiff ℝ ⊤ f :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).pow 3
  have hf_eq : f = fun x ↦
      (1 / 4 : ℝ) * Real.cos (15 * x) - (3 / 4 : ℝ) * Real.cos (12 * x) +
        (3 / 4 : ℝ) * Real.cos (9 * x) - (3 / 4 : ℝ) * Real.cos (8 * x) -
        (1 / 4 : ℝ) * Real.cos (6 * x) + (9 / 4 : ℝ) * Real.cos (5 * x) -
        (9 / 4 : ℝ) * Real.cos (2 * x) + (3 / 4 : ℝ) * Real.cos (1 * x) :=
    funext cos_cubed_sub_cos_cubed_5_2
  have hderiv1 : ∀ x : ℝ, iteratedDeriv 1 f x =
      -(15 / 4 : ℝ) * Real.sin (15 * x) + 9 * Real.sin (12 * x) -
        (27 / 4 : ℝ) * Real.sin (9 * x) + 6 * Real.sin (8 * x) +
        (3 / 2 : ℝ) * Real.sin (6 * x) - (45 / 4 : ℝ) * Real.sin (5 * x) +
        (9 / 2 : ℝ) * Real.sin (2 * x) - (3 / 4 : ℝ) * Real.sin (1 * x) := by
    intro x; rw [hf_eq, iteratedDeriv_one]
    have hd : HasDerivAt (fun t : ℝ ↦
        (1 / 4 : ℝ) * Real.cos (15 * t) - (3 / 4 : ℝ) * Real.cos (12 * t) +
          (3 / 4 : ℝ) * Real.cos (9 * t) - (3 / 4 : ℝ) * Real.cos (8 * t) -
          (1 / 4 : ℝ) * Real.cos (6 * t) + (9 / 4 : ℝ) * Real.cos (5 * t) -
          (9 / 4 : ℝ) * Real.cos (2 * t) + (3 / 4 : ℝ) * Real.cos (1 * t))
        (-(15 / 4 : ℝ) * Real.sin (15 * x) + 9 * Real.sin (12 * x) -
          (27 / 4 : ℝ) * Real.sin (9 * x) + 6 * Real.sin (8 * x) +
          (3 / 2 : ℝ) * Real.sin (6 * x) - (45 / 4 : ℝ) * Real.sin (5 * x) +
          (9 / 2 : ℝ) * Real.sin (2 * x) - (3 / 4 : ℝ) * Real.sin (1 * x)) x := by
      have hterm : ∀ (w c : ℝ), HasDerivAt (fun t : ℝ ↦ w * Real.cos (c * t))
          (-w * c * Real.sin (c * x)) x := fun w c ↦ by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (((Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id x).const_mul c)).const_mul w)
      convert (((((((hterm (1 / 4) 15).sub (hterm (3 / 4) 12)).add (hterm (3 / 4) 9)).sub
        (hterm (3 / 4) 8)).sub (hterm (1 / 4) 6)).add (hterm (9 / 4) 5)).sub
        (hterm (9 / 4) 2)).add (hterm (3 / 4) 1) using 1; ring
    exact hd.deriv
  have hint_deriv :
      HasImproperIntegralIoi (fun x ↦ iteratedDeriv 1 f x / x) (-(3 * Real.pi / 4)) := by
    have h15 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 15)).const_mul (-(15 / 4 : ℝ))
    have h12 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 12)).const_mul (9 : ℝ)
    have h9 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 9)).const_mul (-(27 / 4 : ℝ))
    have h8 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 8)).const_mul (6 : ℝ)
    have h6 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 6)).const_mul (3 / 2 : ℝ)
    have h5 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 5)).const_mul (-(45 / 4 : ℝ))
    have h2 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 2)).const_mul (9 / 2 : ℝ)
    have h1 :=
      (hasImproperIntegralIoi_sin_div_of_pos (by norm_num : (0 : ℝ) < 1)).const_mul (-(3 / 4 : ℝ))
    have hloc : ∀ a c : ℝ,
        LocallyIntegrableOn (fun x ↦ a * (Real.sin (c * x) / x)) (Ioi (0 : ℝ)) := fun a c ↦
      ContinuousOn.locallyIntegrableOn
        (by fun_prop (disch := intro x hx; exact hx.ne')) measurableSet_Ioi
    have hsum := (((((((h15.add (hloc _ 15) (hloc _ 12) h12).add
      ((hloc _ 15).add (hloc _ 12)) (hloc _ 9) h9).add
      (((hloc _ 15).add (hloc _ 12)).add (hloc _ 9)) (hloc _ 8) h8).add
      ((((hloc _ 15).add (hloc _ 12)).add (hloc _ 9)).add (hloc _ 8)) (hloc _ 6) h6).add
      (((((hloc _ 15).add (hloc _ 12)).add (hloc _ 9)).add (hloc _ 8)).add (hloc _ 6))
      (hloc _ 5) h5).add
      ((((((hloc _ 15).add (hloc _ 12)).add (hloc _ 9)).add (hloc _ 8)).add (hloc _ 6)).add
        (hloc _ 5)) (hloc _ 2) h2).add
      (((((((hloc _ 15).add (hloc _ 12)).add (hloc _ 9)).add (hloc _ 8)).add (hloc _ 6)).add
        (hloc _ 5)).add (hloc _ 2)) (hloc _ 1) h1)
    convert hsum.congr fun x _ ↦ ?_ using 1
    · ring
    · dsimp only [Pi.add_apply]; rw [hderiv1 x]; ring
  have hmain := hasImproperIntegralIoi_div_pow_eq_iteratedDeriv (f := f) (k := 6) (l := 2)
    (by omega) (by omega) hcd_f
    (fun m hm ↦ iteratedDeriv_cosDiff_pow_zero 5 2 3 m hm)
    (fun m _ ↦ iteratedDeriv_cosDiff_pow_bound (by omega) 5 2 m) hint_deriv
  have hmain' : HasCosDiffIntegral 3 2 5 2 (-(3 * Real.pi / 4)) := by
    have h1 : HasImproperIntegralIoi (cosDiffIntegrand 3 2 5 2)
        (-(3 * Real.pi / 4) / ((2 - 1).factorial : ℝ)) :=
      hmain.congr fun x _ ↦ by simp [cosDiffIntegrand_def, f]
    have hfact : ((2 - 1).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    rwa [hfact, div_one] at h1
  exact hmain'.improperIntegralIoi_eq

private lemma cos_cubed_sub_cos_cubed_3_1 (x : ℝ) :
    (Real.cos (3 * x) - Real.cos (1 * x)) ^ 3 =
      (1 / 4 : ℝ) * Real.cos (9 * x) - (3 / 4 : ℝ) * Real.cos (7 * x) +
        2 * Real.cos (3 * x) - (3 / 2 : ℝ) * Real.cos (1 * x) := by
  have hcos2 : ∀ y : ℝ, Real.cos (2 * y) = 2 * Real.cos y ^ 2 - 1 := fun y ↦ by
    rw [two_mul, Real.cos_add, ← sq, ← sq, Real.sin_sq]; ring
  have hsin2 : ∀ y : ℝ, Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := fun y ↦ by
    rw [two_mul, Real.sin_add]; ring
  have hcos3 : ∀ y : ℝ, Real.cos (3 * y) = 4 * Real.cos y ^ 3 - 3 * Real.cos y := fun y ↦ by
    rw [show 3 * y = 2 * y + y by ring, Real.cos_add, hcos2, hsin2]
    have hsq : 2 * Real.sin y * Real.cos y * Real.sin y = 2 * Real.cos y * Real.sin y ^ 2 := by
      ring
    rw [hsq, Real.sin_sq]; ring
  have hc2 := hcos2 x
  have hc3 := hcos3 x
  have hc4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, hcos2]
  have hs3 : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [show 3 * x = 2 * x + x by ring, Real.sin_add, hc2, hsin2]
    ring_nf; simp only [Real.cos_sq']; ring
  have hs2 := hsin2 x
  have hc7 : Real.cos (7 * x) = Real.cos (4 * x) * Real.cos (3 * x) -
      Real.sin (4 * x) * Real.sin (3 * x) := by
    rw [show 7 * x = 4 * x + 3 * x by ring, Real.cos_add]
  have hs4 : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
    rw [show 4 * x = 2 * (2 * x) by ring, hsin2]
  have hc9 : Real.cos (9 * x) = 4 * Real.cos (3 * x) ^ 3 - 3 * Real.cos (3 * x) := by
    rw [show 9 * x = 3 * (3 * x) by ring, hcos3]
  rw [hc9, hc7, hs4, hs3, hs2, hc4, hc3, hc2]
  calc (4 * Real.cos x ^ 3 - 3 * Real.cos x - Real.cos (1 * x)) ^ 3
    _ = (4 * Real.cos x ^ 3 - 4 * Real.cos x) ^ 3 := by rw [one_mul]; ring
    _ = 1 / 4 * (4 * (4 * Real.cos x ^ 3 - 3 * Real.cos x) ^ 3 -
          3 * (4 * Real.cos x ^ 3 - 3 * Real.cos x)) -
        3 / 4 * ((2 * (2 * Real.cos x ^ 2 - 1) ^ 2 - 1) * (4 * Real.cos x ^ 3 - 3 * Real.cos x) -
          2 * (2 * Real.sin x * Real.cos x) * (2 * Real.cos x ^ 2 - 1) *
            (3 * Real.sin x - 4 * Real.sin x ^ 3)) +
        2 * (4 * Real.cos x ^ 3 - 3 * Real.cos x) - 3 / 2 * Real.cos (1 * x) := by
      rw [one_mul]
      have hsin4 : 2 * (2 * Real.sin x * Real.cos x) * (2 * Real.cos x ^ 2 - 1) *
          (3 * Real.sin x - 4 * Real.sin x ^ 3) =
          4 * Real.cos x * (2 * Real.cos x ^ 2 - 1) * (3 - 4 * Real.sin x ^ 2) *
            Real.sin x ^ 2 := by ring
      rw [hsin4, Real.sin_sq]; ring

/-- **Example 4.5 (second identity)**:
`𝓘_{3, 5}(3, 1) = (1 / 32)(2401 log 7 - 4590 log 3)`. -/
theorem cosDiffIntegral_three_five_three_one :
    cosDiffIntegral 3 5 3 1 = (1 / 32 : ℝ) * (2401 * Real.log 7 - 4590 * Real.log 3) := by
  let f : ℝ → ℝ := fun x ↦ (Real.cos (3 * x) - Real.cos (1 * x)) ^ 3
  have hcd_f : ContDiff ℝ ⊤ f :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).pow 3
  have hf_eq : f = fun x ↦
      ((1 / 4 : ℝ) * Real.cos (9 * x) + (-(3 / 4 : ℝ)) * Real.cos (7 * x)) +
        (2 * Real.cos (3 * x) + (-(3 / 2 : ℝ)) * Real.cos (1 * x)) := by
    ext x; dsimp [f]; rw [cos_cubed_sub_cos_cubed_3_1]; ring
  have hderiv4 : ∀ x : ℝ, iteratedDeriv 4 f x =
      (6561 / 4 : ℝ) * (Real.cos (9 * x) - Real.cos (7 * x)) -
        (321 / 2 : ℝ) * (Real.cos (7 * x) - Real.cos (3 * x)) +
        (3 / 2 : ℝ) * (Real.cos (3 * x) - Real.cos (1 * x)) := by
    intro x
    have hcd_term : ∀ w c : ℝ, ContDiff ℝ ⊤ (fun t : ℝ ↦ w * Real.cos (c * t)) := fun w c ↦
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    rw [hf_eq,
      iteratedDeriv_fun_add (((hcd_term _ 9).add (hcd_term _ 7)).contDiffAt.of_le le_top)
        (((hcd_term _ 3).add (hcd_term _ 1)).contDiffAt.of_le le_top),
      iteratedDeriv_fun_add ((hcd_term _ 9).contDiffAt.of_le le_top)
        ((hcd_term _ 7).contDiffAt.of_le le_top),
      iteratedDeriv_fun_add ((hcd_term _ 3).contDiffAt.of_le le_top)
        ((hcd_term _ 1).contDiffAt.of_le le_top),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      show (4 : ℕ) = 2 * 2 by rfl,
      iteratedDeriv_cos_mul_even 9 2 x, iteratedDeriv_cos_mul_even 7 2 x,
      iteratedDeriv_cos_mul_even 3 2 x, iteratedDeriv_cos_mul_even 1 2 x]
    ring
  let I₄ : ℝ := (6561 / 4 : ℝ) * Real.log |(7 : ℝ) / 9| -
      (321 / 2 : ℝ) * Real.log |(3 : ℝ) / 7| + (3 / 2 : ℝ) * Real.log |(1 : ℝ) / 3|
  have hint_deriv : HasImproperIntegralIoi (fun x ↦ iteratedDeriv 4 f x / x) I₄ := by
    have h1 := (hasImproperIntegralIoi_cos_sub_cos_div
      (by norm_num : (9 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)).const_mul (6561 / 4 : ℝ)
    have h2 := (hasImproperIntegralIoi_cos_sub_cos_div
      (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)).const_mul (321 / 2 : ℝ)
    have h3 := (hasImproperIntegralIoi_cos_sub_cos_div
      (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)).const_mul (3 / 2 : ℝ)
    have hloc : ∀ c a b : ℝ,
        LocallyIntegrableOn (fun x ↦ c * ((Real.cos (a * x) - Real.cos (b * x)) / x))
          (Ioi (0 : ℝ)) := fun c a b ↦
      ContinuousOn.locallyIntegrableOn
        (by fun_prop (disch := intro x hx; exact hx.ne')) measurableSet_Ioi
    have hsub12 := h1.sub (hloc _ 9 7) (hloc _ 7 3) h2
    have hadd123 := hsub12.add ((hloc _ 9 7).sub (hloc _ 7 3)) (hloc _ 3 1) h3
    refine hadd123.congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [hderiv4 x]; ring
  have hmain := hasImproperIntegralIoi_div_pow_eq_iteratedDeriv (f := f) (k := 6) (l := 5)
    (by omega) (by omega) hcd_f
    (fun m hm ↦ iteratedDeriv_cosDiff_pow_zero 3 1 3 m hm)
    (fun m _ ↦ iteratedDeriv_cosDiff_pow_bound (by omega) 3 1 m) hint_deriv
  have hmain' : HasCosDiffIntegral 3 5 3 1 (I₄ / (24 : ℝ)) := by
    have h1 : HasImproperIntegralIoi (cosDiffIntegrand 3 5 3 1)
        (I₄ / ((5 - 1).factorial : ℝ)) :=
      hmain.congr fun x _ ↦ by simp [cosDiffIntegrand_def, f]
    have hfact : ((5 - 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rwa [hfact] at h1
  rw [show cosDiffIntegral 3 5 3 1 = improperIntegralIoi (cosDiffIntegrand 3 5 3 1) from rfl,
    hmain'.improperIntegralIoi_eq]
  dsimp only [I₄]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 9),
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 7),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),
    Real.log_one, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; ring

end Papers.arxiv_2605_26153
