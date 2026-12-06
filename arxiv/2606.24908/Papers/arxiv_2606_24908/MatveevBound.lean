module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "On common values of $F_n$
   and Nathanson's totient function $\Phi(m)$", arXiv:2606.24908 (v1),
   https://arxiv.org/abs/2606.24908v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2606_24908.NathansonTotient
public import TauCeti.NumberTheory.Height.NumberField

/-!
# Matveev Linear Form Bound for $F_{12k} = \Phi(m)$ (`arXiv:2606.24908`, Sections 2–3)

This module establishes the Fibonacci identities (`Eq. (2)` `coe_fib_eq_binet`, `Eq. (3)`, and
$6 \mid F_n \iff 12 \mid n$), computes the logarithmic heights of $\sqrt{5}$, $2$, and
$\phi = (1 + \sqrt{5}) / 2$ in $\mathbb{K} = \mathbb{Q}(\sqrt{5})$, applies Matveev's lower
bound for linear forms in logarithms (`PaperLib.Real.matveev_linearForm_log` /
`PaperLib.Real.mul_log_sub_log_lt_of_matveev`) to deduce the initial upper bound
$k < 1.91 \times 10^{14}$, and derives the reduced linear form inequality (`Eq. (5)`) for
Dujella–Pethő reduction.
-/

public section

namespace Papers.arxiv_2606_24908

/-- **Equation (2)** (Binet's formula): $F_n = \frac{\phi^n - \psi^n}{\sqrt{5}}$ for all
$n \ge 0$. -/
theorem coe_fib_eq_binet (n : ℕ) :
    (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

/-- **Equation (3)** (lower bound): $\phi^{n-2} \le F_n$ for all $n \ge 1$. -/
theorem goldenRatio_pow_sub_two_le_fib {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ (n - 2) ≤ (Nat.fib n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k ih₀ ih₁ =>
    rcases k with _ | _ | u
    · norm_num [Nat.fib_two]
    · have hfib3 : Nat.fib 3 = 2 := by decide
      norm_num [hfib3]
      linarith [Real.goldenRatio_lt_two]
    · have hk1 : 1 ≤ u + 2 + 1 := by omega
      have hfib : (Nat.fib (u + 2 + 2) : ℝ) =
          (Nat.fib (u + 2 + 1) : ℝ) + (Nat.fib (u + 2) : ℝ) := by
        have hnat : Nat.fib (u + 2 + 2) = Nat.fib (u + 2) + Nat.fib (u + 2 + 1) :=
          Nat.fib_add_two (n := u + 2)
        have hnat' : Nat.fib (u + 2 + 2) = Nat.fib (u + 2 + 1) + Nat.fib (u + 2) := by linarith
        exact_mod_cast hnat'
      have hpow : Real.goldenRatio ^ (u + 2) =
          Real.goldenRatio ^ (u + 1) + Real.goldenRatio ^ u := by
        linarith [Real.goldenRatio_pow_sub_goldenRatio_pow u]
      have h1 := ih₀ (by omega)
      have h2 := ih₁ hk1
      simpa [hfib, hpow] using add_le_add h2 h1

/-- **Equation (3)** (upper bound): $F_n \le \phi^{n-1}$ for all $n \ge 1$. -/
theorem fib_le_goldenRatio_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k ih₀ ih₁ =>
    rcases k with _ | u
    · have h1 : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
      norm_num [Nat.fib_two]
      linarith
    · have hk1 : 1 ≤ u + 1 + 1 := by omega
      have hfib : (Nat.fib (u + 1 + 2) : ℝ) =
          (Nat.fib (u + 1 + 1) : ℝ) + (Nat.fib (u + 1) : ℝ) := by
        have hnat : Nat.fib (u + 1 + 2) = Nat.fib (u + 1) + Nat.fib (u + 1 + 1) :=
          Nat.fib_add_two (n := u + 1)
        have hnat' : Nat.fib (u + 1 + 2) = Nat.fib (u + 1 + 1) + Nat.fib (u + 1) := by linarith
        exact_mod_cast hnat'
      have hpow : Real.goldenRatio ^ (u + 2) =
          Real.goldenRatio ^ (u + 1) + Real.goldenRatio ^ u := by
        linarith [Real.goldenRatio_pow_sub_goldenRatio_pow u]
      have h1 := ih₀ (by omega)
      have h2 := ih₁ hk1
      simpa [hfib, hpow] using add_le_add h2 h1

private lemma fib_mod_six_periodic (n : ℕ) : Nat.fib (n + 24) % 6 = Nat.fib n % 6 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih₀ ih₁ =>
    have h1 : Nat.fib (k + 2 + 24) = Nat.fib (k + 24) + Nat.fib (k + 1 + 24) := by
      have heq1 : k + 2 + 24 = (k + 24) + 2 := by omega
      have heq2 : k + 1 + 24 = (k + 24) + 1 := by omega
      rw [heq1, heq2]
      exact Nat.fib_add_two (n := k + 24)
    have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two (n := k)
    rw [h1, h2, Nat.add_mod, ih₀, ih₁, ← Nat.add_mod]

private lemma fib_mod_six_eq_mod_24 (n : ℕ) : Nat.fib n % 6 = Nat.fib (n % 24) % 6 := by
  have hdiv : n = n % 24 + 24 * (n / 24) := (Nat.mod_add_div n 24).symm
  conv_lhs => rw [hdiv]
  induction (n / 24) with
  | zero => simp
  | succ q ih =>
    rw [show n % 24 + 24 * (q + 1) = (n % 24 + 24 * q) + 24 by omega,
      fib_mod_six_periodic, ih]

/-- Pisano period modulo $6$: $6 \mid F_n$ if and only if $12 \mid n$. -/
theorem six_dvd_fib_iff (n : ℕ) : 6 ∣ Nat.fib n ↔ 12 ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero, fib_mod_six_eq_mod_24]
  have hr : n % 24 < 24 := Nat.mod_lt n (by decide)
  have h12 : 12 ∣ n ↔ n % 24 = 0 ∨ n % 24 = 12 := by omega
  rw [h12]
  interval_cases h : n % 24 <;> decide

/-- Structural consequences for any solution $(n, m)$ of $F_n = \Phi(m)$ with $m \ge 79$:
$n = 12k$ for some $k \ge 7$ and $m < 12k$. -/
theorem exists_twelve_mul_of_fib_eq_nathansonTotient
    {n m : ℕ} (hm : 79 ≤ m) (heq : Nat.fib n = nathansonTotient m) :
    ∃ k : ℕ, 7 ≤ k ∧ n = 12 * k ∧ m < 12 * k := by
  have h6phi : 6 ∣ nathansonTotient m := six_dvd_nathansonTotient (by omega)
  have h12n : 12 ∣ n := (six_dvd_fib_iff n).mp (heq ▸ h6phi)
  obtain ⟨k, rfl⟩ := h12n
  have hpow_lt : (2 : ℝ) ^ (m - 1) < (2 : ℝ) ^ (12 * k - 1) := by
    have hlow : (2 : ℝ) ^ (m - 1) < (nathansonTotient m : ℝ) := by
      have hnat : 2 ^ m - 2 ^ (m - 2) ≤ nathansonTotient m :=
        nathansonTotient_ge_two_pow_sub (by omega)
      have hcast : ((2 ^ m - 2 ^ (m - 2) : ℕ) : ℝ) ≤ (nathansonTotient m : ℝ) :=
        Nat.cast_le.mpr hnat
      let u := m - 2
      have hm_eq : m = u + 2 := by omega
      have hm1_eq : m - 1 = u + 1 := by omega
      have h2pow : (2 : ℕ) ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_sub h2pow, Nat.cast_pow, Nat.cast_pow] at hcast
      have hcast' : (2 : ℝ) ^ (u + 2) - (2 : ℝ) ^ u ≤ (nathansonTotient m : ℝ) := by
        simpa [hm_eq, show m - 2 = u from rfl] using hcast
      rw [pow_add] at hcast'
      have hpos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
      rw [hm1_eq, pow_add]
      linarith
    have hk_pos : 1 ≤ 12 * k := by
      by_contra hk0
      have hk_eq : 12 * k = 0 := by omega
      rw [hk_eq, Nat.fib_zero] at heq
      have hpos := nathansonTotient_pos (by omega : 1 ≤ m)
      omega
    have hhigh : (Nat.fib (12 * k) : ℝ) < (2 : ℝ) ^ (12 * k - 1) := by
      calc (Nat.fib (12 * k) : ℝ)
          ≤ Real.goldenRatio ^ (12 * k - 1) := fib_le_goldenRatio_pow_sub_one hk_pos
        _ < (2 : ℝ) ^ (12 * k - 1) :=
            pow_lt_pow_left₀ Real.goldenRatio_lt_two Real.goldenRatio_pos.le (by omega)
    rw [heq] at hhigh
    exact hlow.trans hhigh
  have hlt_sub : m - 1 < 12 * k - 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
  exact ⟨k, by omega, rfl, by omega⟩

/-- The real quadratic field $\mathbb{K} = \mathbb{Q}(\sqrt{5}) \subset \mathbb{R}$. -/
noncomputable def quadFieldSqrt5 : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt 5}

private lemma irrational_sqrt_five : Irrational (Real.sqrt 5) :=
  Nat.prime_five.irrational_sqrt

/-- Minimal polynomial of $\sqrt{5}$ over $\mathbb{Q}$ is $X^2 - 5$. -/
theorem minpoly_sqrt_five :
    minpoly ℚ (Real.sqrt 5) = Polynomial.X ^ 2 - Polynomial.C 5 := by
  have hint : IsIntegral ℚ (Real.sqrt 5) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C 5 (by decide), by simp⟩
  have hdvd : minpoly ℚ (Real.sqrt 5) ∣ Polynomial.X ^ 2 - Polynomial.C 5 :=
    minpoly.dvd ℚ (Real.sqrt 5)
      (show Polynomial.aeval (Real.sqrt 5) (Polynomial.X ^ 2 - Polynomial.C 5) = 0 by simp)
  have hdeg_gt : 1 < (minpoly ℚ (Real.sqrt 5)).natDegree := by
    by_contra hle
    have h1 : (minpoly ℚ (Real.sqrt 5)).natDegree = 1 := by
      have hpos := minpoly.natDegree_pos hint
      omega
    have hcoeff1 : (minpoly ℚ (Real.sqrt 5)).coeff 1 = 1 := by
      rw [← h1, Polynomial.coeff_natDegree, (minpoly.monic hint).leadingCoeff]
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one
      (by omega : (minpoly ℚ (Real.sqrt 5)).natDegree ≤ 1)
    rw [hcoeff1, map_one, one_mul] at hlin
    have hroot := minpoly.aeval ℚ (Real.sqrt 5)
    rw [hlin] at hroot
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hroot
    exact irrational_sqrt_five ⟨-(minpoly ℚ (Real.sqrt 5)).coeff 0, by push_cast; linarith⟩
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C (5 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C 5 (by decide)
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hmonic.ne_zero hq
  have hmp_ne : minpoly ℚ (Real.sqrt 5) ≠ 0 := (minpoly.monic hint).ne_zero
  have hdeg_sum : (minpoly ℚ (Real.sqrt 5)).natDegree + q.natDegree = 2 := by
    have h := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul hmp_ne hq_ne] at h
    exact h.symm
  have hq_deg : q.natDegree = 0 := by omega
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq_lc : q.coeff 0 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hint).leadingCoeff,
      one_mul, hq_C, Polynomial.leadingCoeff_C] at hlc
    exact hlc.symm
  rw [hq_C, hq_lc, map_one, mul_one] at hq
  exact hq.symm

/-- $[\mathbb{Q}(\sqrt{5}) : \mathbb{Q}] = 2$. -/
theorem finrank_quadFieldSqrt5 : Module.finrank ℚ quadFieldSqrt5 = 2 := by
  have hint : IsIntegral ℚ (Real.sqrt 5) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C 5 (by decide), by simp⟩
  rw [quadFieldSqrt5, IntermediateField.adjoin.finrank hint, minpoly_sqrt_five,
    Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (5 : ℚ))]

/-- $\sqrt{5} \in \mathbb{Q}(\sqrt{5})$. -/
theorem sqrt_five_mem_quadField : Real.sqrt 5 ∈ quadFieldSqrt5 :=
  IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 5)

/-- $2 \in \mathbb{Q}(\sqrt{5})$. -/
theorem two_mem_quadField : (2 : ℝ) ∈ quadFieldSqrt5 :=
  quadFieldSqrt5.algebraMap_mem 2

/-- $\phi = (1 + \sqrt{5}) / 2 \in \mathbb{Q}(\sqrt{5})$. -/
theorem goldenRatio_mem_quadField : Real.goldenRatio ∈ quadFieldSqrt5 := by
  rw [Real.goldenRatio]
  exact quadFieldSqrt5.div_mem
    (quadFieldSqrt5.add_mem (quadFieldSqrt5.one_mem) sqrt_five_mem_quadField)
    two_mem_quadField

private lemma absLogHeight₁_two : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
  simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 2

/-- Absolute logarithmic height $h(\sqrt{5}) = \frac{1}{2} \log 5$. -/
theorem absLogHeight₁_sqrt_five : NumberField.absLogHeight₁ (Real.sqrt 5) = Real.log 5 / 2 := by
  have h2 : 2 * NumberField.absLogHeight₁ (Real.sqrt 5) = Real.log 5 := by
    calc 2 * NumberField.absLogHeight₁ (Real.sqrt 5)
        = ((2 : ℕ) : ℝ) * NumberField.absLogHeight₁ (Real.sqrt 5) := by norm_num
      _ = NumberField.absLogHeight₁ ((Real.sqrt 5) ^ 2) :=
          (NumberField.absLogHeight₁_pow (Real.sqrt 5) 2).symm
      _ = NumberField.absLogHeight₁ (5 : ℝ) := by norm_num
      _ = Real.log 5 := by simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 5
  linarith

/-- Absolute logarithmic height $h(\phi) = \frac{1}{2} \log \phi$. -/
theorem absLogHeight₁_goldenRatio :
    NumberField.absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio / 2 := by
  classical
  let K := quadFieldSqrt5
  have hint_Q : IsIntegral ℚ (Real.sqrt 5) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C 5 (by decide), by simp⟩
  have hfd : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_Q
  have : NumberField K := ⟨⟩
  have hfin : Module.finrank ℚ K = 2 := finrank_quadFieldSqrt5
  let α : K := ⟨Real.goldenRatio, goldenRatio_mem_quadField⟩
  have hmap : NumberField.absLogHeight₁ Real.goldenRatio = NumberField.absLogHeight₁ α :=
    NumberField.absLogHeight₁_map K.val.toRingHom α
  rw [hmap, NumberField.absLogHeight₁_eq_div α, hfin]
  have hα_sq : α ^ 2 = α + 1 := by
    ext
    exact Real.goldenRatio_sq
  have hfin_zero : ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
    unfold Real.posLog
    have hv_nonneg : 0 ≤ v α := apply_nonneg v α
    have hv_le : v α ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hsq : (v α) ^ 2 = v (α + 1) := by
        rw [← map_pow, hα_sq]
      have hadd : v (α + 1) ≤ max (v α) (v 1) := NumberField.FinitePlace.add_le v α 1
      rw [map_one, max_eq_left hgt.le] at hadd
      nlinarith
    exact max_eq_left (Real.log_nonpos hv_nonneg hv_le)
  let σ₁ : K →+* ℂ := Complex.ofRealHom.comp K.val.toRingHom
  let v₁ : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk σ₁
  have hv₁_apply : v₁ α = Real.goldenRatio := by
    rw [NumberField.InfinitePlace.apply]
    change ‖(Real.goldenRatio : ℂ)‖ = Real.goldenRatio
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
  have hv₁_real : NumberField.InfinitePlace.IsReal v₁ := by
    rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
    ext x
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq, σ₁]
  have hv₁_mult : v₁.mult = 1 := hv₁_real.mult_eq_one
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hint_Q
  have hgen : pb.gen = ⟨Real.sqrt 5, sqrt_five_mem_quadField⟩ :=
    IntermediateField.adjoin.powerBasis_gen hint_Q
  have hmp_gen : minpoly ℚ pb.gen = minpoly ℚ (Real.sqrt 5) := by
    rw [hgen]
    exact (minpoly.algHom_eq K.val Subtype.val_injective _).symm
  let φ₂ : K →ₐ[ℚ] ℂ :=
    pb.lift (-(Real.sqrt 5 : ℂ)) (by
      rw [hmp_gen, minpoly_sqrt_five]
      simp only [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
      norm_cast
      norm_num)
  let σ₂ : K →+* ℂ := φ₂.toRingHom
  let v₂ : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk σ₂
  have hσ₂_sqrt : σ₂ ⟨Real.sqrt 5, sqrt_five_mem_quadField⟩ = -(Real.sqrt 5 : ℂ) := by
    change φ₂ ⟨Real.sqrt 5, sqrt_five_mem_quadField⟩ = -(Real.sqrt 5 : ℂ)
    rw [← hgen]
    exact pb.lift_gen _ _
  have hσ₂_α : σ₂ α = (Real.goldenConj : ℂ) := by
    have hα_eq : (2 : K) * α = 1 + ⟨Real.sqrt 5, sqrt_five_mem_quadField⟩ := by
      ext
      change 2 * Real.goldenRatio = 1 + Real.sqrt 5
      rw [Real.goldenRatio]
      ring
    have hmap2 := congrArg σ₂ hα_eq
    simp only [map_mul, map_ofNat, map_add, map_one, hσ₂_sqrt] at hmap2
    have hdiv : σ₂ α = (1 - (Real.sqrt 5 : ℂ)) / 2 := by
      linear_combination hmap2 / 2
    rw [hdiv]
    simp [Real.goldenConj]
  have hv₂_apply : v₂ α = |Real.goldenConj| := by
    rw [NumberField.InfinitePlace.apply, hσ₂_α]
    exact Complex.norm_real Real.goldenConj
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    intro heq
    have hval := congrArg (fun v : NumberField.InfinitePlace K ↦ v α) heq
    rw [hv₁_apply, hv₂_apply] at hval
    have hlt : |Real.goldenConj| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
    linarith [Real.one_lt_goldenRatio]
  have huniv : (Finset.univ : Finset (NumberField.InfinitePlace K)) = {v₁, v₂} := by
    ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    rw [not_or] at hnot
    have hsum_mult : ∑ w : NumberField.InfinitePlace K, w.mult = 2 := by
      rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank, hfin]
    have hsub : ({v₁, v₂, v} : Finset (NumberField.InfinitePlace K)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun w : NumberField.InfinitePlace K ↦ w.mult) hsub (fun _ _ _ ↦ Nat.zero_le _)
    have hv12 : v₁ ∉ ({v₂, v} : Finset (NumberField.InfinitePlace K)) := by
      simp [hv₁_ne_v₂, Ne.symm hnot.1]
    have hv2v : v₂ ∉ ({v} : Finset (NumberField.InfinitePlace K)) := by
      simp [Ne.symm hnot.2]
    rw [Finset.sum_insert hv12, Finset.sum_insert hv2v, Finset.sum_singleton, hsum_mult,
      hv₁_mult] at hle
    have hv₂_pos : 0 < v₂.mult := NumberField.InfinitePlace.mult_pos
    have hv_pos : 0 < v.mult := NumberField.InfinitePlace.mult_pos
    omega
  rw [NumberField.logHeight₁_eq α, hfin_zero, add_zero, huniv,
    Finset.sum_pair hv₁_ne_v₂, hv₁_mult, hv₁_apply, hv₂_apply]
  have hpos1 : Real.posLog Real.goldenRatio = Real.log Real.goldenRatio := by
    unfold Real.posLog
    exact max_eq_right (Real.log_nonneg Real.one_lt_goldenRatio.le)
  have hpos2 : Real.posLog |Real.goldenConj| = 0 := by
    unfold Real.posLog
    exact max_eq_left (Real.log_nonpos (abs_nonneg _)
      (abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le, (Real.goldenConj_neg.trans zero_lt_one).le⟩))
  rw [hpos1, hpos2]
  push_cast
  ring

/-- Non-vanishing of the linear form $\Lambda = \sqrt{5} \cdot 2^m \cdot \phi^{-12k} - 1 \ne 0$
for all $m \in \mathbb{N}$ and $k \ge 1$. -/
theorem lambda_ne_zero (m : ℕ) {k : ℕ} (_hk : 1 ≤ k) :
    Real.sqrt 5 * (2 : ℝ) ^ (m : ℤ) * Real.goldenRatio ^ (-(12 * (k : ℤ))) - 1 ≠ 0 := by
  intro hzero
  have h1 : Real.sqrt 5 * (2 : ℝ) ^ (m : ℤ) * Real.goldenRatio ^ (-(12 * (k : ℤ))) = 1 :=
    sub_eq_zero.mp hzero
  have hφ_pos : 0 < Real.goldenRatio ^ (12 * k) := pow_pos Real.goldenRatio_pos _
  have hφ_eq : Real.goldenRatio ^ (12 * k) = Real.sqrt 5 * (2 : ℝ) ^ m := by
    have hneg : Real.goldenRatio ^ (-(12 * (k : ℤ))) = (Real.goldenRatio ^ (12 * k))⁻¹ := by
      rw [zpow_neg]
      norm_cast
    rw [hneg, zpow_natCast] at h1
    calc Real.goldenRatio ^ (12 * k)
        = (Real.sqrt 5 * (2 : ℝ) ^ m * (Real.goldenRatio ^ (12 * k))⁻¹) *
            Real.goldenRatio ^ (12 * k) := by rw [h1, one_mul]
      _ = Real.sqrt 5 * (2 : ℝ) ^ m := by
          rw [mul_assoc, inv_mul_cancel₀ hφ_pos.ne', mul_one]
  have hbinet := Real.coe_fib_eq (12 * k)
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hψ_eq :
      Real.goldenConj ^ (12 * k) = (((2 : ℤ) ^ m - (Nat.fib (12 * k) : ℤ)) : ℝ) * Real.sqrt 5 := by
    have hmul : (Nat.fib (12 * k) : ℝ) * Real.sqrt 5 =
        Real.goldenRatio ^ (12 * k) - Real.goldenConj ^ (12 * k) := by
      rw [hbinet, div_mul_cancel₀ _ h5_ne]
    rw [hφ_eq] at hmul
    push_cast
    linarith
  let z : ℤ := (2 : ℤ) ^ m - (Nat.fib (12 * k) : ℤ)
  have hsq : (Real.goldenConj ^ 2) ^ (12 * k) = ((5 * z ^ 2 : ℤ) : ℝ) := by
    calc (Real.goldenConj ^ 2) ^ (12 * k)
        = (Real.goldenConj ^ (12 * k)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = ((z : ℝ) * Real.sqrt 5) ^ 2 := by
          rw [hψ_eq]
          simp [z]
      _ = (z : ℝ) ^ 2 * (Real.sqrt 5) ^ 2 := mul_pow _ _ 2
      _ = ((5 * z ^ 2 : ℤ) : ℝ) := by
          rw [Real.sq_sqrt (by norm_num)]
          push_cast
          ring
  have hψ2_pos : 0 < Real.goldenConj ^ 2 := sq_pos_of_neg Real.goldenConj_neg
  have hψ2_lt_one : Real.goldenConj ^ 2 < 1 := by
    have habs : |Real.goldenConj| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
    nlinarith [abs_nonneg Real.goldenConj, sq_abs Real.goldenConj]
  have hpow_pos : 0 < (Real.goldenConj ^ 2) ^ (12 * k) := pow_pos hψ2_pos _
  have hpow_le : (Real.goldenConj ^ 2) ^ (12 * k) ≤ 1 := pow_le_one₀ hψ2_pos.le hψ2_lt_one.le
  rw [hsq] at hpow_pos hpow_le
  have hz_pos : (0 : ℤ) < 5 * z ^ 2 := by exact_mod_cast hpow_pos
  have hz_le : 5 * z ^ 2 ≤ 1 := by exact_mod_cast hpow_le
  rcases eq_or_ne z 0 with hz0 | hz0
  · rw [hz0] at hz_pos
    norm_num at hz_pos
  · have hzsq : (1 : ℤ) ≤ z ^ 2 := sq_pos_of_ne_zero hz0
    omega

/-- **Equation (4)**: For any solution $F_{12k} = \Phi(m)$ with $m \ge 79$ and $k \ge 1$,
$$\left\lvert 1 - \frac{\sqrt{5} \cdot 2^m}{\phi^{12k}} \right\rvert
  \le \frac{9 \cdot 2^{2m/3}}{4 \cdot \phi^{12k}}.$$ -/
theorem inequality_four
    {m k : ℕ} (hm : 79 ≤ m) (_hk : 1 ≤ k) (heq : Nat.fib (12 * k) = nathansonTotient m) :
    |1 - Real.sqrt 5 * (2 : ℝ) ^ m / Real.goldenRatio ^ (12 * k)| ≤
      (9 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / (4 * Real.goldenRatio ^ (12 * k)) := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_ne : Real.sqrt 5 ≠ 0 := h5_pos.ne'
  have hφ_pos : 0 < Real.goldenRatio ^ (12 * k) := pow_pos Real.goldenRatio_pos _
  have hphi_formula :
      (nathansonTotient m : ℝ) =
        (2 : ℝ) ^ m +
          ∑ d ∈ m.divisors.filter (1 < ·),
            (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (m / d) := by
    have hZ := nathansonTotient_eq_sum_moebius (by omega : 1 < m)
    have hR : (nathansonTotient m : ℝ) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (m / d) := by
      exact_mod_cast hZ
    rw [hR, ← Finset.add_sum_erase m.divisors _ (Nat.one_mem_divisors.mpr (by omega : m ≠ 0))]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.div_one]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd1, hdm, hm0⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
      exact ⟨⟨hdm, hm0⟩, by omega⟩
    · rintro ⟨⟨hdm, hm0⟩, hd1⟩
      exact ⟨by omega, hdm, hm0⟩
  have hbinet_eq :
      Real.goldenRatio ^ (12 * k) - Real.sqrt 5 * (2 : ℝ) ^ m =
        Real.goldenConj ^ (12 * k) +
          Real.sqrt 5 *
            ∑ d ∈ m.divisors.filter (1 < ·),
              (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (m / d) := by
    have h1 : (Nat.fib (12 * k) : ℝ) * Real.sqrt 5 =
        Real.goldenRatio ^ (12 * k) - Real.goldenConj ^ (12 * k) := by
      rw [Real.coe_fib_eq, div_mul_cancel₀ _ h5_ne]
    have h2 : (Nat.fib (12 * k) : ℝ) * Real.sqrt 5 = (nathansonTotient m : ℝ) * Real.sqrt 5 := by
      rw [heq]
    rw [hphi_formula] at h2
    linarith
  have hψ_le : |Real.goldenConj ^ (12 * k)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _)
      (abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le, (Real.goldenConj_neg.trans zero_lt_one).le⟩)
  have hsum_le := abs_sum_moebius_two_pow_le hm
  have hsqrt5_lt : Real.sqrt 5 < 2.237 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2pow_gt : (80 : ℝ) ≤ (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) := by
    have h1 : (2 : ℝ) ^ (52 : ℝ) ≤ (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hmR : (79 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith)
    have h2 : (80 : ℝ) ≤ (2 : ℝ) ^ (52 : ℝ) := by
      rw [show (52 : ℝ) = ((52 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact h2.trans h1
  have hnum_le :
      |Real.goldenRatio ^ (12 * k) - Real.sqrt 5 * (2 : ℝ) ^ m| ≤
        (9 / 4 : ℝ) * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) := by
    calc |Real.goldenRatio ^ (12 * k) - Real.sqrt 5 * (2 : ℝ) ^ m|
        = |Real.goldenConj ^ (12 * k) +
            Real.sqrt 5 *
              ∑ d ∈ m.divisors.filter (1 < ·),
                (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (m / d)| := by rw [hbinet_eq]
      _ ≤ |Real.goldenConj ^ (12 * k)| +
            |Real.sqrt 5 *
              ∑ d ∈ m.divisors.filter (1 < ·),
                (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (m / d)| := abs_add_le _ _
      _ = |Real.goldenConj ^ (12 * k)| +
            Real.sqrt 5 *
              |∑ d ∈ m.divisors.filter (1 < ·),
                (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (m / d)| := by
          rw [abs_mul, abs_of_pos h5_pos]
      _ ≤ 1 + Real.sqrt 5 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) := by
          gcongr
      _ ≤ (9 / 4 : ℝ) * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) := by
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((2 * (m : ℝ)) / 3)]
  have hdiv :
      |1 - Real.sqrt 5 * (2 : ℝ) ^ m / Real.goldenRatio ^ (12 * k)| =
        |Real.goldenRatio ^ (12 * k) - Real.sqrt 5 * (2 : ℝ) ^ m| /
          Real.goldenRatio ^ (12 * k) := by
    have h1 : 1 - Real.sqrt 5 * (2 : ℝ) ^ m / Real.goldenRatio ^ (12 * k) =
        (Real.goldenRatio ^ (12 * k) - Real.sqrt 5 * (2 : ℝ) ^ m) /
          Real.goldenRatio ^ (12 * k) := by
      rw [sub_div, div_self hφ_pos.ne']
    rw [h1, abs_div, abs_of_pos hφ_pos]
  rw [hdiv]
  calc |Real.goldenRatio ^ (12 * k) - Real.sqrt 5 * (2 : ℝ) ^ m| / Real.goldenRatio ^ (12 * k)
      ≤ ((9 / 4 : ℝ) * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / Real.goldenRatio ^ (12 * k) :=
        div_le_div_of_nonneg_right hnum_le hφ_pos.le
    _ = (9 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / (4 * Real.goldenRatio ^ (12 * k)) := by ring

/-- **Initial Matveev upper bound**: for any solution $F_{12k} = \Phi(m)$ with $m \ge 79$ and
$k \ge 1$, we have $k < 1.91 \times 10^{14}$ (`k < 191 * 10 ^ 12`). -/
theorem matveev_bound_k
    {m k : ℕ} (hm : 79 ≤ m) (hk : 1 ≤ k) (heq : Nat.fib (12 * k) = nathansonTotient m) :
    k < 191 * 10 ^ 12 := by
  obtain ⟨k', hk'7, _, hm_lt⟩ := exists_twelve_mul_of_fib_eq_nathansonTotient hm heq
  have hk_eq' : k = k' := by omega
  subst hk_eq'
  have hint_Q : IsIntegral ℚ (Real.sqrt 5) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C 5 (by decide), by simp⟩
  let E := quadFieldSqrt5
  have hfd : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint_Q
  have hfin : Module.finrank ℚ E = 2 := finrank_quadFieldSqrt5
  let γ : Fin 3 → E :=
    ![⟨Real.sqrt 5, sqrt_five_mem_quadField⟩,
      ⟨2, two_mem_quadField⟩,
      ⟨Real.goldenRatio, goldenRatio_mem_quadField⟩]
  let b : Fin 3 → ℤ := ![1, (m : ℤ), -(12 * (k : ℤ))]
  let A : Fin 3 → ℝ := ![1.7, 1.4, 0.49]
  let B : ℝ := ((12 * k : ℕ) : ℝ)
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i
    fin_cases i
    · dsimp [γ]; exact Real.sqrt_pos.mpr (by norm_num)
    · dsimp [γ]; norm_num
    · dsimp [γ]; exact Real.goldenRatio_pos
  have hΛ_eq :
      PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
        Real.sqrt 5 * (2 : ℝ) ^ (m : ℤ) * Real.goldenRatio ^ (-(12 * (k : ℤ))) - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]
    simp [γ, b, mul_assoc]
  have hΛ_ne : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hΛ_eq]
    exact lambda_ne_zero m hk
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := by
    intro i
    fin_cases i
    · dsimp [b, B]
      norm_num
      exact_mod_cast (by omega : 1 ≤ 12 * k)
    · dsimp [b, B]
      rw [Int.cast_natCast, Nat.abs_cast]
      exact Nat.cast_le.mpr hm_lt.le
    · dsimp [b, B]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, abs_neg,
        abs_of_nonneg (by positivity)]
      push_cast
      rfl
  have hlog5_lt : Real.log 5 < 1.61 := lt_trans Real.log_five_lt_d9 (by norm_num)
  have hlog2_lt : Real.log 2 < 0.69315 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogφ_lt : Real.log Real.goldenRatio < 0.485 := by
    have hφ_lt : Real.goldenRatio < 1.62 := by
      rw [Real.goldenRatio]
      have hs5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have h := Real.log_lt_log Real.goldenRatio_pos hφ_lt
    have h162 : (1.62 : ℝ) < (2 : ℝ) ^ (23 / 33 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 33)]
      rw [← Real.rpow_mul (by norm_num)]
      rw [show (1.62 : ℝ) ^ (33 : ℝ) = (1.62 : ℝ) ^ (33 : ℕ) from Real.rpow_natCast _ 33,
        show (2 : ℝ) ^ (23 / 33 * (33 : ℝ)) = (2 : ℝ) ^ (23 : ℕ) by
          rw [show (23 / 33 : ℝ) * 33 = ((23 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      norm_num
    have hl162 : Real.log 1.62 < 0.485 := by
      have hlog := Real.log_lt_log (by norm_num) h162
      rw [Real.log_rpow (by norm_num)] at hlog
      linarith
    exact h.trans hl162
  have hlogφ_gt : 0.48103 < Real.log Real.goldenRatio := by
    have hφ_gt : (1.618 : ℝ) < Real.goldenRatio := by
      rw [Real.goldenRatio]
      have hs5 : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have h2gt : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog13 : (2.56464 : ℝ) < Real.log 13 := by
      have hpow : (2 : ℝ) ^ (37 : ℕ) < (13 : ℝ) ^ (10 : ℕ) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlog5 : Real.log 5 < 1.609438 := lt_trans Real.log_five_lt_d9 (by norm_num)
    have hφsq : (2.618 : ℝ) < Real.goldenRatio ^ 2 := by
      rw [Real.goldenRatio_sq]
      linarith
    have hratio_pos : 0 < (13 : ℝ) / (5 * Real.goldenRatio ^ 2) := by positivity
    have hlin := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlin
    push_cast at hlin
    have hfrac_le : (13 : ℝ) / (5 * Real.goldenRatio ^ 2) ≤ 13 / (5 * 2.618) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    intro i
    fin_cases i
    · dsimp [γ, A]
      rw [hfin, Nat.cast_ofNat, absLogHeight₁_sqrt_five]
      have hs5_gt1 : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hlog_s5 : Real.log (Real.sqrt 5) = Real.log 5 / 2 := Real.log_sqrt (by norm_num)
      rw [abs_of_pos (Real.log_pos hs5_gt1), hlog_s5]
      refine max_le (by linarith) (max_le (by linarith) (by norm_num))
    · dsimp [γ, A]
      rw [hfin, Nat.cast_ofNat, absLogHeight₁_two]
      rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      refine max_le (by linarith) (max_le (by linarith) (by norm_num))
    · dsimp [γ, A]
      rw [hfin, Nat.cast_ofNat, absLogHeight₁_goldenRatio]
      rw [abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]
      refine max_le (by linarith) (max_le (by linarith) (by norm_num))
  have hub :
      |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤
        ((9 / 4 : ℝ) * (2 : ℝ) ^ (8 * k)) * Real.goldenRatio ^ (-((12 * k : ℕ) : ℝ)) := by
    rw [hΛ_eq]
    have h4 := inequality_four hm hk heq
    have habs_symm :
        |Real.sqrt 5 * (2 : ℝ) ^ (m : ℤ) * Real.goldenRatio ^ (-(12 * (k : ℤ))) - 1| =
          |1 - Real.sqrt 5 * (2 : ℝ) ^ m / Real.goldenRatio ^ (12 * k)| := by
      rw [abs_sub_comm]
      congr 1
      rw [zpow_natCast, zpow_neg, div_eq_mul_inv]
      norm_cast
    rw [habs_symm]
    refine h4.trans ?_
    have h2m_le : (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) ≤ (2 : ℝ) ^ (8 * k) := by
      have hexp : (2 * (m : ℝ)) / 3 ≤ ((8 * k : ℕ) : ℝ) := by
        have hmR : (m : ℝ) < ((12 * k : ℕ) : ℝ) := Nat.cast_lt.mpr hm_lt
        push_cast at hmR ⊢
        linarith
      calc (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)
          ≤ (2 : ℝ) ^ (((8 * k : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (8 * k) := Real.rpow_natCast 2 (8 * k)
    have hrpow_φ : Real.goldenRatio ^ (-((12 * k : ℕ) : ℝ)) =
        (Real.goldenRatio ^ (12 * k))⁻¹ := by
      rw [Real.rpow_neg Real.goldenRatio_pos.le, Real.rpow_natCast]
    rw [hrpow_φ, div_eq_mul_inv]
    calc (9 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) * (4 * Real.goldenRatio ^ (12 * k))⁻¹
        = ((9 / 4 : ℝ) * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) * (Real.goldenRatio ^ (12 * k))⁻¹ := by
          ring
      _ ≤ ((9 / 4 : ℝ) * (2 : ℝ) ^ (8 * k)) * (Real.goldenRatio ^ (12 * k))⁻¹ := by
          gcongr
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev E hγ_pos hΛ_ne hB hA
    (by positivity) Real.goldenRatio_pos hub
  rw [hfin, PaperLib.Real.matveevLowerBoundRHS_def] at hmat
  have hprodA : (∏ i : Fin 3, A i) = 1.7 * 1.4 * 0.49 := by
    simp [Fin.prod_univ_three, A, mul_assoc]
  rw [hprodA] at hmat
  have h3_rpow : ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) < 141 := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog2_d : Real.log ((2 : ℕ) : ℝ) < 0.69315 := by simpa using hlog2_lt
  have h12k_ge : (84 : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast (by omega : 84 ≤ 12 * k)
  have h1logB_pos : 0 < 1 + Real.log B := by
    have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    linarith
  have hrhs_bound :
      1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
        (1 + Real.log ((2 : ℕ) : ℝ)) * (1 + Real.log B) * (1.7 * 1.4 * 0.49) <
        114 * 10 ^ 10 * (1 + Real.log B) := by
    have hc :
        1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
          (1 + Real.log ((2 : ℕ) : ℝ)) * (1.7 * 1.4 * 0.49) < 114 * 10 ^ 10 := by
      have h3_pos : (0 : ℝ) < ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) := by positivity
      have hl_pos : (0 : ℝ) < 1 + Real.log ((2 : ℕ) : ℝ) := by positivity
      have hprod_lt :
          ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * (1 + Real.log ((2 : ℕ) : ℝ)) < 141 * (1 + 0.69315) :=
        mul_lt_mul'' h3_rpow (by linarith) h3_pos.le hl_pos.le
      have hnum :
          1.4 * (30 : ℝ) ^ (3 + 3) * ((2 : ℕ) : ℝ) ^ 2 * (1.7 * 1.4 * 0.49) = 4760894880 := by
        norm_num
      have h114 : (114 : ℝ) * 10 ^ 10 = 1140000000000 := by norm_num
      rw [h114]
      calc 1.4 * (30 : ℝ) ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
            (1 + Real.log ((2 : ℕ) : ℝ)) * (1.7 * 1.4 * 0.49)
          = (1.4 * (30 : ℝ) ^ (3 + 3) * ((2 : ℕ) : ℝ) ^ 2 * (1.7 * 1.4 * 0.49)) *
              (((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * (1 + Real.log ((2 : ℕ) : ℝ))) := by ring
        _ < 4760894880 * (141 * (1 + 0.69315)) := by
            rw [hnum]
            exact mul_lt_mul_of_pos_left hprod_lt (by norm_num)
        _ < 1140000000000 := by norm_num
    have hrearr :
        1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
          (1 + Real.log ((2 : ℕ) : ℝ)) * (1 + Real.log B) * (1.7 * 1.4 * 0.49) =
          (1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
            (1 + Real.log ((2 : ℕ) : ℝ)) * (1.7 * 1.4 * 0.49)) * (1 + Real.log B) := by ring
    rw [hrearr]
    exact mul_lt_mul_of_pos_right hc h1logB_pos
  have hlogC : Real.log ((9 / 4 : ℝ) * (2 : ℝ) ^ (8 * k)) =
      Real.log (9 / 4) + (8 * k : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hlogC] at hmat
  have hlog94_lt : Real.log (9 / 4) < 1 := by
    have : (9 / 4 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa using Real.log_lt_log (by norm_num) this
  have hcoeff : (0.227 : ℝ) * (k : ℝ) < 1 + 1140000000000 * (1 + Real.log B) := by
    have hkR : (7 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk'7
    have hlhs_ge : (0.227 : ℝ) * (k : ℝ) ≤
        ((12 * k : ℕ) : ℝ) * Real.log Real.goldenRatio - (8 * k : ℝ) * Real.log 2 := by
      push_cast
      nlinarith [hlogφ_gt, hlog2_lt]
    have h114 : (114 : ℝ) * 10 ^ 10 = 1140000000000 := by norm_num
    rw [h114] at hrhs_bound
    linarith [hmat.trans hrhs_bound]
  by_contra hnot_lt
  have hk_ge : 191 * 10 ^ 12 ≤ k := Nat.not_lt.mp hnot_lt
  have hkR_ge : (191000000000000 : ℝ) ≤ (k : ℝ) := by
    have : (191000000000000 : ℕ) ≤ k := by omega
    exact_mod_cast this
  have hlogB_le : Real.log B ≤ (k : ℝ) / 191000000000000 + 36 := by
    have hB_pos : 0 < B := by linarith
    have hB_le : B ≤ (2 : ℝ) ^ 52 * ((k : ℝ) / 191000000000000) := by
      have hB_eq : B = 12 * (k : ℝ) := by dsimp [B]; push_cast; ring
      rw [hB_eq]
      norm_num
      linarith
    have hlog_step : Real.log B ≤ 52 * Real.log 2 + Real.log ((k : ℝ) / 191000000000000) := by
      calc Real.log B ≤ Real.log ((2 : ℝ) ^ 52 * ((k : ℝ) / 191000000000000)) :=
            Real.log_le_log hB_pos hB_le
        _ = 52 * Real.log 2 + Real.log ((k : ℝ) / 191000000000000) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            norm_num
    have hlog_lin : Real.log ((k : ℝ) / 191000000000000) ≤ (k : ℝ) / 191000000000000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith [hlog2_lt]
  linarith

/-- **Equation (5)**: For any solution $F_{12k} = \Phi(m)$ with $79 \le m$, $1 \le k \le K$,
$$\left\lvert m \frac{\log 2}{\log \phi} - 12k + \frac{\log \sqrt{5}}{\log \phi} \right\rvert
  < \frac{4.5}{\log \phi} \left(\frac{32}{27}\right)^{4K} \left(\frac{\phi}{1.5}\right)^{-12k}.$$ -/
theorem inequality_five
    {m k K : ℕ} (hm : 79 ≤ m) (hk : 1 ≤ k) (hkK : k ≤ K)
    (heq : Nat.fib (12 * k) = nathansonTotient m) :
    0 < |(m : ℝ) * (Real.log 2 / Real.log Real.goldenRatio) - (12 * k : ℕ) +
          Real.log (Real.sqrt 5) / Real.log Real.goldenRatio| ∧
      |(m : ℝ) * (Real.log 2 / Real.log Real.goldenRatio) - (12 * k : ℕ) +
          Real.log (Real.sqrt 5) / Real.log Real.goldenRatio| <
        (4.5 / Real.log Real.goldenRatio) * ((32 / 27 : ℝ) ^ (4 * K)) *
          ((Real.goldenRatio / 1.5) ^ (-((12 * k : ℕ) : ℝ))) := by
  obtain ⟨k', hk'7, _, hm_lt⟩ := exists_twelve_mul_of_fib_eq_nathansonTotient hm heq
  have hk_eq' : k = k' := by omega
  subst hk_eq'
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  set φ : ℝ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hlogφ_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  let z : ℝ := Real.log (Real.sqrt 5) + (m : ℝ) * Real.log 2 -
    ((12 * k : ℕ) : ℝ) * Real.log φ
  have hexp_z : Real.exp z = Real.sqrt 5 * (2 : ℝ) ^ m / φ ^ (12 * k) := by
    dsimp [z]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log h5_pos, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log hφ_pos, div_eq_mul_inv]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 : Real.exp z = 1 := by rw [hz0, Real.exp_zero]
    rw [hexp_z] at h1
    apply lambda_ne_zero m hk
    dsimp [φ] at h1
    rw [zpow_natCast, zpow_neg, ← div_eq_mul_inv]
    norm_cast at h1 ⊢
    exact sub_eq_zero.mpr h1
  have h4 := inequality_four hm hk heq
  have hexp_sub : |Real.exp z - 1| ≤
      (9 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / (4 * φ ^ (12 * k)) := by
    rwa [hexp_z, abs_sub_comm]
  have hz_abs_lt : |z| < (4.5 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k) := by
    have h2m_lt : (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) < (2 : ℝ) ^ (8 * k) := by
      have hexp : (2 * (m : ℝ)) / 3 < ((8 * k : ℕ) : ℝ) := by
        have hmR : (m : ℝ) < ((12 * k : ℕ) : ℝ) := Nat.cast_lt.mpr hm_lt
        push_cast at hmR ⊢
        linarith
      calc (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)
          < (2 : ℝ) ^ (((8 * k : ℕ) : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
        _ = (2 : ℝ) ^ (8 * k) := Real.rpow_natCast 2 (8 * k)
    have hstrict :
        (9 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / (4 * φ ^ (12 * k)) <
          (2.25 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k) := by
      have h1 : (9 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / (4 * φ ^ (12 * k)) =
          (2.25 * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3)) / φ ^ (12 * k) := by ring
      rw [h1]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2m_lt (by norm_num))
        (pow_pos hφ_pos _)
    rcases lt_or_gt_of_ne hz_ne with hz_neg | hz_pos
    · have hexp_lt_half : |Real.exp z - 1| < 1 / 2 := by
        refine hexp_sub.trans_lt (hstrict.trans ?_)
        have hφ12 : (321 : ℝ) < φ ^ 12 := by
          have h12 : φ ^ 12 = 144 * φ + 89 := by
            have := Real.goldenRatio_sq
            change φ ^ 2 = φ + 1 at this
            linear_combination
              (φ ^ 10 + φ ^ 9 + 2 * φ ^ 8 + 3 * φ ^ 7 + 5 * φ ^ 6 + 8 * φ ^ 5 +
                13 * φ ^ 4 + 21 * φ ^ 3 + 34 * φ ^ 2 + 55 * φ + 89) * this
          rw [h12]
          have hφ_gt : (1.618 : ℝ) < φ := by
            dsimp [φ]
            rw [Real.goldenRatio]
            have hs5 : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
            linarith
          linarith
        have hratio : ((2 : ℝ) ^ 8 / φ ^ 12) ^ k ≤ ((256 / 321 : ℝ)) ^ 7 := by
          have hbase_le : (2 : ℝ) ^ 8 / φ ^ 12 ≤ 256 / 321 := by
            rw [div_le_div_iff₀ (pow_pos hφ_pos 12) (by norm_num)]
            nlinarith
          calc ((2 : ℝ) ^ 8 / φ ^ 12) ^ k
              ≤ (256 / 321 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
            _ ≤ (256 / 321 : ℝ) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'7
        have hpow_rearr : (2 : ℝ) ^ (8 * k) / φ ^ (12 * k) =
            ((2 : ℝ) ^ 8 / φ ^ 12) ^ k := by
          rw [div_pow ((2 : ℝ) ^ 8) (φ ^ 12) k, ← pow_mul, ← pow_mul]
        rw [mul_div_assoc, hpow_rearr]
        have hnum_lt : (2.25 : ℝ) * (256 / 321 : ℝ) ^ 7 < 1 / 2 := by norm_num
        linarith [mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2.25)]
      have hexp_gt_half : 1 / 2 < Real.exp z := by
        have := (abs_lt.mp hexp_lt_half).1
        linarith
      have hmvt : 1 - Real.exp z ≥ Real.exp z * (-z) := by
        have h := Real.add_one_le_exp (-z)
        rw [Real.exp_neg] at h
        have hexp_pos : 0 < Real.exp z := Real.exp_pos z
        have hmul := mul_le_mul_of_nonneg_left h hexp_pos.le
        rw [mul_add, mul_one, mul_inv_cancel₀ hexp_pos.ne'] at hmul
        linarith
      rw [abs_of_neg hz_neg]
      have h1 : -z < 2 * (1 - Real.exp z) := by nlinarith
      have h2 : 1 - Real.exp z = |Real.exp z - 1| := by
        rw [abs_of_neg (by linarith : Real.exp z - 1 < 0)]
        ring
      rw [h2] at h1
      calc -z < 2 * |Real.exp z - 1| := h1
        _ < 2 * ((2.25 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k)) :=
            mul_lt_mul_of_pos_left (hexp_sub.trans_lt hstrict) (by norm_num)
        _ = (4.5 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k) := by ring
    · rw [abs_of_pos hz_pos]
      have h1 : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
      have h2 : Real.exp z - 1 = |Real.exp z - 1| := (abs_of_pos (by linarith)).symm
      rw [h2] at h1
      calc z ≤ |Real.exp z - 1| := h1
        _ < (2.25 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k) := hexp_sub.trans_lt hstrict
        _ < (4.5 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (by positivity))
              (pow_pos hφ_pos _)
  have hdiv_z :
      |(m : ℝ) * (Real.log 2 / Real.log φ) - (12 * k : ℕ) +
        Real.log (Real.sqrt 5) / Real.log φ| = |z| / Real.log φ := by
    conv_rhs => rw [← abs_of_pos hlogφ_pos]
    rw [← abs_div]
    congr 1
    dsimp [z]
    field_simp [hlogφ_pos.ne']
    ring
  rw [hdiv_z]
  refine ⟨div_pos (abs_pos.mpr hz_ne) hlogφ_pos, ?_⟩
  have hident :
      (2 : ℝ) ^ (8 * k) / φ ^ (12 * k) =
        ((32 / 27 : ℝ) ^ (4 * k)) * ((φ / 1.5) ^ (-((12 * k : ℕ) : ℝ))) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow φ 1.5 (12 * k), inv_div]
    have hpow2 : (2 : ℝ) ^ (8 * k) = (4 : ℝ) ^ (4 * k) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (4 * k) = 8 * k by ring]
    have hpow15 : (1.5 : ℝ) ^ (12 * k) = (27 / 8 : ℝ) ^ (4 * k) := by
      rw [show (27 / 8 : ℝ) = (1.5 : ℝ) ^ 3 by norm_num, ← pow_mul,
        show 3 * (4 * k) = 12 * k by ring]
    have hfrac : ((32 / 27 : ℝ) ^ (4 * k)) * ((27 / 8 : ℝ) ^ (4 * k)) = (4 : ℝ) ^ (4 * k) := by
      rw [← mul_pow]
      norm_num
    calc (2 : ℝ) ^ (8 * k) / φ ^ (12 * k)
        = (4 : ℝ) ^ (4 * k) / φ ^ (12 * k) := by rw [hpow2]
      _ = (((32 / 27 : ℝ) ^ (4 * k)) * ((27 / 8 : ℝ) ^ (4 * k))) / φ ^ (12 * k) := by rw [hfrac]
      _ = ((32 / 27 : ℝ) ^ (4 * k)) * ((1.5 : ℝ) ^ (12 * k) / φ ^ (12 * k)) := by
          rw [hpow15, mul_div_assoc]
  have hmono : (32 / 27 : ℝ) ^ (4 * k) ≤ (32 / 27 : ℝ) ^ (4 * K) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc |z| / Real.log φ
      < ((4.5 * (2 : ℝ) ^ (8 * k)) / φ ^ (12 * k)) / Real.log φ :=
        div_lt_div_of_pos_right hz_abs_lt hlogφ_pos
    _ = (4.5 / Real.log φ) * ((2 : ℝ) ^ (8 * k) / φ ^ (12 * k)) := by
        ring
    _ = (4.5 / Real.log φ) *
          (((32 / 27 : ℝ) ^ (4 * k)) * ((φ / 1.5) ^ (-((12 * k : ℕ) : ℝ)))) := by
        rw [hident]
    _ ≤ (4.5 / Real.log φ) *
          (((32 / 27 : ℝ) ^ (4 * K)) * ((φ / 1.5) ^ (-((12 * k : ℕ) : ℝ)))) := by
        gcongr
    _ = (4.5 / Real.log φ) * ((32 / 27 : ℝ) ^ (4 * K)) *
          ((φ / 1.5) ^ (-((12 * k : ℕ) : ℝ))) := by ring

end Papers.arxiv_2606_24908
