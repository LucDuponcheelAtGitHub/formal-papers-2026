module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa and Guillermo Núñez Ponasso,
"The Minimal Absolute Value of Sums of Fifth Roots of Unity", arXiv:2607.00825 (v2),
https://arxiv.org/abs/2607.00825. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Cyclotomic Weight Sums, Lucas Sequences, and Congruence Exponents

Foundational definitions and preliminary results for determining the minimal absolute value of
non-vanishing weight-`n` sums of `ℓ`-th roots of unity (`arXiv:2607.00825v2`):
1. **Integer-indexed Lucas numbers and Fibonacci–Lucas identities**: extends `Nat.lucas` to `ℤ` via
   `intLucas k = Int.fib (k + 1) + Int.fib (k - 1)`, proving recurrences, reflection, period-`4`
   residues modulo `5`, non-divisibility by `5`, and `Nat.greatestFib` order properties.
2. **Weight-`n` root-of-unity sums and quadratic cases**: defines `stdPrimRoot`, `weightRootSums`,
   `cyclotomicWeightSums`, and `minRootSumNorm`, proving primitive-root invariance and exact
   formulas for `ℓ ∈ {2, 3, 4, 6}`.
3. **Lucas congruence sets and exponent `κ(n)`**: defines `lucasCongrSet`, `lucasMaxIdx`, and
   `fifthLucasExp`, proving boundedness, nonemptiness, congruence-class monotonicity, and the
   Lucas-interval characterization of `κ(n)`.

## Main declarations

* `Papers.arxiv_2607_00825.intLucas`, `Papers.arxiv_2607_00825.intLucas_natCast`,
  `Papers.arxiv_2607_00825.intLucas_add_two`, `Papers.arxiv_2607_00825.intLucas_neg`,
  `Papers.arxiv_2607_00825.intLucas_add_four_modEq_five`,
  `Papers.arxiv_2607_00825.five_not_dvd_intLucas`,
  `Papers.arxiv_2607_00825.five_not_dvd_two_mul_intLucas`.
* `Papers.arxiv_2607_00825.lucas_eq_fib_succ_add_pred`,
  `Papers.arxiv_2607_00825.lucas_eq_fib_add_two_mul_fib_pred`,
  `Papers.arxiv_2607_00825.lucas_succ_add_lucas_pred`,
  `Papers.arxiv_2607_00825.lucas_mod_five`, `Papers.arxiv_2607_00825.lucas_mod_five_ne_zero`,
  `Papers.arxiv_2607_00825.lucas_modEq_two_mul_lucas_succ`,
  `Papers.arxiv_2607_00825.lucas_add_four_modEq_five`,
  `Papers.arxiv_2607_00825.isGreatest_greatestFib`,
  `Papers.arxiv_2607_00825.two_le_greatestFib`.
* `Papers.arxiv_2607_00825.stdPrimRoot`, `Papers.arxiv_2607_00825.weightRootSums`,
  `Papers.arxiv_2607_00825.cyclotomicWeightSums`, `Papers.arxiv_2607_00825.minRootSumNorm`,
  `Papers.arxiv_2607_00825.weightRootSums_eq_cyclotomicWeightSums`,
  `Papers.arxiv_2607_00825.sInf_norm_weightRootSums_eq_minRootSumNorm`,
  `Papers.arxiv_2607_00825.minRootSumNorm_two`, `Papers.arxiv_2607_00825.minRootSumNorm_three`,
  `Papers.arxiv_2607_00825.minRootSumNorm_four`, `Papers.arxiv_2607_00825.minRootSumNorm_six`.
* `Papers.arxiv_2607_00825.lucasCongrSet`, `Papers.arxiv_2607_00825.lucasMaxIdx`,
  `Papers.arxiv_2607_00825.fifthLucasExp`, `Papers.arxiv_2607_00825.coe_fifthLucasExp_eq_max`,
  `Papers.arxiv_2607_00825.fifthLucasExp_le_of_le_of_modEq`,
  `Papers.arxiv_2607_00825.fifthLucasExp_eq_iff`,
  `Papers.arxiv_2607_00825.exists_lucas_interval_of_not_dvd_five`.

## Source correspondence

* `arXiv:2607.00825v2`, Section 1: `Σ_ℓ(n)`, `σ_ℓ(n)`, quadratic cases
  `ℓ ∈ {2, 3, 4, 6}`, Fibonacci–Lucas identities, `κ_i(n)`, `κ(n)`, `ν(k)`.
* `arXiv:2607.00825v2`, Section 3: modulo-`5` Lucas residues and interval
  characterization of `κ(n)`.

## Formalization Notes

* Formalization note (`arXiv:2607.00825v2`, Section 1, illustrative example for `κ_2(7)`): the
  prose example states `κ_2(7) = 2` since `2 L_2 = 6 ≤ 7`, whereas `2 L_2 = 6 ≡ 1 (mod 5)` is not
  congruent to `7 ≡ 2 (mod 5)`. The largest `k` with `2 L_k ≤ 7` and `2 L_k ≡ 7 (mod 5)` is
  `k = 1`, so `κ_2(7) = 1` (`Papers.arxiv_2607_00825.lucasMaxIdx_two_seven`,
  `Papers.arxiv_2607_00825.lucasMaxIdx_two_seven_ne_two`). The resulting value `κ(7) = 3` is
  unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

/-- The integer-indexed Lucas sequence `L_k := F_{k + 1} + F_{k - 1}`, extending `Nat.lucas` to
all `k ∈ ℤ`. -/
def intLucas (k : ℤ) : ℤ := Int.fib (k + 1) + Int.fib (k - 1)
/-- Definitional expansion `intLucas k = Int.fib (k + 1) + Int.fib (k - 1)`. -/
theorem intLucas_def (k : ℤ) : intLucas k = Int.fib (k + 1) + Int.fib (k - 1) := rfl
@[simp, grind =] theorem intLucas_zero : intLucas 0 = 2 := rfl
@[simp, grind =] theorem intLucas_one : intLucas 1 = 1 := rfl

/-- Two-step linear recurrence `L_{k + 2} = L_{k + 1} + L_k` on `ℤ`. -/
theorem intLucas_add_two (k : ℤ) : intLucas (k + 2) = intLucas (k + 1) + intLucas k := by
  have h1 : Int.fib (k + 2 + 1) = Int.fib (k + 1) + Int.fib (k + 2) := by
    simpa [add_assoc] using Int.fib_add_two (k + 1)
  have h2 := Int.fib_add_two (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h2
  simp only [intLucas_def, show k + 2 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega,
    show k + 1 - 1 = k by omega]; omega
/-- Shifted two-step recurrence `L_k = L_{k - 1} + L_{k - 2}` on `ℤ`. -/
theorem intLucas_sub_two_add (k : ℤ) : intLucas k = intLucas (k - 1) + intLucas (k - 2) := by
  simpa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] using
    intLucas_add_two (k - 2)
@[simp, grind =] theorem intLucas_natCast (m : ℕ) : intLucas m = (Nat.lucas m : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 =>
    rw [Nat.cast_add, Nat.cast_ofNat, intLucas_add_two, Nat.lucas_add_two]
    push_cast at ih1 ⊢; omega

/-- Reflection law `L_{-k} = L_k` for even `k` and `L_{-k} = -L_k` for odd `k`. -/
theorem intLucas_neg (k : ℤ) :
    intLucas (-k) = if Even k then intLucas k else -intLucas k := by
  rw [intLucas_def, intLucas_def, show -k + 1 = -(k - 1) by omega, show -k - 1 = -(k + 1) by omega,
    Int.fib_neg (k - 1), Int.fib_neg (k + 1)]
  rcases Int.even_or_odd k with hk | hk
  · have h1 : ¬ Even (k - 1) := by rcases hk with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
    have h2 : ¬ Even (k + 1) := by rcases hk with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
    simp [hk, h1, h2, add_comm]
  · have h1 : Even (k - 1) := by rcases hk with ⟨r, rfl⟩; exact ⟨r, by omega⟩
    have h2 : Even (k + 1) := by rcases hk with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
    simp only [h1, h2, Int.not_even_iff_odd.mpr hk, ↓reduceIte]; omega

/-- Centered Fibonacci–Lucas sum `L_{k + 2} + L_k = 5 F_{k + 1}` on `ℤ`. -/
theorem intLucas_add_two_add_intLucas (k : ℤ) :
    intLucas (k + 2) + intLucas k = 5 * Int.fib (k + 1) := by
  have h1 := Int.fib_add_two (k + 1); have h2 := Int.fib_add_two k
  have h3 := Int.fib_add_two (k - 1)
  rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h1
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h3
  simp only [intLucas_def, show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega]; omega
/-- Half-period sign flip `L_{k + 2} ≡ -L_k (mod 5)` for integer-indexed Lucas numbers. -/
theorem intLucas_add_two_modEq_five (k : ℤ) : intLucas (k + 2) ≡ -intLucas k [ZMOD 5] :=
  Int.modEq_iff_dvd.mpr ⟨-Int.fib (k + 1), by linarith [intLucas_add_two_add_intLucas k]⟩
/-- Period-`4` congruence `L_{k + 4} ≡ L_k (mod 5)` for integer-indexed Lucas numbers. -/
theorem intLucas_add_four_modEq_five (k : ℤ) : intLucas (k + 4) ≡ intLucas k [ZMOD 5] := by
  have h1 := intLucas_add_two_modEq_five (k + 2); rw [show k + 2 + 2 = k + 4 by omega] at h1
  exact h1.trans ((intLucas_add_two_modEq_five k).neg.trans (by simp [Int.ModEq]))
/-- Step congruence `L_k ≡ 2 L_{k + 1} (mod 5)` on `ℤ`. -/
theorem intLucas_modEq_two_mul_intLucas_add_one (k : ℤ) :
    intLucas k ≡ 2 * intLucas (k + 1) [ZMOD 5] :=
  Int.modEq_iff_dvd.mpr ⟨2 * Int.fib (k + 1) - intLucas k,
    by linarith [intLucas_add_two k, intLucas_add_two_add_intLucas k]⟩

/-- Exact modulo-`5` residue of `intLucas k` according to `k % 4 ∈ {0, 1, 2, 3}`. -/
theorem intLucas_emod_five (k : ℤ) :
    intLucas k % 5 =
      if k % 4 = 0 then 2 else if k % 4 = 1 then 1 else if k % 4 = 2 then 3 else 4 := by
  have hstep : ∀ q r : ℤ, intLucas (r + 4 * q) % 5 = intLucas r % 5 := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      intro r; have h4 := intLucas_add_four_modEq_five (r + 4 * (q : ℤ))
      rw [show r + 4 * (q : ℤ) + 4 = r + 4 * ((q : ℤ) + 1) by ring] at h4
      exact (Int.ModEq.eq h4).trans (ih r)
    | pred q ih =>
      intro r; have h4 := intLucas_add_four_modEq_five (r + 4 * (-(q : ℤ) - 1))
      rw [show r + 4 * (-(q : ℤ) - 1) + 4 = r + 4 * (-(q : ℤ)) by ring] at h4
      exact (Int.ModEq.eq h4.symm).trans (ih r)
  have hmod : intLucas k % 5 = intLucas (k % 4) % 5 := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 4]
    exact hstep (k / 4) (k % 4)
  rw [hmod]
  have hr0 := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
  have hr4 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
    · rw [h]; decide
/-- No integer-indexed Lucas number is divisible by `5`. -/
theorem five_not_dvd_intLucas (k : ℤ) : ¬ (5 : ℤ) ∣ intLucas k := by
  rw [Int.dvd_iff_emod_eq_zero]; have h := intLucas_emod_five k; omega
/-- Twice an integer-indexed Lucas number is never divisible by `5`. -/
theorem five_not_dvd_two_mul_intLucas (k : ℤ) : ¬ (5 : ℤ) ∣ 2 * intLucas k := by
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod]; have h := intLucas_emod_five k; omega

/-- Centered Fibonacci expression `L_m = F_{m + 1} + F_{m - 1}` for `1 ≤ m`. -/
theorem lucas_eq_fib_succ_add_pred {m : ℕ} (hm : 1 ≤ m) :
    Nat.lucas m = Nat.fib (m + 1) + Nat.fib (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := Nat.lucas_succ_eq_fib_add_fib_add_two k
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega]; omega
/-- Linear Fibonacci expression `L_m = F_m + 2 F_{m - 1}` for `1 ≤ m`. -/
theorem lucas_eq_fib_add_two_mul_fib_pred {m : ℕ} (hm : 1 ≤ m) :
    Nat.lucas m = Nat.fib m + 2 * Nat.fib (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := Nat.lucas_succ_eq_fib_add_fib_add_two k
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [show k + 1 - 1 = k by omega]; omega
/-- Centered Lucas sum `L_{m + 1} + L_{m - 1} = 5 F_m` for `1 ≤ m`. -/
theorem lucas_succ_add_lucas_pred {m : ℕ} (hm : 1 ≤ m) :
    Nat.lucas (m + 1) + Nat.lucas (m - 1) = 5 * Nat.fib m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := intLucas_add_two_add_intLucas k
  rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    intLucas_natCast, intLucas_natCast, Int.fib_natCast] at h
  have hz : (Nat.lucas (k + 1 + 1) + Nat.lucas (k + 1 - 1) : ℤ) = 5 * Nat.fib (k + 1) := by
    simpa [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega] using h
  exact_mod_cast hz
/-- Exact modulo-`5` residue of `Nat.lucas m` according to `m % 4 ∈ {0, 1, 2, 3}`. -/
theorem lucas_mod_five (m : ℕ) :
    Nat.lucas m % 5 =
      if m % 4 = 0 then 2 else if m % 4 = 1 then 1 else if m % 4 = 2 then 3 else 4 := by
  have h := intLucas_emod_five m; rw [intLucas_natCast] at h; norm_cast at h
/-- `Nat.lucas m % 5` is never `0`. -/
theorem lucas_mod_five_ne_zero (m : ℕ) : Nat.lucas m % 5 ≠ 0 := by
  have h := lucas_mod_five m; split_ifs at h <;> omega
/-- Congruence `L_m ≡ 2 L_{m + 1} (mod 5)` on `ℕ`. -/
theorem lucas_modEq_two_mul_lucas_succ (m : ℕ) :
    Nat.lucas m ≡ 2 * Nat.lucas (m + 1) [MOD 5] := by
  rw [Nat.ModEq, Nat.mul_mod, lucas_mod_five m, lucas_mod_five (m + 1)]
  have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
  rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
    simp [h, hm4]
/-- Period-`4` congruence `L_{m + 4} ≡ L_m (mod 5)` on `ℕ`. -/
theorem lucas_add_four_modEq_five (m : ℕ) : Nat.lucas (m + 4) ≡ Nat.lucas m [MOD 5] := by
  rw [Nat.ModEq, lucas_mod_five (m + 4), lucas_mod_five m]; simp
/-- `Nat.greatestFib k` is the greatest index `m` satisfying `Nat.fib m ≤ k`. -/
theorem isGreatest_greatestFib (k : ℕ) :
    IsGreatest {m : ℕ | Nat.fib m ≤ k} (Nat.greatestFib k) :=
  ⟨Nat.fib_greatestFib_le k, fun _ hm ↦ Nat.le_greatestFib.mpr hm⟩
/-- For every `1 ≤ k`, `2 ≤ Nat.greatestFib k`. -/
theorem two_le_greatestFib {k : ℕ} (hk : 1 ≤ k) : 2 ≤ Nat.greatestFib k :=
  Nat.le_greatestFib.mpr (by simpa using hk)

/-- The standard complex primitive `ℓ`-th root of unity `exp(2πi / ℓ)`. -/
noncomputable def stdPrimRoot (ℓ : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))
/-- Definitional equality for `stdPrimRoot`. -/
theorem stdPrimRoot_def (ℓ : ℕ) : stdPrimRoot ℓ = Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ)) :=
  rfl
/-- For `1 ≤ ℓ`, `stdPrimRoot ℓ` is a primitive `ℓ`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_stdPrimRoot {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : IsPrimitiveRoot (stdPrimRoot ℓ) ℓ :=
  Complex.isPrimitiveRoot_exp ℓ (by omega)
/-- `stdPrimRoot ℓ` lies on the complex unit circle for every `ℓ : ℕ`. -/
@[simp, grind =] theorem norm_stdPrimRoot (ℓ : ℕ) : ‖stdPrimRoot ℓ‖ = 1 := by
  rw [stdPrimRoot_def, show (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
    ((2 * Real.pi / ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The finite set of weight-`n` sums `∑_{i < ℓ} a_i ζ^i` with `a : Fin ℓ → ℕ` and
`∑_{i < ℓ} a_i = n`. -/
noncomputable def weightRootSums (ζ : ℂ) (ℓ n : ℕ) : Finset ℂ := by
  classical
  exact ((Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (n + 1)).filter
    fun a ↦ ∑ i, a i = n).image fun a ↦ ∑ i : Fin ℓ, (a i : ℂ) * ζ ^ (i : ℕ)

/-- Definitional expansion of `weightRootSums`. -/
theorem weightRootSums_def (ζ : ℂ) (ℓ n : ℕ) :
    weightRootSums ζ ℓ n = (by
      classical
      exact ((Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (n + 1)).filter
        fun a ↦ ∑ i, a i = n).image fun a ↦ ∑ i : Fin ℓ, (a i : ℂ) * ζ ^ (i : ℕ)) := rfl

@[simp]
theorem mem_weightRootSums_iff {ζ : ℂ} {ℓ n : ℕ} {s : ℂ} :
    s ∈ weightRootSums ζ ℓ n ↔
      ∃ a : Fin ℓ → ℕ, (∑ i, a i = n) ∧ ∑ i : Fin ℓ, (a i : ℂ) * ζ ^ (i : ℕ) = s := by
  classical
  simp only [weightRootSums, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  refine ⟨fun ⟨a, ⟨_, hsum⟩, ha⟩ ↦ ⟨a, hsum, ha⟩, fun ⟨a, hsum, ha⟩ ↦ ⟨a, ⟨fun i ↦ ?_, hsum⟩, ha⟩⟩
  have hle := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The canonical finite set `Σ_ℓ(n)` of weight-`n` sums of `ℓ`-th roots of unity generated by
`stdPrimRoot ℓ`. -/
noncomputable def cyclotomicWeightSums (ℓ n : ℕ) : Finset ℂ := weightRootSums (stdPrimRoot ℓ) ℓ n
/-- Definitional equality `cyclotomicWeightSums ℓ n = weightRootSums (stdPrimRoot ℓ) ℓ n`. -/
theorem cyclotomicWeightSums_def (ℓ n : ℕ) :
    cyclotomicWeightSums ℓ n = weightRootSums (stdPrimRoot ℓ) ℓ n := rfl
@[simp] theorem mem_cyclotomicWeightSums_iff {ℓ n : ℕ} {s : ℂ} :
    s ∈ cyclotomicWeightSums ℓ n ↔
      ∃ a : Fin ℓ → ℕ,
        (∑ i, a i = n) ∧ ∑ i : Fin ℓ, (a i : ℂ) * (stdPrimRoot ℓ) ^ (i : ℕ) = s :=
  mem_weightRootSums_iff

/-- Any two primitive `ℓ`-th roots of unity generate the exact same finite set of weight-`n` sums
in `ℂ`. -/
theorem weightRootSums_eq_of_isPrimitiveRoot {ζ₁ ζ₂ : ℂ} {ℓ : ℕ}
    (h₁ : IsPrimitiveRoot ζ₁ ℓ) (h₂ : IsPrimitiveRoot ζ₂ ℓ) (n : ℕ) :
    weightRootSums ζ₁ ℓ n = weightRootSums ζ₂ ℓ n := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · ext s; simp
  · suffices hsub : ∀ {ξ₁ ξ₂ : ℂ}, IsPrimitiveRoot ξ₁ ℓ → IsPrimitiveRoot ξ₂ ℓ →
        weightRootSums ξ₁ ℓ n ⊆ weightRootSums ξ₂ ℓ n from
      Finset.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁)
    intro ξ₁ ξ₂ hξ₁ hξ₂ s hs
    rw [mem_weightRootSums_iff] at hs ⊢; rcases hs with ⟨a, hsum, rfl⟩
    let _ : NeZero ℓ := ⟨hℓ.ne'⟩
    obtain ⟨r, -, hr_cop, rfl⟩ := (hξ₂.isPrimitiveRoot_iff).mp hξ₁
    let u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime r hr_cop
    let f : Fin ℓ ≃ Fin ℓ :=
      (ZMod.finEquiv ℓ).toEquiv.trans
        ((MulAction.toPerm u).trans (ZMod.finEquiv ℓ).toEquiv.symm)
    have hf_pow : ∀ i : Fin ℓ, (ξ₂ ^ r) ^ (i : ℕ) = ξ₂ ^ (f i : ℕ) := fun i ↦ by
      have hval : (f i : ℕ) = (r * (i : ℕ)) % ℓ := by
        cases ℓ with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m =>
          have hfin : ∀ z : ZMod (m + 1), ((ZMod.finEquiv (m + 1)).symm z : ℕ) = z.val :=
            fun _ ↦ rfl
          have hfin_i : ZMod.finEquiv (m + 1) i = (i.val : ZMod (m + 1)) := by
            change i = Fin.ofNat (m + 1) i.val; ext; simp
          change ((ZMod.finEquiv (m + 1)).symm
            (u * (ZMod.finEquiv (m + 1) i) : ZMod (m + 1)) : ℕ) = r * i.val % (m + 1)
          rw [hfin, hfin_i, ← ZMod.val_natCast (m + 1) (r * i.val)]
          congr 1; simp [u, ZMod.coe_unitOfCoprime]
      rw [← pow_mul, hval, pow_eq_pow_of_modEq (Nat.mod_modEq (r * i) ℓ).symm hξ₂.pow_eq_one]
    refine ⟨a ∘ f.symm, (Equiv.sum_comp f.symm a).trans hsum, ?_⟩
    exact ((Equiv.sum_comp f fun j ↦ ((a (f.symm j) : ℕ) : ℂ) * ξ₂ ^ (j : ℕ)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by simp [hf_pow i]))

/-- The minimal absolute value `σ_ℓ(n) = inf {|s| : s ∈ Σ_ℓ(n) \ {0}}` of a non-vanishing weight-`n`
sum of `ℓ`-th roots of unity. -/
noncomputable def minRootSumNorm (ℓ n : ℕ) : ℝ :=
  sInf (norm '' ((cyclotomicWeightSums ℓ n : Set ℂ) \ {0}))

/-- Definitional equality for `minRootSumNorm`. -/
theorem minRootSumNorm_def (ℓ n : ℕ) :
    minRootSumNorm ℓ n = sInf (norm '' ((cyclotomicWeightSums ℓ n : Set ℂ) \ {0})) := rfl

/-- For any primitive `ℓ`-th root of unity `ζ`, `weightRootSums ζ ℓ n` coincides with
`cyclotomicWeightSums ℓ n`. -/
theorem weightRootSums_eq_cyclotomicWeightSums {ζ : ℂ} {ℓ : ℕ}
    (hζ : IsPrimitiveRoot ζ ℓ) (n : ℕ) :
    weightRootSums ζ ℓ n = cyclotomicWeightSums ℓ n := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · ext s; simp [cyclotomicWeightSums_def]
  · exact weightRootSums_eq_of_isPrimitiveRoot hζ (isPrimitiveRoot_stdPrimRoot hℓ) n

/-- The minimal nonzero norm of weight-`n` sums does not depend on the choice of primitive `ℓ`-th
root of unity `ζ`. -/
theorem sInf_norm_weightRootSums_eq_minRootSumNorm {ζ : ℂ} {ℓ : ℕ}
    (hζ : IsPrimitiveRoot ζ ℓ) (n : ℕ) :
    sInf (norm '' ((weightRootSums ζ ℓ n : Set ℂ) \ {0})) =
      minRootSumNorm ℓ n := by
  rw [weightRootSums_eq_cyclotomicWeightSums hζ, minRootSumNorm_def]

private lemma natCast_mem_cyclotomicWeightSums_diff_zero {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (n : ℂ) ∈ (cyclotomicWeightSums ℓ n : Set ℂ) \ {0} := by
  refine ⟨?_, by simp [show n ≠ 0 by omega]⟩
  rw [Finset.mem_coe, mem_cyclotomicWeightSums_iff]
  refine ⟨fun i ↦ if (i : ℕ) = 0 then n else 0, ?_, ?_⟩ <;>
    · rw [Finset.sum_eq_single ⟨0, hℓ⟩]
      · simp
      · intro i _ hi; have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Every non-vanishing weight-`n` sum in `cyclotomicWeightSums ℓ n` has norm at least
`minRootSumNorm ℓ n`. -/
theorem minRootSumNorm_le_of_mem {ℓ n : ℕ} {s : ℂ}
    (hs : s ∈ cyclotomicWeightSums ℓ n) (hs0 : s ≠ 0) : minRootSumNorm ℓ n ≤ ‖s‖ :=
  csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩ ⟨s, ⟨hs, hs0⟩, rfl⟩

/-- For `1 ≤ ℓ` and `1 ≤ n`, some non-vanishing sum in `cyclotomicWeightSums ℓ n` attains
`minRootSumNorm ℓ n`. -/
theorem exists_mem_cyclotomicWeightSums_norm_eq {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    ∃ s ∈ cyclotomicWeightSums ℓ n, s ≠ 0 ∧ ‖s‖ = minRootSumNorm ℓ n := by
  have hfin : (norm '' ((cyclotomicWeightSums ℓ n : Set ℂ) \ {0})).Finite :=
    ((cyclotomicWeightSums ℓ n).finite_toSet.sdiff).image norm
  have hne : (norm '' ((cyclotomicWeightSums ℓ n : Set ℂ) \ {0})).Nonempty :=
    ⟨‖(n : ℂ)‖, (n : ℂ), natCast_mem_cyclotomicWeightSums_diff_zero hℓ hn, rfl⟩
  obtain ⟨s, ⟨hs, hs0⟩, hnorm⟩ := hfin.isCompact.isClosed.csInf_mem hne
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
  exact ⟨s, hs, hs0, hnorm⟩

/-- Greatest-lower-bound characterization of `minRootSumNorm ℓ n` for `1 ≤ ℓ` and `1 ≤ n`. -/
theorem le_minRootSumNorm_iff {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) {r : ℝ} :
    r ≤ minRootSumNorm ℓ n ↔ ∀ s ∈ cyclotomicWeightSums ℓ n, s ≠ 0 → r ≤ ‖s‖ := by
  have hne : (norm '' ((cyclotomicWeightSums ℓ n : Set ℂ) \ {0})).Nonempty :=
    ⟨‖(n : ℂ)‖, (n : ℂ), natCast_mem_cyclotomicWeightSums_diff_zero hℓ hn, rfl⟩
  rw [minRootSumNorm_def, le_csInf_iff ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩ hne]
  exact ⟨fun h s hs hs0 ↦ h ‖s‖ ⟨s, ⟨hs, hs0⟩, rfl⟩,
    by rintro h _ ⟨s, ⟨hs, hs0⟩, rfl⟩; exact h s hs hs0⟩

private lemma stdPrimRoot_two_eq : stdPrimRoot 2 = -1 := by
  rw [stdPrimRoot_def, show (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I by
    push_cast; ring]; exact Complex.exp_pi_mul_I
private lemma stdPrimRoot_four_eq : stdPrimRoot 4 = Complex.I := by
  rw [stdPrimRoot_def, show (2 * Real.pi * Complex.I / ((4 : ℕ) : ℂ)) = Real.pi / 2 * Complex.I by
    push_cast; ring]; exact Complex.exp_pi_div_two_mul_I
private lemma stdPrimRoot_three_re_im :
    (stdPrimRoot 3).re = -1 / 2 ∧ (stdPrimRoot 3).im = Real.sqrt 3 / 2 := by
  rw [stdPrimRoot_def, show (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨by ring, rfl⟩
private lemma stdPrimRoot_six_re_im :
    (stdPrimRoot 6).re = 1 / 2 ∧ (stdPrimRoot 6).im = Real.sqrt 3 / 2 := by
  rw [stdPrimRoot_def, show (2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ)) =
    ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨by norm_num, rfl⟩
private lemma minRootSumNorm_eq_sqrt_of_witness {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    {s : ℂ} (hs : s ∈ cyclotomicWeightSums ℓ n) {r : ℝ} (hr : 0 < r) (hnsq : Complex.normSq s = r)
    (hlb : ∀ t ∈ cyclotomicWeightSums ℓ n, t ≠ 0 → r ≤ Complex.normSq t) :
    minRootSumNorm ℓ n = Real.sqrt r := by
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hnsq; linarith
  refine le_antisymm ((show ‖s‖ = Real.sqrt r by rw [Complex.norm_def, hnsq]) ▸
    minRootSumNorm_le_of_mem hs hs0) ((le_minRootSumNorm_iff hℓ hn).mpr fun t ht ht0 ↦ ?_)
  rw [Complex.norm_def]; exact Real.sqrt_le_sqrt (hlb t ht ht0)
private lemma minRootSumNorm_eq_one_of_witness {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    {s : ℂ} (hs : s ∈ cyclotomicWeightSums ℓ n) (hnsq : Complex.normSq s = 1)
    (hlb : ∀ t ∈ cyclotomicWeightSums ℓ n, t ≠ 0 → 1 ≤ Complex.normSq t) :
    minRootSumNorm ℓ n = 1 := by
  simpa using minRootSumNorm_eq_sqrt_of_witness hℓ hn hs zero_lt_one hnsq hlb
private lemma one_le_int_of_normSq_eq {s : ℂ} {M : ℤ} (hs0 : s ≠ 0)
    (hM : Complex.normSq s = (M : ℝ)) : 1 ≤ M := by
  have hpos : (0 : ℤ) < M := by exact_mod_cast (hM ▸ Complex.normSq_pos.mpr hs0)
  omega
private lemma one_le_real_of_normSq_eq {s : ℂ} {M : ℤ} (hs0 : s ≠ 0)
    (hM : Complex.normSq s = (M : ℝ)) : (1 : ℝ) ≤ (M : ℝ) := by
  exact_mod_cast one_le_int_of_normSq_eq hs0 hM

/-- Exact formula for `σ_2(n)`: `minRootSumNorm 2 n` equals `2` when `2 ∣ n` and `1` otherwise. -/
theorem minRootSumNorm_two {n : ℕ} (hn : 1 ≤ n) :
    minRootSumNorm 2 n = if 2 ∣ n then 2 else 1 := by
  have hnorm_sq : ∀ a : Fin 2 → ℕ,
      Complex.normSq (∑ i : Fin 2, (a i : ℂ) * (stdPrimRoot 2) ^ (i : ℕ)) =
        ((((a 0 : ℤ) - a 1) ^ 2 : ℤ) : ℝ) := fun a ↦ by
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
      stdPrimRoot_two_eq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im]; push_cast; ring
  split_ifs with h2
  · rcases h2 with ⟨k, rfl⟩; have hk : 1 ≤ k := by omega
    let a : Fin 2 → ℕ := ![k + 1, k - 1]
    have hs : ∑ i : Fin 2, (a i : ℂ) * (stdPrimRoot 2) ^ (i : ℕ) ∈
        cyclotomicWeightSums 2 (2 * k) :=
      mem_cyclotomicWeightSums_iff.mpr ⟨a, by simp [a, Fin.sum_univ_two]; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 2, (a i : ℂ) * (stdPrimRoot 2) ^ (i : ℕ)) = 4 := by
      rw [hnorm_sq]; change (((((k + 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)) ^ 2 : ℤ) : ℝ) = 4
      rw [Nat.cast_sub hk]; push_cast; ring
    have heq := minRootSumNorm_eq_sqrt_of_witness (by decide) hn hs (by norm_num) hnsq
      fun t ht ht0 ↦ by
        rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨b, hsum, rfl⟩
        have hm1 := one_le_int_of_normSq_eq ht0 (hnorm_sq b)
        have hsum_z : (b 0 : ℤ) + b 1 = 2 * k := by simp only [Fin.sum_univ_two] at hsum; omega
        set t : ℤ := (k : ℤ) - b 1
        have hm_even : (b 0 : ℤ) - b 1 = 2 * t := by omega
        have ht_nz : t ≠ 0 := by intro h0; rw [hm_even, h0] at hm1; omega
        have ht1 : 1 ≤ t ^ 2 := by
          rcases lt_or_gt_of_ne ht_nz with hlt | hgt <;> nlinarith
        have hsq4 : (4 : ℤ) ≤ ((b 0 : ℤ) - b 1) ^ 2 := by rw [hm_even]; nlinarith
        have h4r : (4 : ℝ) ≤ ((((b 0 : ℤ) - b 1) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hsq4
        exact (hnorm_sq b).symm ▸ h4r
    exact heq.trans (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    let a : Fin 2 → ℕ := ![k + 1, k]
    have hs : ∑ i : Fin 2, (a i : ℂ) * (stdPrimRoot 2) ^ (i : ℕ) ∈
        cyclotomicWeightSums 2 (2 * k + 1) :=
      mem_cyclotomicWeightSums_iff.mpr ⟨a, by simp [a, Fin.sum_univ_two]; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 2, (a i : ℂ) * (stdPrimRoot 2) ^ (i : ℕ)) = 1 := by
      rw [hnorm_sq]; change (((((k + 1 : ℕ) : ℤ) - (k : ℤ)) ^ 2 : ℤ) : ℝ) = 1; push_cast; ring
    refine minRootSumNorm_eq_one_of_witness (by decide) hn hs hnsq fun t ht ht0 ↦ ?_
    rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨b, _, rfl⟩
    exact (hnorm_sq b).symm ▸ one_le_real_of_normSq_eq ht0 (hnorm_sq b)

/-- Exact formula for `σ_3(n)`: `minRootSumNorm 3 n` equals `√3` when `3 ∣ n` and `1` otherwise. -/
theorem minRootSumNorm_three {n : ℕ} (hn : 1 ≤ n) :
    minRootSumNorm 3 n = if 3 ∣ n then Real.sqrt 3 else 1 := by
  have hζ := stdPrimRoot_three_re_im
  have hζ_sq : (stdPrimRoot 3 ^ 2).re = -1 / 2 ∧ (stdPrimRoot 3 ^ 2).im = -Real.sqrt 3 / 2 := by
    rw [sq, Complex.mul_re, Complex.mul_im, hζ.1, hζ.2]
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hnorm_sq : ∀ a : Fin 3 → ℕ,
      let M : ℤ := (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 -
        (a 0 : ℤ) * a 1 - (a 1 : ℤ) * a 2 - (a 2 : ℤ) * a 0
      Complex.normSq (∑ i : Fin 3, (a i : ℂ) * (stdPrimRoot 3) ^ (i : ℕ)) = (M : ℝ) := by
    intro a M
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
      Fin.val_two, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero,
      hζ.1, hζ.2, hζ_sq.1, hζ_sq.2]; push_cast [M]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩; have hk : 1 ≤ k := by omega
    let a : Fin 3 → ℕ := ![k + 1, k, k - 1]
    have hs : ∑ i : Fin 3, (a i : ℂ) * (stdPrimRoot 3) ^ (i : ℕ) ∈
        cyclotomicWeightSums 3 (3 * k) :=
      mem_cyclotomicWeightSums_iff.mpr
        ⟨a, by rw [Fin.sum_univ_three]; change (k + 1) + k + (k - 1) = 3 * k; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 3, (a i : ℂ) * (stdPrimRoot 3) ^ (i : ℕ)) = 3 := by
      rw [hnorm_sq a]
      change ((((k + 1 : ℕ) : ℤ) ^ 2 + (k : ℤ) ^ 2 + ((k - 1 : ℕ) : ℤ) ^ 2 -
        ((k + 1 : ℕ) : ℤ) * (k : ℤ) - (k : ℤ) * ((k - 1 : ℕ) : ℤ) -
        ((k - 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = 3
      rw [Nat.cast_sub hk]; push_cast; ring
    refine minRootSumNorm_eq_sqrt_of_witness (by decide) hn hs (by norm_num) hnsq fun t ht ht0 ↦ ?_
    rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨b, hsum, rfl⟩
    set M : ℤ := (b 0 : ℤ) ^ 2 + (b 1 : ℤ) ^ 2 + (b 2 : ℤ) ^ 2 -
      (b 0 : ℤ) * b 1 - (b 1 : ℤ) * b 2 - (b 2 : ℤ) * b 0
    have hM1 := one_le_int_of_normSq_eq ht0 (hnorm_sq b)
    have hsum_z : (b 0 : ℤ) + b 1 + b 2 = 3 * k := by simp only [Fin.sum_univ_three] at hsum; omega
    have hM_dvd : 3 ∣ M := ⟨3 * (k : ℤ) ^ 2 - ((b 0 : ℤ) * b 1 + (b 1 : ℤ) * b 2 + (b 2 : ℤ) * b 0),
      by have hsq : ((b 0 : ℤ) + b 1 + b 2) ^ 2 = (3 * (k : ℤ)) ^ 2 := by rw [hsum_z];
         linarith⟩
    have hM3 : 3 ≤ M := by omega
    have h3r : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
    exact (hnorm_sq b).symm ▸ h3r
  · let q := n / 3
    let a : Fin 3 → ℕ := if n % 3 = 1 then ![q + 1, q, q] else ![q + 1, q + 1, q]
    have hs : ∑ i : Fin 3, (a i : ℂ) * (stdPrimRoot 3) ^ (i : ℕ) ∈ cyclotomicWeightSums 3 n := by
      rw [mem_cyclotomicWeightSums_iff]; refine ⟨a, ?_, rfl⟩
      rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with hm | hm
      · simp [a, hm, Fin.sum_univ_three]; omega
      · simp [a, show n % 3 ≠ 1 by omega, Fin.sum_univ_three]; omega
    have hnsq : Complex.normSq (∑ i : Fin 3, (a i : ℂ) * (stdPrimRoot 3) ^ (i : ℕ)) = 1 := by
      rw [hnorm_sq a]
      rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with hm | hm
      · simp [a, hm]; ring
      · simp [a, show n % 3 ≠ 1 by omega]; ring
    refine minRootSumNorm_eq_one_of_witness (by decide) hn hs hnsq fun t ht ht0 ↦ ?_
    rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨b, _, rfl⟩
    exact (hnorm_sq b).symm ▸ one_le_real_of_normSq_eq ht0 (hnorm_sq b)

/-- Exact formula for `σ_4(n)`: `minRootSumNorm 4 n` equals `√2` when `2 ∣ n` and `1` otherwise. -/
theorem minRootSumNorm_four {n : ℕ} (hn : 1 ≤ n) :
    minRootSumNorm 4 n = if 2 ∣ n then Real.sqrt 2 else 1 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hnorm_sq : ∀ a : Fin 4 → ℕ,
      Complex.normSq (∑ i : Fin 4, (a i : ℂ) * (stdPrimRoot 4) ^ (i : ℕ)) =
        ((((a 0 : ℤ) - a 2) ^ 2 + ((a 1 : ℤ) - a 3) ^ 2 : ℤ) : ℝ) := fun a ↦ by
    rw [Fin.sum_univ_four]
    change Complex.normSq ((a 0 : ℂ) * stdPrimRoot 4 ^ 0 + (a 1 : ℂ) * stdPrimRoot 4 ^ 1 +
      (a 2 : ℂ) * stdPrimRoot 4 ^ 2 + (a 3 : ℂ) * stdPrimRoot 4 ^ 3) = _
    rw [pow_zero, mul_one, pow_one, stdPrimRoot_four_eq, Complex.I_sq, hI3, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im]; push_cast; ring
  split_ifs with h2
  · rcases h2 with ⟨k, rfl⟩; have hk : 1 ≤ k := by omega
    let a : Fin 4 → ℕ := ![k, 1, k - 1, 0]
    have hs : ∑ i : Fin 4, (a i : ℂ) * (stdPrimRoot 4) ^ (i : ℕ) ∈
        cyclotomicWeightSums 4 (2 * k) :=
      mem_cyclotomicWeightSums_iff.mpr
        ⟨a, by rw [Fin.sum_univ_four]; change k + 1 + (k - 1) + 0 = 2 * k; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 4, (a i : ℂ) * (stdPrimRoot 4) ^ (i : ℕ)) = 2 := by
      rw [hnorm_sq a]
      change (((((k : ℤ) - ((k - 1 : ℕ) : ℤ)) ^ 2 + ((1 : ℤ) - 0) ^ 2 : ℤ) : ℝ)) = 2
      rw [Nat.cast_sub hk]; push_cast; ring
    refine minRootSumNorm_eq_sqrt_of_witness (by decide) hn hs (by norm_num) hnsq fun t ht ht0 ↦ ?_
    rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨b, hsum, rfl⟩
    set u : ℤ := (b 0 : ℤ) - b 2; set v : ℤ := (b 1 : ℤ) - b 3
    have hpos_z : 1 ≤ u ^ 2 + v ^ 2 := one_le_int_of_normSq_eq ht0 (hnorm_sq b)
    have hsum_z : (b 0 : ℤ) + b 1 + b 2 + b 3 = 2 * k := by
      simp only [Fin.sum_univ_four] at hsum; omega
    have huv : u + v = 2 * ((k : ℤ) - b 2 - b 3) := by omega
    have huv_even : 2 ∣ u ^ 2 + v ^ 2 := ⟨2 * ((k : ℤ) - b 2 - b 3) ^ 2 - u * v,
      by have hsq : (u + v) ^ 2 = (2 * ((k : ℤ) - b 2 - b 3)) ^ 2 := by rw [huv];
         linarith⟩
    have h2le : 2 ≤ u ^ 2 + v ^ 2 := by omega
    have h2r : (2 : ℝ) ≤ ((u ^ 2 + v ^ 2 : ℤ) : ℝ) := by exact_mod_cast h2le
    exact (hnorm_sq b).symm ▸ h2r
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    let a : Fin 4 → ℕ := ![k + 1, 0, k, 0]
    have hs : ∑ i : Fin 4, (a i : ℂ) * (stdPrimRoot 4) ^ (i : ℕ) ∈
        cyclotomicWeightSums 4 (2 * k + 1) :=
      mem_cyclotomicWeightSums_iff.mpr
        ⟨a, by rw [Fin.sum_univ_four]; change (k + 1) + 0 + k + 0 = 2 * k + 1; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 4, (a i : ℂ) * (stdPrimRoot 4) ^ (i : ℕ)) = 1 := by
      rw [hnorm_sq a]; change (((((k + 1 : ℕ) : ℤ) - (k : ℤ)) ^ 2 + ((0 : ℤ) - 0) ^ 2 : ℤ) : ℝ) = 1
      push_cast; ring
    refine minRootSumNorm_eq_one_of_witness (by decide) hn hs hnsq fun t ht ht0 ↦ ?_
    rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨b, _, rfl⟩
    exact (hnorm_sq b).symm ▸ one_le_real_of_normSq_eq ht0 (hnorm_sq b)

/-- Exact formula for `σ_6(n)`: `minRootSumNorm 6 n = 1` for every `1 ≤ n`. -/
theorem minRootSumNorm_six {n : ℕ} (hn : 1 ≤ n) : minRootSumNorm 6 n = 1 := by
  have hζ := stdPrimRoot_six_re_im
  have hζ2 : (stdPrimRoot 6 ^ 2).re = -1 / 2 ∧ (stdPrimRoot 6 ^ 2).im = Real.sqrt 3 / 2 := by
    rw [sq, Complex.mul_re, Complex.mul_im, hζ.1, hζ.2]
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hζ3 : stdPrimRoot 6 ^ 3 = -1 := by
    rw [stdPrimRoot_def, ← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ)) =
        Real.pi * Complex.I by push_cast; ring]; exact Complex.exp_pi_mul_I
  have hζ4 : stdPrimRoot 6 ^ 4 = -stdPrimRoot 6 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, hζ3]; ring
  have hζ5 : stdPrimRoot 6 ^ 5 = -stdPrimRoot 6 ^ 2 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hζ3]; ring
  have hnorm_sq : ∀ a : Fin 6 → ℕ,
      let c : ℤ := (a 0 : ℤ) - a 3; let d : ℤ := (a 1 : ℤ) - a 4; let e : ℤ := (a 2 : ℤ) - a 5
      Complex.normSq (∑ i : Fin 6, (a i : ℂ) * (stdPrimRoot 6) ^ (i : ℕ)) =
        (((c + d) ^ 2 - (c + d) * (d + e) + (d + e) ^ 2 : ℤ) : ℝ) := by
    intro a c d e
    have hsum6 : ∑ i : Fin 6, (a i : ℂ) * (stdPrimRoot 6) ^ (i : ℕ) =
        (a 0 : ℂ) + (a 1 : ℂ) * stdPrimRoot 6 + (a 2 : ℂ) * stdPrimRoot 6 ^ 2 +
          (a 3 : ℂ) * stdPrimRoot 6 ^ 3 + (a 4 : ℂ) * stdPrimRoot 6 ^ 4 +
          (a 5 : ℂ) * stdPrimRoot 6 ^ 5 := by simp [Fin.sum_univ_six, add_assoc]
    rw [hsum6, hζ3, hζ4, hζ5, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, hζ.1, hζ.2, hζ2.1, hζ2.2]; push_cast [c, d, e]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hlb : ∀ t ∈ cyclotomicWeightSums 6 n, t ≠ 0 → 1 ≤ Complex.normSq t := fun t ht ht0 ↦ by
    rw [mem_cyclotomicWeightSums_iff] at ht; rcases ht with ⟨a, _, rfl⟩
    exact (hnorm_sq a).symm ▸ one_le_real_of_normSq_eq ht0 (hnorm_sq a)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    let a : Fin 6 → ℕ := ![k - 1, 0, 1, k - 1, 1, 0]
    have hs : ∑ i : Fin 6, (a i : ℂ) * (stdPrimRoot 6) ^ (i : ℕ) ∈
        cyclotomicWeightSums 6 (2 * k) := mem_cyclotomicWeightSums_iff.mpr
      ⟨a, by rw [show ∑ i : Fin 6, a i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 by
        simp [Fin.sum_univ_six, add_assoc]]
             change (k - 1) + 0 + 1 + (k - 1) + 1 + 0 = 2 * k; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 6, (a i : ℂ) * (stdPrimRoot 6) ^ (i : ℕ)) = 1 := by
      rw [hnorm_sq a]
      change (((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + ((0 : ℕ) - (1 : ℕ))) ^ 2 -
        (((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + ((0 : ℕ) - (1 : ℕ))) *
          (((0 : ℕ) - (1 : ℕ)) + ((1 : ℕ) - (0 : ℕ))) +
        (((0 : ℕ) - (1 : ℕ)) + ((1 : ℕ) - (0 : ℕ))) ^ 2 : ℤ) : ℝ) = 1; norm_num
    exact minRootSumNorm_eq_one_of_witness (by decide) hn hs hnsq hlb
  · let a : Fin 6 → ℕ := ![k + 1, 0, 0, k, 0, 0]
    have hs : ∑ i : Fin 6, (a i : ℂ) * (stdPrimRoot 6) ^ (i : ℕ) ∈
        cyclotomicWeightSums 6 (2 * k + 1) := mem_cyclotomicWeightSums_iff.mpr
      ⟨a, by rw [show ∑ i : Fin 6, a i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 by
        simp [Fin.sum_univ_six, add_assoc]]
             change (k + 1) + 0 + 0 + k + 0 + 0 = 2 * k + 1; omega, rfl⟩
    have hnsq : Complex.normSq (∑ i : Fin 6, (a i : ℂ) * (stdPrimRoot 6) ^ (i : ℕ)) = 1 := by
      rw [hnorm_sq a]
      change (((((k + 1 : ℕ) : ℤ) - (k : ℤ) + 0) ^ 2 -
        (((k + 1 : ℕ) : ℤ) - (k : ℤ) + 0) * (0 + 0) + (0 + 0) ^ 2 : ℤ) : ℝ) = 1; push_cast; ring
    exact minRootSumNorm_eq_one_of_witness (by decide) hn hs hnsq hlb

/-- The index set `𝓚_i(n) := {k : ℤ | i * L_k ≤ n ∧ i * L_k ≡ n (mod 5)}`. -/
def lucasCongrSet (i n : ℕ) : Set ℤ :=
  {k : ℤ | (i : ℤ) * intLucas k ≤ (n : ℤ) ∧ (i : ℤ) * intLucas k ≡ (n : ℤ) [ZMOD 5]}
/-- Definitional characterization of `lucasCongrSet`. -/
theorem lucasCongrSet_def (i n : ℕ) :
    lucasCongrSet i n =
      {k : ℤ | (i : ℤ) * intLucas k ≤ (n : ℤ) ∧ (i : ℤ) * intLucas k ≡ (n : ℤ) [ZMOD 5]} := rfl
@[simp, grind =] theorem mem_lucasCongrSet_iff {i n : ℕ} {k : ℤ} :
    k ∈ lucasCongrSet i n ↔
      (i : ℤ) * intLucas k ≤ (n : ℤ) ∧ (i : ℤ) * intLucas k ≡ (n : ℤ) [ZMOD 5] := Iff.rfl

private lemma intLucas_ge_self_of_one_le {k : ℤ} (hk : 1 ≤ k) : k ≤ intLucas k := by
  lift k to ℕ using (by omega : 0 ≤ k); rw [intLucas_natCast]; norm_cast
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k _ ih1 =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1_le := ih1 (by omega); have hk_pos := Nat.one_le_lucas k
      rw [Nat.lucas_add_two]; omega

private lemma intLucas_strictMono_Ici_one : StrictMonoOn intLucas (Set.Ici 1) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := by simp only [Set.mem_Ici] at ha; omega
  have hb0 : 0 ≤ b := by simp only [Set.mem_Ici] at hb; omega
  lift a to ℕ using ha0; lift b to ℕ using hb0
  have ha1 : 1 ≤ a := by simp only [Set.mem_Ici] at ha; omega
  have hb1 : 1 ≤ b := by simp only [Set.mem_Ici] at hb; omega
  rw [intLucas_natCast, intLucas_natCast]
  exact_mod_cast Nat.lucas_strictMonoOn ha1 hb1 (by exact_mod_cast hab)

/-- Every `lucasCongrSet i n` with `1 ≤ i` is bounded above in `ℤ`. -/
theorem bddAbove_lucasCongrSet {i : ℕ} (hi : 1 ≤ i) (n : ℕ) : BddAbove (lucasCongrSet i n) := by
  refine ⟨max (n : ℤ) 1, fun k hk ↦ ?_⟩; rw [mem_lucasCongrSet_iff] at hk
  by_cases hk1 : 1 ≤ k
  · have hkl := intLucas_ge_self_of_one_le hk1
    have hpos : 0 ≤ intLucas k := by omega
    exact le_max_of_le_left (le_trans hkl (le_trans (by nlinarith) hk.1))
  · exact le_max_of_le_right (by omega)

/-- The largest index `κ_i(n) := max 𝓚_i(n)` in `WithBot ℤ`, returning `⊥` when `𝓚_i(n)` is
empty. -/
noncomputable def lucasMaxIdx (i n : ℕ) : WithBot ℤ := by
  classical
  exact if (lucasCongrSet i n).Nonempty ∧ BddAbove (lucasCongrSet i n) then
    ((sSup (lucasCongrSet i n) : ℤ) : WithBot ℤ) else ⊥

/-- Definitional expansion of `lucasMaxIdx`. -/
theorem lucasMaxIdx_def (i n : ℕ) :
    lucasMaxIdx i n = (by
      classical
      exact if (lucasCongrSet i n).Nonempty ∧ BddAbove (lucasCongrSet i n) then
        ((sSup (lucasCongrSet i n) : ℤ) : WithBot ℤ) else ⊥) := rfl

/-- `lucasMaxIdx i n = ⊥` if and only if `lucasCongrSet i n` is empty or unbounded above. -/
theorem lucasMaxIdx_eq_bot_iff {i n : ℕ} :
    lucasMaxIdx i n = ⊥ ↔ ¬ ((lucasCongrSet i n).Nonempty ∧ BddAbove (lucasCongrSet i n)) := by
  classical
  rw [lucasMaxIdx_def]; split_ifs with h
  · exact iff_of_false WithBot.coe_ne_bot (not_not.mpr h)
  · exact iff_of_true rfl h

/-- For `1 ≤ i`, `lucasMaxIdx i n = (k : ℤ)` if and only if `k` is the greatest element of
`lucasCongrSet i n`. -/
theorem lucasMaxIdx_eq_coe_iff_isGreatest {i : ℕ} (hi : 1 ≤ i) {n : ℕ} {k : ℤ} :
    lucasMaxIdx i n = (k : WithBot ℤ) ↔ IsGreatest (lucasCongrSet i n) k := by
  classical
  have hbdd := bddAbove_lucasCongrSet hi n
  rw [lucasMaxIdx_def]; split_ifs with h
  · rw [WithBot.coe_eq_coe]
    exact ⟨by rintro rfl; exact ⟨Int.csSup_mem h.1 h.2, fun x hx ↦ le_csSup h.2 hx⟩,
      fun hk ↦ le_antisymm (csSup_le h.1 hk.2) (le_csSup h.2 hk.1)⟩
  · exact ⟨fun habs ↦ False.elim (WithBot.coe_ne_bot habs.symm),
      fun hk ↦ False.elim (h ⟨⟨k, hk.1⟩, hbdd⟩)⟩

private lemma le_lucasMaxIdx_of_mem {i : ℕ} (hi : 1 ≤ i) {n : ℕ} {k : ℤ}
    (hk : k ∈ lucasCongrSet i n) : (k : WithBot ℤ) ≤ lucasMaxIdx i n := by
  classical
  have hbdd := bddAbove_lucasCongrSet hi n
  rw [lucasMaxIdx_def]; split_ifs with h
  · exact WithBot.coe_le_coe.mpr (le_csSup hbdd hk)
  · exact False.elim (h ⟨⟨k, hk⟩, hbdd⟩)
private lemma lucasMaxIdx_le_of_forall {i : ℕ} (hi : 1 ≤ i) {n : ℕ} {b : ℤ}
    (hb : ∀ k ∈ lucasCongrSet i n, k ≤ b) : lucasMaxIdx i n ≤ (b : WithBot ℤ) := by
  classical
  by_cases hne : (lucasCongrSet i n).Nonempty
  · have hbdd := bddAbove_lucasCongrSet hi n
    rw [lucasMaxIdx_def]; split_ifs with h
    · exact WithBot.coe_le_coe.mpr (csSup_le hne hb)
    · exact False.elim (h ⟨hne, hbdd⟩)
  · rw [lucasMaxIdx_eq_bot_iff.mpr fun ⟨h, _⟩ ↦ hne h]; exact bot_le
private lemma nat_lucas_two : Nat.lucas 2 = 3 := Nat.lucas_two
private lemma nat_lucas_three : Nat.lucas 3 = 4 := by
  rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
private lemma nat_lucas_four : Nat.lucas 4 = 7 := by
  rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, nat_lucas_three]
private lemma nat_lucas_five : Nat.lucas 5 = 11 := by
  rw [show 5 = 3 + 2 from rfl, Nat.lucas_add_two, nat_lucas_three, nat_lucas_four]
/-- For every `n ≥ 1` not divisible by `5`, `𝓚_1(n)` is nonempty. -/
theorem nonempty_lucasCongrSet_one {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    (lucasCongrSet 1 n).Nonempty := by
  rcases (show n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with hm | hm | hm | hm
  · refine ⟨1, ?_⟩; rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_one]
    exact ⟨by omega, by rw [Int.ModEq]; omega⟩
  · refine ⟨0, ?_⟩; rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_zero]
    exact ⟨by omega, by rw [Int.ModEq]; omega⟩
  · refine ⟨2, ?_⟩; rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, intLucas_natCast, nat_lucas_two]
    exact ⟨by omega, by rw [Int.ModEq]; omega⟩
  · refine ⟨3, ?_⟩; rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, intLucas_natCast, nat_lucas_three]
    exact ⟨by omega, by rw [Int.ModEq]; omega⟩
/-- For every `n ≥ 1` not divisible by `5`, `𝓚_1(n) ∪ 𝓚_2(n)` is nonempty. -/
theorem nonempty_lucasCongrSet_union {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    (lucasCongrSet 1 n ∪ lucasCongrSet 2 n).Nonempty :=
  let ⟨k, hk⟩ := nonempty_lucasCongrSet_one hn h5; ⟨k, Set.mem_union_left _ hk⟩

/-- Concrete value `κ_1(7) = 4`. -/
theorem lucasMaxIdx_one_seven : lucasMaxIdx 1 7 = (4 : ℤ) := by
  rw [lucasMaxIdx_eq_coe_iff_isGreatest (by decide)]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
      intLucas_natCast, nat_lucas_four]; decide
  · rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul] at hk; by_contra hlt
    have hL5 : intLucas 5 = 11 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, intLucas_natCast, nat_lucas_five]; rfl
    have hmono := intLucas_strictMono_Ici_one.monotoneOn
      (by simp) (by simp; omega) (by omega : 5 ≤ k)
    omega

/-- Concrete value `κ_2(7) = 1` (not `2`, since `2 L_2 = 6 ≢ 7 (mod 5)`). -/
theorem lucasMaxIdx_two_seven : lucasMaxIdx 2 7 = (1 : ℤ) := by
  rw [lucasMaxIdx_eq_coe_iff_isGreatest (by decide)]
  refine ⟨by rw [mem_lucasCongrSet_iff, intLucas_one]; decide, fun k hk ↦ ?_⟩
  rw [mem_lucasCongrSet_iff] at hk; by_contra hlt
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, intLucas_natCast, nat_lucas_two] at hk
    have hmod := Int.ModEq.eq hk.2; omega
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, intLucas_natCast, nat_lucas_three] at hk; omega
  · have hL4 : intLucas 4 = 7 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, intLucas_natCast, nat_lucas_four]; rfl
    have hmono := intLucas_strictMono_Ici_one.monotoneOn (by simp) (by simp; omega) hk4; omega

/-- Discrepancy witness for `arXiv:2607.00825v2` line 178: `κ_2(7) ≠ 2`. -/
theorem lucasMaxIdx_two_seven_ne_two : lucasMaxIdx 2 7 ≠ (2 : ℤ) := by
  rw [lucasMaxIdx_two_seven]; decide

private lemma nonneg_of_max_lucasCongr {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    0 ≤ max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n) := by
  by_cases hm2 : n % 5 = 2
  · have hm : (1 : ℤ) ∈ lucasCongrSet 2 n := by
      rw [mem_lucasCongrSet_iff]
      change (2 : ℤ) * intLucas 1 ≤ (n : ℤ) ∧ (2 : ℤ) * intLucas 1 ≡ (n : ℤ) [ZMOD 5]
      rw [intLucas_one]; exact ⟨by omega, by rw [Int.ModEq]; omega⟩
    exact le_trans (WithBot.coe_le_coe.mpr (by decide : (0 : ℤ) ≤ 1))
      (le_max_of_le_right (le_lucasMaxIdx_of_mem (by decide) hm))
  · obtain ⟨m, hm1, hm⟩ : ∃ k : ℕ, 1 ≤ k ∧ (k : ℤ) ∈ lucasCongrSet 1 n := by
      rcases (show n % 5 = 1 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with hm | hm | hm
      · refine ⟨1, le_rfl, ?_⟩
        rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_one]
        exact ⟨by omega, by rw [Int.ModEq]; omega⟩
      · refine ⟨2, by decide, ?_⟩
        rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_natCast, nat_lucas_two]
        exact ⟨by omega, by rw [Int.ModEq]; omega⟩
      · refine ⟨3, by decide, ?_⟩
        rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_natCast, nat_lucas_three]
        exact ⟨by omega, by rw [Int.ModEq]; omega⟩
    have hm_le : (((m : ℤ) : WithBot ℤ)).map (· - 1) ≤ (lucasMaxIdx 1 n).map (· - 1) :=
      WithBot.monotone_map_iff.mpr (fun _ _ h ↦ by omega) (le_lucasMaxIdx_of_mem (by decide) hm)
    exact le_trans (WithBot.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ m - 1))
      (le_max_of_le_left (by simpa using hm_le))

/-- The fifth-root Lucas congruence exponent `κ(n) := max {κ_1(n) - 1, κ_2(n)}` for `n ≥ 1`
with `¬ 5 ∣ n`. -/
noncomputable def fifthLucasExp (n : ℕ) : ℕ :=
  (WithBot.unbotD 0 (max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n))).toNat

/-- Definitional expansion of `fifthLucasExp`. -/
theorem fifthLucasExp_def (n : ℕ) :
    fifthLucasExp n =
      (WithBot.unbotD 0 (max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n))).toNat := rfl

/-- For `1 ≤ n` with `¬ 5 ∣ n`, `fifthLucasExp n` coincides with
`max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n)` in `WithBot ℤ`. -/
theorem coe_fifthLucasExp_eq_max {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    ((fifthLucasExp n : ℤ) : WithBot ℤ) =
      max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n) := by
  have h0 := nonneg_of_max_lucasCongr hn h5
  set x : WithBot ℤ := max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n)
  have hne : x ≠ ⊥ := fun hbot ↦ by rw [hbot] at h0; exact WithBot.not_coe_le_bot 0 h0
  rcases WithBot.ne_bot_iff_exists.mp hne with ⟨z, hz⟩
  have hunbot : x.unbotD 0 = z := by rw [← hz]; rfl
  rw [fifthLucasExp_def]; change (((x.unbotD 0).toNat : ℤ) : WithBot ℤ) = x
  rw [hunbot, Int.toNat_of_nonneg (WithBot.coe_le_coe.mp (hz.symm ▸ h0)), hz]

/-- Along each congruence class modulo `5`, `fifthLucasExp` is monotone non-decreasing in `n`. -/
theorem fifthLucasExp_le_of_le_of_modEq {m n : ℕ} (hm : 1 ≤ m) (h5 : ¬ 5 ∣ m)
    (hmn : m ≤ n) (hmod : m ≡ n [MOD 5]) : fifthLucasExp m ≤ fifthLucasExp n := by
  have hn5 : ¬ 5 ∣ n := fun hdvd ↦ h5 (Nat.dvd_of_mod_eq_zero
    (by simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hdvd] using hmod))
  have hsub : ∀ i : ℕ, lucasCongrSet i m ⊆ lucasCongrSet i n := fun i k hk ↦
    ⟨hk.1.trans (Int.ofNat_le.mpr hmn), hk.2.trans (Int.natCast_modEq_iff.mpr hmod)⟩
  have hidx_le : ∀ {i : ℕ}, 1 ≤ i → lucasMaxIdx i m ≤ lucasMaxIdx i n := fun {i} hi ↦ by
    by_cases hbot : lucasMaxIdx i m = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp hbot
      have hmem := ((lucasMaxIdx_eq_coe_iff_isGreatest hi).mp hz.symm).1
      exact hz ▸ le_lucasMaxIdx_of_mem hi (hsub i hmem)
  have hmax_le : max ((lucasMaxIdx 1 m).map (· - 1)) (lucasMaxIdx 2 m) ≤
      max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n) :=
    max_le (le_trans (WithBot.monotone_map_iff.mpr (fun _ _ h ↦ by omega)
      (hidx_le (by decide))) (le_max_left _ _))
      (le_trans (hidx_le (by decide)) (le_max_right _ _))
  rw [← coe_fifthLucasExp_eq_max hm h5, ← coe_fifthLucasExp_eq_max (hm.trans hmn) hn5,
    WithBot.coe_le_coe] at hmax_le
  exact_mod_cast hmax_le

private lemma four_le_sub_of_lucas_modEq {a : ℕ} {k : ℤ} (hk : (a : ℤ) < k)
    (hmod : intLucas k ≡ intLucas (a : ℤ) [ZMOD 5]) : (a : ℤ) + 4 ≤ k := by
  by_contra hlt
  have hnot : ∀ b : ℕ, b = 1 ∨ b = 2 ∨ b = 3 → ¬ (Nat.lucas (a + b) ≡ Nat.lucas a [MOD 5]) := by
    rintro b (rfl | rfl | rfl) <;>
      · rw [Nat.ModEq, lucas_mod_five, lucas_mod_five a]
        rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega)
          with ha | ha | ha | ha <;>
          simp [ha, show (a + 1) % 4 = (a % 4 + 1) % 4 by omega,
            show (a + 2) % 4 = (a % 4 + 2) % 4 by omega,
            show (a + 3) % 4 = (a % 4 + 3) % 4 by omega]
  rcases (show k = ((a + 1 : ℕ) : ℤ) ∨ k = ((a + 2 : ℕ) : ℤ) ∨ k = ((a + 3 : ℕ) : ℤ) by omega)
    with rfl | rfl | rfl <;> rw [intLucas_natCast, intLucas_natCast] at hmod
  · exact hnot 1 (Or.inl rfl) (Int.natCast_modEq_iff.mp hmod)
  · exact hnot 2 (Or.inr (Or.inl rfl)) (Int.natCast_modEq_iff.mp hmod)
  · exact hnot 3 (Or.inr (Or.inr rfl)) (Int.natCast_modEq_iff.mp hmod)

private lemma cancel_two_modEq_five {x y : ℤ} (h : 2 * x ≡ 2 * y [ZMOD 5]) : x ≡ y [ZMOD 5] := by
  rw [Int.modEq_iff_dvd] at h ⊢; rcases h with ⟨q, hq⟩
  exact (by decide : IsCoprime (5 : ℤ) 2).dvd_of_dvd_mul_left ⟨q, by linarith⟩

/-- Exact interval characterization of `fifthLucasExp n = m` (`Section 3`, eq. (i)–(ii)). -/
theorem fifthLucasExp_eq_iff {n m : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    fifthLucasExp n = m ↔
      (n ≡ Nat.lucas (m + 1) [MOD 5] ∧ Nat.lucas (m + 1) ≤ n ∧ n < 2 * Nat.lucas (m + 2)) ∨
        (n ≡ 2 * Nat.lucas m [MOD 5] ∧ 2 * Nat.lucas m ≤ n ∧ n < Nat.lucas (m + 3)) := by
  have hpart :
      (n ≡ Nat.lucas (m + 1) [MOD 5] ∧ Nat.lucas (m + 1) ≤ n ∧ n < 2 * Nat.lucas (m + 2)) ∨
        (n ≡ 2 * Nat.lucas m [MOD 5] ∧ 2 * Nat.lucas m ≤ n ∧ n < Nat.lucas (m + 3)) ↔
        max ((lucasMaxIdx 1 n).map (· - 1)) (lucasMaxIdx 2 n) = (m : WithBot ℤ) := by
    constructor
    · rintro (⟨hmod, hlo, hhi⟩ | ⟨hmod, hlo, hhi⟩)
      · have hm1_mem : ((m + 1 : ℕ) : ℤ) ∈ lucasCongrSet 1 n := by
          rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_natCast]
          exact ⟨by exact_mod_cast hlo, Int.natCast_modEq_iff.mpr hmod.symm⟩
        have h1_eq : lucasMaxIdx 1 n = (((m : ℤ) + 1 : ℤ) : WithBot ℤ) := by
          rw [lucasMaxIdx_eq_coe_iff_isGreatest (by decide)]; refine ⟨hm1_mem, fun k hk ↦ ?_⟩
          rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul] at hk; by_contra hlt
          have hgap := four_le_sub_of_lucas_modEq (a := m + 1) (by omega)
            (hk.2.trans (by rw [intLucas_natCast]; exact Int.natCast_modEq_iff.mpr hmod))
          have hm5 := intLucas_strictMono_Ici_one.monotoneOn
            (a := ((m + 5 : ℕ) : ℤ)) (b := k) (by simp; omega) (by simp; omega) (by omega)
          have ha : Nat.lucas (m + 5) = Nat.lucas (m + 3) + Nat.lucas (m + 4) :=
            Nat.lucas_add_two (m + 3)
          have hb : Nat.lucas (m + 4) = Nat.lucas (m + 2) + Nat.lucas (m + 3) :=
            Nat.lucas_add_two (m + 2)
          have hc : Nat.lucas (m + 3) = Nat.lucas (m + 1) + Nat.lucas (m + 2) :=
            Nat.lucas_add_two (m + 1)
          have hpos := Nat.one_le_lucas (m + 1); rw [intLucas_natCast] at hm5
          have hL5 := Int.ofNat_le.mpr (by omega : 2 * Nat.lucas (m + 2) ≤ Nat.lucas (m + 5))
          omega
        have h2_le : lucasMaxIdx 2 n ≤ ((m : ℤ) : WithBot ℤ) :=
          lucasMaxIdx_le_of_forall (by decide) fun k hk ↦ by
            rw [mem_lucasCongrSet_iff] at hk; by_contra hlt
            have hmod_step : 2 * intLucas k ≡ intLucas ((m + 1 : ℕ) : ℤ) [ZMOD 5] :=
              hk.2.trans (by rw [intLucas_natCast]; exact Int.natCast_modEq_iff.mpr hmod)
            have hk2 : (m : ℤ) + 2 ≤ k := by
              by_contra hlt2; have hkeq : k = (m : ℤ) + 1 := by omega
              rw [hkeq, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring] at hmod_step
              have hgap := four_le_sub_of_lucas_modEq (a := m) (k := (m : ℤ) + 1) (by omega)
                ((intLucas_modEq_two_mul_intLucas_add_one (m : ℤ)).trans hmod_step).symm
              omega
            have hL2 := intLucas_strictMono_Ici_one.monotoneOn
              (a := ((m + 2 : ℕ) : ℤ)) (b := k) (by simp; omega) (by simp; omega) (by omega)
            rw [intLucas_natCast] at hL2; omega
        have h1_map : (lucasMaxIdx 1 n).map (· - 1) = ((m : ℤ) : WithBot ℤ) := by
          rw [h1_eq, WithBot.map_coe, WithBot.coe_eq_coe]; omega
        rw [h1_map]; exact max_eq_left h2_le
      · have hm2_mem : (m : ℤ) ∈ lucasCongrSet 2 n := by
          rw [mem_lucasCongrSet_iff, intLucas_natCast]
          exact ⟨by exact_mod_cast hlo, Int.natCast_modEq_iff.mpr hmod.symm⟩
        have h2_eq : lucasMaxIdx 2 n = ((m : ℤ) : WithBot ℤ) := by
          rw [lucasMaxIdx_eq_coe_iff_isGreatest (by decide)]; refine ⟨hm2_mem, fun k hk ↦ ?_⟩
          rw [mem_lucasCongrSet_iff] at hk; by_contra hlt
          have h2m : (n : ℤ) ≡ 2 * intLucas (m : ℤ) [ZMOD 5] := by
            rw [intLucas_natCast]; exact_mod_cast Int.natCast_modEq_iff.mpr hmod
          have hk4 := four_le_sub_of_lucas_modEq (a := m) (by omega)
            (cancel_two_modEq_five (hk.2.trans h2m))
          have hL4_le := intLucas_strictMono_Ici_one.monotoneOn
            (a := ((m + 4 : ℕ) : ℤ)) (b := k) (by simp; omega) (by simp; omega) (by omega)
          have ha : Nat.lucas (m + 4) = Nat.lucas (m + 2) + Nat.lucas (m + 3) :=
            Nat.lucas_add_two (m + 2)
          have hpos := Nat.one_le_lucas (m + 2); rw [intLucas_natCast] at hL4_le
          have hL4 := Int.ofNat_le.mpr (by omega : Nat.lucas (m + 3) ≤ 2 * Nat.lucas (m + 4))
          omega
        have h1_le : (lucasMaxIdx 1 n).map (· - 1) ≤ ((m : ℤ) : WithBot ℤ) := by
          have hub := lucasMaxIdx_le_of_forall (i := 1) (by decide) (n := n) (b := (m : ℤ) + 1)
            fun k hk ↦ by
              rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul] at hk; by_contra hlt
              have h2m : (n : ℤ) ≡ 2 * intLucas (m : ℤ) [ZMOD 5] := by
                rw [intLucas_natCast]; exact_mod_cast Int.natCast_modEq_iff.mpr hmod
              have hk3 := four_le_sub_of_lucas_modEq (a := m) (k := k + 1) (by omega)
                (cancel_two_modEq_five ((intLucas_modEq_two_mul_intLucas_add_one k).symm.trans
                  (hk.2.trans h2m)))
              have hL3 := intLucas_strictMono_Ici_one.monotoneOn
                (a := ((m + 3 : ℕ) : ℤ)) (b := k) (by simp; omega) (by simp; omega) (by omega)
              rw [intLucas_natCast] at hL3; omega
          have hmono :
              (lucasMaxIdx 1 n).map (· - 1) ≤ (((m : ℤ) + 1 : ℤ) : WithBot ℤ).map (· - 1) :=
            WithBot.monotone_map_iff.mpr (fun _ _ h ↦ by omega) hub
          have hmap_rhs : (((m : ℤ) + 1 : ℤ) : WithBot ℤ).map (· - 1) = ((m : ℤ) : WithBot ℤ) := by
            rw [WithBot.map_coe, WithBot.coe_eq_coe]; omega
          exact hmap_rhs ▸ hmono
        rw [h2_eq]; exact max_eq_right h1_le
    · intro hmax
      rcases max_eq_iff.mp hmax with ⟨h1_eq, h2_le⟩ | ⟨h2_eq, h1_le⟩
      · left
        have hm1_eq : lucasMaxIdx 1 n = ((m + 1 : ℕ) : WithBot ℤ) := by
          by_cases hbot : lucasMaxIdx 1 n = ⊥
          · rw [hbot, WithBot.map_bot] at h1_eq; exact False.elim (WithBot.coe_ne_bot h1_eq.symm)
          · obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp hbot
            rw [← hz, WithBot.map_coe] at h1_eq
            have hz_eq : z - 1 = (m : ℤ) := WithBot.coe_eq_coe.mp h1_eq
            rw [← hz]; change (z : WithBot ℤ) = (((m + 1 : ℕ) : ℤ) : WithBot ℤ)
            rw [WithBot.coe_eq_coe]; omega
        have hmem := ((lucasMaxIdx_eq_coe_iff_isGreatest (by decide)).mp hm1_eq).1
        rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_natCast] at hmem
        have hmod : n ≡ Nat.lucas (m + 1) [MOD 5] := (Int.natCast_modEq_iff.mp hmem.2).symm
        refine ⟨hmod, by exact_mod_cast hmem.1, ?_⟩; by_contra hge
        have hm2_mem : ((m + 2 : ℕ) : ℤ) ∈ lucasCongrSet 2 n := by
          rw [mem_lucasCongrSet_iff, intLucas_natCast]
          exact ⟨by omega, Int.natCast_modEq_iff.mpr
            ((lucas_modEq_two_mul_lucas_succ (m + 1)).symm.trans hmod.symm)⟩
        have hle_m := (le_lucasMaxIdx_of_mem (by decide) hm2_mem).trans (h1_eq ▸ h2_le)
        have : (m + 2 : ℤ) ≤ m := WithBot.coe_le_coe.mp hle_m; omega
      · right
        have hmem := ((lucasMaxIdx_eq_coe_iff_isGreatest (by decide)).mp h2_eq).1
        rw [mem_lucasCongrSet_iff, intLucas_natCast] at hmem
        have hmod : n ≡ 2 * Nat.lucas m [MOD 5] := (Int.natCast_modEq_iff.mp hmem.2).symm
        refine ⟨hmod, by exact_mod_cast hmem.1, ?_⟩; by_contra hge
        have hm3_mem : ((m + 3 : ℕ) : ℤ) ∈ lucasCongrSet 1 n := by
          rw [mem_lucasCongrSet_iff, Nat.cast_one, one_mul, intLucas_natCast]
          exact ⟨by omega, Int.natCast_modEq_iff.mpr
            (((lucas_modEq_two_mul_lucas_succ (m + 3)).trans
              (Nat.ModEq.mul_left 2 (lucas_add_four_modEq_five m))).trans hmod.symm)⟩
        have hmono : (((m + 3 : ℕ) : ℤ) : WithBot ℤ).map (· - 1) ≤ (lucasMaxIdx 1 n).map (· - 1) :=
          WithBot.monotone_map_iff.mpr (fun _ _ h ↦ by omega)
            (le_lucasMaxIdx_of_mem (by decide) hm3_mem)
        have hmap_lhs :
            (((m + 3 : ℕ) : ℤ) : WithBot ℤ).map (· - 1) = ((m + 2 : ℤ) : WithBot ℤ) := by
          rw [WithBot.map_coe, WithBot.coe_eq_coe]; omega
        have hle_m := (hmap_lhs ▸ hmono).trans (h2_eq ▸ h1_le)
        have : (m + 2 : ℤ) ≤ m := WithBot.coe_le_coe.mp hle_m; omega
  rw [hpart, ← coe_fifthLucasExp_eq_max hn h5]
  exact ⟨fun h ↦ by subst h; rfl, fun h ↦ by exact_mod_cast WithBot.coe_eq_coe.mp h⟩

/-- Every `n ≥ 1` not divisible by `5` belongs either to `[L_m, 2 L_{m + 1})` (with `κ(n) = m - 1`)
or to `[2 L_m, L_{m + 3})` (with `κ(n) = m`) for some `m ≥ 1`. -/
theorem exists_lucas_interval_of_not_dvd_five {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    (∃ m ≥ 1, n ≡ Nat.lucas m [MOD 5] ∧ Nat.lucas m ≤ n ∧ n < 2 * Nat.lucas (m + 1) ∧
        fifthLucasExp n = m - 1) ∨
      (∃ m ≥ 1, n ≡ 2 * Nat.lucas m [MOD 5] ∧ 2 * Nat.lucas m ≤ n ∧ n < Nat.lucas (m + 3) ∧
        fifthLucasExp n = m) := by
  rcases (fifthLucasExp_eq_iff hn h5 (m := fifthLucasExp n)).mp rfl with
    ⟨hmod, hlo, hhi⟩ | ⟨hmod, hlo, hhi⟩
  · exact Or.inl ⟨fifthLucasExp n + 1, by omega, hmod, hlo, hhi, by omega⟩
  · by_cases hk0 : fifthLucasExp n = 0
    · exfalso; have hhi' := hhi; have hlo' := hlo
      rw [hk0, Nat.zero_add, nat_lucas_three] at hhi'
      rw [hk0, Nat.lucas_zero] at hlo'
      have hn4 : n = 4 := by omega
      have hcontr : fifthLucasExp 4 = 2 := (fifthLucasExp_eq_iff (by decide) (by decide)).mpr
        (Or.inl ⟨by rw [Nat.ModEq, nat_lucas_three], by rw [nat_lucas_three],
          by rw [nat_lucas_four]; omega⟩)
      rw [hn4] at hk0; omega
    · exact Or.inr ⟨fifthLucasExp n, by omega, hmod, hlo, hhi, rfl⟩

end Papers.arxiv_2607_00825
