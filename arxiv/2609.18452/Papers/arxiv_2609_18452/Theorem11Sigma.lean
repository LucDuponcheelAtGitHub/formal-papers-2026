module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18452.GalSumSigmaLower
public import Papers.arxiv_2609_18452.CentralValues
public import PaperLib.NumberTheory.FunctionField.QuadraticLFunction
public import PaperLib.NumberTheory.FunctionField.QuadraticCharSum
public import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics

import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Unified Sharp Repaired Theorem 1.1 for All $\kappa \ge 0$ (`arXiv:2609.18452v3`, Section 4)

Formalizes the generalized resonance sums $\mathcal{S}_2(\sigma)$, $\mathcal{S}_{21}(\sigma)$,
$\mathcal{S}_{22}(\sigma)$, and $\mathcal{D}(\sigma)$ for $\sigma = 1/2 + \kappa / \ln g$
($\kappa \ge 0$), and proves the unified sharp Repaired Theorem 1.1 of Hossain
(`arXiv:2609.18452v3`, `New_version.tex`, Theorem 1.1, lines 276–287) using the uniform sharp
generalized Gál-sum lower bound `galSumSigma_galResonatorSet_ratio_lower` from
`GalSumSigmaLower.lean`:
$$\max_{P \in \mathcal{P}_{2g+1}} |L(1/2 + \kappa / \ln g, \chi_P)|
  \ge \exp\!\left(\left(2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q} - \delta\right)
    \sqrt{\frac{g \ln_2 g}{\ln g}}\right)$$
for every odd-characteristic finite field $\mathbb{F}_q$, every $\kappa \ge 0$, every
$\varepsilon \in (0, 1/2)$, every $\delta > 0$, and all sufficiently large $g$.

## Main declarations

* `centralS2Sigma`, `centralS2PartSigma`, `centralDiagSigma`.
* `centralS2Sigma_eq_add`, `centralS2Sigma_div_centralS1_le_sup'`,
  `centralS2Sigma_div_centralS1_le_max`.
* `galSumSigma_le_centralDiagSigma_add`, `centralS2PartSigma_ge`.
* `theorem_1_1_repaired_kappa`, `theorem_1_1_repaired_kappa_max`,
  `theorem_1_1_repaired_kappa_complex`.
-/

namespace Papers.arxiv_2609_18452

open Polynomial

public section

/-! ### 1. Generalized Resonance Sums and Approximate Functional Equation Split -/

section SigmaResonanceDefs

/-- Second resonance moment $\mathcal{S}_2(\sigma) = \sum_{P \in \mathcal{P}_{2g+1}}
L(\sigma, \chi_P) \mathcal{R}_P^2$. -/
@[expose] noncomputable def centralS2Sigma (F : Type*) [Field F] [Finite F]
    (g : ℕ) (σ : ℝ) (R : Finset F[X]) : ℝ :=
  ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
    Polynomial.quadLFunctionReal P σ * centralResonator R P ^ 2

/-- Unfolding identity for `centralS2Sigma`. -/
theorem centralS2Sigma_def (F : Type*) [Field F] [Finite F]
    (g : ℕ) (σ : ℝ) (R : Finset F[X]) :
    centralS2Sigma F g σ R =
      ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Polynomial.quadLFunctionReal P σ * centralResonator R P ^ 2 := rfl

/-- Expanded approximate-functional-equation half-sum
$\sum_{M, N \in \mathfrak{R}} \sum_{K \in \mathcal{M}_{\le d_{\max}}}
|K|^{-s} \sum_{P \in \mathcal{P}_{2g+1}} \chi_P(KMN)$. -/
@[expose] noncomputable def centralS2PartSigma (F : Type*) [Field F] [Finite F]
    (g dMax : ℕ) (s : ℝ) (R : Finset F[X]) : ℝ :=
  ∑ M ∈ R, ∑ N ∈ R, ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
    ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
      ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        (Polynomial.quadChar P (K * M * N) : ℝ)

/-- Unfolding identity for `centralS2PartSigma`. -/
theorem centralS2PartSigma_def (F : Type*) [Field F] [Finite F]
    (g dMax : ℕ) (s : ℝ) (R : Finset F[X]) :
    centralS2PartSigma F g dMax s R =
      ∑ M ∈ R, ∑ N ∈ R, ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
          ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
            (Polynomial.quadChar P (K * M * N) : ℝ) := rfl

/-- Generalized diagonal sum $\mathcal{D}(d_{\max}, s) = \sum_{M, N \in \mathfrak{R}}
\sum_{K \in \mathcal{M}_{\le d_{\max}},\, KMN = \square} |K|^{-s}$. -/
@[expose] noncomputable def centralDiagSigma (F : Type*) [Field F] [Finite F]
    (dMax : ℕ) (s : ℝ) (R : Finset F[X]) : ℝ := by
  classical
  exact ∑ M ∈ R, ∑ N ∈ R,
    ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N)),
      ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹

/-- Unfolding identity for `centralDiagSigma`. -/
theorem centralDiagSigma_def (F : Type*) [Field F] [Finite F]
    (dMax : ℕ) (s : ℝ) (R : Finset F[X]) [∀ p : F[X], Decidable (IsSquare p)] :
    centralDiagSigma F dMax s R =
      ∑ M ∈ R, ∑ N ∈ R,
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ := by
  classical
  unfold centralDiagSigma
  refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ ?_
  congr 1; ext K; simp

/-- Complex modulus equals real absolute value for `quadLFunction` at any real `σ`. -/
private lemma norm_quadLFunction_real {F : Type*} [Field F] [Finite F] (P : F[X]) (σ : ℝ) :
    ‖Polynomial.quadLFunction P (σ : ℂ)‖ = |Polynomial.quadLFunctionReal P σ| := by
  rw [← Polynomial.quadLFunctionReal_cast, Complex.norm_real, Real.norm_eq_abs]

/-- `centralDiagSigma F dMax s R` is always nonnegative. -/
theorem centralDiagSigma_nonneg {F : Type*} [Field F] [Finite F]
    (dMax : ℕ) (s : ℝ) (R : Finset F[X]) :
    0 ≤ centralDiagSigma F dMax s R := by
  classical
  rw [centralDiagSigma_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma sum_poly_approx_mul_resonator_sq_sigma {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (g dMax : ℕ) (s : ℝ) (R : Finset F[X]) :
    ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
          (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ s) *
          centralResonator R P ^ 2 =
      centralS2PartSigma F g dMax s R := by
  have hterm : ∀ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ s) *
        centralResonator R P ^ 2 =
      ∑ M ∈ R, ∑ N ∈ R, ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
          (Polynomial.quadChar P (K * M * N) : ℝ) := fun P hP ↦ by
    have hPm := (Polynomial.mem_monicIrreduciblesFinset.mp hP).1
    rw [centralResonator_def, sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun N _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Polynomial.quadChar_mul_right h2 hPm, Polynomial.quadChar_mul_right h2 hPm, Int.cast_mul,
      Int.cast_mul, div_eq_inv_mul]
    ring
  rw [Finset.sum_congr rfl hterm, centralS2PartSigma_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.mul_sum]

/-- Exact approximate-functional-equation split
`centralS2Sigma F g σ R = S₂₁(σ) + q^{g(1-2σ)} S₂₂(1 - σ)` for odd-characteristic `F`
and `1 ≤ g`. -/
theorem centralS2Sigma_eq_add {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g : ℕ} (hg : 1 ≤ g) (σ : ℝ) (R : Finset F[X]) :
    centralS2Sigma F g σ R =
      centralS2PartSigma F g g σ R +
        (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
          centralS2PartSigma F g (g - 1) (1 - σ) R := by
  set c : ℝ := (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ))
  have hfe : ∀ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      Polynomial.quadLFunctionReal P σ * centralResonator R P ^ 2 =
        (∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
          (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ σ) *
          centralResonator R P ^ 2 +
        c * ((∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
          (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) *
          centralResonator R P ^ 2) := fun P hP ↦ by
    obtain ⟨hPm, hPi, hPdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
    rw [Polynomial.quadLFunctionReal_approx_fe_of_odd h2 hPm hPi hPdeg hg σ]
    dsimp only [c]; ring
  rw [centralS2Sigma_def, Finset.sum_congr rfl hfe, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_poly_approx_mul_resonator_sq_sigma h2 g g σ R,
    sum_poly_approx_mul_resonator_sq_sigma h2 g (g - 1) (1 - σ) R]

/-- Ratio bound against the maximum over `monicIrreduciblesFinset F (2 * g + 1)`:
if `0 < centralS1 F g R`, then `centralS2Sigma / centralS1 ≤ max_{P ∈ P_{2g+1}} |L(σ, χ_P)|`. -/
theorem centralS2Sigma_div_centralS1_le_sup' {F : Type*} [Field F] [Finite F] {g : ℕ}
    {σ : ℝ} {R : Finset F[X]} (hS1 : 0 < centralS1 F g R)
    (hs : (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).Nonempty) :
    centralS2Sigma F g σ R / centralS1 F g R ≤
      (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).sup' hs
        (fun P ↦ |Polynomial.quadLFunctionReal P σ|) := by
  set S := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  set M := S.sup' hs (fun P ↦ |Polynomial.quadLFunctionReal P σ|)
  have hle : centralS2Sigma F g σ R ≤ M * centralS1 F g R := by
    rw [centralS2Sigma_def, centralS1_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hL : Polynomial.quadLFunctionReal P σ ≤ M :=
      (le_abs_self _).trans (Finset.le_sup' (fun Q ↦ |Polynomial.quadLFunctionReal Q σ|) hP)
    exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  exact (div_le_iff₀ hS1).mpr hle

/-- Existential maximum extraction: if `0 < centralS1 F g R`, there exists
`P ∈ monicIrreduciblesFinset F (2 * g + 1)` with `centralS2Sigma / centralS1 ≤ |L(σ, χ_P)|`. -/
theorem centralS2Sigma_div_centralS1_le_max {F : Type*} [Field F] [Finite F] {g : ℕ}
    {σ : ℝ} {R : Finset F[X]} (hS1 : 0 < centralS1 F g R) :
    ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      centralS2Sigma F g σ R / centralS1 F g R ≤ |Polynomial.quadLFunctionReal P σ| := by
  set S := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  have hs : S.Nonempty := monicIrreduciblesFinset_odd_nonempty F g
  obtain ⟨P, hPS, hPmax⟩ := Finset.exists_mem_eq_sup' hs
    (fun Q ↦ |Polynomial.quadLFunctionReal Q σ|)
  exact ⟨P, hPS, (centralS2Sigma_div_centralS1_le_sup' hS1 hs).trans_eq hPmax⟩

end SigmaResonanceDefs

/-! ### 2. Comparing `galSumSigma` with `centralDiagSigma` -/

section GalSumSigmaDiag

private lemma exists_monic_kernel_sigma {F : Type*} [Field F] [Finite F] [GCDMonoid F[X]]
    (σ : ℝ) {M N : F[X]} (hM : M.Monic) (hN : N.Monic) :
    ∃ K : F[X], K.Monic ∧ K.natDegree ≤ M.natDegree + N.natDegree ∧ IsSquare (K * M * N) ∧
      ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹ =
        ((Polynomial.polyNorm (gcd M N) : ℝ) / (Polynomial.polyNorm (lcm M N) : ℝ)) ^ σ := by
  have hg₀_ne : gcd M N ≠ 0 := fun h0 ↦ hM.ne_zero (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left M N))
  have hlc : (gcd M N).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne
  let g : F[X] := C (gcd M N).leadingCoeff⁻¹ * gcd M N
  have hg_mon : g.Monic := by
    dsimp only [g]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hg_unit : IsUnit (C (gcd M N).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  have hg_assoc : Associated (gcd M N) g := ⟨hg_unit.unit, mul_comm _ _⟩
  obtain ⟨M', hM'⟩ := hg_assoc.dvd_iff_dvd_left.mp (gcd_dvd_left M N)
  obtain ⟨N', hN'⟩ := hg_assoc.dvd_iff_dvd_left.mp (gcd_dvd_right M N)
  have hM'm : M'.Monic := hg_mon.of_mul_monic_left (hM' ▸ hM)
  have hN'm : N'.Monic := hg_mon.of_mul_monic_left (hN' ▸ hN)
  let K := M' * N'
  have hKm : K.Monic := hM'm.mul hN'm
  have hM'_deg : M'.natDegree ≤ M.natDegree := by
    have := congrArg Polynomial.natDegree hM'
    rw [hg_mon.natDegree_mul hM'm] at this; omega
  have hN'_deg : N'.natDegree ≤ N.natDegree := by
    have := congrArg Polynomial.natDegree hN'
    rw [hg_mon.natDegree_mul hN'm] at this; omega
  have hK_deg : K.natDegree ≤ M.natDegree + N.natDegree := by
    rw [hM'm.natDegree_mul hN'm]; omega
  have hK_sq : IsSquare (K * M * N) := ⟨M' * N' * g, by dsimp only [K]; rw [hM', hN']; ring⟩
  have hMN_eq : M * N = g * (g * K) := by dsimp only [K]; rw [hM', hN']; ring
  have hL_assoc : Associated (lcm M N) (g * K) :=
    (hMN_eq ▸ gcd_mul_lcm M N).of_mul_left hg_assoc hg₀_ne
  have hg_pos : (0 : ℝ) < (Polynomial.polyNorm g : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hg_mon.ne_zero
  have hK_pos : (0 : ℝ) < (Polynomial.polyNorm K : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hKm.ne_zero
  have hLgK : (Polynomial.polyNorm (lcm M N) : ℝ) =
      (Polynomial.polyNorm g : ℝ) * (Polynomial.polyNorm K : ℝ) := by
    rw [Polynomial.polyNorm_associated hL_assoc, Polynomial.polyNorm_mul, Nat.cast_mul]
  have hval : ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹ =
      ((Polynomial.polyNorm (gcd M N) : ℝ) / (Polynomial.polyNorm (lcm M N) : ℝ)) ^ σ := by
    rw [Polynomial.polyNorm_associated hg_assoc, hLgK,
      show (Polynomial.polyNorm g : ℝ) / ((Polynomial.polyNorm g : ℝ) *
        (Polynomial.polyNorm K : ℝ)) = ((Polynomial.polyNorm K : ℝ))⁻¹ by
          field_simp [hg_pos.ne', hK_pos.ne'],
      Real.inv_rpow hK_pos.le]
  exact ⟨K, hKm, hK_deg, hK_sq, hval⟩

/-- **Generalized Gál-sum comparison with degree tail**: for any `σ ≥ 1 / 2`, any finset `R` of
monic polynomials, and any degree cutoff `dMax`,
`galSumSigma σ R ≤ centralDiagSigma F dMax σ R + |R|^2 * q^(-dMax / 2)`. -/
theorem galSumSigma_le_centralDiagSigma_add {F : Type*} [Field F] [Finite F]
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (dMax : ℕ) {R : Finset F[X]} (hR : ∀ M ∈ R, M.Monic) :
    galSumSigma σ R ≤
      centralDiagSigma F dMax σ R + (R.card : ℝ) ^ 2 * (Nat.card F : ℝ) ^ (-(dMax : ℝ) / 2) := by
  classical
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hterm : ∀ M ∈ R, ∀ N ∈ R,
      ((Polynomial.polyNorm (gcd M N) : ℝ) / (Polynomial.polyNorm (lcm M N) : ℝ)) ^ σ ≤
        (∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) +
          (Nat.card F : ℝ) ^ (-(dMax : ℝ) / 2) := fun M hM N hN ↦ by
    obtain ⟨K, hKm, _, hK_sq, hval⟩ := exists_monic_kernel_sigma σ (hR M hM) (hR N hN)
    have hdiag_nn : 0 ≤ ∑ K' ∈
        (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K' ↦ IsSquare (K' * M * N)),
          ((Polynomial.polyNorm K' : ℝ) ^ σ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hKd : K.natDegree ≤ dMax
    · have hmem : K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
          (fun K' ↦ IsSquare (K' * M * N)) :=
        Finset.mem_filter.mpr ⟨(Polynomial.mem_monicPolysLeNatDegree dMax).mpr ⟨hKm, hKd⟩, hK_sq⟩
      have hle := Finset.single_le_sum
        (f := fun K' ↦ ((Polynomial.polyNorm K' : ℝ) ^ σ)⁻¹)
        (fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmem
      have htail_nn : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ (-(dMax : ℝ) / 2) :=
        Real.rpow_nonneg hq_pos.le _
      linarith
    · have hd_le : (dMax : ℝ) ≤ (K.natDegree : ℝ) := by
        exact_mod_cast (by omega : dMax ≤ K.natDegree)
      have hKnorm : ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹ =
          (Nat.card F : ℝ) ^ (-(K.natDegree : ℝ) * σ) := by
        rw [hKm.polyNorm, Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) K.natDegree,
          ← Real.rpow_mul hq_pos.le, ← Real.rpow_neg hq_pos.le]
        congr 1; ring
      have hexp : -(K.natDegree : ℝ) * σ ≤ -(dMax : ℝ) / 2 := by
        have h1 : (K.natDegree : ℝ) * (1 / 2) ≤ (K.natDegree : ℝ) * σ :=
          mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _)
        linarith
      have hpow : (Nat.card F : ℝ) ^ (-(K.natDegree : ℝ) * σ) ≤
          (Nat.card F : ℝ) ^ (-(dMax : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq.le hexp
      linarith
  rw [galSumSigma_def, centralDiagSigma_def]
  calc ∑ M ∈ R, ∑ N ∈ R,
        ((Polynomial.polyNorm (gcd M N) : ℝ) / (Polynomial.polyNorm (lcm M N) : ℝ)) ^ σ
      ≤ ∑ M ∈ R, ∑ N ∈ R,
          ((∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
              (fun K ↦ IsSquare (K * M * N)), ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) +
            (Nat.card F : ℝ) ^ (-(dMax : ℝ) / 2)) :=
        Finset.sum_le_sum fun M hM ↦ Finset.sum_le_sum fun N hN ↦ hterm M hM N hN
    _ = (∑ M ∈ R, ∑ N ∈ R,
          ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N)),
            ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) +
          (R.card : ℝ) ^ 2 * (Nat.card F : ℝ) ^ (-(dMax : ℝ) / 2) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring

end GalSumSigmaDiag

/-! ### 3. Bounds for `centralS2PartSigma` -/

section SigmaMomentBounds

private lemma sum_monicPolysLeNatDegree_inv_sqrt_le' (F : Type*) [Field F] [Finite F]
    (dMax : ℕ) :
    ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        ((Polynomial.polyNorm K : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤
      (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  set r : ℝ := Real.sqrt (Nat.card F)
  have hr1 : 1 < r := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hr_eq : ∀ d : ℕ, r ^ d = (Nat.card F : ℝ) ^ ((d : ℝ) / 2) := fun d ↦ by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  have hslice : ∀ d : ℕ,
      ∑ K ∈ Polynomial.monicPolysOfNatDegree F d,
        ((Polynomial.polyNorm K : ℝ) ^ (1 / 2 : ℝ))⁻¹ = r ^ d := fun d ↦ by
    have hcongr : ∑ K ∈ Polynomial.monicPolysOfNatDegree F d,
        ((Polynomial.polyNorm K : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
        ∑ _K ∈ Polynomial.monicPolysOfNatDegree F d,
          ((Nat.card F : ℝ) ^ ((d : ℝ) / 2))⁻¹ :=
      Finset.sum_congr rfl fun K hK ↦ by
        obtain ⟨hKm, hKd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hK
        rw [hKm.polyNorm, hKd, Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) d,
          ← Real.rpow_mul hq_pos.le]
        congr 2; ring
    rw [hcongr, Finset.sum_const, Polynomial.card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) d,
      ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos, hr_eq d]
    congr 1; ring
  rw [Polynomial.sum_monicPolysLeNatDegree, Finset.sum_congr rfl fun d _ ↦ hslice d,
    geom_sum_eq hr1.ne']
  have h1r : 0 < r - 1 := by linarith
  calc (r ^ (dMax + 1) - 1) / (r - 1)
      ≤ r ^ (dMax + 1) / (r - 1) := div_le_div_of_nonneg_right (by linarith) h1r.le
    _ = (r / (r - 1)) * r ^ dMax := by rw [pow_succ']; ring
    _ = (r / (r - 1)) * (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by rw [hr_eq dMax]

private lemma sum_monicPolysLeNatDegree_inv_rpow_le (F : Type*) [Field F] [Finite F]
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (dMax : ℕ) :
    ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax, ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹ ≤
      (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by
  refine (Finset.sum_le_sum fun K hK ↦ ?_).trans (sum_monicPolysLeNatDegree_inv_sqrt_le' F dMax)
  have hKm : K.Monic := ((Polynomial.mem_monicPolysLeNatDegree dMax).mp hK).1
  have hKn1 : (1 : ℝ) ≤ (Polynomial.polyNorm K : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hKm.ne_zero
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hKn1 hσ)

private lemma mul_sum_monicPolysLeNatDegree_dual_le (F : Type*) [Field F] [Finite F]
    {g dMax : ℕ} (hd : dMax ≤ g) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
      ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax, ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹ ≤
      (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun K hK ↦ ?_).trans (sum_monicPolysLeNatDegree_inv_sqrt_le' F dMax)
  obtain ⟨hKm, hKd⟩ := (Polynomial.mem_monicPolysLeNatDegree dMax).mp hK
  have hd_le_g : (K.natDegree : ℝ) ≤ (g : ℝ) := by exact_mod_cast hKd.trans hd
  rw [hKm.polyNorm, Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) K.natDegree,
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le,
    ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
  refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
  have h2g : 0 ≤ 2 * (g : ℝ) - (K.natDegree : ℝ) := by linarith
  have hdiff : (g : ℝ) * (1 - 2 * σ) + -((K.natDegree : ℝ) * (1 - σ)) -
      -((K.natDegree : ℝ) * (1 / 2)) =
      (2 * (g : ℝ) - (K.natDegree : ℝ)) * (1 / 2 - σ) := by ring
  nlinarith

private lemma sum_quadChar_sq_eq_card_of_no_prime_dvd' {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {g : ℕ} {A : F[X]}
    (hndvd : ∀ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1), ¬ P ∣ A) :
    ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        (Polynomial.quadChar P (A ^ 2) : ℝ) =
      (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ) := by
  classical
  have hnat : ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      Polynomial.quadChar P (A ^ 2) =
      (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℤ) := by
    rw [Polynomial.sum_quadChar_sq_eq_card_sub_dvd h2 A (2 * g + 1)]
    have hfilt : (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).filter (· ∣ A) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hndvd
    rw [hfilt, Finset.card_empty, Nat.cast_zero, sub_zero]
  exact_mod_cast hnat

/-- Lower bound for `centralS2PartSigma` for any real exponent `s` and upper bound `W` on
$\sum_{K \in \mathcal{M}_{\le d_{\max}}} |K|^{-s}$. -/
theorem centralS2PartSigma_ge {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g dMax : ℕ} (hd : dMax ≤ g) {s W : ℝ}
    (hW : ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax, ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ ≤ W)
    {R : Finset F[X]} {D_R : ℝ}
    (hR : ∀ M ∈ R, M.Monic ∧ (M.natDegree : ℝ) ≤ D_R ∧
      ∀ P : F[X], Irreducible P → P ∣ M → P.natDegree < 2 * g + 1) :
    (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ) * centralDiagSigma F dMax s R -
      (R.card : ℝ) ^ 2 * W *
        (2 * ((dMax : ℝ) + 2 * D_R) *
          (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1)) ≤
      centralS2PartSigma F g dMax s R := by
  classical
  set S_P := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  set S_K := Polynomial.monicPolysLeNatDegree F dMax
  set π := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
  set E_bound : ℝ := 2 * ((dMax : ℝ) + 2 * D_R) *
    (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1)
  have hinner : ∀ M ∈ R, ∀ N ∈ R,
      π * (∑ K ∈ S_K.filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹) - W * E_bound ≤
      ∑ K ∈ S_K, ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
        ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) := fun M hM N hN ↦ by
    obtain ⟨hMm, hMdeg, hMfac⟩ := hR M hM
    obtain ⟨hNm, _, hNfac⟩ := hR N hN
    have hD_nn : 0 ≤ D_R := le_trans (Nat.cast_nonneg _) hMdeg
    have hE_nn : 0 ≤ E_bound := by dsimp only [E_bound]; positivity
    have hsplit : ∑ K ∈ S_K, ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
          ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) =
        (∑ K ∈ S_K.filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ)) +
        (∑ K ∈ S_K.filter (fun K ↦ ¬ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not S_K (fun K ↦ IsSquare (K * M * N)) _).symm
    have hsq_part : ∑ K ∈ S_K.filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) =
        π * ∑ K ∈ S_K.filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      obtain ⟨hKS, ⟨A, hA⟩⟩ := Finset.mem_filter.mp hK
      obtain ⟨hKm, hKd⟩ := (Polynomial.mem_monicPolysLeNatDegree dMax).mp hKS
      rw [hA, ← sq, mul_comm π]
      congr 1
      refine sum_quadChar_sq_eq_card_of_no_prime_dvd' h2 fun P hP hPA ↦ ?_
      obtain ⟨_, hPi, hPd⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
      have hPKMN : P ∣ K * M * N := hA ▸ hPA.trans (dvd_mul_right A A)
      rcases hPi.prime.dvd_or_dvd hPKMN with hPKM | hPN
      · rcases hPi.prime.dvd_or_dvd hPKM with hPK | hPM
        · have := Polynomial.natDegree_le_of_dvd hPK hKm.ne_zero; omega
        · exact absurd (hMfac P hPi hPM) (by omega)
      · exact absurd (hNfac P hPi hPN) (by omega)
    have hnsq_term : ∀ K ∈ S_K.filter (fun K ↦ ¬ IsSquare (K * M * N)),
        -E_bound ≤ ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) := fun K hK ↦ by
      obtain ⟨hKS, hnsq⟩ := Finset.mem_filter.mp hK
      obtain ⟨hKm, hKd⟩ := (Polynomial.mem_monicPolysLeNatDegree dMax).mp hKS
      have hwb := Polynomial.abs_sum_quadChar_le_of_not_isSquare h2
        ((hKm.mul hMm).mul hNm) hnsq (by omega : 1 ≤ 2 * g + 1)
      push_cast at hwb
      have hdeg : ((K * M * N).natDegree : ℝ) ≤ (dMax : ℝ) + 2 * D_R := by
        rw [(hKm.mul hMm).natDegree_mul hNm, hKm.natDegree_mul hMm, Nat.cast_add, Nat.cast_add]
        have hKd' : (K.natDegree : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hKd
        have hNdeg := (hR N hN).2.1
        linarith
      have hE_le : 2 * ((K * M * N).natDegree : ℝ) *
            (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1) ≤ E_bound := by
        dsimp only [E_bound]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg two_pos.le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (by positivity)
      linarith [(abs_le.mp hwb).1]
    have hnsq_part : -(W * E_bound) ≤
        ∑ K ∈ S_K.filter (fun K ↦ ¬ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) := by
      have h1 : -(∑ K ∈ S_K.filter (fun K ↦ ¬ IsSquare (K * M * N)),
            ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹) * E_bound ≤
          ∑ K ∈ S_K.filter (fun K ↦ ¬ IsSquare (K * M * N)),
            ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
              ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun K hK ↦ ?_
        have hw : 0 ≤ ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hm := mul_le_mul_of_nonneg_left (hnsq_term K hK) hw
        linarith
      have h2' : ∑ K ∈ S_K.filter (fun K ↦ ¬ IsSquare (K * M * N)),
            ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ ≤ W :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hW
      have hmul := neg_le_neg (mul_le_mul_of_nonneg_right h2' hE_nn)
      linarith
    linarith
  rw [centralS2PartSigma_def, centralDiagSigma_def, Finset.mul_sum]
  calc ∑ M ∈ R, π * ∑ N ∈ R, ∑ K ∈ S_K.filter (fun K ↦ IsSquare (K * M * N)),
          ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ - (R.card : ℝ) ^ 2 * W * E_bound
      = ∑ M ∈ R, ∑ N ∈ R,
          (π * ∑ K ∈ S_K.filter (fun K ↦ IsSquare (K * M * N)),
              ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ - W * E_bound) := by
        simp_rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ M ∈ R, ∑ N ∈ R, ∑ K ∈ S_K, ((Polynomial.polyNorm K : ℝ) ^ s)⁻¹ *
          ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N) : ℝ) :=
        Finset.sum_le_sum fun M hM ↦ Finset.sum_le_sum fun N hN ↦ hinner M hM N hN

end SigmaMomentBounds

/-! ### 4. Asymptotic Resonance Bound and Unified Repaired Theorem 1.1 (All $\kappa \ge 0$) -/

section RepairedTheorem11Sigma

private lemma log_le_two_sqrt_self' {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [show x = Real.sqrt x ^ 2 from (Real.sq_sqrt hx.le).symm, Real.log_pow]; norm_num
  linarith

private lemma resonator_sigma_ratio_lower {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g : ℕ} (hg : 1 ≤ g) {ε σ : ℝ} (hε0 : 0 < ε) (hσ : 1 / 2 ≤ σ)
    {R : Finset F[X]} {D_R : ℝ} (hR1 : 1 ≤ R.card)
    (hR_card : (R.card : ℝ) ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 / 2 - ε)))
    (hR : ∀ M ∈ R, M.Monic ∧ Squarefree M ∧ (M.natDegree : ℝ) ≤ D_R ∧
      ∀ P : F[X], Irreducible P → P ∣ M → P.natDegree < 2 * g + 1)
    (hgal2 : 2 ≤ galSumSigma σ R / (R.card : ℝ))
    (herr : 2 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        ((g : ℝ) + 2 * D_R) * Real.exp (-(ε * Real.log (Nat.card F)) * (g : ℝ)) ≤ 1 / 8) :
    0 < centralS1 F g R ∧
      (1 / 8 : ℝ) * (galSumSigma σ R / (R.card : ℝ)) ≤
        centralS2Sigma F g σ R / centralS1 F g R := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hA_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR1
  have hπ_pos : (0 : ℝ) < (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ) := by
    exact_mod_cast Polynomial.monicIrreducibleCount_pos F (by omega)
  have hs_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hq_pos _
  set q : ℝ := (Nat.card F : ℝ)
  set A : ℝ := (R.card : ℝ)
  set π : ℝ := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
  set s : ℝ := q ^ ((2 * g + 1 : ℝ) / 2)
  set C_q : ℝ := Real.sqrt q / (Real.sqrt q - 1)
  have hr1 : 1 < Real.sqrt q := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hCq_gt1 : 1 < C_q := by
    dsimp only [C_q]; rw [one_lt_div (by linarith)]; linarith
  have hπ_low : q ^ (2 * g + 1) / (2 * ((2 * g + 1 : ℕ) : ℝ)) ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    have h : (Nat.card F : ℝ) ^ (2 * g + 1) ≤
        2 * ((2 * g + 1 : ℕ) : ℝ) *
          (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ) := by
      exact_mod_cast
        Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega : 0 < 2 * g + 1)
    exact h.trans_eq (by dsimp only [q, π]; ring)
  have hq2g1 : q ^ (2 * g + 1) = s * s := by
    symm; dsimp only [s]
    rw [← Real.rpow_add hq_pos, show (2 * (g : ℝ) + 1) / 2 + (2 * (g : ℝ) + 1) / 2 =
      ((2 * g + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hAq_exp : A * q ^ ((g : ℝ) / 2) ≤ s * Real.exp (-(ε * Real.log q) * (g : ℝ)) := by
    have hq_ge : q ^ ((g : ℝ) + 1 / 2) = s := by dsimp only [s]; congr 1; ring
    have h1 : A * q ^ ((g : ℝ) / 2) ≤ q ^ ((g : ℝ) * (1 / 2 - ε)) * q ^ ((g : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hR_card (Real.rpow_nonneg hq_pos.le _)
    have h2' : q ^ ((g : ℝ) * (1 / 2 - ε)) * q ^ ((g : ℝ) / 2) =
        q ^ (g : ℝ) * Real.exp (-(ε * Real.log q) * (g : ℝ)) := by
      rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h3 : q ^ (g : ℝ) ≤ s := by
      rw [← hq_ge]; exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    exact h1.trans (h2'.trans_le (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
  have hD_nn : 0 ≤ D_R := by
    obtain ⟨M, hMR⟩ := Finset.card_pos.mp hR1
    exact le_trans (Nat.cast_nonneg _) (hR M hMR).2.2.1
  have herr_d : ∀ dMax ≤ g,
      A ^ 2 * (C_q * q ^ ((dMax : ℝ) / 2)) *
          (2 * ((dMax : ℝ) + 2 * D_R) * s / (2 * g + 1)) ≤
        (1 / 4 : ℝ) * π * A := fun dMax hdMax ↦ by
    have hds : (dMax : ℝ) ≤ (g : ℝ) := by exact_mod_cast hdMax
    have hqd : q ^ ((dMax : ℝ) / 2) ≤ q ^ ((g : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    have hcore : A * C_q * q ^ ((dMax : ℝ) / 2) * 2 * ((dMax : ℝ) + 2 * D_R) ≤ (1 / 8) * s :=
      calc A * C_q * q ^ ((dMax : ℝ) / 2) * 2 * ((dMax : ℝ) + 2 * D_R)
          = (A * q ^ ((dMax : ℝ) / 2)) * (2 * C_q * ((dMax : ℝ) + 2 * D_R)) := by ring
        _ ≤ (A * q ^ ((g : ℝ) / 2)) * (2 * C_q * ((g : ℝ) + 2 * D_R)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqd hA_pos.le)
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by positivity) (by positivity)
        _ ≤ (s * Real.exp (-(ε * Real.log q) * (g : ℝ))) * (2 * C_q * ((g : ℝ) + 2 * D_R)) :=
            mul_le_mul_of_nonneg_right hAq_exp (by positivity)
        _ = s * (2 * C_q * ((g : ℝ) + 2 * D_R) * Real.exp (-(ε * Real.log q) * (g : ℝ))) := by
            ring
        _ ≤ s * (1 / 8) := mul_le_mul_of_nonneg_left herr hs_pos.le
        _ = (1 / 8) * s := by ring
    have hstep : A ^ 2 * (C_q * q ^ ((dMax : ℝ) / 2)) *
          (2 * ((dMax : ℝ) + 2 * D_R) * s / (2 * g + 1)) ≤
        (1 / 8 : ℝ) * A * (s * s / (2 * g + 1)) := by
      have : A ^ 2 * (C_q * q ^ ((dMax : ℝ) / 2)) * (2 * ((dMax : ℝ) + 2 * D_R) * s / (2 * g + 1)) =
          (A * C_q * q ^ ((dMax : ℝ) / 2) * 2 * ((dMax : ℝ) + 2 * D_R)) *
            (A * s / (2 * g + 1)) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_right hcore (by positivity)).trans_eq (by ring)
    have hπ_cmp : (1 / 8 : ℝ) * A * (s * s / (2 * g + 1)) ≤ (1 / 4 : ℝ) * π * A := by
      have h1 : s * s / (2 * (g : ℝ) + 1) ≤ 2 * π := by
        rw [← hq2g1]
        have hπ_low' : q ^ (2 * g + 1) / (2 * (2 * (g : ℝ) + 1)) ≤ π := by simpa using hπ_low
        rw [div_le_iff₀ (by positivity)] at hπ_low' ⊢
        linarith
      calc (1 / 8 : ℝ) * A * (s * s / (2 * (g : ℝ) + 1))
          ≤ (1 / 8 : ℝ) * A * (2 * π) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 4 : ℝ) * π * A := by ring
    exact hstep.trans hπ_cmp
  have herr1 : 2 * (2 * D_R) * A ^ 2 * s / (2 * g + 1) ≤ (1 / 2 : ℝ) * π * A := by
    have h1 : 2 * (2 * D_R) * A ^ 2 * s / (2 * g + 1) ≤
        A ^ 2 * (C_q * q ^ ((g : ℝ) / 2)) * (2 * ((g : ℝ) + 2 * D_R) * s / (2 * g + 1)) := by
      have hqg1 : 1 ≤ q ^ ((g : ℝ) / 2) := Real.one_le_rpow hq1.le (by positivity)
      have hCq_qg : 1 ≤ C_q * q ^ ((g : ℝ) / 2) :=
        one_le_mul_of_one_le_of_one_le hCq_gt1.le hqg1
      have h4D : 2 * (2 * D_R) ≤ C_q * q ^ ((g : ℝ) / 2) * (2 * ((g : ℝ) + 2 * D_R)) := by
        have hmul := mul_le_mul hCq_qg (show 2 * (2 * D_R) ≤ 2 * ((g : ℝ) + 2 * D_R) by linarith)
          (by positivity) (by positivity)
        linarith
      rw [show 2 * (2 * D_R) * A ^ 2 * s / (2 * g + 1) =
            (2 * (2 * D_R)) * (A ^ 2 * s / (2 * g + 1)) by ring,
          show A ^ 2 * (C_q * q ^ ((g : ℝ) / 2)) * (2 * ((g : ℝ) + 2 * D_R) * s / (2 * g + 1)) =
            (C_q * q ^ ((g : ℝ) / 2) * (2 * ((g : ℝ) + 2 * D_R))) *
              (A ^ 2 * s / (2 * g + 1)) by ring]
      exact mul_le_mul_of_nonneg_right h4D (by positivity)
    have hπA : 0 ≤ π * A := mul_nonneg hπ_pos.le hA_pos.le
    linarith [herr_d g le_rfl]
  have hdiag_low : A * (galSumSigma σ R / A - 1) ≤ centralDiagSigma F g σ R := by
    have hgd := galSumSigma_le_centralDiagSigma_add hσ g fun M hM ↦ (hR M hM).1
    have hAq : A * q ^ (-(g : ℝ) / 2) ≤ 1 := by
      calc A * q ^ (-(g : ℝ) / 2)
          ≤ q ^ ((g : ℝ) * (1 / 2 - ε)) * q ^ (-(g : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hR_card (Real.rpow_nonneg hq_pos.le _)
        _ = q ^ (-ε * (g : ℝ)) := by rw [← Real.rpow_add hq_pos]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1.le
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε0.le) (Nat.cast_nonneg g))
    have hdiv : galSumSigma σ R / A ≤
        centralDiagSigma F g σ R / A + A * q ^ (-(g : ℝ) / 2) := by
      have h1 : galSumSigma σ R / A ≤
          (centralDiagSigma F g σ R + A ^ 2 * q ^ (-(g : ℝ) / 2)) / A :=
        div_le_div_of_nonneg_right hgd hA_pos.le
      refine h1.trans_eq ?_; field_simp [hA_pos.ne']
    exact (mul_le_mul_of_nonneg_left (by linarith) hA_pos.le).trans_eq
      (mul_div_cancel₀ _ hA_pos.ne')
  have hR_proj : ∀ M ∈ R, M.Monic ∧ (M.natDegree : ℝ) ≤ D_R ∧
      ∀ P : F[X], Irreducible P → P ∣ M → P.natDegree < 2 * g + 1 :=
    fun M hM ↦ ⟨(hR M hM).1, (hR M hM).2.2.1, (hR M hM).2.2.2⟩
  have hS21 : π * A * (galSumSigma σ R / A - 5 / 4) ≤ centralS2PartSigma F g g σ R := by
    have h1 := centralS2PartSigma_ge h2 (le_rfl : g ≤ g)
      (sum_monicPolysLeNatDegree_inv_rpow_le F hσ g) hR_proj
    have h2' := mul_le_mul_of_nonneg_left hdiag_low hπ_pos.le
    have hpiA : π * (A * (galSumSigma σ R / A - 1)) = π * A * (galSumSigma σ R / A - 1) := by ring
    linarith [herr_d g le_rfl]
  have hS22 : -(1 / 4 : ℝ) * π * A ≤
      q ^ ((g : ℝ) * (1 - 2 * σ)) * centralS2PartSigma F g (g - 1) (1 - σ) R := by
    set c : ℝ := q ^ ((g : ℝ) * (1 - 2 * σ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hq_pos _
    set W2 : ℝ := ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
      ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹
    have h1 := centralS2PartSigma_ge h2 (Nat.sub_le g 1) (le_refl W2) hR_proj
    have h1_mul := mul_le_mul_of_nonneg_left h1 hc_pos.le
    have hcW2 : c * W2 ≤ C_q * q ^ (((g - 1 : ℕ) : ℝ) / 2) :=
      mul_sum_monicPolysLeNatDegree_dual_le F (Nat.sub_le g 1) hσ
    have hdiag_nn : 0 ≤ c * (π * centralDiagSigma F (g - 1) (1 - σ) R) :=
      mul_nonneg hc_pos.le (mul_nonneg hπ_pos.le (centralDiagSigma_nonneg (g - 1) (1 - σ) R))
    have hE_nn : 0 ≤ A ^ 2 * (2 * (((g - 1 : ℕ) : ℝ) + 2 * D_R) * s / (2 * g + 1)) := by
      positivity
    have herr2 : c * (A ^ 2 * W2 * (2 * (((g - 1 : ℕ) : ℝ) + 2 * D_R) * s / (2 * g + 1))) ≤
        (1 / 4 : ℝ) * π * A := by
      calc c * (A ^ 2 * W2 * (2 * (((g - 1 : ℕ) : ℝ) + 2 * D_R) * s / (2 * g + 1)))
          = (c * W2) * (A ^ 2 * (2 * (((g - 1 : ℕ) : ℝ) + 2 * D_R) * s / (2 * g + 1))) := by ring
        _ ≤ (C_q * q ^ (((g - 1 : ℕ) : ℝ) / 2)) *
              (A ^ 2 * (2 * (((g - 1 : ℕ) : ℝ) + 2 * D_R) * s / (2 * g + 1))) :=
            mul_le_mul_of_nonneg_right hcW2 hE_nn
        _ = A ^ 2 * (C_q * q ^ (((g - 1 : ℕ) : ℝ) / 2)) *
              (2 * (((g - 1 : ℕ) : ℝ) + 2 * D_R) * s / (2 * g + 1)) := by ring
        _ ≤ (1 / 4 : ℝ) * π * A := herr_d (g - 1) (Nat.sub_le g 1)
    rw [mul_sub] at h1_mul
    linarith
  have hS2_low : (1 / 4 : ℝ) * π * A * (galSumSigma σ R / A) ≤ centralS2Sigma F g σ R := by
    rw [centralS2Sigma_eq_add h2 hg σ R]
    have hlin : (1 / 4 : ℝ) * (galSumSigma σ R / A) ≤ (galSumSigma σ R / A - 5 / 4) - 1 / 4 := by
      linarith
    have := mul_le_mul_of_nonneg_left hlin (mul_nonneg hπ_pos.le hA_pos.le)
    linarith [show π * A * ((1 / 4 : ℝ) * (galSumSigma σ R / A)) =
      (1 / 4 : ℝ) * π * A * (galSumSigma σ R / A) by ring,
      show π * A * (galSumSigma σ R / A - 5 / 4 - 1 / 4) =
        π * A * (galSumSigma σ R / A - 5 / 4) - (1 / 4 : ℝ) * π * A by ring]
  have hS1_low : (1 / 2 : ℝ) * π * A ≤ centralS1 F g R := by linarith [centralS1_ge h2 g hR]
  have hS1_high : centralS1 F g R ≤ 2 * π * A := by linarith [centralS1_le h2 g hR]
  have hS1_pos : 0 < centralS1 F g R := lt_of_lt_of_le (by positivity) hS1_low
  refine ⟨hS1_pos, ?_⟩
  calc (1 / 8 : ℝ) * (galSumSigma σ R / A)
      = ((1 / 4 : ℝ) * π * A * (galSumSigma σ R / A)) / (2 * π * A) := by
        field_simp [hπ_pos.ne', hA_pos.ne']; ring
    _ ≤ centralS2Sigma F g σ R / centralS1 F g R :=
        div_le_div₀ (le_trans (mul_nonneg (by positivity)
          (div_nonneg (galSumSigma_nonneg σ R) hA_pos.le)) hS2_low) hS2_low hS1_pos hS1_high

private lemma large_g_log_bounds_sigma {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {N₀ g : ℕ} (hg_pos : (0 : ℝ) < (g : ℝ))
    (hg_a : Real.log (2 * (N₀ : ℝ) + 4) + Real.log 2 / θ + 2 ≤ a * (g : ℝ))
    (hg_exp2 : Real.exp (Real.exp (max (max (max (|Real.log a| / θ) (|Real.log (a / 2)| / θ)) 2)
      (max (Real.log 2 / θ) 2))) ≤ (g : ℝ)) :
    let N := Nat.floor (Real.exp (a * (g : ℝ)))
    N₀ ≤ N ∧ 0 < Real.log (g : ℝ) ∧ 2 ≤ Real.log (Real.log (g : ℝ)) ∧
      1 < Real.log (N : ℝ) ∧ Real.log (N : ℝ) ≤ a * (g : ℝ) ∧
      (1 - θ) * (a * (g : ℝ)) ≤ Real.log (N : ℝ) ∧
      1 < Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ (1 + θ) * Real.log (g : ℝ) ∧
      (1 - θ) * Real.log (Real.log (g : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
  set T_log : ℝ := max (max (|Real.log a| / θ) (|Real.log (a / 2)| / θ)) 2
  have hg_L₁ : Real.exp (max T_log (max (Real.log 2 / θ) 2)) ≤ Real.log (g : ℝ) :=
    (Real.le_log_iff_exp_le hg_pos).mpr hg_exp2
  have hg_L₁_pos : 0 < Real.log (g : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hg_L₁
  have hg_L₂ : max T_log (max (Real.log 2 / θ) 2) ≤ Real.log (Real.log (g : ℝ)) :=
    (Real.le_log_iff_exp_le hg_L₁_pos).mpr hg_L₁
  have hg_L₂_ge2 : 2 ≤ Real.log (Real.log (g : ℝ)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hg_L₂)
  have hg_L₁_ge : T_log ≤ Real.log (g : ℝ) :=
    ((le_max_left _ _).trans hg_L₂).trans
      (by linarith [Real.log_le_sub_one_of_pos hg_L₁_pos])
  set X_val : ℝ := Real.exp (a * (g : ℝ))
  set N : ℕ := Nat.floor X_val
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogN_nn : 0 ≤ Real.log (2 * (N₀ : ℝ) + 4) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
  have hX_ge : 2 * (N₀ : ℝ) + 4 ≤ X_val := by
    dsimp only [X_val]
    rw [← Real.exp_log (by positivity : 0 < 2 * (N₀ : ℝ) + 4)]
    exact Real.exp_le_exp.mpr (by linarith [div_nonneg hlog2_nn hθ0.le])
  have hN_ge_N₀ : N₀ ≤ N := by
    have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by have := Nat.sub_one_lt_floor X_val; linarith
    exact_mod_cast h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := Nat.sub_one_lt_floor X_val; linarith
  have hN_half : X_val / 2 ≤ (N : ℝ) := by have := Nat.sub_one_lt_floor X_val; linarith
  have hL₁_up : Real.log (N : ℝ) ≤ a * (g : ℝ) :=
    (Real.log_le_log hN_pos (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hL₁_lo : (1 - θ) * (a * (g : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : a * (g : ℝ) - Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp (a * (g : ℝ)), ← Real.log_div (Real.exp_pos _).ne' two_ne_zero]
      exact Real.log_le_log (by positivity) hN_half
    have h2' : Real.log 2 ≤ θ * (a * (g : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (show Real.log 2 / θ ≤ a * (g : ℝ) by linarith) hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    linarith
  have hL₁_pos : 1 < Real.log (N : ℝ) := by
    have hag2 : 2 ≤ a * (g : ℝ) := by linarith [div_nonneg hlog2_nn hθ0.le]
    have hmul := mul_le_mul (show (3 / 4 : ℝ) ≤ 1 - θ by linarith) hag2 (by norm_num) (by linarith)
    linarith
  have hL₂_up : Real.log (Real.log (N : ℝ)) ≤ (1 + θ) * Real.log (g : ℝ) := by
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log a + Real.log (g : ℝ) := by
      rw [← Real.log_mul ha.ne' hg_pos.ne']
      exact Real.log_le_log (by linarith) hL₁_up
    have h2' : Real.log a ≤ θ * Real.log (g : ℝ) := by
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_left _ _).trans
        hg_L₁_ge)) hθ0.le
      rw [mul_div_cancel₀ _ hθ0.ne'] at this
      exact (le_abs_self _).trans this
    linarith
  have hL₂_lo : (1 - θ) * Real.log (g : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have hhalf_g : (a / 2) * (g : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith)
        (mul_nonneg ha.le hg_pos.le)
      linarith
    have h1 : Real.log (a / 2) + Real.log (g : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      rw [← Real.log_mul (by positivity) hg_pos.ne']
      exact Real.log_le_log (by positivity) hhalf_g
    have h2' : -Real.log (a / 2) ≤ θ * Real.log (g : ℝ) := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_left _ _).trans
        hg_L₁_ge)) hθ0.le
      rw [mul_div_cancel₀ _ hθ0.ne'] at this
      exact (neg_le_abs _).trans this
    linarith
  have hL₂_pos : 1 < Real.log (Real.log (N : ℝ)) := by
    have hgL1_2 : 2 ≤ Real.log (g : ℝ) := (le_max_right _ _).trans hg_L₁_ge
    have hmul := mul_le_mul (show (3 / 4 : ℝ) ≤ 1 - θ by linarith) hgL1_2
      (by norm_num) (by linarith)
    linarith
  have hL₃_lo : (1 - θ) * Real.log (Real.log (g : ℝ)) ≤
      Real.log (Real.log (Real.log (N : ℝ))) := by
    have hhalf_L : Real.log (g : ℝ) / 2 ≤ Real.log (Real.log (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith) hg_L₁_pos.le
      linarith
    have h1 : Real.log (Real.log (g : ℝ)) - Real.log 2 ≤
        Real.log (Real.log (Real.log (N : ℝ))) := by
      rw [← Real.log_div hg_L₁_pos.ne' two_ne_zero]
      exact Real.log_le_log (by positivity) hhalf_L
    have h2' : Real.log 2 ≤ θ * Real.log (Real.log (g : ℝ)) := by
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_right _ _).trans
        hg_L₂)) hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    linarith
  exact ⟨hN_ge_N₀, hg_L₁_pos, hg_L₂_ge2, hL₁_pos, hL₁_up, hL₁_lo, hL₂_pos, hL₂_up, hL₃_lo⟩

private lemma large_g_deg_lt_and_err_sigma (F : Type*) [Field F] [Finite F]
    {a ε γ C_deg : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (hγ1 : γ < 1) (hC_deg : 0 < C_deg)
    {g N : ℕ} (hg1 : 1 ≤ g)
    (hL₁_pos : 1 < Real.log (N : ℝ)) (hL₁_up : Real.log (N : ℝ) ≤ a * (g : ℝ))
    (hL₂_pos : 1 < Real.log (Real.log (N : ℝ)))
    (hL₂_up2 : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (g : ℝ))
    (hg_deg : (8 / Real.log (Nat.card F) + 5) ^ 2 ≤ (g : ℝ))
    (hg_err : 24 * (16 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
      (1 + 2 * C_deg * a ^ 2)) / (ε * Real.log (Nat.card F)) ^ 3 ≤ (g : ℝ)) :
    galBaseDeg F N + galKMax N γ + 1 < 2 * g + 1 ∧
      2 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
        Real.exp (-(ε * Real.log (Nat.card F)) * (g : ℝ)) ≤ 1 / 8 := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  set C_q : ℝ := Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)
  set c_exp : ℝ := ε * Real.log (Nat.card F)
  set M_err : ℝ := 16 * C_q * (1 + 2 * C_deg * a ^ 2)
  set M_deg : ℝ := 8 / Real.log (Nat.card F) + 4
  have hdeg_lt : galBaseDeg F N + galKMax N γ + 1 < 2 * g + 1 := by
    have hL₂_le : Real.log (Real.log (N : ℝ)) ≤ 4 * Real.sqrt (g : ℝ) := by
      have := log_le_two_sqrt_self' hg_pos; linarith
    have hbase : (galBaseDeg F N : ℝ) ≤ 8 / Real.log (Nat.card F) * Real.sqrt (g : ℝ) := by
      have h1mul : 1 < Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
        one_lt_mul_of_lt_of_le hL₁_pos hL₂_pos.le
      have hfl : (galBaseDeg F N : ℝ) ≤
          Real.logb (Nat.card F) (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
        Nat.floor_le (Real.logb_pos hq h1mul).le
      have hlogL₂ : Real.log (Real.log (Real.log (N : ℝ))) ≤
          Real.log (Real.log (N : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Real.log (N : ℝ)))]
      rw [Real.logb, Real.log_mul (by linarith) (by linarith)] at hfl
      have hnum : Real.log (Real.log (N : ℝ)) + Real.log (Real.log (Real.log (N : ℝ))) ≤
          8 * Real.sqrt (g : ℝ) := by linarith
      exact hfl.trans ((div_le_div_of_nonneg_right hnum hlq.le).trans_eq (by ring))
    have hkmax : (galKMax N γ : ℝ) ≤ 4 * Real.sqrt (g : ℝ) := by
      have hfl : (galKMax N γ : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ γ :=
        Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      have hpow : (Real.log (Real.log (N : ℝ))) ^ γ ≤ Real.log (Real.log (N : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL₂_pos.le hγ1.le
      exact hfl.trans (hpow.trans hL₂_le)
    have hsr : M_deg + 1 ≤ Real.sqrt (g : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ M_deg + 1 by dsimp only [M_deg]; positivity)]
      exact Real.sqrt_le_sqrt
        (by dsimp only [M_deg]; rw [add_assoc, show (4 : ℝ) + 1 = 5 by norm_num]; exact hg_deg)
    have hsum : ((galBaseDeg F N + galKMax N γ + 1 : ℕ) : ℝ) < (2 * g + 1 : ℝ) := by
      have h1 : 1 ≤ Real.sqrt (g : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hg1)
      have hmul : (M_deg + 1) * Real.sqrt (g : ℝ) ≤ Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
        mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)
      have hsqg : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hg_pos.le
      have hle_g : M_deg * Real.sqrt (g : ℝ) + 1 ≤ (g : ℝ) := by linarith
      push_cast; dsimp only [M_deg] at hle_g; linarith
    exact_mod_cast hsum
  have herr_bound : 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
      Real.exp (-c_exp * (g : ℝ)) ≤ 1 / 8 := by
    have hc_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
    have hlogN2 : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤ a ^ 2 * (g : ℝ) ^ 2 := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (N : ℝ))]
      have hmul := mul_le_mul hL₁_up (h1.trans hL₁_up) (by linarith) (by positivity)
      linarith [show a * (g : ℝ) * (a * (g : ℝ)) = a ^ 2 * (g : ℝ) ^ 2 by ring]
    have hg_cub : (g : ℝ) ^ 3 * Real.exp (-c_exp * (g : ℝ)) ≤ 6 / c_exp ^ 3 := by
      have h1 := Real.pow_div_factorial_le_exp (c_exp * (g : ℝ)) (by positivity) 3
      rw [mul_pow, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num)] at h1
      rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hc_pos 3)]
      linarith
    have hg_sq : (g : ℝ) ^ 2 * Real.exp (-c_exp * (g : ℝ)) ≤ 6 / (c_exp ^ 3 * (g : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (pow_pos hc_pos 3) hg_pos)]
      have := (le_div_iff₀' (pow_pos hc_pos 3)).mp hg_cub
      linarith [show c_exp ^ 3 * (g : ℝ) * ((g : ℝ) ^ 2 * Real.exp (-c_exp * (g : ℝ))) =
        c_exp ^ 3 * ((g : ℝ) ^ 3 * Real.exp (-c_exp * (g : ℝ))) by ring]
    have hCq_pos : 0 < C_q := by
      have : 1 < Real.sqrt (Nat.card F) := by rw [Real.lt_sqrt zero_le_one]; linarith
      dsimp only [C_q]; positivity
    have hpoly : 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) ≤
        (M_err / 8) * (g : ℝ) ^ 2 := by
      have h1g : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have hg_sq_le : (g : ℝ) ≤ (g : ℝ) ^ 2 :=
        (le_mul_of_one_le_left hg_pos.le h1g).trans_eq (sq _).symm
      have hsub : (g : ℝ) + 2 * (C_deg * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
          (1 + 2 * C_deg * a ^ 2) * (g : ℝ) ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hlogN2 (by positivity : 0 ≤ 2 * C_deg)
        linarith
      calc 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N)))
          = 2 * C_q * ((g : ℝ) + 2 * (C_deg * (Real.log N * Real.log (Real.log N)))) := by ring
        _ ≤ 2 * C_q * ((1 + 2 * C_deg * a ^ 2) * (g : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (M_err / 8) * (g : ℝ) ^ 2 := by dsimp only [M_err]; ring
    have hM_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
    have hfrac : M_err * (6 / (c_exp ^ 3 * (g : ℝ))) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (mul_pos (pow_pos hc_pos 3) hg_pos)]
      have := (div_le_iff₀ (pow_pos hc_pos 3)).mp hg_err
      linarith
    calc 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
          Real.exp (-c_exp * (g : ℝ))
        ≤ ((M_err / 8) * (g : ℝ) ^ 2) * Real.exp (-c_exp * (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (M_err * ((g : ℝ) ^ 2 * Real.exp (-c_exp * (g : ℝ)))) / 8 := by ring
      _ ≤ (M_err * (6 / (c_exp ^ 3 * (g : ℝ)))) / 8 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg_sq hM_nn) (by norm_num)
      _ ≤ 1 / 8 := by linarith
  exact ⟨hdeg_lt, by simpa only [C_q, c_exp, mul_assoc] using herr_bound⟩

private lemma large_g_exp_cmp_sigma {a θ δ B_target B_src : ℝ}
    (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (hδ : 0 < δ) (hBsrc : 0 < B_src)
    (hcoef : B_target - δ / 2 ≤ B_src * (1 - 2 * θ) * Real.sqrt a)
    {g N : ℕ} (hg_pos : (0 : ℝ) < (g : ℝ)) (hg_L₁_pos : 0 < Real.log (g : ℝ))
    (hg_L₂_ge2 : 2 ≤ Real.log (Real.log (g : ℝ)))
    (hL₁_lo : (1 - θ) * (a * (g : ℝ)) ≤ Real.log (N : ℝ)) (hL₁_pos : 1 < Real.log (N : ℝ))
    (hL₂_up : Real.log (Real.log (N : ℝ)) ≤ (1 + θ) * Real.log (g : ℝ))
    (hL₂_pos : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_lo : (1 - θ) * Real.log (Real.log (g : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hg_Q : (2 * (max (2 * Real.log 8 / δ)
      (1 / (B_src * (1 - 2 * θ) * Real.sqrt a))) ^ 2) ^ 2 ≤ (g : ℝ)) :
    1 ≤ B_src *
        Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N)) ∧
      Real.exp ((B_target - δ) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))) ≤
        (1 / 8 : ℝ) * Real.exp (B_src *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N))) := by
  set T_Q1 : ℝ := 2 * Real.log 8 / δ
  set T_Q : ℝ := max T_Q1 (1 / (B_src * (1 - 2 * θ) * Real.sqrt a))
  set Q_g := Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))
  set Q_N := Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
    Real.log (Real.log (N : ℝ)))
  have hL₃_pos : 0 ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
    mul_nonneg (by linarith) (by linarith) |>.trans hL₃_lo
  have hQ_cmp : (1 - 2 * θ) * Real.sqrt a * Q_g ≤ Q_N := by
    have hsq_coef : (1 - 2 * θ) ^ 2 * (1 + θ) ≤ (1 - θ) ^ 2 := by
      have hdiff : (1 - θ) ^ 2 - (1 - 2 * θ) ^ 2 * (1 + θ) = θ * (1 + θ - 4 * θ ^ 2) := by ring
      have h4t : 4 * θ ^ 2 ≤ 1 := by
        have h1 : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq' (by linarith) hθ4
        linarith
      have hpos : 0 ≤ θ * (1 + θ - 4 * θ ^ 2) := mul_nonneg hθ0 (by linarith)
      linarith
    have hprod : ((1 - θ) ^ 2 / (1 + θ)) * a *
          ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) ≤
        Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
          Real.log (Real.log (N : ℝ)) := by
      have hnum : (1 - θ) ^ 2 * (a * (g : ℝ) * Real.log (Real.log (g : ℝ))) ≤
          Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) := by
        have h1 : (1 - θ) * (a * (g : ℝ)) * ((1 - θ) * Real.log (Real.log (g : ℝ))) ≤
            Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) :=
          mul_le_mul hL₁_lo hL₃_lo (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      have hdiv : ((1 - θ) ^ 2 * (a * (g : ℝ) * Real.log (Real.log (g : ℝ)))) /
            ((1 + θ) * Real.log (g : ℝ)) ≤
          (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) /
            Real.log (Real.log (N : ℝ)) :=
        div_le_div₀ (mul_nonneg (by linarith) hL₃_pos) hnum (by linarith) hL₂_up
      exact hdiv.trans_eq' (by field_simp)
    have hg_rat_nn : 0 ≤ (g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ) :=
      div_nonneg (mul_nonneg hg_pos.le (by linarith)) hg_L₁_pos.le
    have hsq_full : ((1 - 2 * θ) * Real.sqrt a * Q_g) ^ 2 ≤ Q_N ^ 2 := by
      have hQN_nn : 0 ≤ Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
          Real.log (Real.log (N : ℝ)) :=
        div_nonneg (mul_nonneg (by linarith) hL₃_pos) (by linarith)
      rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hg_rat_nn, Real.sq_sqrt hQN_nn]
      have hθ1 : 0 < 1 + θ := by linarith
      calc (1 - 2 * θ) ^ 2 * a * ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))
          ≤ ((1 - θ) ^ 2 / (1 + θ)) * a *
              ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hθ1).mpr hsq_coef)
              (mul_nonneg ha.le hg_rat_nn)
        _ ≤ Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
              Real.log (Real.log (N : ℝ)) := hprod
    have hsr := Real.sqrt_le_sqrt hsq_full
    rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
  have hQ_ge : T_Q ≤ Q_g := by
    have hTQ1_nn : 0 ≤ T_Q1 := by
      have hln8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      dsimp only [T_Q1]; positivity
    have hTQ_nn : 0 ≤ T_Q := le_trans hTQ1_nn (le_max_left _ _)
    have hsq : 2 * T_Q ^ 2 ≤ Real.sqrt (g : ℝ) := by
      have h2' := Real.sqrt_le_sqrt hg_Q
      rwa [Real.sqrt_sq (by positivity)] at h2'
    have h1 : T_Q ^ 2 * Real.log (g : ℝ) ≤ (g : ℝ) * Real.log (Real.log (g : ℝ)) := by
      have hg1 : (g : ℝ) ≤ (g : ℝ) * Real.log (Real.log (g : ℝ)) :=
        le_mul_of_one_le_right hg_pos.le (by linarith)
      have hmul1 : T_Q ^ 2 * Real.log (g : ℝ) ≤ T_Q ^ 2 * (2 * Real.sqrt (g : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_le_two_sqrt_self' hg_pos) (sq_nonneg T_Q)
      have hmul2 : (2 * T_Q ^ 2) * Real.sqrt (g : ℝ) ≤
          Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      have hsqg : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) :=
        Real.mul_self_sqrt hg_pos.le
      linarith
    have hsr := Real.sqrt_le_sqrt ((le_div_iff₀ hg_L₁_pos).mpr h1)
    rwa [Real.sqrt_sq hTQ_nn] at hsr
  have hlog8 : Real.log 8 ≤ (δ / 2) * Q_g := by
    have h1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hQ_ge) (by positivity : 0 ≤ δ / 2)
    rwa [show (δ / 2) * T_Q1 = Real.log 8 by dsimp only [T_Q1]; field_simp [hδ.ne']] at h1
  have hQN_ge1 : 1 ≤ B_src * Q_N := by
    have hpos_c : 0 < B_src * (1 - 2 * θ) * Real.sqrt a :=
      mul_pos (mul_pos hBsrc (by linarith)) (Real.sqrt_pos.mpr ha)
    have h1 : 1 ≤ B_src * (1 - 2 * θ) * Real.sqrt a * Q_g := by
      have hle := (div_le_iff₀' hpos_c).mp ((le_max_right _ _).trans hQ_ge)
      linarith
    have h2' := mul_le_mul_of_nonneg_left hQ_cmp hBsrc.le
    linarith [show B_src * ((1 - 2 * θ) * Real.sqrt a * Q_g) =
      B_src * (1 - 2 * θ) * Real.sqrt a * Q_g by ring]
  have hmain : (B_target - δ) * Q_g ≤ B_src * Q_N - Real.log 8 := by
    have h1 := mul_le_mul_of_nonneg_left hQ_cmp hBsrc.le
    have h2' : (B_target - δ / 2) * Q_g ≤ B_src * ((1 - 2 * θ) * Real.sqrt a * Q_g) :=
      (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)).trans_eq (by ring)
    linarith
  rw [show (1 / 8 : ℝ) = Real.exp (-Real.log 8) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
    ← Real.exp_add]
  exact ⟨hQN_ge1, Real.exp_le_exp.mpr (by linarith)⟩

/-- **Unified Sharp Repaired Theorem 1.1 for all $\kappa \ge 0$ (`arXiv:2609.18452v3`,
`New_version.tex`, Theorem 1.1, lines 276–287)**:
for every odd-characteristic finite field `F`, every `κ ≥ 0`, `ε ∈ (0, 1 / 2)`, and `δ > 0`,
for all sufficiently large `g`, there exists `P ∈ monicIrreduciblesFinset F (2 * g + 1)` with
$$|L(1/2 + \kappa / \ln g, \chi_P)| \ge
  \exp\!\left(\left(2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q} - \delta\right)
    \sqrt{\frac{g \ln_2 g}{\ln g}}\right).$$
This unifies the $\kappa = 0$ and $\kappa > 0$ regimes of Theorem 1.1 via the generalized Gál sum
$S_\sigma$ (`galSumSigma`) with the sharp constant $2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q}$.
-/
theorem theorem_1_1_repaired_kappa (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Real.exp ((2 * Real.exp (-κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) - δ) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
          |Polynomial.quadLFunctionReal P (1 / 2 + κ / Real.log g)| := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set a : ℝ := (1 / 2 - ε) * Real.log (Nat.card F)
  have ha : 0 < a := mul_pos (by linarith) hlq
  set Eκ : ℝ := Real.exp (-κ)
  have hEκ_pos : 0 < Eκ := Real.exp_pos _
  have hEκ_le1 : Eκ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set η : ℝ := min (Eκ / 2) (δ / (8 * Real.sqrt a + 1))
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη_Eκ : η ≤ Eκ / 2 := min_le_left _ _
  have hη_a : η * Real.sqrt a ≤ δ / 8 := by
    have h1 : η ≤ δ / (8 * Real.sqrt a + 1) := min_le_right _ _
    have h2' := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg a)
    have h3 : (δ / (8 * Real.sqrt a + 1)) * Real.sqrt a ≤ δ / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg a]
    exact h2'.trans h3
  set θ : ℝ := min (1 / 10)
    (min (δ / (32 * Real.sqrt a + 1))
      (min (δ / (16 * (κ + 1) * Real.sqrt a + 1)) (1 / (4 * (κ + 1)))))
  have hθ0 : 0 < θ := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hθ4 : θ ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hθ10 : θ ≤ 1 / 10 := min_le_left _ _
  have hθκ_quarter : θ * κ ≤ 1 / 4 := by
    have h1 : θ ≤ 1 / (4 * (κ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2' := mul_le_mul_of_nonneg_right h1 hκ
    have h3 : (1 / (4 * (κ + 1))) * κ ≤ 1 / 4 := by
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h2'.trans h3
  have hθ_a : 4 * θ * Real.sqrt a ≤ δ / 8 := by
    have h1 : θ ≤ δ / (32 * Real.sqrt a + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) (Real.sqrt_nonneg a)
    have h3 : 4 * (δ / (32 * Real.sqrt a + 1)) * Real.sqrt a ≤ δ / 8 := by
      calc 4 * (δ / (32 * Real.sqrt a + 1)) * Real.sqrt a
          = (4 * δ * Real.sqrt a) / (32 * Real.sqrt a + 1) := by ring
        _ ≤ δ / 8 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
            (by nlinarith [Real.sqrt_nonneg a])
    exact h2'.trans h3
  have hθκ_a : 2 * θ * κ * Real.sqrt a ≤ δ / 8 := by
    have h1 : θ ≤ δ / (16 * (κ + 1) * Real.sqrt a + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)) (Real.sqrt_nonneg a)
    have h3 : 2 * κ * (δ / (16 * (κ + 1) * Real.sqrt a + 1)) * Real.sqrt a ≤ δ / 8 := by
      calc 2 * κ * (δ / (16 * (κ + 1) * Real.sqrt a + 1)) * Real.sqrt a
          = (2 * κ * δ * Real.sqrt a) / (16 * (κ + 1) * Real.sqrt a + 1) := by ring
        _ ≤ δ / 8 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
            (by nlinarith [Real.sqrt_nonneg a])
    linarith
  set κ' : ℝ := (1 + θ) * κ
  have hκ'_nn : 0 ≤ κ' := mul_nonneg (by linarith) hκ
  have hκ'_le : κ' ≤ 2 * κ := by dsimp only [κ']; nlinarith
  set B_src : ℝ := 2 * Real.exp (-κ') - η
  have hEκ'_ge : Eκ * (1 - θ * κ) ≤ Real.exp (-κ') := by
    have hrew : Real.exp (-κ') = Eκ * Real.exp (-(θ * κ)) := by
      dsimp only [Eκ, κ']; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(θ * κ))]) hEκ_pos.le
  have hBsrc_ge : Eκ ≤ B_src := by
    dsimp only [B_src]
    have h1 : (3 / 4 : ℝ) * Eκ ≤ Eκ * (1 - θ * κ) := by nlinarith
    linarith
  have hBsrc_pos : 0 < B_src := lt_of_lt_of_le hEκ_pos hBsrc_ge
  have hBsrc_le2 : B_src ≤ 2 := by
    have : Real.exp (-κ') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [B_src]; linarith
  have hcoef : 2 * Eκ * Real.sqrt a - δ / 2 ≤ B_src * (1 - 2 * θ) * Real.sqrt a := by
    have h1 : 2 * Eκ - 2 * θ * κ - η ≤ B_src := by
      dsimp only [B_src]
      have h2' : Eκ - θ * κ ≤ Eκ * (1 - θ * κ) := by
        nlinarith only [hEκ_le1, mul_nonneg hθ0.le hκ]
      linarith
    have h2' : 2 * Eκ - 2 * θ * κ - η - 4 * θ ≤ B_src * (1 - 2 * θ) := by
      have : B_src * (1 - 2 * θ) = B_src - 2 * θ * B_src := by ring
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg a)
    linarith
  obtain ⟨c, hc, γ, hγ0, hγ1, _, N₁, hN₁⟩ :=
    galSumSigma_galResonatorSet_ratio_lower F (K := 2 * κ) (by linarith) hη0
  obtain ⟨C_deg, hC_deg, N₂, hN₂⟩ := natDegree_le_of_mem_galResonatorSet F hc hγ0 hγ1
  set N₀ : ℕ := max N₁ N₂
  set C_q : ℝ := Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)
  set c_exp : ℝ := ε * Real.log (Nat.card F)
  set M_err : ℝ := 16 * C_q * (1 + 2 * C_deg * a ^ 2)
  set M_deg : ℝ := 8 / Real.log (Nat.card F) + 5
  set T_log : ℝ := max (max (|Real.log a| / θ) (|Real.log (a / 2)| / θ)) 2
  set T_Q : ℝ := max (2 * Real.log 8 / δ) (1 / (B_src * (1 - 2 * θ) * Real.sqrt a))
  set T_g : ℝ := max (max ((Real.log (2 * (N₀ : ℝ) + 4) + Real.log 2 / θ + 2) / a)
      (max (24 * M_err / c_exp ^ 3) (M_deg ^ 2)))
      (max ((2 * T_Q ^ 2) ^ 2)
        (Real.exp (Real.exp (max T_log (max (Real.log 2 / θ) 2)))))
  refine ⟨Nat.ceil T_g + 4, fun g hg ↦ ?_⟩
  have hg1 : 1 ≤ g := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg_real : T_g ≤ (g : ℝ) :=
    (Nat.le_ceil T_g).trans (by exact_mod_cast (by omega : Nat.ceil T_g ≤ g))
  have hg_a : Real.log (2 * (N₀ : ℝ) + 4) + Real.log 2 / θ + 2 ≤ a * (g : ℝ) :=
    (div_le_iff₀ ha).mp ((le_max_left _ _).trans ((le_max_left _ _).trans hg_real)) |>.trans_eq
      (by ring)
  have hg_err : 24 * M_err / c_exp ^ 3 ≤ (g : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg_real))
  have hg_deg : M_deg ^ 2 ≤ (g : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg_real))
  have hg_Q : (2 * T_Q ^ 2) ^ 2 ≤ (g : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hg_real)
  have hg_exp2 : Real.exp (Real.exp (max T_log (max (Real.log 2 / θ) 2))) ≤ (g : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hg_real)
  obtain ⟨hN_ge, hgL1, hgL2, hL1p, hL1u, hL1l, hL2p, hL2u, hL3l⟩ :=
    large_g_log_bounds_sigma ha hθ0 hθ4 hg_pos hg_a hg_exp2
  set N : ℕ := Nat.floor (Real.exp (a * (g : ℝ)))
  have hL2u2 : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (g : ℝ) :=
    hL2u.trans (mul_le_mul_of_nonneg_right (by linarith) hgL1.le)
  obtain ⟨hdeg_lt, herr⟩ :=
    large_g_deg_lt_and_err_sigma F ha hε0 hγ1 hC_deg hg1 hL1p hL1u hL2p hL2u2 hg_deg hg_err
  obtain ⟨hQN1, hexp⟩ :=
    large_g_exp_cmp_sigma ha hθ0.le hθ4 hδ hBsrc_pos hcoef hg_pos hgL1 hgL2 hL1l hL1p hL2u hL2p
      hL3l hg_Q
  set R := galResonatorSet F N c γ
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN_ge
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN_ge
  obtain ⟨hRN, hR1, hgal_all⟩ := hN₁ N hN1
  have hgal_ratio' := hgal_all κ' hκ'_nn hκ'_le
  set σ : ℝ := 1 / 2 + κ / Real.log (g : ℝ)
  set σ' : ℝ := 1 / 2 + κ' / Real.log (Real.log (N : ℝ))
  have hσ_ge : 1 / 2 ≤ σ := by dsimp only [σ]; linarith [div_nonneg hκ hgL1.le]
  have hσ_le_σ' : σ ≤ σ' := by
    dsimp only [σ, σ', κ']
    have hdiv : κ / Real.log (g : ℝ) ≤ (1 + θ) * κ / Real.log (Real.log (N : ℝ)) := by
      rw [div_le_div_iff₀ hgL1 (by linarith : 0 < Real.log (Real.log (N : ℝ)))]
      calc κ * Real.log (Real.log (N : ℝ))
          ≤ κ * ((1 + θ) * Real.log (g : ℝ)) := mul_le_mul_of_nonneg_left hL2u hκ
        _ = (1 + θ) * κ * Real.log (g : ℝ) := by ring
    linarith
  have hgal_mono : galSumSigma σ' R ≤ galSumSigma σ R :=
    galSumSigma_anti_sigma (fun M hM ↦ (galResonatorSet_monic_squarefree N c γ M hM).1.ne_zero)
      hσ_le_σ'
  have hgal_ratio : Real.exp (B_src *
        Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N))) ≤
      galSumSigma σ R / (R.card : ℝ) :=
    hgal_ratio'.trans (div_le_div_of_nonneg_right hgal_mono (Nat.cast_nonneg _))
  have hN_pow : (N : ℝ) ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 / 2 - ε)) := by
    refine (Nat.floor_le (Real.exp_pos _).le).trans_eq ?_
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; dsimp only [a]; ring
  have hR_card : (R.card : ℝ) ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 / 2 - ε)) :=
    (by exact_mod_cast hRN : (R.card : ℝ) ≤ (N : ℝ)).trans hN_pow
  have hR_spec : ∀ M ∈ R, M.Monic ∧ Squarefree M ∧
      (M.natDegree : ℝ) ≤ C_deg * Real.log N * Real.log (Real.log N) ∧
      ∀ P : F[X], Irreducible P → P ∣ M → P.natDegree < 2 * g + 1 := fun M hM ↦ by
    obtain ⟨hMm, hMs⟩ := galResonatorSet_monic_squarefree N c γ M hM
    obtain ⟨hMdeg, hMfac⟩ := hN₂ N hN2 M hM
    exact ⟨hMm, hMs, hMdeg, fun P hPi hPd ↦ (hMfac P hPi hPd).trans_lt hdeg_lt⟩
  have hgal2 : 2 ≤ galSumSigma σ R / (R.card : ℝ) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      ((Real.exp_le_exp.mpr hQN1).trans hgal_ratio)
  obtain ⟨hS1, hrat⟩ :=
    resonator_sigma_ratio_lower h2 hg1 hε0 hσ_ge hR1 hR_card hR_spec hgal2 herr
  obtain ⟨P, hPS, hP⟩ := centralS2Sigma_div_centralS1_le_max hS1
  refine ⟨P, hPS, ?_⟩
  calc Real.exp ((2 * Real.exp (-κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) - δ) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)))
      ≤ (1 / 8 : ℝ) * Real.exp (B_src *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
            Real.log (Real.log N))) := hexp
    _ ≤ (1 / 8 : ℝ) * (galSumSigma σ R / (R.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hgal_ratio (by norm_num)
    _ ≤ centralS2Sigma F g σ R / centralS1 F g R := hrat
    _ ≤ |Polynomial.quadLFunctionReal P σ| := hP

/-- Maximum (`Finset.sup'`) version of Unified Sharp Repaired Theorem 1.1 over
`monicIrreduciblesFinset F (2 * g + 1)` for all `κ ≥ 0`. -/
theorem theorem_1_1_repaired_kappa_max (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      Real.exp ((2 * Real.exp (-κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) - δ) *
        Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
        (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).sup'
          (monicIrreduciblesFinset_odd_nonempty F g)
          (fun P ↦ |Polynomial.quadLFunctionReal P (1 / 2 + κ / Real.log g)|) := by
  obtain ⟨g₀, hg₀⟩ := theorem_1_1_repaired_kappa F h2 hκ hε0 hε1 hδ
  exact ⟨g₀, fun g hg ↦ let ⟨P, hP, hle⟩ := hg₀ g hg
    hle.trans (Finset.le_sup'
      (fun Q ↦ |Polynomial.quadLFunctionReal Q (1 / 2 + κ / Real.log g)|) hP)⟩

/-- Complex `quadLFunction` norm version of Unified Sharp Repaired Theorem 1.1 for all `κ ≥ 0`. -/
theorem theorem_1_1_repaired_kappa_complex (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Real.exp ((2 * Real.exp (-κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) - δ) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
          ‖Polynomial.quadLFunction P ((1 / 2 + κ / Real.log g : ℝ) : ℂ)‖ := by
  obtain ⟨g₀, hg₀⟩ := theorem_1_1_repaired_kappa F h2 hκ hε0 hε1 hδ
  exact ⟨g₀, fun g hg ↦ let ⟨P, hP, hle⟩ := hg₀ g hg
    ⟨P, hP, hle.trans_eq (norm_quadLFunction_real P _).symm⟩⟩

end RepairedTheorem11Sigma

end

end Papers.arxiv_2609_18452
